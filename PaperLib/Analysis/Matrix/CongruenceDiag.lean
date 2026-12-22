/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order

import TauCeti.Analysis.Matrix.Hermitian.Signature.Continuity
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Simultaneous Congruence Diagonalization, Kronecker Inverse Differences, and `PosDef` Persistence

This module develops four reusable analytic matrix tools over `ℝ` and `RCLike` scalar fields on
top of `TauCeti.Analysis.Matrix.Sqrt`, `TauCeti.Analysis.Matrix.PosDef`,
`TauCeti.Analysis.Matrix.Hermitian.Signature.Continuity`, `TauCeti.LinearAlgebra.Matrix.Vec`,
and `Mathlib.Analysis.Matrix.Order`:

1. **Simultaneous congruence diagonalization** of a positive-definite matrix `S` and a
   Hermitian/symmetric matrix `A`: conjugating `A` by `(CFC.sqrt S)⁻¹` and applying the spectral
   theorem produces an invertible matrix `P` satisfying `Pᴴ * S * P = 1` and
   `Pᴴ * A * P = diagonal d` (and `Pᵀ * S * P = 1`, `Pᵀ * A * P = diagonal d` over `ℝ`), together
   with spectral positivity characterizations for `A`, `A - S`, and `A + S`.
2. **Kronecker inverse-difference positivity and induced linear equivalences**: for real matrices
   with `S.PosDef` and `(Ψ - S).PosDef`, simultaneous congruence diagonalization factors
   `(Ψ - S)⁻¹ ⊗ₖ (Ψ - S)⁻¹ - (Ψ + S)⁻¹ ⊗ₖ (Ψ + S)⁻¹` as a congruence of a strictly positive
   diagonal matrix by `P ⊗ₖ P`, establishing positive definiteness and hence bijectivity (and
   `ContinuousLinearEquiv`s) of the two-sided operators
   `X ↦ (Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹` and their invertible congruences
   `X ↦ (Φᵀ)⁻¹ * ((Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹) * Φ⁻¹` on both
   `Matrix n n ℝ` and `selfAdjoint (Matrix n n ℝ)`.
3. **Trace positivity and nondegeneracy**: extending `TauCeti`'s
   `Matrix.PosSemidef.trace_transpose_mul_mul_mul_nonneg` to the Hermitian setting
   `0 ≤ (Kᴴ * R * K * S).trace` and proving strict positivity and the nondegeneracy equivalence
   `(Kᵀ * R * K * S).trace = 0 ↔ K = 0` (and its Hermitian counterpart) for positive-definite `R`
   and `S`.
4. **Connected-curve `PosDef` persistence and compact-family openness**: local congruence of nearby
   nonsingular Hermitian matrices implies that positive definiteness propagates across any
   preconnected nonsingular continuous Hermitian family (in particular, across `Set.Icc a b` for
   real symmetric curves), while openness of the positive-definite cone in `selfAdjoint` plus the
   tube lemma shows that uniform positive definiteness over a compact parameter set (in particular
   `Set.Icc a b`) defines an open set of parameters.

Note that `Matrix.PosDef.kronecker`, `Matrix.PosSemidef.kronecker` (`Mathlib.Analysis.Matrix.Order`)
and `Matrix.PosSemidef.trace_transpose_mul_mul_mul_nonneg` (`TauCeti.LinearAlgebra.Matrix.Vec`) are
reused directly from Layers 1–2 without duplication.

## Main declarations

- `Matrix.PosDef.exists_simultaneous_conjTranspose_congruence_diag`,
  `Matrix.PosDef.exists_simultaneous_congruence_diag`,
  `Matrix.posDef_iff_forall_pos_of_congruence_diag`,
  `Matrix.posSemidef_iff_forall_nonneg_of_congruence_diag`,
  `Matrix.posDef_sub_iff_forall_one_lt_of_simultaneous_congruence_diag`,
  `Matrix.posDef_add_iff_forall_neg_one_lt_of_simultaneous_congruence_diag`,
  `Matrix.PosDef.exists_simultaneous_congruence_diag_pos`,
  `Matrix.PosDef.exists_simultaneous_congruence_diag_one_lt`: simultaneous congruence
  diagonalization and diagonal positivity characterizations.
- `Matrix.PosDef.add_of_sub_posDef`, `Matrix.kronecker_inv_sub_eq_congruence_diagonal`,
  `Matrix.PosDef.kronecker_inv_sub_posDef`,
  `Matrix.bijective_sub_mul_transpose_of_kronecker_isUnit`,
  `Matrix.PosDef.bijective_inv_sub_mul_sub_inv_add_mul`,
  `Matrix.PosDef.invSubDiffCLE`, `Matrix.PosDef.invSubDiffSelfAdjointCLE`,
  `Matrix.PosDef.bijective_selfAdjoint_inv_sub_mul_sub_inv_add_mul`,
  `Matrix.PosDef.bijective_congr_inv_sub_mul_sub_inv_add_mul`,
  `Matrix.PosDef.congrInvSubDiffCLE`, `Matrix.PosDef.congrInvSubDiffSelfAdjointCLE`,
  `Matrix.PosDef.bijective_selfAdjoint_congr_inv_sub_mul_sub_inv_add_mul`: Kronecker
  inverse-difference positivity and induced continuous linear equivalences.
- `Matrix.PosSemidef.trace_conjTranspose_mul_mul_mul_nonneg`,
  `Matrix.PosDef.trace_conjTranspose_mul_mul_mul_eq_zero_iff`,
  `Matrix.PosDef.trace_transpose_mul_mul_mul_pos`,
  `Matrix.PosDef.trace_transpose_mul_mul_mul_eq_zero_iff`: trace positivity and nondegeneracy.
- `Matrix.PosDef.of_isPreconnected_continuousOn_isHermitian_isUnit`,
  `Matrix.PosDef.of_continuousOn_isSymm_isUnit_Icc`,
  `Matrix.isOpen_setOf_forall_mem_isCompact_posDef`,
  `Matrix.isOpen_setOf_forall_Icc_posDef`: connected-set `PosDef` persistence and openness of
  compact-family positive definiteness.
- `Matrix.kronecker_inv_sub_posDef_fin_two_witness`,
  `Matrix.not_kronecker_inv_sub_posDef_fin_two_witness`,
  `Matrix.posDef_Icc_fin_two_witness`,
  `Matrix.not_posDef_Icc_of_singular_fin_two_witness`: nontrivial `Fin 2` positive and negative
  sharpness witnesses.

## References

* Jiulin Wang, Mengmeng Song, Yong Xia, *On local minimizers of generalized trust-region
  subproblem*, arXiv:2108.13729 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder Topology

namespace Matrix

/-! ### 1. Simultaneous congruence diagonalization -/

section SimultaneousCongruence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Simultaneous `*`-congruence diagonalization over an `RCLike` field.** Given a
positive-definite matrix `S` and a Hermitian matrix `A`, there exist an invertible matrix `P`
and real diagonal entries `d` such that `Pᴴ * S * P = 1` and
`Pᴴ * A * P = diagonal (RCLike.ofReal ∘ d)`. -/
theorem PosDef.exists_simultaneous_conjTranspose_congruence_diag {𝕜 : Type*} [RCLike 𝕜]
    {S A : Matrix n n 𝕜} (hS : S.PosDef) (hA : A.IsHermitian) :
    ∃ (P : Matrix n n 𝕜) (d : n → ℝ),
      IsUnit P ∧ Pᴴ * S * P = 1 ∧ Pᴴ * A * P = diagonal (RCLike.ofReal ∘ d) := by
  let R : Matrix n n 𝕜 := CFC.sqrt S
  have hR_unit : IsUnit R := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have hR_det : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR_unit
  have hR_inv_unit : IsUnit R⁻¹ := isUnit_nonsing_inv_iff.mpr hR_unit
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hR_inv_herm : R⁻¹.IsHermitian := by
    rw [IsHermitian, conjTranspose_nonsing_inv, hR_herm.eq]
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  let B : Matrix n n 𝕜 := R⁻¹ * A * R⁻¹
  have hB : B.IsHermitian := by
    simpa only [B, hR_inv_herm.eq] using isHermitian_conjTranspose_mul_mul R⁻¹ hA
  let U : Matrix n n 𝕜 := (hB.eigenvectorUnitary : Matrix n n 𝕜)
  have hU_unit : IsUnit U := by
    refine ⟨⟨U, Uᴴ, ?_, ?_⟩, rfl⟩
    · exact Unitary.coe_mul_star_self hB.eigenvectorUnitary
    · exact Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hU_star_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hU_diag : Uᴴ * B * U = diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      star_eq_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc] using
      hB.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨R⁻¹ * U, hB.eigenvalues, hR_inv_unit.mul hU_unit, ?_, ?_⟩
  · calc
      (R⁻¹ * U)ᴴ * S * (R⁻¹ * U)
        = Uᴴ * (R⁻¹ * (R * R) * R⁻¹) * U := by
            rw [conjTranspose_mul, hR_inv_herm.eq, hR_sq]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * ((R⁻¹ * R) * (R * R⁻¹)) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * U := by
            rw [nonsing_inv_mul R hR_det, mul_nonsing_inv R hR_det, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := hU_star_mul
  · calc
      (R⁻¹ * U)ᴴ * A * (R⁻¹ * U)
        = Uᴴ * B * U := by
            rw [conjTranspose_mul, hR_inv_herm.eq]; simp only [B, Matrix.mul_assoc]
      _ = diagonal (RCLike.ofReal ∘ hB.eigenvalues) := hU_diag

/-- **Simultaneous congruence diagonalization over `ℝ`.** Given a positive-definite real matrix `S`
and a real symmetric matrix `A`, there exist an invertible real matrix `P` and real entries `d`
such that `Pᵀ * S * P = 1` and `Pᵀ * A * P = diagonal d`. -/
theorem PosDef.exists_simultaneous_congruence_diag {S A : Matrix n n ℝ} (hS : S.PosDef)
    (hA : A.IsSymm) :
    ∃ (P : Matrix n n ℝ) (d : n → ℝ),
      IsUnit P ∧ Pᵀ * S * P = 1 ∧ Pᵀ * A * P = diagonal d := by
  obtain ⟨P, d, hP, hPSP, hPAP⟩ :=
    hS.exists_simultaneous_conjTranspose_congruence_diag (isHermitian_iff_isSymm.mpr hA)
  exact ⟨P, d, hP, by simpa [conjTranspose_eq_transpose_of_trivial] using hPSP,
    by simpa [conjTranspose_eq_transpose_of_trivial] using hPAP⟩

/-- A real matrix congruent via an invertible matrix `P` to `diagonal d` is positive definite if
and only if every entry of `d` is strictly positive. -/
theorem posDef_iff_forall_pos_of_congruence_diag {A P : Matrix n n ℝ} {d : n → ℝ}
    (hP : IsUnit P) (hPAP : Pᵀ * A * P = diagonal d) :
    A.PosDef ↔ ∀ i, 0 < d i := by
  have hstar : star P = Pᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [← Matrix.IsUnit.posDef_star_left_conjugate_iff hP, hstar, hPAP, posDef_diagonal_iff]

/-- A real matrix congruent via an invertible matrix `P` to `diagonal d` is positive semidefinite
if and only if every entry of `d` is nonnegative. -/
theorem posSemidef_iff_forall_nonneg_of_congruence_diag {A P : Matrix n n ℝ} {d : n → ℝ}
    (hP : IsUnit P) (hPAP : Pᵀ * A * P = diagonal d) :
    A.PosSemidef ↔ ∀ i, 0 ≤ d i := by
  have hstar : star P = Pᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [← Matrix.IsUnit.posSemidef_star_left_conjugate_iff hP, hstar, hPAP, posSemidef_diagonal_iff]

/-- Under simultaneous congruence `Pᵀ * S * P = 1` and `Pᵀ * A * P = diagonal d` with invertible
`P`, `A - S` is positive definite if and only if every `d i > 1`. -/
theorem posDef_sub_iff_forall_one_lt_of_simultaneous_congruence_diag
    {S A P : Matrix n n ℝ} {d : n → ℝ} (hP : IsUnit P)
    (hPSP : Pᵀ * S * P = 1) (hPAP : Pᵀ * A * P = diagonal d) :
    (A - S).PosDef ↔ ∀ i, 1 < d i := by
  have hsub : Pᵀ * (A - S) * P = diagonal (fun i ↦ d i - 1) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hPAP, hPSP, ← diagonal_one, diagonal_sub]
  rw [posDef_iff_forall_pos_of_congruence_diag hP hsub]
  simp only [sub_pos]

/-- Under simultaneous congruence `Pᵀ * S * P = 1` and `Pᵀ * A * P = diagonal d` with invertible
`P`, `A + S` is positive definite if and only if every `-1 < d i`. -/
theorem posDef_add_iff_forall_neg_one_lt_of_simultaneous_congruence_diag
    {S A P : Matrix n n ℝ} {d : n → ℝ} (hP : IsUnit P)
    (hPSP : Pᵀ * S * P = 1) (hPAP : Pᵀ * A * P = diagonal d) :
    (A + S).PosDef ↔ ∀ i, -1 < d i := by
  have hadd : Pᵀ * (A + S) * P = diagonal (fun i ↦ d i + 1) := by
    rw [Matrix.mul_add, Matrix.add_mul, hPAP, hPSP, ← diagonal_one, diagonal_add]
  rw [posDef_iff_forall_pos_of_congruence_diag hP hadd]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro hi <;> linarith

/-- Simultaneous congruence diagonalization of two positive-definite real matrices yields strictly
positive diagonal entries. -/
theorem PosDef.exists_simultaneous_congruence_diag_pos {S A : Matrix n n ℝ}
    (hS : S.PosDef) (hA : A.PosDef) :
    ∃ (P : Matrix n n ℝ) (d : n → ℝ),
      IsUnit P ∧ Pᵀ * S * P = 1 ∧ Pᵀ * A * P = diagonal d ∧ ∀ i, 0 < d i := by
  obtain ⟨P, d, hP, hPSP, hPAP⟩ := hS.exists_simultaneous_congruence_diag hA.isHermitian.isSymm
  exact ⟨P, d, hP, hPSP, hPAP, (posDef_iff_forall_pos_of_congruence_diag hP hPAP).mp hA⟩

/-- Simultaneous congruence diagonalization of `S` and `A` when `S` and `A - S` are positive
definite yields diagonal entries strictly greater than `1`. -/
theorem PosDef.exists_simultaneous_congruence_diag_one_lt {S A : Matrix n n ℝ}
    (hS : S.PosDef) (hsub : (A - S).PosDef) :
    ∃ (P : Matrix n n ℝ) (d : n → ℝ),
      IsUnit P ∧ Pᵀ * S * P = 1 ∧ Pᵀ * A * P = diagonal d ∧ ∀ i, 1 < d i := by
  have hA : A.PosDef := by
    have heq : A = (A - S) + S := (sub_add_cancel A S).symm
    rw [heq]
    exact hsub.add hS
  obtain ⟨P, d, hP, hPSP, hPAP⟩ := hS.exists_simultaneous_congruence_diag hA.isHermitian.isSymm
  exact ⟨P, d, hP, hPSP, hPAP,
    (posDef_sub_iff_forall_one_lt_of_simultaneous_congruence_diag hP hPSP hPAP).mp hsub⟩

end SimultaneousCongruence

/-! ### 2. Kronecker inverse-difference positivity and induced linear equivalences -/

/-- If `S` and `Ψ - S` are positive definite, then `Ψ + S` is positive definite. -/
theorem PosDef.add_of_sub_posDef {n : Type*} {S Ψ : Matrix n n ℝ} (hS : S.PosDef)
    (hsub : (Ψ - S).PosDef) : (Ψ + S).PosDef := by
  have heq : Ψ + S = (Ψ - S) + (S + S) := by abel
  rw [heq]
  exact hsub.add (hS.add hS)

private lemma bijective_restrict_selfAdjoint {n : Type*} {f : Matrix n n ℝ → Matrix n n ℝ}
    (hf : Function.Bijective f) (htr : ∀ X, (f X)ᵀ = f Xᵀ) :
    Function.Bijective fun X : selfAdjoint (Matrix n n ℝ) ↦
      (⟨f (X : Matrix n n ℝ), by
        rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
          htr, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
          selfAdjoint.mem_iff.mp X.property]⟩ : selfAdjoint (Matrix n n ℝ)) := by
  refine ⟨fun X Y hXY ↦ Subtype.ext (hf.1 (congr_arg Subtype.val hXY)), fun Y ↦ ?_⟩
  obtain ⟨X, hX⟩ := hf.2 (Y : Matrix n n ℝ)
  have hX_symm : X ∈ selfAdjoint (Matrix n n ℝ) := by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    apply hf.1
    rw [← htr, hX, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
      selfAdjoint.mem_iff.mp Y.property]
  exact ⟨⟨X, hX_symm⟩, Subtype.ext hX⟩

section KroneckerInvSub

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inv_eq_mul_diagonal_mul_transpose_of_congruence {M P : Matrix n n ℝ} {v : n → ℝ}
    (hP : IsUnit P) (hv : ∀ i, v i ≠ 0) (hPMP : Pᵀ * M * P = diagonal v) :
    M⁻¹ = P * diagonal (fun i ↦ (v i)⁻¹) * Pᵀ := by
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hdiag_mul : diagonal (fun i ↦ (v i)⁻¹) * diagonal v = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij, hv, Matrix.one_apply]
  have hmul : (P * diagonal (fun i ↦ (v i)⁻¹) * Pᵀ) * M = 1 := by
    have hright : ((P * diagonal (fun i ↦ (v i)⁻¹) * Pᵀ) * M) * P = 1 * P := by
      calc
        ((P * diagonal (fun i ↦ (v i)⁻¹) * Pᵀ) * M) * P
          = P * (diagonal (fun i ↦ (v i)⁻¹) * (Pᵀ * M * P)) := by simp only [Matrix.mul_assoc]
        _ = P * (diagonal (fun i ↦ (v i)⁻¹) * diagonal v) := by rw [hPMP]
        _ = P := by rw [hdiag_mul, Matrix.mul_one]
        _ = 1 * P := by rw [Matrix.one_mul]
    calc
      (P * diagonal (fun i ↦ (v i)⁻¹) * Pᵀ) * M
        = ((P * diagonal (fun i ↦ (v i)⁻¹) * Pᵀ) * M * P) * P⁻¹ := by
            simp only [Matrix.mul_assoc, mul_nonsing_inv P hP_det, Matrix.mul_one]
      _ = (1 * P) * P⁻¹ := by rw [hright]
      _ = 1 := by rw [Matrix.one_mul, mul_nonsing_inv P hP_det]
  exact inv_eq_left_inv hmul

/-- **Congruence factorization of the Kronecker inverse difference.** Under simultaneous congruence
`Pᵀ * S * P = 1`, `Pᵀ * Ψ * P = diagonal d` with `∀ i, 1 < d i`, the Kronecker difference
`(Ψ - S)⁻¹ ⊗ₖ (Ψ - S)⁻¹ - (Ψ + S)⁻¹ ⊗ₖ (Ψ + S)⁻¹` factors as a congruence of a strictly positive
diagonal matrix by `P ⊗ₖ P`. -/
theorem kronecker_inv_sub_eq_congruence_diagonal {S Ψ P : Matrix n n ℝ} {d : n → ℝ}
    (hP : IsUnit P) (hPSP : Pᵀ * S * P = 1) (hPΨP : Pᵀ * Ψ * P = diagonal d)
    (hd : ∀ i, 1 < d i) :
    (Ψ - S)⁻¹ ⊗ₖ (Ψ - S)⁻¹ - (Ψ + S)⁻¹ ⊗ₖ (Ψ + S)⁻¹ =
      (P ⊗ₖ P) *
        diagonal (fun ij : n × n ↦
          2 * (d ij.1 + d ij.2) / ((d ij.1 ^ 2 - 1) * (d ij.2 ^ 2 - 1))) *
        (P ⊗ₖ P)ᵀ := by
  have hsub_diag : Pᵀ * (Ψ - S) * P = diagonal (fun i ↦ d i - 1) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hPΨP, hPSP, ← diagonal_one, diagonal_sub]
  have hadd_diag : Pᵀ * (Ψ + S) * P = diagonal (fun i ↦ d i + 1) := by
    rw [Matrix.mul_add, Matrix.add_mul, hPΨP, hPSP, ← diagonal_one, diagonal_add]
  have hsub_inv : (Ψ - S)⁻¹ = P * diagonal (fun i ↦ (d i - 1)⁻¹) * Pᵀ :=
    inv_eq_mul_diagonal_mul_transpose_of_congruence hP
      (fun i ↦ sub_ne_zero.mpr (hd i).ne') hsub_diag
  have hadd_inv : (Ψ + S)⁻¹ = P * diagonal (fun i ↦ (d i + 1)⁻¹) * Pᵀ :=
    inv_eq_mul_diagonal_mul_transpose_of_congruence hP
      (fun i ↦ by linarith [hd i]) hadd_diag
  have hkron_sub :
      (Ψ - S)⁻¹ ⊗ₖ (Ψ - S)⁻¹ =
        (P ⊗ₖ P) * diagonal (fun ij : n × n ↦ (d ij.1 - 1)⁻¹ * (d ij.2 - 1)⁻¹) * (P ⊗ₖ P)ᵀ := by
    rw [hsub_inv, mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal,
      ← kroneckerMap_transpose]
  have hkron_add :
      (Ψ + S)⁻¹ ⊗ₖ (Ψ + S)⁻¹ =
        (P ⊗ₖ P) * diagonal (fun ij : n × n ↦ (d ij.1 + 1)⁻¹ * (d ij.2 + 1)⁻¹) * (P ⊗ₖ P)ᵀ := by
    rw [hadd_inv, mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal,
      ← kroneckerMap_transpose]
  rw [hkron_sub, hkron_add, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  congr 3
  ext ⟨i, j⟩
  have hi1 : d i - 1 ≠ 0 := sub_ne_zero.mpr (hd i).ne'
  have hi2 : d i + 1 ≠ 0 := by linarith [hd i]
  have hj1 : d j - 1 ≠ 0 := sub_ne_zero.mpr (hd j).ne'
  have hj2 : d j + 1 ≠ 0 := by linarith [hd j]
  have hisq : d i ^ 2 - 1 ≠ 0 := by
    have : d i ^ 2 - 1 = (d i - 1) * (d i + 1) := by ring
    rw [this]; exact mul_ne_zero hi1 hi2
  have hjsq : d j ^ 2 - 1 ≠ 0 := by
    have : d j ^ 2 - 1 = (d j - 1) * (d j + 1) := by ring
    rw [this]; exact mul_ne_zero hj1 hj2
  change (d i - 1)⁻¹ * (d j - 1)⁻¹ - (d i + 1)⁻¹ * (d j + 1)⁻¹ =
    2 * (d i + d j) / ((d i ^ 2 - 1) * (d j ^ 2 - 1))
  field_simp [hi1, hi2, hj1, hj2, hisq, hjsq]
  ring

/-- **Kronecker inverse-difference positivity.** If `S` and `Ψ - S` are positive definite real
matrices, then `(Ψ - S)⁻¹ ⊗ₖ (Ψ - S)⁻¹ - (Ψ + S)⁻¹ ⊗ₖ (Ψ + S)⁻¹` is positive definite. -/
theorem PosDef.kronecker_inv_sub_posDef {S Ψ : Matrix n n ℝ} (hS : S.PosDef)
    (hsub : (Ψ - S).PosDef) :
    ((Ψ - S)⁻¹ ⊗ₖ (Ψ - S)⁻¹ - (Ψ + S)⁻¹ ⊗ₖ (Ψ + S)⁻¹).PosDef := by
  obtain ⟨P, d, hP, hPSP, hPΨP, hd⟩ := hS.exists_simultaneous_congruence_diag_one_lt hsub
  rw [kronecker_inv_sub_eq_congruence_diagonal hP hPSP hPΨP hd]
  have hdiag : (diagonal fun ij : n × n ↦
      2 * (d ij.1 + d ij.2) / ((d ij.1 ^ 2 - 1) * (d ij.2 ^ 2 - 1))).PosDef := by
    rw [posDef_diagonal_iff]
    intro ⟨i, j⟩
    have hi : 0 < d i ^ 2 - 1 := by nlinarith [hd i]
    have hj : 0 < d j ^ 2 - 1 := by nlinarith [hd j]
    have hnum : 0 < 2 * (d i + d j) := by linarith [hd i, hd j]
    exact div_pos hnum (mul_pos hi hj)
  have hPP : IsUnit (P ⊗ₖ P) := Matrix.IsUnit.kronecker hP hP
  have hstar : (P ⊗ₖ P)ᵀ = star (P ⊗ₖ P) := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [hstar]
  exact Matrix.IsUnit.posDef_star_right_conjugate_iff hPP |>.mpr hdiag

private lemma bijective_mulVec_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : IsUnit M) : Function.Bijective M.mulVec := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨M⁻¹ *ᵥ y, ?_⟩⟩
  · calc
      x = 1 *ᵥ x := (one_mulVec x).symm
      _ = (M⁻¹ * M) *ᵥ x := by rw [nonsing_inv_mul M hdet]
      _ = M⁻¹ *ᵥ (M *ᵥ x) := (mulVec_mulVec x M⁻¹ M).symm
      _ = M⁻¹ *ᵥ (M *ᵥ y) := by rw [hxy]
      _ = (M⁻¹ * M) *ᵥ y := mulVec_mulVec y M⁻¹ M
      _ = y := by rw [nonsing_inv_mul M hdet, one_mulVec]
  · rw [mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec]

/-- If `A ⊗ₖ A - B ⊗ₖ B` is invertible over `ℝ`, then the two-sided difference operator
`X ↦ A * X * Aᵀ - B * X * Bᵀ` is bijective on `Matrix n n ℝ`. -/
theorem bijective_sub_mul_transpose_of_kronecker_isUnit {A B : Matrix n n ℝ}
    (hunit : IsUnit (A ⊗ₖ A - B ⊗ₖ B)) :
    Function.Bijective fun X : Matrix n n ℝ ↦ A * X * Aᵀ - B * X * Bᵀ := by
  have hvec : ∀ X : Matrix n n ℝ,
      vecLinearEquiv ℝ (A * X * Aᵀ - B * X * Bᵀ) =
        (A ⊗ₖ A - B ⊗ₖ B) *ᵥ vecLinearEquiv ℝ X := by
    intro X
    rw [vecLinearEquiv_apply, vecLinearEquiv_apply, sub_mulVec, kronecker_mulVec_vec,
      kronecker_mulVec_vec, ← vec_sub]
  have hfun : (fun X : Matrix n n ℝ ↦ A * X * Aᵀ - B * X * Bᵀ) =
      (vecLinearEquiv ℝ).symm ∘ (A ⊗ₖ A - B ⊗ₖ B).mulVec ∘ vecLinearEquiv ℝ := by
    ext X i j
    have := congr_arg (vecLinearEquiv ℝ).symm (hvec X)
    simpa only [LinearEquiv.symm_apply_apply, Function.comp_apply] using congr_fun₂ this i j
  rw [hfun]
  exact ((vecLinearEquiv ℝ).symm.bijective.comp (bijective_mulVec_of_isUnit hunit)).comp
    (vecLinearEquiv ℝ).bijective

private def selfAdjointLinearEquivToCLE
    (e : selfAdjoint (Matrix n n ℝ) ≃ₗ[ℝ] selfAdjoint (Matrix n n ℝ)) :
    selfAdjoint (Matrix n n ℝ) ≃L[ℝ] selfAdjoint (Matrix n n ℝ) :=
  let toSub : selfAdjoint (Matrix n n ℝ) →ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix n n ℝ) :=
    { toFun := fun X ↦ ⟨X.val, X.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ofSub : selfAdjoint.submodule ℝ (Matrix n n ℝ) →ₗ[ℝ] selfAdjoint (Matrix n n ℝ) :=
    { toFun := fun X ↦ ⟨X.val, X.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let valMap : selfAdjoint.submodule ℝ (Matrix n n ℝ) →ₗ[ℝ] Matrix n n ℝ :=
    (selfAdjoint.submodule ℝ (Matrix n n ℝ)).subtype
  have htoSub : Continuous toSub := Continuous.subtype_mk continuous_subtypeVal _
  have hfwd : Continuous e := by
    have hlin : Continuous (valMap ∘ₗ toSub ∘ₗ e.toLinearMap ∘ₗ ofSub) :=
      LinearMap.continuous_of_finiteDimensional _
    exact Continuous.subtype_mk (hlin.comp htoSub) _
  have hinv : Continuous e.symm := by
    have hlin : Continuous (valMap ∘ₗ toSub ∘ₗ e.symm.toLinearMap ∘ₗ ofSub) :=
      LinearMap.continuous_of_finiteDimensional _
    exact Continuous.subtype_mk (hlin.comp htoSub) _
  { toLinearEquiv := e
    continuous_toFun := hfwd
    continuous_invFun := hinv }

/-- If `S` and `Ψ - S` are positive definite, then the two-sided inverse-difference operator
`X ↦ (Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹` is bijective on `Matrix n n ℝ`. -/
theorem PosDef.bijective_inv_sub_mul_sub_inv_add_mul {S Ψ : Matrix n n ℝ} (hS : S.PosDef)
    (hsub : (Ψ - S).PosDef) :
    Function.Bijective fun X : Matrix n n ℝ ↦
      (Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹ := by
  have hadd : (Ψ + S).PosDef := hS.add_of_sub_posDef hsub
  have hsub_tr : ((Ψ - S)⁻¹)ᵀ = (Ψ - S)⁻¹ := hsub.inv.isHermitian.isSymm.eq
  have hadd_tr : ((Ψ + S)⁻¹)ᵀ = (Ψ + S)⁻¹ := hadd.inv.isHermitian.isSymm.eq
  have hbij := bijective_sub_mul_transpose_of_kronecker_isUnit
    (hS.kronecker_inv_sub_posDef hsub).isUnit
  simpa only [hsub_tr, hadd_tr] using hbij

private def invSubDiffLM (S Ψ : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun X := (Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' r X := by simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]

/-- The two-sided inverse-difference operator
`X ↦ (Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹` bundled as a continuous linear
equivalence on `Matrix n n ℝ`. -/
def PosDef.invSubDiffCLE {S Ψ : Matrix n n ℝ} (hS : S.PosDef) (hsub : (Ψ - S).PosDef) :
    Matrix n n ℝ ≃L[ℝ] Matrix n n ℝ :=
  (LinearEquiv.ofBijective (invSubDiffLM S Ψ)
    (hS.bijective_inv_sub_mul_sub_inv_add_mul hsub)).toContinuousLinearEquiv

/-- Applying `Matrix.PosDef.invSubDiffCLE` yields the inverse-difference sandwich. -/
@[simp, grind =]
theorem PosDef.invSubDiffCLE_apply {S Ψ : Matrix n n ℝ} (hS : S.PosDef) (hsub : (Ψ - S).PosDef)
    (X : Matrix n n ℝ) :
    hS.invSubDiffCLE hsub X = (Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹ := by rfl

private lemma invSubDiff_transpose {S Ψ : Matrix n n ℝ} (hS : S.PosDef) (hsub : (Ψ - S).PosDef)
    (X : Matrix n n ℝ) :
    ((Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹)ᵀ =
      (Ψ - S)⁻¹ * Xᵀ * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * Xᵀ * (Ψ + S)⁻¹ := by
  have hsub_tr : ((Ψ - S)⁻¹)ᵀ = (Ψ - S)⁻¹ := hsub.inv.isHermitian.isSymm.eq
  have hadd_tr : ((Ψ + S)⁻¹)ᵀ = (Ψ + S)⁻¹ := (hS.add_of_sub_posDef hsub).inv.isHermitian.isSymm.eq
  simp only [transpose_sub, transpose_mul, hsub_tr, hadd_tr, Matrix.mul_assoc]

/-- The inverse-difference sandwich preserves `selfAdjoint (Matrix n n ℝ)`. -/
theorem PosDef.invSubDiff_mem_selfAdjoint {S Ψ : Matrix n n ℝ} (hS : S.PosDef)
    (hsub : (Ψ - S).PosDef) {X : Matrix n n ℝ} (hX : X ∈ selfAdjoint (Matrix n n ℝ)) :
    (Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹ ∈ selfAdjoint (Matrix n n ℝ) := by
  have hXt : Xᵀ = X := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      selfAdjoint.mem_iff.mp hX
  rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    invSubDiff_transpose hS hsub, hXt]

/-- Restriction of the inverse-difference operator
`X ↦ (Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹` to `selfAdjoint (Matrix n n ℝ)` is
bijective. -/
theorem PosDef.bijective_selfAdjoint_inv_sub_mul_sub_inv_add_mul {S Ψ : Matrix n n ℝ}
    (hS : S.PosDef) (hsub : (Ψ - S).PosDef) :
    Function.Bijective fun X : selfAdjoint (Matrix n n ℝ) ↦
      (⟨(Ψ - S)⁻¹ * (X : Matrix n n ℝ) * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * (X : Matrix n n ℝ) * (Ψ + S)⁻¹,
        hS.invSubDiff_mem_selfAdjoint hsub X.property⟩ : selfAdjoint (Matrix n n ℝ)) :=
  bijective_restrict_selfAdjoint (hS.bijective_inv_sub_mul_sub_inv_add_mul hsub)
    (invSubDiff_transpose hS hsub)

/-- The inverse-difference operator restricted to `selfAdjoint (Matrix n n ℝ)`, bundled as a
continuous linear equivalence. -/
def PosDef.invSubDiffSelfAdjointCLE {S Ψ : Matrix n n ℝ} (hS : S.PosDef)
    (hsub : (Ψ - S).PosDef) :
    selfAdjoint (Matrix n n ℝ) ≃L[ℝ] selfAdjoint (Matrix n n ℝ) :=
  selfAdjointLinearEquivToCLE <|
    LinearEquiv.ofBijective
      ({ toFun := fun X ↦
           ⟨invSubDiffLM S Ψ (X : Matrix n n ℝ), hS.invSubDiff_mem_selfAdjoint hsub X.property⟩
         map_add' := fun X Y ↦ Subtype.ext ((invSubDiffLM S Ψ).map_add X.val Y.val)
         map_smul' := fun r X ↦ Subtype.ext ((invSubDiffLM S Ψ).map_smul r X.val) } :
        selfAdjoint (Matrix n n ℝ) →ₗ[ℝ] selfAdjoint (Matrix n n ℝ))
      (hS.bijective_selfAdjoint_inv_sub_mul_sub_inv_add_mul hsub)

/-- Applying `Matrix.PosDef.invSubDiffSelfAdjointCLE` agrees on underlying matrices with the
inverse-difference sandwich. -/
@[simp, grind =]
theorem PosDef.coe_invSubDiffSelfAdjointCLE_apply {S Ψ : Matrix n n ℝ} (hS : S.PosDef)
    (hsub : (Ψ - S).PosDef) (X : selfAdjoint (Matrix n n ℝ)) :
    ((hS.invSubDiffSelfAdjointCLE hsub X : selfAdjoint (Matrix n n ℝ)) : Matrix n n ℝ) =
      (Ψ - S)⁻¹ * (X : Matrix n n ℝ) * (Ψ - S)⁻¹ -
        (Ψ + S)⁻¹ * (X : Matrix n n ℝ) * (Ψ + S)⁻¹ := by rfl

private lemma bijective_congr_inv {Φ : Matrix n n ℝ} (hΦ : IsUnit Φ) :
    Function.Bijective fun Y : Matrix n n ℝ ↦ (Φᵀ)⁻¹ * Y * Φ⁻¹ := by
  have hΦ_det : IsUnit Φ.det := (isUnit_iff_isUnit_det Φ).mp hΦ
  have hΦt_det : IsUnit Φᵀ.det := by simpa only [det_transpose] using hΦ_det
  refine ⟨fun X Y hXY ↦ ?_, fun Z ↦ ⟨Φᵀ * Z * Φ, ?_⟩⟩
  · have h1 := congr_arg (fun M ↦ Φᵀ * M * Φ) hXY
    have hL : ∀ W : Matrix n n ℝ, Φᵀ * ((Φᵀ)⁻¹ * W * Φ⁻¹) * Φ = W := fun W ↦ by
      calc
        Φᵀ * ((Φᵀ)⁻¹ * W * Φ⁻¹) * Φ
          = (Φᵀ * (Φᵀ)⁻¹) * W * (Φ⁻¹ * Φ) := by simp only [Matrix.mul_assoc]
        _ = W := by
            rw [mul_nonsing_inv Φᵀ hΦt_det, nonsing_inv_mul Φ hΦ_det,
              Matrix.one_mul, Matrix.mul_one]
    simpa only [hL] using h1
  · calc
      (Φᵀ)⁻¹ * (Φᵀ * Z * Φ) * Φ⁻¹
        = ((Φᵀ)⁻¹ * Φᵀ) * Z * (Φ * Φ⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Z := by
          rw [nonsing_inv_mul Φᵀ hΦt_det, mul_nonsing_inv Φ hΦ_det,
            Matrix.one_mul, Matrix.mul_one]

/-- For any invertible `Φ`, the congruence-twisted inverse-difference operator
`X ↦ (Φᵀ)⁻¹ * ((Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹) * Φ⁻¹` is bijective on
`Matrix n n ℝ`. -/
theorem PosDef.bijective_congr_inv_sub_mul_sub_inv_add_mul {S Ψ Φ : Matrix n n ℝ}
    (hS : S.PosDef) (hsub : (Ψ - S).PosDef) (hΦ : IsUnit Φ) :
    Function.Bijective fun X : Matrix n n ℝ ↦
      (Φᵀ)⁻¹ * ((Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹) * Φ⁻¹ :=
  (bijective_congr_inv hΦ).comp (hS.bijective_inv_sub_mul_sub_inv_add_mul hsub)

private lemma congrInvSubDiff_transpose {S Ψ : Matrix n n ℝ} (hS : S.PosDef)
    (hsub : (Ψ - S).PosDef) (Φ X : Matrix n n ℝ) :
    ((Φᵀ)⁻¹ * ((Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹) * Φ⁻¹)ᵀ =
      (Φᵀ)⁻¹ * ((Ψ - S)⁻¹ * Xᵀ * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * Xᵀ * (Ψ + S)⁻¹) * Φ⁻¹ := by
  rw [transpose_mul, transpose_mul, transpose_nonsing_inv, transpose_nonsing_inv,
    transpose_transpose, invSubDiff_transpose hS hsub, ← Matrix.mul_assoc]

/-- The congruence-twisted inverse-difference operator preserves `selfAdjoint (Matrix n n ℝ)`. -/
theorem PosDef.congrInvSubDiff_mem_selfAdjoint {S Ψ : Matrix n n ℝ} (hS : S.PosDef)
    (hsub : (Ψ - S).PosDef) (Φ : Matrix n n ℝ) {X : Matrix n n ℝ}
    (hX : X ∈ selfAdjoint (Matrix n n ℝ)) :
    (Φᵀ)⁻¹ * ((Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹) * Φ⁻¹ ∈
      selfAdjoint (Matrix n n ℝ) := by
  have hXt : Xᵀ = X := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      selfAdjoint.mem_iff.mp hX
  rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    congrInvSubDiff_transpose hS hsub, hXt]

/-- For any invertible `Φ`, the congruence-twisted inverse-difference operator restricts to a
bijection on `selfAdjoint (Matrix n n ℝ)`. -/
theorem PosDef.bijective_selfAdjoint_congr_inv_sub_mul_sub_inv_add_mul {S Ψ Φ : Matrix n n ℝ}
    (hS : S.PosDef) (hsub : (Ψ - S).PosDef) (hΦ : IsUnit Φ) :
    Function.Bijective fun X : selfAdjoint (Matrix n n ℝ) ↦
      (⟨(Φᵀ)⁻¹ *
          ((Ψ - S)⁻¹ * (X : Matrix n n ℝ) * (Ψ - S)⁻¹ -
            (Ψ + S)⁻¹ * (X : Matrix n n ℝ) * (Ψ + S)⁻¹) * Φ⁻¹,
        hS.congrInvSubDiff_mem_selfAdjoint hsub Φ X.property⟩ : selfAdjoint (Matrix n n ℝ)) :=
  bijective_restrict_selfAdjoint (hS.bijective_congr_inv_sub_mul_sub_inv_add_mul hsub hΦ)
    (congrInvSubDiff_transpose hS hsub Φ)

private def congrInvSubDiffLM (S Ψ Φ : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun X := (Φᵀ)⁻¹ * invSubDiffLM S Ψ X * Φ⁻¹
  map_add' X Y := by
    rw [(invSubDiffLM S Ψ).map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by
    rw [(invSubDiffLM S Ψ).map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The congruence-twisted inverse-difference operator
`X ↦ (Φᵀ)⁻¹ * ((Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹) * Φ⁻¹` bundled as a
continuous linear equivalence on `Matrix n n ℝ`. -/
def PosDef.congrInvSubDiffCLE {S Ψ Φ : Matrix n n ℝ} (hS : S.PosDef) (hsub : (Ψ - S).PosDef)
    (hΦ : IsUnit Φ) : Matrix n n ℝ ≃L[ℝ] Matrix n n ℝ :=
  (LinearEquiv.ofBijective (congrInvSubDiffLM S Ψ Φ)
    (hS.bijective_congr_inv_sub_mul_sub_inv_add_mul hsub hΦ)).toContinuousLinearEquiv

/-- Applying `Matrix.PosDef.congrInvSubDiffCLE` yields the congruence-twisted inverse-difference
sandwich. -/
@[simp, grind =]
theorem PosDef.congrInvSubDiffCLE_apply {S Ψ Φ : Matrix n n ℝ} (hS : S.PosDef)
    (hsub : (Ψ - S).PosDef) (hΦ : IsUnit Φ) (X : Matrix n n ℝ) :
    hS.congrInvSubDiffCLE hsub hΦ X =
      (Φᵀ)⁻¹ * ((Ψ - S)⁻¹ * X * (Ψ - S)⁻¹ - (Ψ + S)⁻¹ * X * (Ψ + S)⁻¹) * Φ⁻¹ := by rfl

/-- The congruence-twisted inverse-difference operator restricted to `selfAdjoint (Matrix n n ℝ)`,
bundled as a continuous linear equivalence. -/
def PosDef.congrInvSubDiffSelfAdjointCLE {S Ψ Φ : Matrix n n ℝ} (hS : S.PosDef)
    (hsub : (Ψ - S).PosDef) (hΦ : IsUnit Φ) :
    selfAdjoint (Matrix n n ℝ) ≃L[ℝ] selfAdjoint (Matrix n n ℝ) :=
  selfAdjointLinearEquivToCLE <|
    LinearEquiv.ofBijective
      ({ toFun := fun X ↦
           ⟨congrInvSubDiffLM S Ψ Φ (X : Matrix n n ℝ),
            hS.congrInvSubDiff_mem_selfAdjoint hsub Φ X.property⟩
         map_add' := fun X Y ↦ Subtype.ext ((congrInvSubDiffLM S Ψ Φ).map_add X.val Y.val)
         map_smul' := fun r X ↦ Subtype.ext ((congrInvSubDiffLM S Ψ Φ).map_smul r X.val) } :
        selfAdjoint (Matrix n n ℝ) →ₗ[ℝ] selfAdjoint (Matrix n n ℝ))
      (hS.bijective_selfAdjoint_congr_inv_sub_mul_sub_inv_add_mul hsub hΦ)

/-- Applying `Matrix.PosDef.congrInvSubDiffSelfAdjointCLE` agrees on underlying matrices with the
congruence-twisted inverse-difference sandwich. -/
@[simp, grind =]
theorem PosDef.coe_congrInvSubDiffSelfAdjointCLE_apply {S Ψ Φ : Matrix n n ℝ} (hS : S.PosDef)
    (hsub : (Ψ - S).PosDef) (hΦ : IsUnit Φ) (X : selfAdjoint (Matrix n n ℝ)) :
    ((hS.congrInvSubDiffSelfAdjointCLE hsub hΦ X : selfAdjoint (Matrix n n ℝ)) : Matrix n n ℝ) =
      (Φᵀ)⁻¹ *
        ((Ψ - S)⁻¹ * (X : Matrix n n ℝ) * (Ψ - S)⁻¹ -
          (Ψ + S)⁻¹ * (X : Matrix n n ℝ) * (Ψ + S)⁻¹) * Φ⁻¹ := by rfl

end KroneckerInvSub

/-! ### 3. Trace positivity and nondegeneracy -/

section TracePositivity

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma trace_conjTranspose_mul_mul_mul_eq_sqrt {𝕜 : Type*} [RCLike 𝕜]
    {R : Matrix m m 𝕜} {S : Matrix n n 𝕜} (hR : R.PosSemidef) (hS : S.PosSemidef)
    (K : Matrix m n 𝕜) :
    let : DecidableEq m := Classical.decEq m
    let : DecidableEq n := Classical.decEq n
    (Kᴴ * R * K * S).trace =
      ((CFC.sqrt R * K * CFC.sqrt S)ᴴ * (CFC.sqrt R * K * CFC.sqrt S)).trace := by
  classical
  have hS_sq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hS_herm : (CFC.sqrt S).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hR_sq : CFC.sqrt R * CFC.sqrt R = R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  have hR_herm : (CFC.sqrt R).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  calc
    (Kᴴ * R * K * S).trace
      = (Kᴴ * (CFC.sqrt R * CFC.sqrt R) * K * (CFC.sqrt S * CFC.sqrt S)).trace := by
          rw [hR_sq, hS_sq]
    _ = (CFC.sqrt S * (Kᴴ * (CFC.sqrt R * CFC.sqrt R) * K * CFC.sqrt S)).trace := by
          rw [← Matrix.mul_assoc, trace_mul_comm]
    _ = ((CFC.sqrt R * K * CFC.sqrt S)ᴴ * (CFC.sqrt R * K * CFC.sqrt S)).trace := by
          congr 1
          simp only [conjTranspose_mul, hR_herm.eq, hS_herm.eq, Matrix.mul_assoc]

/-- **Hermitian trace nonnegativity.** For positive-semidefinite matrices `R : Matrix m m 𝕜` and
`S : Matrix n n 𝕜` over an `RCLike` field and any `K : Matrix m n 𝕜`, the trace
`(Kᴴ * R * K * S).trace` is nonnegative (in particular real and `≥ 0`). -/
theorem PosSemidef.trace_conjTranspose_mul_mul_mul_nonneg {𝕜 : Type*} [RCLike 𝕜]
    {R : Matrix m m 𝕜} {S : Matrix n n 𝕜} (hR : R.PosSemidef) (hS : S.PosSemidef)
    (K : Matrix m n 𝕜) : 0 ≤ (Kᴴ * R * K * S).trace := by
  classical
  rw [trace_conjTranspose_mul_mul_mul_eq_sqrt hR hS K]
  exact (posSemidef_conjTranspose_mul_self _).trace_nonneg

/-- **Hermitian trace nondegeneracy.** For positive-definite `R : Matrix m m 𝕜` and
`S : Matrix n n 𝕜` over an `RCLike` field, `(Kᴴ * R * K * S).trace = 0` if and only if `K = 0`. -/
theorem PosDef.trace_conjTranspose_mul_mul_mul_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜]
    {R : Matrix m m 𝕜} {S : Matrix n n 𝕜} (hR : R.PosDef) (hS : S.PosDef)
    (K : Matrix m n 𝕜) : (Kᴴ * R * K * S).trace = 0 ↔ K = 0 := by
  classical
  rw [trace_conjTranspose_mul_mul_mul_eq_sqrt hR.posSemidef hS.posSemidef K,
    (posSemidef_conjTranspose_mul_self _).trace_eq_zero_iff, conjTranspose_mul_self_eq_zero]
  have hR_det : IsUnit (CFC.sqrt R).det :=
    (isUnit_iff_isUnit_det _).mp (hR.isStrictlyPositive.isUnit_cfcSqrt R)
  have hS_det : IsUnit (CFC.sqrt S).det :=
    (isUnit_iff_isUnit_det _).mp (hS.isStrictlyPositive.isUnit_cfcSqrt S)
  constructor
  · intro hM
    calc
      K = ((CFC.sqrt R)⁻¹ * CFC.sqrt R) * K * (CFC.sqrt S * (CFC.sqrt S)⁻¹) := by
            rw [nonsing_inv_mul _ hR_det, mul_nonsing_inv _ hS_det,
              Matrix.one_mul, Matrix.mul_one]
      _ = (CFC.sqrt R)⁻¹ * (CFC.sqrt R * K * CFC.sqrt S) * (CFC.sqrt S)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hM, Matrix.mul_zero, Matrix.zero_mul]
  · rintro rfl
    simp

/-- **Strict positivity of real trace quadratic forms.** For positive-definite real matrices `R`
and `S` and any nonzero matrix `K`, `0 < (Kᵀ * R * K * S).trace`. -/
theorem PosDef.trace_transpose_mul_mul_mul_pos {R : Matrix m m ℝ} {S : Matrix n n ℝ}
    (hR : R.PosDef) (hS : S.PosDef) {K : Matrix m n ℝ} (hK : K ≠ 0) :
    0 < (Kᵀ * R * K * S).trace := by
  have hvec : K.vec ≠ 0 := by
    intro h
    exact hK (vec_inj.mp (h.trans vec_zero.symm))
  have hpos := (hS.kronecker hR).dotProduct_mulVec_pos hvec
  simpa only [star_trivial, hS.isHermitian.isSymm.vec_dotProduct_kronecker_mulVec_vec] using hpos

/-- **Nondegeneracy of real trace quadratic forms.** For positive-definite real matrices `R` and
`S`, `(Kᵀ * R * K * S).trace = 0` if and only if `K = 0`. -/
theorem PosDef.trace_transpose_mul_mul_mul_eq_zero_iff {R : Matrix m m ℝ} {S : Matrix n n ℝ}
    (hR : R.PosDef) (hS : S.PosDef) (K : Matrix m n ℝ) :
    (Kᵀ * R * K * S).trace = 0 ↔ K = 0 := by
  constructor
  · intro htr
    by_contra hK
    exact (hR.trace_transpose_mul_mul_mul_pos hS hK).ne' htr
  · rintro rfl
    simp

end TracePositivity

/-! ### 4. Connected-curve `PosDef` persistence and compact-family openness -/

section PersistenceAndOpenness

/-- **Connected-set persistence of positive definiteness.** Along a continuous family of
nonsingular Hermitian matrices parameterized by a preconnected set `s`, if `M a` is positive
definite at one point `a ∈ s`, then `M t` is positive definite for every `t ∈ s`. -/
theorem PosDef.of_isPreconnected_continuousOn_isHermitian_isUnit
    {𝕜 X n : Type*} [RCLike 𝕜] [TopologicalSpace X] [Fintype n] [DecidableEq n]
    {s : Set X} {M : X → Matrix n n 𝕜} {a : X}
    (hs : IsPreconnected s) (hM : ContinuousOn M s)
    (hHerm : ∀ t ∈ s, (M t).IsHermitian) (hUnit : ∀ t ∈ s, IsUnit (M t))
    (ha : a ∈ s) (hPos : (M a).PosDef) :
    ∀ t ∈ s, (M t).PosDef := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  let U : Set s := {t : s | (M t).PosDef}
  have hlocal : ∀ t : s, ∀ᶠ y : s in 𝓝 t, (M y).PosDef ↔ (M t).PosDef := by
    intro t
    have hcont : ContinuousAt (s.domRestrict M) t := hM.domRestrict.continuousAt
    have hdet : IsUnit (M t).det := (isUnit_iff_isUnit_det _).mp (hUnit t t.property)
    have hev := hcont.eventually (eventually_exists_conjTranspose_mul_mul_eq (A := M t) hdet)
    filter_upwards [hev] with y hy
    obtain ⟨R, hRdet, hR⟩ := hy (hHerm y y.property)
    have hRunit : IsUnit R := (isUnit_iff_isUnit_det R).mpr hRdet
    change (s.domRestrict M y).PosDef ↔ (M t).PosDef
    rw [← hR, ← star_eq_conjTranspose, Matrix.IsUnit.posDef_star_left_conjugate_iff hRunit]
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [hlocal t] with y hy
    exact hy.mpr ht
  have hU_compl_open : IsOpen Uᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [hlocal t] with y hy
    exact fun hpos ↦ ht (hy.mp hpos)
  have hU_clopen : IsClopen U := ⟨isOpen_compl_iff.mp hU_compl_open, hU_open⟩
  have hU_univ : U = Set.univ := hU_clopen.eq_univ ⟨⟨a, ha⟩, hPos⟩
  intro t ht
  have hmem : (⟨t, ht⟩ : s) ∈ U := by rw [hU_univ]; trivial
  exact hmem

/-- **Connected-curve `PosDef` persistence on `[a, b]`.** Along a continuous curve of invertible
real symmetric matrices on `Set.Icc a b` (`a ≤ b`), positive definiteness at the left endpoint `a`
persists across the entire interval `Set.Icc a b`. -/
theorem PosDef.of_continuousOn_isSymm_isUnit_Icc {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hM : ContinuousOn M (Set.Icc a b))
    (hsymm : ∀ t ∈ Set.Icc a b, (M t).IsSymm)
    (hunit : ∀ t ∈ Set.Icc a b, IsUnit (M t))
    (ha : (M a).PosDef) :
    ∀ t ∈ Set.Icc a b, (M t).PosDef :=
  PosDef.of_isPreconnected_continuousOn_isHermitian_isUnit isPreconnected_Icc hM
    (fun t ht ↦ isHermitian_iff_isSymm.mpr (hsymm t ht)) hunit (Set.left_mem_Icc.mpr hab) ha

/-- **Openness of uniform positive definiteness over a compact family.** If
`M : E → T → Matrix n n 𝕜` is jointly continuous on `U ×ˢ K` with `U` open and `K` compact, and
Hermitian throughout `U ×ˢ K`, then `{p ∈ U | ∀ t ∈ K, (M p t).PosDef}` is open in `E`. -/
theorem isOpen_setOf_forall_mem_isCompact_posDef
    {𝕜 E T n : Type*} [RCLike 𝕜] [TopologicalSpace E] [TopologicalSpace T] [Finite n]
    {U : Set E} {K : Set T} {M : E → T → Matrix n n 𝕜}
    (hU : IsOpen U) (hK : IsCompact K)
    (hM : ContinuousOn (Function.uncurry M) (U ×ˢ K))
    (hHerm : ∀ p ∈ U, ∀ t ∈ K, (M p t).IsHermitian) :
    IsOpen {p ∈ U | ∀ t ∈ K, (M p t).PosDef} := by
  let f : U × K → selfAdjoint (Matrix n n 𝕜) := fun q ↦
    ⟨M q.1 q.2, isHermitian_iff_isSelfAdjoint.mp (hHerm q.1 q.1.property q.2 q.2.property)⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    have hcomp : (fun q : U × K ↦ M q.1 q.2) =
        (U ×ˢ K).domRestrict (Function.uncurry M) ∘
          fun q : U × K ↦ ⟨(q.1.val, q.2.val), ⟨q.1.property, q.2.property⟩⟩ := rfl
    rw [hcomp]
    refine hM.domRestrict.comp ?_
    exact Continuous.subtype_mk
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd)) _
  let W : Set (U × K) := f ⁻¹' {A : selfAdjoint (Matrix n n 𝕜) | (A : Matrix n n 𝕜).PosDef}
  have hW_open : IsOpen W := Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hf_cont
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hslice : ({(⟨p, hp.1⟩ : U)} ×ˢ (Set.univ : Set K)) ⊆ W := by
    rintro ⟨q, t⟩ ⟨hq, -⟩
    have hqp : q = ⟨p, hp.1⟩ := Set.mem_singleton_iff.mp hq
    subst hqp
    exact hp.2 t.val t.property
  obtain ⟨V, V', hV_open, _, hpV, hK_sub, hVV'⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW_open hslice
  have hN_open : IsOpen ((Subtype.val : U → E) '' V) :=
    hU.isOpenMap_subtypeVal V hV_open
  refine mem_nhds_iff.mpr ⟨(Subtype.val : U → E) '' V, ?_, hN_open,
    ⟨⟨p, hp.1⟩, hpV rfl, rfl⟩⟩
  rintro x ⟨q, hqV, rfl⟩
  refine ⟨q.property, fun t ht ↦ ?_⟩
  exact hVV' (Set.mk_mem_prod hqV (hK_sub (Set.mem_univ ⟨t, ht⟩)))

/-- **Openness of uniform positive definiteness over `Set.Icc a b`.** If `M : E → ℝ → Matrix n n ℝ`
is jointly continuous on `U ×ˢ Set.Icc a b` (`U` open) and symmetric throughout `U ×ˢ Set.Icc a b`,
then `{p ∈ U | ∀ t ∈ Set.Icc a b, (M p t).PosDef}` is open in `E`. -/
theorem isOpen_setOf_forall_Icc_posDef
    {E n : Type*} [TopologicalSpace E] [Finite n]
    {U : Set E} {a b : ℝ} {M : E → ℝ → Matrix n n ℝ}
    (hU : IsOpen U)
    (hM : ContinuousOn (Function.uncurry M) (U ×ˢ Set.Icc a b))
    (hsymm : ∀ p ∈ U, ∀ t ∈ Set.Icc a b, (M p t).IsSymm) :
    IsOpen {p ∈ U | ∀ t ∈ Set.Icc a b, (M p t).PosDef} :=
  isOpen_setOf_forall_mem_isCompact_posDef hU isCompact_Icc hM
    (fun p hp t ht ↦ isHermitian_iff_isSymm.mpr (hsymm p hp t ht))

end PersistenceAndOpenness

/-! ### 5. Nontrivial `Fin 2` witnesses -/

section Witnesses

/-- Positive `Fin 2` witness for `Matrix.PosDef.kronecker_inv_sub_posDef`: with `S = 1` and
`Ψ = diagonal ![2, 3]`, both `S` and `Ψ - S` are positive definite, and hence so is
`(Ψ - S)⁻¹ ⊗ₖ (Ψ - S)⁻¹ - (Ψ + S)⁻¹ ⊗ₖ (Ψ + S)⁻¹`. -/
theorem kronecker_inv_sub_posDef_fin_two_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Ψ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
    S.PosDef ∧ (Ψ - S).PosDef ∧ ((Ψ - S)⁻¹ ⊗ₖ (Ψ - S)⁻¹ - (Ψ + S)⁻¹ ⊗ₖ (Ψ + S)⁻¹).PosDef := by
  dsimp only
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
  have hsub : (diagonal ![(2 : ℝ), 3] - 1).PosDef := by
    rw [← diagonal_one, diagonal_sub, posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  exact ⟨hS, hsub, hS.kronecker_inv_sub_posDef hsub⟩

/-- Negative sharpness `Fin 2` witness for `Matrix.PosDef.kronecker_inv_sub_posDef`: with `S = 1`
and `Ψ = diagonal ![0, 2]`, `S` and `Ψ + S` are positive definite and `Ψ - S` is invertible, yet
`Ψ - S` fails positive definiteness and `(Ψ - S)⁻¹ ⊗ₖ (Ψ - S)⁻¹ - (Ψ + S)⁻¹ ⊗ₖ (Ψ + S)⁻¹`
has negative `((0, 1), (0, 1))` diagonal entry `-4 / 3`, hence fails positive definiteness. -/
theorem not_kronecker_inv_sub_posDef_fin_two_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Ψ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 2]
    S.PosDef ∧ Ψ.IsSymm ∧ IsUnit (Ψ - S) ∧ (Ψ + S).PosDef ∧ ¬ (Ψ - S).PosDef ∧
      ¬ ((Ψ - S)⁻¹ ⊗ₖ (Ψ - S)⁻¹ - (Ψ + S)⁻¹ ⊗ₖ (Ψ + S)⁻¹).PosDef := by
  dsimp only
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
  have hΨ : (diagonal ![(0 : ℝ), 2]).IsSymm := isSymm_diagonal _
  have hsub_eq : diagonal ![(0 : ℝ), 2] - 1 = diagonal ![(-1 : ℝ), 1] := by
    rw [← diagonal_one, diagonal_sub]
    congr 1; ext i; fin_cases i <;> norm_num
  have hadd_eq : diagonal ![(0 : ℝ), 2] + 1 = diagonal ![(1 : ℝ), 3] := by
    rw [← diagonal_one, diagonal_add]
    congr 1; ext i; fin_cases i <;> norm_num
  have hsub_unit : IsUnit (diagonal ![(0 : ℝ), 2] - 1) := by
    rw [hsub_eq, isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]
    norm_num
  have hadd_pos : (diagonal ![(0 : ℝ), 2] + 1).PosDef := by
    rw [hadd_eq, posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hsub_not_pos : ¬ (diagonal ![(0 : ℝ), 2] - 1).PosDef := by
    rw [hsub_eq, posDef_diagonal_iff]
    intro h
    have h0 : (0 : ℝ) < -1 := by simpa using h 0
    linarith
  have hsub_inv : (diagonal ![(-1 : ℝ), 1])⁻¹ = diagonal ![(-1 : ℝ), 1] := by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  have hadd_inv : (diagonal ![(1 : ℝ), 3])⁻¹ = diagonal ![(1 : ℝ), 3⁻¹] := by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  have hkron_not_pos :
      ¬ ((diagonal ![(0 : ℝ), 2] - 1)⁻¹ ⊗ₖ (diagonal ![(0 : ℝ), 2] - 1)⁻¹ -
          (diagonal ![(0 : ℝ), 2] + 1)⁻¹ ⊗ₖ (diagonal ![(0 : ℝ), 2] + 1)⁻¹).PosDef := by
    intro h
    have hdiag := h.diag_pos (i := ((0 : Fin 2), (1 : Fin 2)))
    rw [hsub_eq, hadd_eq, hsub_inv, hadd_inv] at hdiag
    norm_num at hdiag
  exact ⟨hS, hΨ, hsub_unit, hadd_pos, hsub_not_pos, hkron_not_pos⟩

/-- Positive `Fin 2` witness for `Matrix.PosDef.of_continuousOn_isSymm_isUnit_Icc`: the curve
`t ↦ diagonal ![1 + t, 2 + t]` stays positive definite across `Set.Icc (0 : ℝ) 1`. -/
theorem posDef_Icc_fin_two_witness :
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ diagonal ![1 + t, 2 + t]
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).PosDef := by
  dsimp only
  refine PosDef.of_continuousOn_isSymm_isUnit_Icc (a := 0) (b := 1) (by norm_num) ?_ ?_ ?_ ?_
  · refine Continuous.continuousOn ?_
    refine Continuous.matrix_diagonal (continuous_pi fun i ↦ ?_)
    fin_cases i
    · change Continuous fun t : ℝ ↦ 1 + t; fun_prop
    · change Continuous fun t : ℝ ↦ 2 + t; fun_prop
  · intro t _
    exact isSymm_diagonal _
  · intro t ht
    rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact isUnit_iff_ne_zero.mpr (by nlinarith [ht.1])
  · rw [posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num

/-- Negative sharpness `Fin 2` witness for `Matrix.PosDef.of_continuousOn_isSymm_isUnit_Icc`:
dropping invertibility allows `t ↦ diagonal ![1 - 2 * t, 1]` to start positive definite at `0`
and lose positive definiteness at `1` after passing through a singular matrix at `1 / 2`. -/
theorem not_posDef_Icc_of_singular_fin_two_witness :
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ diagonal ![1 - 2 * t, 1]
    ContinuousOn M (Set.Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).IsSymm) ∧
      (M 0).PosDef ∧ ¬ (M 1).PosDef := by
  dsimp only
  refine ⟨?_, fun _ _ ↦ isSymm_diagonal _, ?_, ?_⟩
  · refine Continuous.continuousOn ?_
    refine Continuous.matrix_diagonal (continuous_pi fun i ↦ ?_)
    fin_cases i
    · change Continuous fun t : ℝ ↦ 1 - 2 * t; fun_prop
    · change Continuous fun _ : ℝ ↦ (1 : ℝ); fun_prop
  · rw [posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  · rw [posDef_diagonal_iff]
    intro h
    have h0 : (0 : ℝ) < 1 - 2 * 1 := by simpa using h 0
    linarith

end Witnesses

end Matrix
