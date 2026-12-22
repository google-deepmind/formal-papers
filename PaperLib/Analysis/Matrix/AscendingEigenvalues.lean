/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Ascending Eigenvalues and Spectral Cones

This module develops spectral identities, diagonalization, and spectral cones for Hermitian and
real symmetric matrices on top of the ascending eigenvalue enumeration
`Matrix.IsHermitian.eigenvaluesInc` from `PaperLib.Analysis.Matrix.Interlacing`:

1. **Hermitian ascending eigenvalue API (`Matrix.IsHermitian.eigenvaluesInc`)**:
   multiset agreement, characteristic-polynomial factorization and uniqueness, trace and squared
   Frobenius norm identities, unitary conjugation invariance (`Matrix.IsHermitian.conj_unitary`,
   `Matrix.IsHermitian.conj_unitary'`), continuity, and unitary/orthogonal ascending diagonalization
   (`exists_unitaryGroup_eq_conj_diagonal_eigenvaluesInc`,
   `Matrix.IsSymm.exists_orthogonalGroup_eq_conj_diagonal_eigenvaluesInc`).
2. **Real symmetric ascending eigenvalues (`selfAdjoint.diagonal`, `selfAdjoint.conjOrthogonal`,
   `Matrix.symmEigAsc`)**:
   diagonal embedding and orthogonal conjugation equivalence on
   `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`, together with `Matrix.symmEigAsc` landing
   in `EuclideanSpace ℝ (Fin n)`, orthogonal invariance, diagonal evaluation, real spectral
   factorization, and `1`-Lipschitz continuity via the Hoffman–Wielandt inequality.
3. **Spectral cones (`Matrix.monotoneCone`, `Matrix.strictMonoCone`)**:
   convexity, closedness/openness, adjacent-step characterizations, and exact surjectivity
   `Set.range (Matrix.symmEigAsc n) = Matrix.monotoneCone n`.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Matrix.IsHermitian.map_eigenvaluesInc_eq_map_eigenvalues₀`,
  `Matrix.IsHermitian.map_eigenvaluesInc_eq_map_eigenvalues`,
  `Matrix.IsHermitian.roots_charpoly_eq_eigenvaluesInc`,
  `Matrix.IsHermitian.charpoly_eq_prod_eigenvaluesInc`,
  `Matrix.IsHermitian.sum_eigenvaluesInc_eq_trace`,
  `Matrix.IsHermitian.sum_eigenvaluesInc_eq_trace_real`,
  `Matrix.IsHermitian.sum_sq_eigenvaluesInc_eq_frobenius_norm_sq`,
  `Matrix.IsHermitian.eigenvaluesInc_eq_iff_charpoly_eq`,
  `Matrix.IsHermitian.conj_unitary`, `Matrix.IsHermitian.conj_unitary'`,
  `Matrix.IsHermitian.eigenvaluesInc_conj_unitary`,
  `Matrix.IsHermitian.eigenvaluesInc_conj_unitary'`,
  `Matrix.IsHermitian.continuous_eigenvaluesInc`,
  `Matrix.IsHermitian.exists_unitaryGroup_eq_conj_diagonal_eigenvaluesInc`,
  `Matrix.IsSymm.exists_orthogonalGroup_eq_conj_diagonal_eigenvaluesInc`.
* `selfAdjoint.diagonal` (`diagonal_def`, `coe_diagonal`) and `selfAdjoint.conjOrthogonal`
  (`conjOrthogonal_def`, `coe_conjOrthogonal`, `coe_conjOrthogonal_symm`).
* `Matrix.symmEigAsc` (`symmEigAsc_def`, `symmEigAsc_apply`), `monotone_symmEigAsc`,
  `sum_symmEigAsc_eq_trace`, `norm_sq_symmEigAsc_eq_norm_sq`, `charpoly_eq_prod_symmEigAsc`,
  `roots_charpoly_eq_symmEigAsc`, `symmEigAsc_eq_iff_charpoly_eq`, `symmEigAsc_conjOrthogonal`,
  `symmEigAsc_selfAdjoint_diagonal_of_monotone`, `symmEigAsc_diagonal_of_monotone`,
  `exists_orthogonalGroup_eq_conj_diagonal_symmEigAsc`, `lipschitzWith_symmEigAsc`,
  `continuous_symmEigAsc`.
* `Matrix.monotoneCone` (`monotoneCone_def`, `mem_monotoneCone_iff`), `convex_monotoneCone`,
  `isClosed_monotoneCone`, `mem_monotoneCone_iff_forall_succ`, `symmEigAsc_mem_monotoneCone`,
  `surjOn_symmEigAsc_monotoneCone`, `range_symmEigAsc`.
* `Matrix.isOpen_strictMonoCone`, `Matrix.strictMonoCone` (`coe_strictMonoCone`,
  `mem_strictMonoCone_iff`), `convex_strictMonoCone`, `mem_strictMonoCone_iff_forall_succ`,
  `strictMonoCone_subset_monotoneCone`.

## References

* Elodie Maignant, Xavier Pennec, Alain Trouvé, Anna Calissano, *Barycentric subspace analysis
  of network-valued data*, arXiv:2507.23559 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Matrix

/-! ### Ascending eigenvalues of Hermitian matrices -/

namespace IsHermitian

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜]

/-- As multisets, `hA.eigenvaluesInc` agrees with `hA.eigenvalues₀`. -/
theorem map_eigenvaluesInc_eq_map_eigenvalues₀ {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    Finset.univ.val.map hA.eigenvaluesInc = Finset.univ.val.map hA.eigenvalues₀ := by
  conv_rhs => rw [← Finset.map_univ_equiv Fin.revPerm, Finset.map_val, Multiset.map_map]
  rfl

/-- As multisets, `hA.eigenvaluesInc` agrees with `hA.eigenvalues`. -/
theorem map_eigenvaluesInc_eq_map_eigenvalues {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    Finset.univ.val.map hA.eigenvaluesInc = Finset.univ.val.map hA.eigenvalues := by
  let e : Fin (Fintype.card ι) ≃ ι :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [hA.map_eigenvaluesInc_eq_map_eigenvalues₀, ← Finset.map_univ_equiv e, Finset.map_val,
    Multiset.map_map]
  refine congrArg (Multiset.map · Finset.univ.val) (funext fun i ↦ ?_)
  simp [IsHermitian.eigenvalues, e]

/-- The roots of `A.charpoly` are the `RCLike.ofReal` images of `hA.eigenvaluesInc`. -/
theorem roots_charpoly_eq_eigenvaluesInc {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.charpoly.roots = Multiset.map (RCLike.ofReal ∘ hA.eigenvaluesInc) Finset.univ.val := by
  rw [hA.roots_charpoly_eq_eigenvalues₀, ← Multiset.map_map, ← Multiset.map_map,
    hA.map_eigenvaluesInc_eq_map_eigenvalues₀]

/-- The characteristic polynomial of a Hermitian matrix factors over `hA.eigenvaluesInc`. -/
theorem charpoly_eq_prod_eigenvaluesInc {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.charpoly =
      ∏ i : Fin (Fintype.card ι), (Polynomial.X - Polynomial.C (hA.eigenvaluesInc i : 𝕜)) := by
  let e : Fin (Fintype.card ι) ≃ ι :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)))
  rw [hA.charpoly_eq]
  refine (Finset.prod_equiv e (fun _ ↦ by simp) fun i _ ↦ ?_).symm
  have hi : hA.eigenvalues (e i) = hA.eigenvaluesInc i := by
    rw [IsHermitian.eigenvaluesInc_def]
    simp [IsHermitian.eigenvalues, e]
  rw [hi]

/-- The sum of the ascending eigenvalues of a Hermitian matrix equals its trace. -/
theorem sum_eigenvaluesInc_eq_trace {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvaluesInc i : 𝕜) = A.trace := by
  let e : Fin (Fintype.card ι) ≃ ι :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)))
  rw [hA.trace_eq_sum_eigenvalues]
  exact Finset.sum_equiv e (fun _ ↦ by simp) fun i _ ↦ by
    rw [IsHermitian.eigenvaluesInc_def]
    simp [IsHermitian.eigenvalues, e]

/-- For a real Hermitian (symmetric) matrix, the real sum of `hA.eigenvaluesInc` equals
`A.trace`. -/
theorem sum_eigenvaluesInc_eq_trace_real {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∑ i, hA.eigenvaluesInc i = A.trace :=
  hA.sum_eigenvaluesInc_eq_trace

/-- The sum of squares of `hA.eigenvaluesInc` equals the squared Frobenius norm `‖A‖ ^ 2`. -/
theorem sum_sq_eigenvaluesInc_eq_frobenius_norm_sq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    ∑ i, hA.eigenvaluesInc i ^ 2 = ‖A‖ ^ 2 := by
  let e : Fin (Fintype.card ι) ≃ ι :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)))
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [RCLike.ofReal_sum]
  have hnorm : ((‖A‖ ^ 2 : ℝ) : 𝕜) = (A ^ 2).trace := by
    push_cast
    rw [← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), frobenius_inner_eq_trace_conjTranspose_mul,
      hA.eq, sq]
  rw [hnorm, hA.trace_pow_eq_sum_eigenvalues_pow 2]
  refine Finset.sum_equiv e (fun _ ↦ by simp) fun i _ ↦ ?_
  have hi : hA.eigenvalues (e i) = hA.eigenvaluesInc i := by
    rw [IsHermitian.eigenvaluesInc_def]
    simp [IsHermitian.eigenvalues, e]
  simp [hi]

/-- Two Hermitian matrices have the same ascending eigenvalue tuple iff they have the same
characteristic polynomial. -/
theorem eigenvaluesInc_eq_iff_charpoly_eq {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    hA.eigenvaluesInc = hB.eigenvaluesInc ↔ A.charpoly = B.charpoly := by
  constructor <;> intro h
  · rw [hA.charpoly_eq_prod_eigenvaluesInc, hB.charpoly_eq_prod_eigenvaluesInc, h]
  · have h0 : hA.eigenvalues₀ = hB.eigenvalues₀ := by
      have heig : hA.eigenvalues = hB.eigenvalues :=
        (hA.eigenvalues_eq_eigenvalues_iff hB).mpr h
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
      funext i
      simpa [IsHermitian.eigenvalues, e] using congr_fun heig (e i)
    funext i
    rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def, h0]

/-- Conjugating a Hermitian matrix by a unitary matrix preserves Hermitian symmetry. -/
theorem conj_unitary {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (U : unitaryGroup ι 𝕜) :
    ((U : Matrix ι ι 𝕜) * A * (U : Matrix ι ι 𝕜)ᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hA.eq, Matrix.mul_assoc]

/-- Conjugating a Hermitian matrix on the right by a unitary matrix preserves Hermitian
symmetry. -/
theorem conj_unitary' {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (U : unitaryGroup ι 𝕜) :
    ((U : Matrix ι ι 𝕜)ᴴ * A * (U : Matrix ι ι 𝕜)).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hA.eq, Matrix.mul_assoc]

/-- Conjugating a Hermitian matrix by a unitary matrix leaves `eigenvaluesInc` unchanged. -/
theorem eigenvaluesInc_conj_unitary {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (U : unitaryGroup ι 𝕜) :
    (hA.conj_unitary U).eigenvaluesInc = hA.eigenvaluesInc := by
  rw [eigenvaluesInc_eq_iff_charpoly_eq]
  have hU : (U : Matrix ι ι 𝕜)ᴴ * (U : Matrix ι ι 𝕜) = 1 := by
    simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp U.property)
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, hU, one_mul]

/-- Conjugating a Hermitian matrix by the adjoint of a unitary matrix leaves `eigenvaluesInc`
unchanged. -/
theorem eigenvaluesInc_conj_unitary' {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (U : unitaryGroup ι 𝕜) :
    (hA.conj_unitary' U).eigenvaluesInc = hA.eigenvaluesInc := by
  rw [eigenvaluesInc_eq_iff_charpoly_eq]
  have hU : (U : Matrix ι ι 𝕜) * (U : Matrix ι ι 𝕜)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp U.property)
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, hU, one_mul]

/-- The ascending eigenvalue tuple `A.2.eigenvaluesInc` depends continuously on the Hermitian
matrix `A`. -/
@[fun_prop]
theorem continuous_eigenvaluesInc :
    Continuous (fun A : {A : Matrix ι ι 𝕜 // A.IsHermitian} ↦ A.property.eigenvaluesInc) :=
  continuous_pi fun i ↦ (continuous_apply i.rev).comp continuous_eigenvalues₀

end General

section DiagonalAndSpectral

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma permMatrix_mul_diagonal_mul_conjTranspose {n : ℕ} (σ : Equiv.Perm (Fin n))
    (d : Fin n → 𝕜) :
    Equiv.Perm.permMatrix 𝕜 σ * diagonal d * (Equiv.Perm.permMatrix 𝕜 σ)ᴴ = diagonal (d ∘ σ) := by
  ext i j
  have hcol :
      (Equiv.Perm.permMatrix 𝕜 σ * diagonal d * (Equiv.Perm.permMatrix 𝕜 σ)ᴴ) *ᵥ
          Pi.single j 1 =
        diagonal (d ∘ σ) *ᵥ Pi.single j 1 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.conjTranspose_permMatrix,
      Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
    ext k
    simp [Matrix.mulVec_diagonal, Pi.single_apply]
  have h1 := congr_fun hcol i
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mulVec_diagonal] at h1
  simpa [Matrix.diagonal_apply, Pi.single_apply, eq_comm] using h1

/-- Every Hermitian `n × n` matrix over `[RCLike 𝕜]` is unitarily diagonalizable in ascending
eigenvalue order: `A = U * diagonal (fun i ↦ (hA.eigenvaluesInc (i.cast _) : 𝕜)) * Uᴴ`. -/
theorem exists_unitaryGroup_eq_conj_diagonal_eigenvaluesInc {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    ∃ U : unitaryGroup (Fin n) 𝕜,
      A = (U : Matrix (Fin n) (Fin n) 𝕜) *
        diagonal (fun i : Fin n ↦ (hA.eigenvaluesInc (i.cast (Fintype.card_fin n).symm) : 𝕜)) *
        (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  let e₀ : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
  let e : Fin n ≃ Fin n :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans
      (Fin.revPerm.trans e₀.symm)
  have he_eig : ∀ i : Fin n, hA.eigenvalues i =
      hA.eigenvaluesInc ((e i).cast (Fintype.card_fin n).symm) := fun i ↦ by
    simp only [IsHermitian.eigenvalues, IsHermitian.eigenvaluesInc_def, e, e₀, Equiv.trans_apply,
      Fin.revPerm_apply]
    congr 1
    ext
    simp
  let σ : Equiv.Perm (Fin n) := e
  let P : Matrix (Fin n) (Fin n) 𝕜 := Equiv.Perm.permMatrix 𝕜 σ
  have hP_mem : P ∈ unitaryGroup (Fin n) 𝕜 := by
    rw [mem_unitaryGroup_iff]
    dsimp only [P]
    rw [Matrix.star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul, inv_mul_cancel,
      permMatrix_one]
  have hP_diag :
      P * diagonal (fun i : Fin n ↦
          (hA.eigenvaluesInc (i.cast (Fintype.card_fin n).symm) : 𝕜)) * Pᴴ =
        diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    dsimp only [P]
    rw [permMatrix_mul_diagonal_mul_conjTranspose]
    congr 1
    funext i
    simp [σ, he_eig i]
  refine ⟨hA.eigenvectorUnitary * ⟨P, hP_mem⟩, ?_⟩
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hspec
  conv_lhs => rw [hspec]
  rw [← hP_diag]
  simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]

end DiagonalAndSpectral

end IsHermitian

/-- **Real ascending spectral theorem**: every real symmetric `n × n` matrix `A` factors as
`A = Q.1 * diagonal (fun i ↦ hA'.eigenvaluesInc (i.cast _)) * Q.1ᵀ` for some
`Q : orthogonalGroup (Fin n) ℝ`. -/
theorem IsSymm.exists_orthogonalGroup_eq_conj_diagonal_eigenvaluesInc {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∃ Q : orthogonalGroup (Fin n) ℝ,
      A = (Q : Matrix (Fin n) (Fin n) ℝ) *
        diagonal (fun i : Fin n ↦
          (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc (i.cast (Fintype.card_fin n).symm)) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  let hH := isHermitian_iff_isSymm.mpr hA
  obtain ⟨U, hU⟩ := hH.exists_unitaryGroup_eq_conj_diagonal_eigenvaluesInc
  have hU_orth : (U : Matrix (Fin n) (Fin n) ℝ) ∈ orthogonalGroup (Fin n) ℝ := by
    rw [mem_orthogonalGroup_iff]
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff.mp U.property)
  refine ⟨⟨U, hU_orth⟩, ?_⟩
  simpa [conjTranspose_eq_transpose_of_trivial] using hU

end Matrix

/-! ### Diagonal embedding and orthogonal conjugation on `selfAdjoint.submodule` -/

namespace selfAdjoint

/-- Embed a vector `d : ι → ℝ` as a diagonal matrix in
`selfAdjoint.submodule ℝ (Matrix ι ι ℝ)`. -/
def diagonal {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    selfAdjoint.submodule ℝ (Matrix ι ι ℝ) :=
  ⟨Matrix.diagonal d, Matrix.isHermitian_iff_isSelfAdjoint.1 <| by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose]⟩

/-- Definitional identification of `selfAdjoint.diagonal` with a subtype element. -/
theorem diagonal_def {ι : Type*} [DecidableEq ι] (d : ι → ℝ)
    (h : Matrix.diagonal d ∈ selfAdjoint.submodule ℝ (Matrix ι ι ℝ)) :
    diagonal d = ⟨Matrix.diagonal d, h⟩ := by rfl

/-- Underlying matrix of `selfAdjoint.diagonal d`. -/
@[simp, grind =]
theorem coe_diagonal {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    ((diagonal d : selfAdjoint.submodule ℝ (Matrix ι ι ℝ)) : Matrix ι ι ℝ) =
      Matrix.diagonal d := by rfl

/-- Conjugation by an orthogonal matrix as a continuous linear equivalence on the real symmetric
matrix subspace `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`. -/
def conjOrthogonal {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ≃L[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun X :=
        ⟨(Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (X : Matrix (Fin n) (Fin n) ℝ) * Q,
          Matrix.isHermitian_iff_isSelfAdjoint.1 <| by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
              Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              selfAdjoint.transpose_coe, Matrix.mul_assoc]⟩
      map_add' X Y := by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' c X := by ext i j; simp
      invFun X :=
        ⟨(Q : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) *
            (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ,
          Matrix.isHermitian_iff_isSelfAdjoint.1 <| by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
              Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              selfAdjoint.transpose_coe, Matrix.mul_assoc]⟩
      left_inv X := by
        have hQ : (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
          (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Q.property
        ext i j
        have h : (Q : Matrix (Fin n) (Fin n) ℝ) *
            ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (X : Matrix (Fin n) (Fin n) ℝ) * Q) *
            (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = X := by
          simp only [Matrix.mul_assoc]
          rw [hQ, Matrix.mul_one, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
        simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) h
      right_inv X := by
        have hQ : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
          (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.property
        ext i j
        have h : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ *
            ((Q : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) *
              (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) * Q = X := by
          simp only [Matrix.mul_assoc]
          rw [hQ, Matrix.mul_one, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
        simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) h }

/-- Definitional identification of `selfAdjoint.conjOrthogonal Q X` with a subtype element. -/
theorem conjOrthogonal_def {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (h : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (X : Matrix (Fin n) (Fin n) ℝ) * Q ∈
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    conjOrthogonal Q X =
      ⟨(Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (X : Matrix (Fin n) (Fin n) ℝ) * Q, h⟩ := by rfl

/-- Underlying matrix of `selfAdjoint.conjOrthogonal Q X`. -/
@[simp, grind =]
theorem coe_conjOrthogonal {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    (conjOrthogonal Q X : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (X : Matrix (Fin n) (Fin n) ℝ) * Q := by rfl

/-- Underlying matrix of `(selfAdjoint.conjOrthogonal Q).symm X`. -/
@[simp, grind =]
theorem coe_conjOrthogonal_symm {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    ((conjOrthogonal Q).symm X : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by rfl

end selfAdjoint

/-! ### Ascending eigenvalues on `selfAdjoint.submodule` -/

namespace Matrix

section SymmEigAsc

/-- The ascending eigenvalue map on the real symmetric matrix space
`selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`, landing in `EuclideanSpace ℝ (Fin n)`. -/
def symmEigAsc (n : ℕ) (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    (selfAdjoint.isHermitian_coe X).eigenvaluesInc (i.cast (Fintype.card_fin n).symm)

/-- Definitional expansion of `Matrix.symmEigAsc`. -/
theorem symmEigAsc_def (n : ℕ) (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    symmEigAsc n X =
      WithLp.toLp 2 fun i : Fin n ↦
        (selfAdjoint.isHermitian_coe X).eigenvaluesInc
          (i.cast (Fintype.card_fin n).symm) := by rfl

/-- Coordinatewise evaluation of `Matrix.symmEigAsc`. -/
@[simp, grind =]
theorem symmEigAsc_apply (n : ℕ) (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (i : Fin n) :
    symmEigAsc n X i =
      (selfAdjoint.isHermitian_coe X).eigenvaluesInc
        (i.cast (Fintype.card_fin n).symm) := by rfl

/-- `symmEigAsc n X` is monotone nondecreasing on `Fin n`. -/
theorem monotone_symmEigAsc (n : ℕ) (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Monotone (symmEigAsc n X) := fun _ _ hij ↦
  (selfAdjoint.isHermitian_coe X).eigenvaluesInc_mono (Fin.mk_le_mk.mpr hij)

/-- The trace of a symmetric matrix equals the sum of `symmEigAsc n X`. -/
theorem sum_symmEigAsc_eq_trace (n : ℕ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    ∑ i, symmEigAsc n X i = (X : Matrix (Fin n) (Fin n) ℝ).trace := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
  rw [← (selfAdjoint.isHermitian_coe X).sum_eigenvaluesInc_eq_trace_real]
  exact Finset.sum_equiv e (fun _ ↦ by simp) fun i _ ↦ rfl

/-- The squared Frobenius norm of a symmetric matrix equals `‖symmEigAsc n X‖ ^ 2`. -/
theorem norm_sq_symmEigAsc_eq_norm_sq (n : ℕ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    ‖symmEigAsc n X‖ ^ 2 = ‖X‖ ^ 2 := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, symmEigAsc_apply]
  have hsum :
      ∑ i : Fin n,
          (selfAdjoint.isHermitian_coe X).eigenvaluesInc (i.cast (Fintype.card_fin n).symm) ^ 2 =
        ∑ j : Fin (Fintype.card (Fin n)),
          (selfAdjoint.isHermitian_coe X).eigenvaluesInc j ^ 2 :=
    Finset.sum_equiv e (fun _ ↦ by simp) fun i _ ↦ rfl
  rw [hsum, (selfAdjoint.isHermitian_coe X).sum_sq_eigenvaluesInc_eq_frobenius_norm_sq]
  rfl

/-- The characteristic polynomial of a symmetric matrix factors over `symmEigAsc n X`. -/
theorem charpoly_eq_prod_symmEigAsc (n : ℕ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    (X : Matrix (Fin n) (Fin n) ℝ).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (symmEigAsc n X i)) := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
  rw [(selfAdjoint.isHermitian_coe X).charpoly_eq_prod_eigenvaluesInc]
  exact (Finset.prod_equiv e (fun _ ↦ by simp) fun i _ ↦ rfl).symm

/-- The multiset of roots of `(X : Matrix (Fin n) (Fin n) ℝ).charpoly` equals the image of
`Finset.univ` under `symmEigAsc n X`. -/
theorem roots_charpoly_eq_symmEigAsc (n : ℕ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    (X : Matrix (Fin n) (Fin n) ℝ).charpoly.roots =
      Multiset.map (fun i : Fin n ↦ symmEigAsc n X i) Finset.univ.val := by
  rw [charpoly_eq_prod_symmEigAsc, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- Two real symmetric matrices have the same `symmEigAsc` iff their characteristic polynomials
agree. -/
theorem symmEigAsc_eq_iff_charpoly_eq {n : ℕ}
    (X Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    symmEigAsc n X = symmEigAsc n Y ↔
      (X : Matrix (Fin n) (Fin n) ℝ).charpoly = (Y : Matrix (Fin n) (Fin n) ℝ).charpoly := by
  constructor
  · intro h
    rw [charpoly_eq_prod_symmEigAsc, charpoly_eq_prod_symmEigAsc, h]
  · intro h
    have heig :=
      ((selfAdjoint.isHermitian_coe X).eigenvaluesInc_eq_iff_charpoly_eq
        (selfAdjoint.isHermitian_coe Y)).mpr h
    ext i
    rw [symmEigAsc_apply, symmEigAsc_apply]
    exact congr_fun heig _

/-- Orthogonal conjugation preserves `symmEigAsc`. -/
@[simp, grind =]
theorem symmEigAsc_conjOrthogonal {n : ℕ} (Q : orthogonalGroup (Fin n) ℝ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    symmEigAsc n (selfAdjoint.conjOrthogonal Q X) = symmEigAsc n X := by
  rw [symmEigAsc_eq_iff_charpoly_eq, selfAdjoint.coe_conjOrthogonal]
  have hQ : (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin n) ℝ).mp Q.property
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, hQ, one_mul]

/-- The ascending eigenvalues of `selfAdjoint.diagonal d` for a monotone vector `d` equal
`WithLp.toLp 2 d`. -/
theorem symmEigAsc_selfAdjoint_diagonal_of_monotone {n : ℕ} {d : Fin n → ℝ} (hd : Monotone d) :
    symmEigAsc n (selfAdjoint.diagonal d) = WithLp.toLp 2 d := by
  ext i
  rw [symmEigAsc_apply]
  simpa using IsHermitian.eigenvaluesInc_diagonal (𝕜 := ℝ) hd
    (selfAdjoint.isHermitian_coe (selfAdjoint.diagonal d)) (i.cast (Fintype.card_fin n).symm)

/-- The ascending eigenvalues of a symmetric diagonal matrix `⟨diagonal d, hD⟩` for a monotone
vector `d` equal `WithLp.toLp 2 d`. -/
theorem symmEigAsc_diagonal_of_monotone {n : ℕ} {d : Fin n → ℝ} (hd : Monotone d)
    (hD : diagonal d ∈ selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    symmEigAsc n ⟨diagonal d, hD⟩ = WithLp.toLp 2 d := by
  rw [← selfAdjoint.diagonal_def d hD]
  exact symmEigAsc_selfAdjoint_diagonal_of_monotone hd

/-- Every real symmetric matrix `X` is orthogonally diagonalizable as
`X.1 = Q.1 * diagonal (symmEigAsc n X) * Q.1ᵀ`. -/
theorem exists_orthogonalGroup_eq_conj_diagonal_symmEigAsc {n : ℕ}
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    ∃ Q : orthogonalGroup (Fin n) ℝ,
      (X : Matrix (Fin n) (Fin n) ℝ) =
        (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X) *
          (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ :=
  (isHermitian_iff_isSymm.mp
    (selfAdjoint.isHermitian_coe X)).exists_orthogonalGroup_eq_conj_diagonal_eigenvaluesInc

/-- **Hoffman–Wielandt Lipschitz continuity**: `symmEigAsc n` is `1`-Lipschitz from the Frobenius
metric on `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)` to `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_symmEigAsc (n : ℕ) : LipschitzWith 1 (symmEigAsc n) := by
  refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, symmEigAsc_apply,
    IsHermitian.eigenvaluesInc_def]
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    Fin.revPerm.trans (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
  have hsum :
      ∑ i : Fin n,
          ((selfAdjoint.isHermitian_coe X).eigenvalues₀ (i.cast (Fintype.card_fin n).symm).rev -
            (selfAdjoint.isHermitian_coe Y).eigenvalues₀
              (i.cast (Fintype.card_fin n).symm).rev) ^ 2 =
        ∑ j : Fin (Fintype.card (Fin n)),
          ((selfAdjoint.isHermitian_coe X).eigenvalues₀ j -
            (selfAdjoint.isHermitian_coe Y).eigenvalues₀ j) ^ 2 := by
    refine Finset.sum_equiv e (fun _ ↦ by simp) fun i _ ↦ ?_
    have hidx : (i.cast (Fintype.card_fin n).symm).rev = e i := by
      ext
      have hi := i.isLt
      simp [e, Fin.val_rev]
    rw [hidx]
  rw [hsum]
  exact ((selfAdjoint.isHermitian_coe X).sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq
    (selfAdjoint.isHermitian_coe Y)).trans_eq rfl

/-- `symmEigAsc n` is continuous on the symmetric matrix subspace. -/
@[fun_prop]
theorem continuous_symmEigAsc (n : ℕ) : Continuous (symmEigAsc n) :=
  (lipschitzWith_symmEigAsc n).continuous

end SymmEigAsc

/-! ### Monotone and strictly monotone spectral cones -/

section SpectralCones

/-- The closed convex cone of monotone nondecreasing vectors in `EuclideanSpace ℝ (Fin n)`. -/
def monotoneCone (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {μ | Monotone μ}

/-- Definitional expansion of `Matrix.monotoneCone`. -/
theorem monotoneCone_def (n : ℕ) :
    monotoneCone n = {μ : EuclideanSpace ℝ (Fin n) | Monotone μ} := by rfl

/-- Membership characterization of `Matrix.monotoneCone`. -/
@[simp, grind =]
theorem mem_monotoneCone_iff {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} :
    μ ∈ monotoneCone n ↔ Monotone μ := by exact Iff.rfl

/-- `monotoneCone n` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_monotoneCone (n : ℕ) : Convex ℝ (monotoneCone n) := by
  intro x hx y hy a b ha hb _ i j hij
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx hij) ha)
    (mul_le_mul_of_nonneg_left (hy hij) hb)

/-- `monotoneCone n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_monotoneCone (n : ℕ) : IsClosed (monotoneCone n) := by
  have heq :
      monotoneCone n =
        ⋂ p : {p : Fin n × Fin n // p.1 ≤ p.2},
          {μ : EuclideanSpace ℝ (Fin n) | μ p.val.1 ≤ μ p.val.2} := by
    ext μ
    simp only [mem_monotoneCone_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall,
      Prod.forall]
    exact ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ h _ _ hij⟩
  rw [heq]
  refine isClosed_iInter fun p ↦ isClosed_le ?_ ?_ <;>
    exact ((continuous_apply _).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous)

/-- A vector `μ : EuclideanSpace ℝ (Fin n)` lies in `monotoneCone n` iff all adjacent steps
satisfy `μ r ≤ μ (r + 1)`. -/
theorem mem_monotoneCone_iff_forall_succ (n : ℕ) (μ : EuclideanSpace ℝ (Fin n)) :
    μ ∈ monotoneCone n ↔
      ∀ r : Fin (n - 1), μ ⟨r.val, by omega⟩ ≤ μ ⟨r.val + 1, by omega⟩ := by
  rw [mem_monotoneCone_iff]
  cases n with
  | zero =>
    constructor <;> intro _ r <;> exact Fin.elim0 r
  | succ m =>
    rw [Fin.monotone_iff_le_succ]
    refine ⟨fun h r ↦ h r, fun h r ↦ h r⟩

/-- `symmEigAsc n X` always lies in `monotoneCone n`. -/
theorem symmEigAsc_mem_monotoneCone (n : ℕ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    symmEigAsc n X ∈ monotoneCone n :=
  monotone_symmEigAsc n X

/-- `symmEigAsc n` maps `Set.univ` surjectively onto `monotoneCone n` via diagonal matrices. -/
theorem surjOn_symmEigAsc_monotoneCone (n : ℕ) :
    Set.SurjOn (symmEigAsc n) Set.univ (monotoneCone n) := fun μ hμ ↦
  ⟨selfAdjoint.diagonal μ, Set.mem_univ _,
    symmEigAsc_selfAdjoint_diagonal_of_monotone (mem_monotoneCone_iff.mp hμ)⟩

/-- The range of `symmEigAsc n` is exactly `monotoneCone n`. -/
theorem range_symmEigAsc (n : ℕ) : Set.range (symmEigAsc n) = monotoneCone n := by
  ext μ
  refine ⟨?_, fun hμ ↦ ?_⟩
  · rintro ⟨X, rfl⟩
    exact symmEigAsc_mem_monotoneCone n X
  · obtain ⟨X, _, hX⟩ := surjOn_symmEigAsc_monotoneCone n hμ
    exact ⟨X, hX⟩

/-- `{μ : EuclideanSpace ℝ (Fin n) | StrictMono μ}` is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_strictMonoCone (n : ℕ) :
    IsOpen {μ : EuclideanSpace ℝ (Fin n) | StrictMono μ} := by
  have heq :
      {μ : EuclideanSpace ℝ (Fin n) | StrictMono μ} =
        ⋂ p : {p : Fin n × Fin n // p.1 < p.2},
          {μ : EuclideanSpace ℝ (Fin n) | μ p.val.1 < μ p.val.2} := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, Prod.forall]
    exact ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ h _ _ hij⟩
  rw [heq]
  refine isOpen_iInter_of_finite fun p ↦ isOpen_lt ?_ ?_ <;>
    exact ((continuous_apply _).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous)

/-- The open convex cone of strictly increasing vectors in `EuclideanSpace ℝ (Fin n)`. -/
def strictMonoCone (n : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) where
  carrier := {μ : EuclideanSpace ℝ (Fin n) | StrictMono μ}
  is_open' := isOpen_strictMonoCone n

/-- Carrier expansion of `Matrix.strictMonoCone`. -/
theorem coe_strictMonoCone (n : ℕ) :
    (strictMonoCone n : Set (EuclideanSpace ℝ (Fin n))) =
      {μ : EuclideanSpace ℝ (Fin n) | StrictMono μ} := by rfl

/-- Membership characterization of `Matrix.strictMonoCone`. -/
@[simp, grind =]
theorem mem_strictMonoCone_iff {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} :
    μ ∈ strictMonoCone n ↔ StrictMono μ := by exact Iff.rfl

/-- `strictMonoCone n` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_strictMonoCone (n : ℕ) :
    Convex ℝ (strictMonoCone n : Set (EuclideanSpace ℝ (Fin n))) := by
  intro x hx y hy a b ha hb hab i j hij
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb_pos : 0 < b := by linarith
    rw [zero_mul, zero_add, zero_mul, zero_add]
    exact mul_lt_mul_of_pos_left (hy hij) hb_pos
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx hij) ha_pos)
      (mul_le_mul_of_nonneg_left (hy.monotone hij.le) hb)

/-- A vector `μ : EuclideanSpace ℝ (Fin n)` lies in `strictMonoCone n` iff `μ r < μ (r + 1)`
for every adjacent pair. -/
theorem mem_strictMonoCone_iff_forall_succ (n : ℕ) (μ : EuclideanSpace ℝ (Fin n)) :
    μ ∈ strictMonoCone n ↔
      ∀ r : Fin (n - 1), μ ⟨r.val, by omega⟩ < μ ⟨r.val + 1, by omega⟩ := by
  rw [mem_strictMonoCone_iff]
  cases n with
  | zero =>
    constructor <;> intro _ r <;> exact Fin.elim0 r
  | succ m =>
    rw [Fin.strictMono_iff_lt_succ]
    refine ⟨fun h r ↦ h r, fun h r ↦ h r⟩

/-- The strictly monotone cone sits inside the monotone cone. -/
theorem strictMonoCone_subset_monotoneCone (n : ℕ) :
    (strictMonoCone n : Set (EuclideanSpace ℝ (Fin n))) ⊆ monotoneCone n :=
  fun _ hμ ↦ hμ.monotone

end SpectralCones

end Matrix
