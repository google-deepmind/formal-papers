/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Deflation Projectors, Adapted Deflation Preconditioning, and ORAS

Algebraic and subspace-projection foundations for deflation preconditioning and one-level
Optimized Restricted Additive Schwarz (ORAS) domain decomposition of non-Hermitian linear systems
$A x = b$, proved unconditionally under standard Lean axioms:

1. **Deflation operators**: the deflation Gram matrix `Matrix.deflationGram`
   ($E = Z^* A Z$), deflation lift `Matrix.deflationLift` ($Q = Z E^{-1} Z^*$), left and
   right oblique deflation projectors `Matrix.leftDeflationProj`
   ($P_{\mathrm{def}} = I - A Q$) and `Matrix.rightDeflationProj`
   ($Q_{\mathrm{def}} = I - Q A$), and adapted deflation preconditioner
   `Matrix.adaptedDeflationPrecond`
   ($P_{\mathrm{adef}} = M_{\mathrm{inv}} P_{\mathrm{def}} + Q$).
2. **Gram nonsingularity, projector calculus, and eigenvector deflation**: exact equivalence
   `Matrix.isUnit_deflationGram_iff_ker_inf_range_eq_bot`, generalized-inverse,
   idempotence, intertwining (`P_def * A = A * Q_def`), and subspace-annihilation identities, exact
   kernel and range descriptions for `P_def` and `Q_def`, and automatic nonsingularity and
   eigenvalue shifting to `1` when deflating along eigenvectors (`A * Z = Z * diagonal lam`) over
   `RCLike` scalar fields.
3. **Adapted deflation nonsingularity (García Ramos–Kehl–Nabben)**: exact bidirectional
   kernel–range characterizations `Matrix.isUnit_adaptedDeflationPrecond_iff` and
   `Matrix.isUnit_mul_adaptedDeflationPrecond_iff` alongside right-preconditioned
   linear-system equivalence.
4. **One-level ORAS preconditioner**: real matrix partitions of unity
   `Matrix.IsPartitionOfUnity` and complex one-level ORAS inverse
   `Matrix.complexOrasInv` with partition-of-unity, reduction, and adapted-deflation
   compatibility theorems.
5. **Non-Hermitian complex witnesses**: an active `Fin 3` overlapping two-subdomain ORAS witness
   with full-rank eigenvector deflation and a `Fin 2` sharpness counterexample where `E` is
   invertible yet `ker Zᴴ ⊓ range (M * Z) ≠ ⊥` forces `P_adef` and `A * P_adef` to be singular.

## Main definitions

* `Matrix.deflationGram`: coarse-grid deflation Gram matrix `Zᴴ * A * Z`.
* `Matrix.deflationLift`: deflation lift `Z * (deflationGram A Z)⁻¹ * Zᴴ`.
* `Matrix.leftDeflationProj`: left oblique deflation projector `1 - A * deflationLift A Z`.
* `Matrix.rightDeflationProj`: right oblique deflation projector
  `1 - deflationLift A Z * A`.
* `Matrix.adaptedDeflationPrecond`: adapted deflation preconditioner
  `M_inv * leftDeflationProj A Z + deflationLift A Z`.
* `Matrix.IsPartitionOfUnity`: matrix partition of unity for subdomain restrictions and
  diagonal weight matrices.
* `Matrix.complexOrasInv`: complex one-level ORAS preconditioner inverse.

## Main results

* `Matrix.isUnit_deflationGram_iff_ker_inf_range_eq_bot`: characterization of Gram
  invertibility via `ker Zᴴ ⊓ range (A * Z) = ⊥`.
* `Matrix.leftDeflationProj_mul_self`, `Matrix.rightDeflationProj_mul_self`,
  `Matrix.leftDeflationProj_mul_eq_mul_rightDeflationProj`: idempotence and intertwining.
* `Matrix.range_mulVecLin_leftDeflationProj`,
  `Matrix.ker_mulVecLin_leftDeflationProj`,
  `Matrix.range_mulVecLin_rightDeflationProj`,
  `Matrix.ker_mulVecLin_rightDeflationProj`: exact range and kernel identities.
* `Matrix.isUnit_deflationGram_of_mul_eq_mul_diagonal`,
  `Matrix.mul_adaptedDeflationPrecond_mul_of_mul_eq_mul_diagonal`: eigenvector deflation
  Gram nonsingularity and eigenvalue shift to `1`.
* `Matrix.isUnit_adaptedDeflationPrecond_iff`,
  `Matrix.isUnit_mul_adaptedDeflationPrecond_iff`,
  `Matrix.mul_adaptedDeflationPrecond_mulVec_eq_iff`,
  `Matrix.mul_adaptedDeflationPrecond_mulVec_inv_mulVec_eq_iff`: García Ramos–Kehl–Nabben
  nonsingularity characterizations and right-preconditioned linear-system equivalence.
* `Matrix.complexOrasInv_one_of_isPartitionOfUnity`,
  `Matrix.isUnit_adaptedDeflationPrecond_complexOrasInv_iff`,
  `Matrix.isUnit_mul_adaptedDeflationPrecond_complexOrasInv_iff`: ORAS partition-of-unity
  and adapted-deflation compatibility theorems.
* `Matrix.exists_nonHermitian_oras_adaptedDeflation_witness`,
  `Matrix.exists_adaptedDeflationPrecond_singular_of_isUnit_deflationGram_fin_two`: concrete
  non-Hermitian overlapping ORAS eigenvector-deflation witness and `Fin 2` sharpness counterexample.

## References

* R. A. Nicolaides, *Deflation of Conjugate Gradients with Applications to Boundary Value
  Problems*, SIAM Journal on Numerical Analysis 24 (1987), `doi:10.1137/0724027`.
* X.-C. Cai and M. Sarkis, *A Restricted Additive Schwarz Preconditioner for General Sparse Linear
  Systems*, SIAM Journal on Scientific Computing 21 (1999), `doi:10.1137/s106482759732678x`.
* M. J. Gander, *Optimized Schwarz Methods*, SIAM Journal on Numerical Analysis 44 (2006),
  `doi:10.1137/s0036142903425409`.
* J. M. Tang, R. Nabben, C. Vuik, and Y. A. Erlangga, *Comparison of Two-Level Preconditioners
  Derived from Deflation, Domain Decomposition and Multigrid Methods*, Journal of Scientific
  Computing 39 (2009), 340–370.
* L. García Ramos, R. Kehl, and R. Nabben, *Adapted Deflation Preconditioners for Non-Hermitian
  Linear Systems* (2020).
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
  `doi:10.1137/1.9780898718003`.
* A. Greenbaum, *Iterative Methods for Solving Linear Systems*, SIAM, 1997,
  `doi:10.1137/1.9781611970937`.
* Victorita Dolean, Pierre Marchand, Axel Modave, Timothée Raynaud, *Preconditioning of GMRES
  for Helmholtz problems with quasimodes*, arXiv:2511.04512 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Matrix

/-! ### 1. Deflation Matrices and Basic Algebraic API -/

section DeflationGram

variable {I J R : Type*} [Fintype I] [Semiring R] [StarRing R]

/-- The **deflation Gram matrix** (coarse-grid deflation operator) `E = Zᴴ * A * Z`. -/
@[expose] def deflationGram (A : Matrix I I R) (Z : Matrix I J R) :
    Matrix J J R :=
  Zᴴ * A * Z

/-- Definitional expansion of `Matrix.deflationGram`. -/
theorem deflationGram_def (A : Matrix I I R) (Z : Matrix I J R) :
    deflationGram A Z = Zᴴ * A * Z := rfl

/-- The deflation Gram matrix vanishes when `A = 0`. -/
@[simp, grind =] theorem deflationGram_zero_left (Z : Matrix I J R) :
    deflationGram (0 : Matrix I I R) Z = 0 := by
  simp [deflationGram_def]

/-- The deflation Gram matrix vanishes when `Z = 0`. -/
@[simp, grind =] theorem deflationGram_zero_right (A : Matrix I I R) :
    deflationGram A (0 : Matrix I J R) = 0 := by
  simp [deflationGram_def]

/-- When `A = 1`, the deflation Gram matrix reduces to `Zᴴ * Z`. -/
@[simp, grind =] theorem deflationGram_one [DecidableEq I] (Z : Matrix I J R) :
    deflationGram (1 : Matrix I I R) Z = Zᴴ * Z := by
  simp [deflationGram_def]

/-- Over an empty coarse index type `J`, the deflation Gram matrix is `0`. -/
@[simp, grind =] theorem deflationGram_empty_right [IsEmpty J] (A : Matrix I I R)
    (Z : Matrix I J R) : deflationGram A Z = 0 := by
  ext i j
  exact (IsEmpty.false i).elim

/-- Conjugate-transpose compatibility of `Matrix.deflationGram`. -/
@[simp, grind =] theorem conjTranspose_deflationGram (A : Matrix I I R)
    (Z : Matrix I J R) : (deflationGram A Z)ᴴ = deflationGram Aᴴ Z := by
  simp [deflationGram_def, conjTranspose_mul, Matrix.mul_assoc]

/-- If `A` is Hermitian, then `deflationGram A Z` is Hermitian. -/
theorem IsHermitian.deflationGram {A : Matrix I I R} (hA : A.IsHermitian)
    (Z : Matrix I J R) : (deflationGram A Z).IsHermitian := by
  rw [IsHermitian, conjTranspose_deflationGram, hA.eq]

end DeflationGram

section DeflationLift

variable {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq J] [CommRing R] [StarRing R]

/-- The **deflation lift** (coarse-grid solve operator) `Q = Z * (Zᴴ * A * Z)⁻¹ * Zᴴ`. -/
@[expose] noncomputable def deflationLift (A : Matrix I I R) (Z : Matrix I J R) :
    Matrix I I R :=
  Z * (deflationGram A Z)⁻¹ * Zᴴ

/-- Definitional expansion of `Matrix.deflationLift`. -/
theorem deflationLift_def (A : Matrix I I R) (Z : Matrix I J R) :
    deflationLift A Z = Z * (deflationGram A Z)⁻¹ * Zᴴ := rfl

/-- Over an empty coarse index type `J`, the deflation lift vanishes. -/
@[simp, grind =] theorem deflationLift_empty_right [IsEmpty J] (A : Matrix I I R)
    (Z : Matrix I J R) : deflationLift A Z = 0 := by
  have hZ : Z = 0 := by
    ext i j
    exact (IsEmpty.false j).elim
  simp [deflationLift_def, hZ]

/-- The deflation lift vanishes when `A = 0`. -/
@[simp, grind =] theorem deflationLift_zero_left (Z : Matrix I J R) :
    deflationLift (0 : Matrix I I R) Z = 0 := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact deflationLift_empty_right 0 Z
  · rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    · have : Nonempty J := hJ
      rw [deflationLift_def, deflationGram_zero_left, nonsing_inv_apply_not_isUnit _
        (by rw [det_zero]; exact not_isUnit_zero), Matrix.mul_zero, Matrix.zero_mul]

/-- The deflation lift vanishes when `Z = 0`. -/
@[simp, grind =] theorem deflationLift_zero_right (A : Matrix I I R) :
    deflationLift A (0 : Matrix I J R) = 0 := by
  simp [deflationLift_def]

/-- Conjugate-transpose compatibility of `Matrix.deflationLift`. -/
@[simp, grind =] theorem conjTranspose_deflationLift (A : Matrix I I R)
    (Z : Matrix I J R) : (deflationLift A Z)ᴴ = deflationLift Aᴴ Z := by
  simp only [deflationLift_def, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_nonsing_inv, conjTranspose_deflationGram, Matrix.mul_assoc]

end DeflationLift

section DeflationProjectors

variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [StarRing R]

/-- The **left deflation projector** `P_def = 1 - A * deflationLift A Z`. -/
@[expose] noncomputable def leftDeflationProj (A : Matrix I I R)
    (Z : Matrix I J R) : Matrix I I R :=
  1 - A * deflationLift A Z

/-- Definitional expansion of `Matrix.leftDeflationProj`. -/
theorem leftDeflationProj_def (A : Matrix I I R) (Z : Matrix I J R) :
    leftDeflationProj A Z = 1 - A * deflationLift A Z := rfl

/-- When `A = 0`, the left deflation projector is `1`. -/
@[simp, grind =] theorem leftDeflationProj_zero_left (Z : Matrix I J R) :
    leftDeflationProj (0 : Matrix I I R) Z = 1 := by
  simp [leftDeflationProj_def]

/-- When `Z = 0`, the left deflation projector is `1`. -/
@[simp, grind =] theorem leftDeflationProj_zero_right (A : Matrix I I R) :
    leftDeflationProj A (0 : Matrix I J R) = 1 := by
  simp [leftDeflationProj_def]

/-- Over an empty coarse index type `J`, the left deflation projector is `1`. -/
@[simp, grind =] theorem leftDeflationProj_empty_right [IsEmpty J] (A : Matrix I I R)
    (Z : Matrix I J R) : leftDeflationProj A Z = 1 := by
  simp [leftDeflationProj_def]

/-- The **right deflation projector** `Q_def = 1 - deflationLift A Z * A`. -/
@[expose] noncomputable def rightDeflationProj (A : Matrix I I R)
    (Z : Matrix I J R) : Matrix I I R :=
  1 - deflationLift A Z * A

/-- Definitional expansion of `Matrix.rightDeflationProj`. -/
theorem rightDeflationProj_def (A : Matrix I I R) (Z : Matrix I J R) :
    rightDeflationProj A Z = 1 - deflationLift A Z * A := rfl

/-- When `A = 0`, the right deflation projector is `1`. -/
@[simp, grind =] theorem rightDeflationProj_zero_left (Z : Matrix I J R) :
    rightDeflationProj (0 : Matrix I I R) Z = 1 := by
  simp [rightDeflationProj_def]

/-- When `Z = 0`, the right deflation projector is `1`. -/
@[simp, grind =] theorem rightDeflationProj_zero_right (A : Matrix I I R) :
    rightDeflationProj A (0 : Matrix I J R) = 1 := by
  simp [rightDeflationProj_def]

/-- Over an empty coarse index type `J`, the right deflation projector is `1`. -/
@[simp, grind =] theorem rightDeflationProj_empty_right [IsEmpty J] (A : Matrix I I R)
    (Z : Matrix I J R) : rightDeflationProj A Z = 1 := by
  simp [rightDeflationProj_def]

/-- The conjugate transpose of `leftDeflationProj A Z` is `rightDeflationProj Aᴴ Z`. -/
@[simp, grind =] theorem conjTranspose_leftDeflationProj (A : Matrix I I R)
    (Z : Matrix I J R) : (leftDeflationProj A Z)ᴴ = rightDeflationProj Aᴴ Z := by
  simp [leftDeflationProj_def, rightDeflationProj_def, conjTranspose_sub, conjTranspose_mul]

/-- The conjugate transpose of `rightDeflationProj A Z` is `leftDeflationProj Aᴴ Z`. -/
@[simp, grind =] theorem conjTranspose_rightDeflationProj (A : Matrix I I R)
    (Z : Matrix I J R) : (rightDeflationProj A Z)ᴴ = leftDeflationProj Aᴴ Z := by
  simp [leftDeflationProj_def, rightDeflationProj_def, conjTranspose_sub, conjTranspose_mul]

/-- The **adapted deflation preconditioner**
`P_adef = M_inv * leftDeflationProj A Z + deflationLift A Z`. -/
@[expose] noncomputable def adaptedDeflationPrecond (M_inv A : Matrix I I R)
    (Z : Matrix I J R) : Matrix I I R :=
  M_inv * leftDeflationProj A Z + deflationLift A Z

/-- Definitional expansion of `Matrix.adaptedDeflationPrecond`. -/
theorem adaptedDeflationPrecond_def (M_inv A : Matrix I I R) (Z : Matrix I J R) :
    adaptedDeflationPrecond M_inv A Z = M_inv * leftDeflationProj A Z + deflationLift A Z := rfl

/-- When `M_inv = 0`, the adapted deflation preconditioner reduces to `deflationLift A Z`. -/
@[simp, grind =] theorem adaptedDeflationPrecond_zero_left (A : Matrix I I R)
    (Z : Matrix I J R) :
    adaptedDeflationPrecond (0 : Matrix I I R) A Z = deflationLift A Z := by
  simp [adaptedDeflationPrecond_def]

/-- When `A = 0`, the adapted deflation preconditioner reduces to `M_inv`. -/
@[simp, grind =] theorem adaptedDeflationPrecond_zero_mid (M_inv : Matrix I I R)
    (Z : Matrix I J R) :
    adaptedDeflationPrecond M_inv (0 : Matrix I I R) Z = M_inv := by
  simp [adaptedDeflationPrecond_def]

/-- When `Z = 0`, the adapted deflation preconditioner reduces to `M_inv`. -/
@[simp, grind =] theorem adaptedDeflationPrecond_zero_right (M_inv A : Matrix I I R) :
    adaptedDeflationPrecond M_inv A (0 : Matrix I J R) = M_inv := by
  simp [adaptedDeflationPrecond_def]

/-- Over an empty coarse index type `J`, the adapted deflation preconditioner reduces to `M_inv`. -/
@[simp, grind =] theorem adaptedDeflationPrecond_empty_right [IsEmpty J]
    (M_inv A : Matrix I I R) (Z : Matrix I J R) :
    adaptedDeflationPrecond M_inv A Z = M_inv := by
  simp [adaptedDeflationPrecond_def]

/-- When `M_inv = 1` and `A = 1`, the adapted deflation preconditioner is `1`. -/
@[simp, grind =] theorem adaptedDeflationPrecond_one_one (Z : Matrix I J R) :
    adaptedDeflationPrecond (1 : Matrix I I R) 1 Z = 1 := by
  simp [adaptedDeflationPrecond_def, leftDeflationProj_def]

end DeflationProjectors

/-! ### 2. Nonsingularity of `E`, Projector Calculus, and Eigenvector Deflation -/

section ProjectorCalculus

variable {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq J] [CommRing R] [StarRing R]

/-- Generalized inverse identity `Zᴴ * A * Q = Zᴴ` when `E = Zᴴ * A * Z` is invertible. -/
theorem conjTranspose_mul_mul_deflationLift {A : Matrix I I R} {Z : Matrix I J R}
    (hE : IsUnit (deflationGram A Z)) : Zᴴ * A * deflationLift A Z = Zᴴ := by
  have hdet := (deflationGram A Z).isUnit_iff_isUnit_det.mp hE
  calc Zᴴ * A * deflationLift A Z
      = (Zᴴ * A * Z) * (deflationGram A Z)⁻¹ * Zᴴ := by
        rw [deflationLift_def]
        simp only [Matrix.mul_assoc]
    _ = deflationGram A Z * (deflationGram A Z)⁻¹ * Zᴴ := by rw [deflationGram_def]
    _ = Zᴴ := by rw [mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Generalized inverse identity `Q * A * Z = Z` when `E = Zᴴ * A * Z` is invertible. -/
theorem deflationLift_mul_mul {A : Matrix I I R} {Z : Matrix I J R}
    (hE : IsUnit (deflationGram A Z)) : deflationLift A Z * A * Z = Z := by
  have hdet := (deflationGram A Z).isUnit_iff_isUnit_det.mp hE
  calc deflationLift A Z * A * Z
      = Z * ((deflationGram A Z)⁻¹ * (Zᴴ * A * Z)) := by
        rw [deflationLift_def]
        simp only [Matrix.mul_assoc]
    _ = Z * ((deflationGram A Z)⁻¹ * deflationGram A Z) := by rw [deflationGram_def]
    _ = Z := by rw [nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Reflexive generalized inverse identity `Q * A * Q = Q` when `E` is invertible. -/
theorem deflationLift_mul_mul_deflationLift {A : Matrix I I R} {Z : Matrix I J R}
    (hE : IsUnit (deflationGram A Z)) :
    deflationLift A Z * A * deflationLift A Z = deflationLift A Z := by
  calc deflationLift A Z * A * deflationLift A Z
      = (deflationLift A Z * A * Z) * (deflationGram A Z)⁻¹ * Zᴴ := by
        nth_rw 2 [deflationLift_def]
        simp only [Matrix.mul_assoc]
    _ = Z * (deflationGram A Z)⁻¹ * Zᴴ := by rw [deflationLift_mul_mul hE]
    _ = deflationLift A Z := rfl

section SquareProjectors

variable [DecidableEq I]

/-- Idempotence `P_def * P_def = P_def` when `E = Zᴴ * A * Z` is invertible. -/
theorem leftDeflationProj_mul_self {A : Matrix I I R} {Z : Matrix I J R}
    (hE : IsUnit (deflationGram A Z)) :
    leftDeflationProj A Z * leftDeflationProj A Z = leftDeflationProj A Z := by
  have hQ : A * deflationLift A Z * (A * deflationLift A Z) = A * deflationLift A Z := by
    calc A * deflationLift A Z * (A * deflationLift A Z)
        = A * (deflationLift A Z * A * deflationLift A Z) := by simp only [Matrix.mul_assoc]
      _ = A * deflationLift A Z := by rw [deflationLift_mul_mul_deflationLift hE]
  simp only [leftDeflationProj_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, hQ, sub_self, sub_zero]

/-- Idempotence `Q_def * Q_def = Q_def` when `E = Zᴴ * A * Z` is invertible. -/
theorem rightDeflationProj_mul_self {A : Matrix I I R} {Z : Matrix I J R}
    (hE : IsUnit (deflationGram A Z)) :
    rightDeflationProj A Z * rightDeflationProj A Z = rightDeflationProj A Z := by
  have hQ : deflationLift A Z * A * (deflationLift A Z * A) = deflationLift A Z * A := by
    calc deflationLift A Z * A * (deflationLift A Z * A)
        = (deflationLift A Z * A * deflationLift A Z) * A := by simp only [Matrix.mul_assoc]
      _ = deflationLift A Z * A := by rw [deflationLift_mul_mul_deflationLift hE]
  simp only [rightDeflationProj_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, hQ, sub_self, sub_zero]

/-- Intertwining identity `P_def * A = A * Q_def`. -/
theorem leftDeflationProj_mul_eq_mul_rightDeflationProj (A : Matrix I I R)
    (Z : Matrix I J R) : leftDeflationProj A Z * A = A * rightDeflationProj A Z := by
  rw [leftDeflationProj_def, rightDeflationProj_def, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]

/-- Left deflation annihilation `P_def * (A * Z) = 0` when `E` is invertible. -/
theorem leftDeflationProj_mul_mul_right {A : Matrix I I R} {Z : Matrix I J R}
    (hE : IsUnit (deflationGram A Z)) : leftDeflationProj A Z * (A * Z) = 0 := by
  rw [leftDeflationProj_def, Matrix.sub_mul, Matrix.one_mul]
  calc A * Z - A * deflationLift A Z * (A * Z)
      = A * Z - A * (deflationLift A Z * A * Z) := by simp only [Matrix.mul_assoc]
    _ = A * Z - A * Z := by rw [deflationLift_mul_mul hE]
    _ = 0 := sub_self _

/-- Right deflation annihilation `Q_def * Z = 0` when `E` is invertible. -/
theorem rightDeflationProj_mul_right {A : Matrix I I R} {Z : Matrix I J R}
    (hE : IsUnit (deflationGram A Z)) : rightDeflationProj A Z * Z = 0 := by
  rw [rightDeflationProj_def, Matrix.sub_mul, Matrix.one_mul,
    deflationLift_mul_mul hE, sub_self]

/-- Left-orthogonal annihilation `Zᴴ * P_def = 0` when `E` is invertible. -/
theorem conjTranspose_mul_leftDeflationProj {A : Matrix I I R} {Z : Matrix I J R}
    (hE : IsUnit (deflationGram A Z)) : Zᴴ * leftDeflationProj A Z = 0 := by
  rw [leftDeflationProj_def, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, conjTranspose_mul_mul_deflationLift hE, sub_self]

/-- Left-orthogonal annihilation `Zᴴ * A * Q_def = 0` when `E` is invertible. -/
theorem conjTranspose_mul_mul_rightDeflationProj {A : Matrix I I R}
    {Z : Matrix I J R} (hE : IsUnit (deflationGram A Z)) :
    Zᴴ * A * rightDeflationProj A Z = 0 := by
  rw [Matrix.mul_assoc, ← leftDeflationProj_mul_eq_mul_rightDeflationProj,
    ← Matrix.mul_assoc, conjTranspose_mul_leftDeflationProj hE, Matrix.zero_mul]

/-- Exact range identity `range P_def = ker Zᴴ` when `E` is invertible. -/
theorem range_mulVecLin_leftDeflationProj {A : Matrix I I R} {Z : Matrix I J R}
    (hE : IsUnit (deflationGram A Z)) :
    LinearMap.range (leftDeflationProj A Z).mulVecLin = LinearMap.ker Zᴴ.mulVecLin := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨?_, fun hy ↦ ⟨y, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    rw [mulVec_mulVec, conjTranspose_mul_leftDeflationProj hE, zero_mulVec]
  · have hQy : deflationLift A Z *ᵥ y = 0 := by
      rw [deflationLift_def, ← mulVec_mulVec, hy, mulVec_zero]
    rw [leftDeflationProj_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, hQy, mulVec_zero, sub_zero]

/-- Exact kernel identity `ker P_def = range (A * Z)` when `E` is invertible. -/
theorem ker_mulVecLin_leftDeflationProj {A : Matrix I I R} {Z : Matrix I J R}
    (hE : IsUnit (deflationGram A Z)) :
    LinearMap.ker (leftDeflationProj A Z).mulVecLin = LinearMap.range (A * Z).mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.mem_range, mulVecLin_apply]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine ⟨(deflationGram A Z)⁻¹ *ᵥ (Zᴴ *ᵥ x), ?_⟩
    rw [leftDeflationProj_def, sub_mulVec, one_mulVec, sub_eq_zero] at hx
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc A Z, Matrix.mul_assoc A,
      ← deflationLift_def, ← hx]
  · rintro ⟨y, rfl⟩
    rw [mulVec_mulVec, leftDeflationProj_mul_mul_right hE, zero_mulVec]

/-- Exact range identity `range Q_def = ker (Zᴴ * A)` when `E` is invertible. -/
theorem range_mulVecLin_rightDeflationProj {A : Matrix I I R} {Z : Matrix I J R}
    (hE : IsUnit (deflationGram A Z)) :
    LinearMap.range (rightDeflationProj A Z).mulVecLin = LinearMap.ker (Zᴴ * A).mulVecLin := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨?_, fun hy ↦ ⟨y, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    rw [mulVec_mulVec, conjTranspose_mul_mul_rightDeflationProj hE, zero_mulVec]
  · have hQAy : (deflationLift A Z * A) *ᵥ y = 0 := by
      rw [deflationLift_def, Matrix.mul_assoc (Z * _), ← mulVec_mulVec, hy, mulVec_zero]
    rw [rightDeflationProj_def, sub_mulVec, one_mulVec, hQAy, sub_zero]

/-- Exact kernel identity `ker Q_def = range Z` when `E` is invertible. -/
theorem ker_mulVecLin_rightDeflationProj {A : Matrix I I R} {Z : Matrix I J R}
    (hE : IsUnit (deflationGram A Z)) :
    LinearMap.ker (rightDeflationProj A Z).mulVecLin = LinearMap.range Z.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.mem_range, mulVecLin_apply]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine ⟨(deflationGram A Z)⁻¹ *ᵥ (Zᴴ *ᵥ (A *ᵥ x)), ?_⟩
    rw [rightDeflationProj_def, sub_mulVec, one_mulVec, sub_eq_zero] at hx
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← deflationLift_def, ← hx]
  · rintro ⟨y, rfl⟩
    rw [mulVec_mulVec, rightDeflationProj_mul_right hE, zero_mulVec]

/-- For every approximate inverse `M_inv`, `(A * P_adef) * (A * Z) = A * Z` whenever `E` is
invertible. -/
theorem mul_adaptedDeflationPrecond_mul_mul_of_isUnit (M_inv : Matrix I I R)
    {A : Matrix I I R} {Z : Matrix I J R} (hE : IsUnit (deflationGram A Z)) :
    (A * adaptedDeflationPrecond M_inv A Z) * (A * Z) = A * Z := by
  calc (A * adaptedDeflationPrecond M_inv A Z) * (A * Z)
      = A * M_inv * (leftDeflationProj A Z * (A * Z)) + A * (deflationLift A Z * A * Z) := by
        rw [adaptedDeflationPrecond_def, Matrix.mul_add, Matrix.add_mul]
        simp only [Matrix.mul_assoc]
    _ = A * Z := by
        rw [leftDeflationProj_mul_mul_right hE, deflationLift_mul_mul hE, Matrix.mul_zero,
          zero_add]

end SquareProjectors

end ProjectorCalculus

section FieldGramCriteria

variable {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Field K] [StarRing K]

/-- If `deflationGram A Z` is invertible, then `ker Zᴴ ⊓ range (A * Z) = ⊥`. -/
theorem ker_conjTranspose_inf_range_mul_eq_bot_of_isUnit_deflationGram
    {A : Matrix I I K} {Z : Matrix I J K} (hE : IsUnit (deflationGram A Z)) :
    LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (A * Z).mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro w ⟨hw_ker, y, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply] at hw_ker ⊢
  have hEy : deflationGram A Z *ᵥ y = 0 := by
    rw [deflationGram_def, Matrix.mul_assoc, ← mulVec_mulVec]
    exact hw_ker
  have hy0 : y = 0 := mulVec_injective_iff_isUnit.mpr hE (by simpa only [mulVec_zero] using hEy)
  rw [hy0, mulVec_zero]

/-- **Nonsingularity of the deflation Gram matrix**: assuming `A` is invertible and `Z` has full
column rank (`Function.Injective Z.mulVec`), `E = Zᴴ * A * Z` is invertible if and only if
`ker Zᴴ ⊓ range (A * Z) = ⊥`. -/
theorem isUnit_deflationGram_iff_ker_inf_range_eq_bot [DecidableEq I]
    {A : Matrix I I K} {Z : Matrix I J K} (hA : IsUnit A)
    (hZ : Function.Injective Z.mulVec) :
    IsUnit (deflationGram A Z) ↔
      LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (A * Z).mulVecLin = ⊥ := by
  refine ⟨ker_conjTranspose_inf_range_mul_eq_bot_of_isUnit_deflationGram, fun hbot ↦ ?_⟩
  rw [← mulVec_injective_iff_isUnit, ← coe_mulVecLin,
    ← LinearMap.ker_eq_bot, ker_mulVecLin_eq_bot_iff]
  intro y hy
  have hmem : (A * Z) *ᵥ y ∈ LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (A * Z).mulVecLin := by
    refine ⟨?_, ⟨y, rfl⟩⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec,
      ← Matrix.mul_assoc, ← deflationGram_def, hy]
  rw [hbot, Submodule.mem_bot, ← mulVec_mulVec] at hmem
  exact hZ (mulVec_injective_iff_isUnit.mpr hA (by simpa only [mulVec_zero] using hmem))

end FieldGramCriteria

section EigenvectorDeflationBasic

variable {I J 𝕜 : Type*} [Fintype I] [Fintype J] [RCLike 𝕜]

private lemma dotProduct_star_self_eq_zero_rclike {v : I → 𝕜} (h : star v ⬝ᵥ v = 0) : v = 0 := by
  have hre : ∑ i : I, ‖v i‖ ^ 2 = 0 := by
    have h0 := congr_arg RCLike.re h
    simpa only [dotProduct, map_sum, map_zero, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
      ← RCLike.ofReal_pow, RCLike.ofReal_re] using h0
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at hre
  ext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hre i (Finset.mem_univ i)))

/-- Over an `RCLike` scalar field (`ℝ` or `ℂ`), `ker Zᴴ ⊓ range Z = ⊥` unconditionally. -/
theorem ker_conjTranspose_inf_range_eq_bot (Z : Matrix I J 𝕜) :
    LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range Z.mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro w ⟨hw_ker, y, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply] at hw_ker ⊢
  have hdot : star (Z *ᵥ y) ⬝ᵥ (Z *ᵥ y) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, hw_ker, dotProduct_zero]
  exact dotProduct_star_self_eq_zero_rclike hdot

/-- If `A * Z = Z * diagonal lam` over an `RCLike` field, then `ker Zᴴ ⊓ range (A * Z) = ⊥`. -/
theorem ker_conjTranspose_inf_range_mul_eq_bot_of_mul_eq_mul_diagonal [DecidableEq J]
    {A : Matrix I I 𝕜} {Z : Matrix I J 𝕜} {lam : J → 𝕜}
    (heig : A * Z = Z * diagonal lam) :
    LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (A * Z).mulVecLin = ⊥ := by
  have hle : LinearMap.range (A * Z).mulVecLin ≤ LinearMap.range Z.mulVecLin := by
    rintro w ⟨y, rfl⟩
    exact ⟨diagonal lam *ᵥ y, by rw [mulVecLin_apply, mulVecLin_apply, heig, mulVec_mulVec]⟩
  exact eq_bot_iff.mpr ((inf_le_inf_left _ hle).trans (ker_conjTranspose_inf_range_eq_bot Z).le)

end EigenvectorDeflationBasic

section EigenvectorDeflation

variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜]

/-- If `A` is invertible, `Z` has full column rank, and `A * Z = Z * diagonal lam`, then every
eigenvalue `lam j` is nonzero. -/
theorem eigenvector_eigenvalue_ne_zero {A : Matrix I I 𝕜} {Z : Matrix I J 𝕜}
    {lam : J → 𝕜} (hA : IsUnit A) (hZ : Function.Injective Z.mulVec)
    (heig : A * Z = Z * diagonal lam) (j : J) : lam j ≠ 0 := by
  intro hj
  have hdiag : diagonal lam *ᵥ Pi.single j (1 : 𝕜) = 0 := by
    ext i
    rw [mulVec_diagonal]
    rcases eq_or_ne i j with rfl | hij
    · simp only [hj, Pi.single_eq_same, mul_one, Pi.zero_apply]
    · simp only [Pi.single_eq_of_ne hij, mul_zero, Pi.zero_apply]
  have h0 : A *ᵥ (Z *ᵥ Pi.single j (1 : 𝕜)) = 0 := by
    rw [mulVec_mulVec, heig, ← mulVec_mulVec, hdiag, mulVec_zero]
  have hZ0 : Z *ᵥ Pi.single j (1 : 𝕜) = 0 :=
    mulVec_injective_iff_isUnit.mpr hA (h0.trans (mulVec_zero A).symm)
  have hej := hZ (hZ0.trans (mulVec_zero Z).symm)
  have h1 := congr_fun hej j
  simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at h1

/-- **Eigenvector deflation Gram nonsingularity**: if `A` is invertible, `Z` has full column rank,
and `A * Z = Z * diagonal lam`, then `deflationGram A Z` is invertible. -/
theorem isUnit_deflationGram_of_mul_eq_mul_diagonal {A : Matrix I I 𝕜}
    {Z : Matrix I J 𝕜} {lam : J → 𝕜} (hA : IsUnit A) (hZ : Function.Injective Z.mulVec)
    (heig : A * Z = Z * diagonal lam) : IsUnit (deflationGram A Z) :=
  (isUnit_deflationGram_iff_ker_inf_range_eq_bot hA hZ).mpr
    (ker_conjTranspose_inf_range_mul_eq_bot_of_mul_eq_mul_diagonal heig)

/-- Under eigenvector deflation `A * Z = Z * diagonal lam`, `(P_def * A) * Z = 0`. -/
theorem leftDeflationProj_mul_mul_eq_zero_of_mul_eq_mul_diagonal {A : Matrix I I 𝕜}
    {Z : Matrix I J 𝕜} {lam : J → 𝕜} (hA : IsUnit A) (hZ : Function.Injective Z.mulVec)
    (heig : A * Z = Z * diagonal lam) : (leftDeflationProj A Z * A) * Z = 0 := by
  rw [Matrix.mul_assoc]
  exact leftDeflationProj_mul_mul_right (isUnit_deflationGram_of_mul_eq_mul_diagonal hA hZ heig)

/-- Under eigenvector deflation `A * Z = Z * diagonal lam`, `(A * Q_def) * Z = 0`. -/
theorem mul_rightDeflationProj_mul_eq_zero_of_mul_eq_mul_diagonal {A : Matrix I I 𝕜}
    {Z : Matrix I J 𝕜} {lam : J → 𝕜} (hA : IsUnit A) (hZ : Function.Injective Z.mulVec)
    (heig : A * Z = Z * diagonal lam) : (A * rightDeflationProj A Z) * Z = 0 := by
  rw [Matrix.mul_assoc,
    rightDeflationProj_mul_right (isUnit_deflationGram_of_mul_eq_mul_diagonal hA hZ heig),
    Matrix.mul_zero]

/-- **Eigenvalue shifting of adapted deflation**: if `A` is invertible, `Z` has full column rank,
and `A * Z = Z * diagonal lam`, then for every `M_inv`, `(A * P_adef) * Z = Z`, shifting every
deflated eigenvector to eigenvalue `1`. -/
theorem mul_adaptedDeflationPrecond_mul_of_mul_eq_mul_diagonal (M_inv : Matrix I I 𝕜)
    {A : Matrix I I 𝕜} {Z : Matrix I J 𝕜} {lam : J → 𝕜} (hA : IsUnit A)
    (hZ : Function.Injective Z.mulVec) (heig : A * Z = Z * diagonal lam) :
    (A * adaptedDeflationPrecond M_inv A Z) * Z = Z := by
  have hE := isUnit_deflationGram_of_mul_eq_mul_diagonal hA hZ heig
  have hlam : ∀ j, lam j ≠ 0 := eigenvector_eigenvalue_ne_zero hA hZ heig
  have hdiag_unit : IsUnit (diagonal lam) := by
    rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun j _ ↦ hlam j
  have hdet_diag := (diagonal lam).isUnit_iff_isUnit_det.mp hdiag_unit
  have hAZ := mul_adaptedDeflationPrecond_mul_mul_of_isUnit M_inv hE
  rw [heig, ← Matrix.mul_assoc] at hAZ
  have hcancel := congr_arg (· * (diagonal lam)⁻¹) hAZ
  simpa only [Matrix.mul_assoc, mul_nonsing_inv _ hdet_diag,
    Matrix.mul_one] using hcancel

end EigenvectorDeflation

/-! ### 3. García Ramos–Kehl–Nabben (2020) Adapted Deflation Nonsingularity -/

section AdaptedDeflationNonsingularity

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field K] [StarRing K]

/-- **García Ramos–Kehl–Nabben adapted deflation nonsingularity**: given invertible `M`,
full-column-rank `Z`, and invertible `E = deflationGram A Z`, `P_adef = M⁻¹ * P_def + Q` is
invertible if and only if `ker Zᴴ ⊓ range (M * Z) = ⊥`. -/
theorem isUnit_adaptedDeflationPrecond_iff {A M : Matrix I I K} {Z : Matrix I J K}
    (hM : IsUnit M) (hZ : Function.Injective Z.mulVec) (hE : IsUnit (deflationGram A Z)) :
    IsUnit (adaptedDeflationPrecond M⁻¹ A Z) ↔
      LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (M * Z).mulVecLin = ⊥ := by
  -- Step 1: Left-multiply by `M` to reduce to invertibility of `B = P_def + M * Q`.
  have hdetM : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  have hMinv : IsUnit M⁻¹ := isUnit_nonsing_inv_iff.mpr hM
  let B : Matrix I I K := leftDeflationProj A Z + M * deflationLift A Z
  have hMB : M * adaptedDeflationPrecond M⁻¹ A Z = B := by
    rw [adaptedDeflationPrecond_def, Matrix.mul_add, ← Matrix.mul_assoc,
      mul_nonsing_inv M hdetM, Matrix.one_mul]
  have hMinvB : M⁻¹ * B = adaptedDeflationPrecond M⁻¹ A Z := by
    rw [← hMB, ← Matrix.mul_assoc, nonsing_inv_mul M hdetM, Matrix.one_mul]
  have hunit_iff : IsUnit (adaptedDeflationPrecond M⁻¹ A Z) ↔ IsUnit B :=
    ⟨fun h ↦ hMB ▸ hM.mul h, fun h ↦ hMinvB ▸ hMinv.mul h⟩
  have hBAZ : B * (A * Z) = M * Z := by
    rw [Matrix.add_mul, leftDeflationProj_mul_mul_right hE, zero_add,
      Matrix.mul_assoc, ← Matrix.mul_assoc (deflationLift A Z),
      deflationLift_mul_mul hE]
  rw [hunit_iff]
  refine ⟨fun hB ↦ ?_, fun hbot ↦ ?_⟩
  -- Step 2: Forward direction, using `B w = w = B (A Z y)` for `w = M Z y ∈ ker Zᴴ`.
  · rw [Submodule.eq_bot_iff]
    rintro w ⟨hw_ker, y, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply] at hw_ker ⊢
    have hQw : deflationLift A Z *ᵥ ((M * Z) *ᵥ y) = 0 := by
      rw [deflationLift_def, ← mulVec_mulVec, ← mulVec_mulVec, hw_ker, mulVec_zero, mulVec_zero]
    have hBw : B *ᵥ ((M * Z) *ᵥ y) = (M * Z) *ᵥ y := by
      have h1 : (A * deflationLift A Z) *ᵥ ((M * Z) *ᵥ y) = 0 := by
        rw [← mulVec_mulVec, hQw, mulVec_zero]
      have h2 : (M * deflationLift A Z) *ᵥ ((M * Z) *ᵥ y) = 0 := by
        rw [← mulVec_mulVec, hQw, mulVec_zero]
      dsimp only [B]
      rw [add_mulVec, leftDeflationProj_def, sub_mulVec, one_mulVec, h1, h2, sub_zero, add_zero]
    have hdiff : (M * Z) *ᵥ y = (A * Z) *ᵥ y :=
      mulVec_injective_iff_isUnit.mpr hB (hBw.trans (by rw [mulVec_mulVec, hBAZ]))
    have hEy : deflationGram A Z *ᵥ y = 0 := by
      rw [deflationGram_def, Matrix.mul_assoc, ← mulVec_mulVec, ← hdiff, hw_ker]
    have hy0 : y = 0 :=
      mulVec_injective_iff_isUnit.mpr hE (by simpa only [mulVec_zero] using hEy)
    rw [hy0, mulVec_zero]
  -- Step 3: Converse direction, showing `B x = 0` forces `x = 0` via `ker Zᴴ ⊓ range (M * Z) = ⊥`.
  · rw [← mulVec_injective_iff_isUnit, ← coe_mulVecLin,
      ← LinearMap.ker_eq_bot, ker_mulVecLin_eq_bot_iff]
    intro x hx
    let y : J → K := (deflationGram A Z)⁻¹ *ᵥ (Zᴴ *ᵥ x)
    have hQx : deflationLift A Z *ᵥ x = Z *ᵥ y := by
      rw [deflationLift_def, mulVec_mulVec, mulVec_mulVec]
    have hsum : leftDeflationProj A Z *ᵥ x + (M * Z) *ᵥ y = 0 := by
      rw [← mulVec_mulVec, ← hQx, mulVec_mulVec, ← add_mulVec]
      exact hx
    have hw_ker : Zᴴ *ᵥ ((M * Z) *ᵥ y) = 0 := by
      have h0 := congr_arg (Zᴴ *ᵥ ·) hsum
      rw [mulVec_add, mulVec_mulVec, conjTranspose_mul_leftDeflationProj hE, zero_mulVec,
        zero_add, mulVec_zero] at h0
      exact h0
    have hMZy0 : (M * Z) *ᵥ y = 0 := by
      have hmem : (M * Z) *ᵥ y ∈
          LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (M * Z).mulVecLin :=
        ⟨hw_ker, ⟨y, rfl⟩⟩
      rwa [hbot, Submodule.mem_bot] at hmem
    have hy0 : y = 0 := by
      rw [← mulVec_mulVec] at hMZy0
      exact hZ (mulVec_injective_iff_isUnit.mpr hM (by simpa only [mulVec_zero] using hMZy0))
    have hQx0 : deflationLift A Z *ᵥ x = 0 := by rw [hQx, hy0, mulVec_zero]
    rw [hMZy0, add_zero, leftDeflationProj_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, hQx0,
      mulVec_zero, sub_zero] at hsum
    exact hsum

/-- Equivalent Gram-matrix form of `Matrix.isUnit_adaptedDeflationPrecond_iff`:
`IsUnit (adaptedDeflationPrecond M⁻¹ A Z) ↔ IsUnit (deflationGram M Z)`. -/
theorem isUnit_adaptedDeflationPrecond_iff_isUnit_deflationGram {A M : Matrix I I K}
    {Z : Matrix I J K} (hM : IsUnit M) (hZ : Function.Injective Z.mulVec)
    (hE : IsUnit (deflationGram A Z)) :
    IsUnit (adaptedDeflationPrecond M⁻¹ A Z) ↔ IsUnit (deflationGram M Z) :=
  (isUnit_adaptedDeflationPrecond_iff hM hZ hE).trans
    (isUnit_deflationGram_iff_ker_inf_range_eq_bot hM hZ).symm

/-- **Combined bidirectional nonsingularity theorem (García Ramos–Kehl–Nabben)**: assuming `A` and
`M` are invertible and `Z` has full column rank, `E = Zᴴ * A * Z` and `A * P_adef` are both
invertible if and only if `ker Zᴴ ⊓ range (A * Z) = ⊥` and `ker Zᴴ ⊓ range (M * Z) = ⊥`. -/
theorem isUnit_mul_adaptedDeflationPrecond_iff {A M : Matrix I I K}
    {Z : Matrix I J K} (hA : IsUnit A) (hM : IsUnit M)
    (hZ : Function.Injective Z.mulVec) :
    IsUnit (deflationGram A Z) ∧ IsUnit (A * adaptedDeflationPrecond M⁻¹ A Z) ↔
      LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (A * Z).mulVecLin = ⊥ ∧
        LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (M * Z).mulVecLin = ⊥ := by
  rw [isUnit_deflationGram_iff_ker_inf_range_eq_bot hA hZ]
  refine ⟨fun ⟨hAZ, hAP⟩ ↦ ⟨hAZ, ?_⟩, fun ⟨hAZ, hMZ⟩ ↦ ⟨hAZ, ?_⟩⟩
  · have hE := (isUnit_deflationGram_iff_ker_inf_range_eq_bot hA hZ).mpr hAZ
    have hAinv : IsUnit A⁻¹ := isUnit_nonsing_inv_iff.mpr hA
    have hP : IsUnit (adaptedDeflationPrecond M⁻¹ A Z) := by
      have hdetA := A.isUnit_iff_isUnit_det.mp hA
      have heq : A⁻¹ * (A * adaptedDeflationPrecond M⁻¹ A Z) =
          adaptedDeflationPrecond M⁻¹ A Z := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul A hdetA, Matrix.one_mul]
      exact heq ▸ hAinv.mul hAP
    exact (isUnit_adaptedDeflationPrecond_iff hM hZ hE).mp hP
  · have hE := (isUnit_deflationGram_iff_ker_inf_range_eq_bot hA hZ).mpr hAZ
    exact hA.mul ((isUnit_adaptedDeflationPrecond_iff hM hZ hE).mpr hMZ)

/-- Exact right-preconditioned linear-system equivalence for `A * P_adef`. -/
theorem mul_adaptedDeflationPrecond_mulVec_eq_iff (M_inv A : Matrix I I K)
    (Z : Matrix I J K) (b u : I → K) :
    (A * adaptedDeflationPrecond M_inv A Z) *ᵥ u = b ↔
      A *ᵥ (adaptedDeflationPrecond M_inv A Z *ᵥ u) = b := by
  rw [mulVec_mulVec]

/-- Change-of-variables equivalence for `A * P_adef` when `P_adef` is invertible:
`(A * P_adef) *ᵥ (P_adef⁻¹ *ᵥ x) = b ↔ A *ᵥ x = b`. -/
theorem mul_adaptedDeflationPrecond_mulVec_inv_mulVec_eq_iff {M_inv A : Matrix I I K}
    {Z : Matrix I J K} (hP : IsUnit (adaptedDeflationPrecond M_inv A Z)) (b x : I → K) :
    (A * adaptedDeflationPrecond M_inv A Z) *ᵥ
        ((adaptedDeflationPrecond M_inv A Z)⁻¹ *ᵥ x) = b ↔ A *ᵥ x = b := by
  rw [mulVec_mulVec, Matrix.mul_assoc,
    mul_nonsing_inv _ ((adaptedDeflationPrecond M_inv A Z).isUnit_iff_isUnit_det.mp hP),
    Matrix.mul_one]

/-- Solvability equivalence `(∃ u, (A * P_adef) *ᵥ u = b) ↔ (∃ x, A *ᵥ x = b)` when `P_adef`
is invertible. -/
theorem exists_mul_adaptedDeflationPrecond_mulVec_eq_iff {M_inv A : Matrix I I K}
    {Z : Matrix I J K} (hP : IsUnit (adaptedDeflationPrecond M_inv A Z)) (b : I → K) :
    (∃ u : I → K, (A * adaptedDeflationPrecond M_inv A Z) *ᵥ u = b) ↔
      (∃ x : I → K, A *ᵥ x = b) :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨adaptedDeflationPrecond M_inv A Z *ᵥ u,
      (mul_adaptedDeflationPrecond_mulVec_eq_iff M_inv A Z b u).mp hu⟩,
   fun ⟨x, hx⟩ ↦ ⟨(adaptedDeflationPrecond M_inv A Z)⁻¹ *ᵥ x,
      (mul_adaptedDeflationPrecond_mulVec_inv_mulVec_eq_iff hP b x).mpr hx⟩⟩

end AdaptedDeflationNonsingularity

/-! ### 4. One-level ORAS Preconditioner and Compatibility with Adapted Deflation -/

section ORASInv

variable {S I : Type*} [Fintype S] {L : S → Type*} [∀ s, Fintype (L s)] [∀ s, DecidableEq (L s)]

/-- The **one-level ORAS preconditioner inverse**
`∑ s, ((R s).map Complex.ofReal)ᵀ * (D s).map Complex.ofReal * (B s)⁻¹ *`
`(R s).map Complex.ofReal`. -/
@[expose] noncomputable def complexOrasInv (R : ∀ s, Matrix (L s) I ℝ)
    (D : ∀ s, Matrix (L s) (L s) ℝ) (B : ∀ s, Matrix (L s) (L s) ℂ) :
    Matrix I I ℂ :=
  ∑ s, ((R s).map Complex.ofReal)ᵀ * (D s).map Complex.ofReal * (B s)⁻¹ *
    (R s).map Complex.ofReal

/-- Definitional expansion of `Matrix.complexOrasInv`. -/
theorem complexOrasInv_def (R : ∀ s, Matrix (L s) I ℝ)
    (D : ∀ s, Matrix (L s) (L s) ℝ) (B : ∀ s, Matrix (L s) (L s) ℂ) :
    complexOrasInv R D B =
      ∑ s, ((R s).map Complex.ofReal)ᵀ * (D s).map Complex.ofReal * (B s)⁻¹ *
        (R s).map Complex.ofReal := rfl

/-- When all subdomain restriction matrices vanish, `complexOrasInv` is `0`. -/
@[simp, grind =] theorem complexOrasInv_zero_left (D : ∀ s, Matrix (L s) (L s) ℝ)
    (B : ∀ s, Matrix (L s) (L s) ℂ) :
    complexOrasInv (fun _ ↦ (0 : Matrix (L _) I ℝ)) D B = 0 := by
  simp [complexOrasInv_def]

/-- When all subdomain weight matrices vanish, `complexOrasInv` is `0`. -/
@[simp, grind =] theorem complexOrasInv_zero_mid (R : ∀ s, Matrix (L s) I ℝ)
    (B : ∀ s, Matrix (L s) (L s) ℂ) :
    complexOrasInv R (fun _ ↦ (0 : Matrix (L _) (L _) ℝ)) B = 0 := by
  simp [complexOrasInv_def]

/-- When all local subdomain operators vanish, `complexOrasInv` is `0`. -/
@[simp, grind =] theorem complexOrasInv_zero_right (R : ∀ s, Matrix (L s) I ℝ)
    (D : ∀ s, Matrix (L s) (L s) ℝ) :
    complexOrasInv R D (fun _ ↦ (0 : Matrix (L _) (L _) ℂ)) = 0 := by
  rw [complexOrasInv_def]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rcases isEmpty_or_nonempty (L s) with hLs | hLs
  · have hRs : R s = 0 := by
      ext i j
      exact (IsEmpty.false i).elim
    simp [hRs]
  · have : Nonempty (L s) := hLs
    rw [nonsing_inv_apply_not_isUnit _ (by rw [det_zero]; exact not_isUnit_zero),
      Matrix.mul_zero, Matrix.zero_mul]

/-- Over an empty subdomain index type `S`, `complexOrasInv` is `0`. -/
@[simp, grind =] theorem complexOrasInv_empty [IsEmpty S] (R : ∀ s, Matrix (L s) I ℝ)
    (D : ∀ s, Matrix (L s) (L s) ℝ) (B : ∀ s, Matrix (L s) (L s) ℂ) :
    complexOrasInv R D B = 0 := by
  simp [complexOrasInv_def]

/-- When all weights are `D s = 1`, `complexOrasInv` reduces to unweighted additive Schwarz form. -/
theorem complexOrasInv_eq_sum_transpose_mul_inv (R : ∀ s, Matrix (L s) I ℝ)
    (B : ∀ s, Matrix (L s) (L s) ℂ) :
    complexOrasInv R (fun _ ↦ 1) B =
      ∑ s, ((R s).map Complex.ofReal)ᵀ * (B s)⁻¹ * (R s).map Complex.ofReal := by
  simp [complexOrasInv_def]

end ORASInv

section PartitionOfUnity

variable {S I : Type*} [Fintype S] [DecidableEq I] {L : S → Type*} [∀ s, Fintype (L s)]

/-- A **matrix partition of unity** for subdomains `(L s)_{s ∈ S}` consists of restriction
matrices `R s : Matrix (L s) I ℝ` and diagonal local weight matrices `D s : Matrix (L s) (L s) ℝ`
satisfying `∑ s, (R s)ᵀ * D s * R s = 1`. -/
@[expose] def IsPartitionOfUnity (R : ∀ s, Matrix (L s) I ℝ)
    (D : ∀ s, Matrix (L s) (L s) ℝ) : Prop :=
  (∀ s, (D s).IsDiag) ∧ ∑ s, (R s)ᵀ * D s * R s = 1

/-- Definitional expansion of `Matrix.IsPartitionOfUnity`. -/
theorem isPartitionOfUnity_def (R : ∀ s, Matrix (L s) I ℝ)
    (D : ∀ s, Matrix (L s) (L s) ℝ) :
    IsPartitionOfUnity R D ↔ (∀ s, (D s).IsDiag) ∧ ∑ s, (R s)ᵀ * D s * R s = 1 := Iff.rfl

/-- Characterization of `Matrix.IsPartitionOfUnity` in terms of diagonal weights and the
partition-of-unity sum. -/
@[simp, grind =] theorem isPartitionOfUnity_iff (R : ∀ s, Matrix (L s) I ℝ)
    (D : ∀ s, Matrix (L s) (L s) ℝ) :
    IsPartitionOfUnity R D ↔ (∀ s, (D s).IsDiag) ∧ ∑ s, (R s)ᵀ * D s * R s = 1 := Iff.rfl

/-- Each weight matrix `D s` in a partition of unity is symmetric. -/
theorem IsPartitionOfUnity.isSymm_weight {R : ∀ s, Matrix (L s) I ℝ}
    {D : ∀ s, Matrix (L s) (L s) ℝ} (hRD : IsPartitionOfUnity R D) (s : S) :
    (D s).IsSymm :=
  (hRD.1 s).isSymm

/-- Lifting a real partition of unity into `ℂ` via `Complex.ofReal` preserves
`∑ s, R sᵀ * D s * R s = 1`. -/
theorem IsPartitionOfUnity.sum_map_ofReal {R : ∀ s, Matrix (L s) I ℝ}
    {D : ∀ s, Matrix (L s) (L s) ℝ} (hRD : IsPartitionOfUnity R D) :
    ∑ s, ((R s).map Complex.ofReal)ᵀ * (D s).map Complex.ofReal * (R s).map Complex.ofReal = 1 := by
  ext i j
  have hij := congr_arg Complex.ofReal (congr_fun (congr_fun hRD.2 i) j)
  simp only [Matrix.sum_apply, Matrix.mul_apply, transpose_apply,
    Matrix.one_apply] at hij ⊢
  split_ifs at hij ⊢ <;>
    simpa [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul] using hij

/-- Conjugate-transpose form of `Matrix.IsPartitionOfUnity.sum_map_ofReal`. -/
theorem IsPartitionOfUnity.sum_conjTranspose_map_ofReal {R : ∀ s, Matrix (L s) I ℝ}
    {D : ∀ s, Matrix (L s) (L s) ℝ} (hRD : IsPartitionOfUnity R D) :
    ∑ s, ((R s).map Complex.ofReal)ᴴ * (D s).map Complex.ofReal * (R s).map Complex.ofReal = 1 := by
  have hH : ∀ s : S, ((R s).map Complex.ofReal)ᴴ = ((R s).map Complex.ofReal)ᵀ := fun s ↦ by
    ext i j
    simp [conjTranspose_apply]
  simp_rw [hH]
  exact hRD.sum_map_ofReal

/-- A partition of unity reconstructs every vector `x : I → ℝ`. -/
theorem IsPartitionOfUnity.sum_mulVec_eq_self [Fintype I] {R : ∀ s, Matrix (L s) I ℝ}
    {D : ∀ s, Matrix (L s) (L s) ℝ} (hRD : IsPartitionOfUnity R D) (x : I → ℝ) :
    ∑ s, (R s)ᵀ *ᵥ (D s *ᵥ (R s *ᵥ x)) = x := by
  simp_rw [mulVec_mulVec, ← Matrix.mul_assoc]
  rw [← sum_mulVec, hRD.2, one_mulVec]

/-- When `(R, D)` is a partition of unity and every local subdomain solve is `1`,
`complexOrasInv R D (fun _ ↦ 1) = 1`. -/
theorem complexOrasInv_one_of_isPartitionOfUnity [∀ s, DecidableEq (L s)]
    {R : ∀ s, Matrix (L s) I ℝ} {D : ∀ s, Matrix (L s) (L s) ℝ}
    (hRD : IsPartitionOfUnity R D) : complexOrasInv R D (fun _ ↦ 1) = 1 := by
  simp only [complexOrasInv_def, inv_one, Matrix.mul_one]
  exact hRD.sum_map_ofReal

/-- **Adapted-deflation nonsingularity with ORAS**: when `M_oras⁻¹ = complexOrasInv R D B` is
invertible, `Z` has full column rank, and `E = deflationGram A Z` is invertible,
`adaptedDeflationPrecond M_oras⁻¹ A Z` is invertible iff
`ker Zᴴ ⊓ range (M_oras⁻¹⁻¹ * Z) = ⊥`. -/
theorem isUnit_adaptedDeflationPrecond_complexOrasInv_iff [Fintype I] [∀ s, DecidableEq (L s)]
    {J : Type*} [Fintype J] [DecidableEq J]
    {R : ∀ s, Matrix (L s) I ℝ} {D : ∀ s, Matrix (L s) (L s) ℝ}
    {B : ∀ s, Matrix (L s) (L s) ℂ} {A : Matrix I I ℂ} {Z : Matrix I J ℂ}
    (hMinv : IsUnit (complexOrasInv R D B)) (hZ : Function.Injective Z.mulVec)
    (hE : IsUnit (deflationGram A Z)) :
    IsUnit (adaptedDeflationPrecond (complexOrasInv R D B) A Z) ↔
      LinearMap.ker Zᴴ.mulVecLin ⊓
        LinearMap.range ((complexOrasInv R D B)⁻¹ * Z).mulVecLin = ⊥ := by
  have hM : IsUnit (complexOrasInv R D B)⁻¹ := isUnit_nonsing_inv_iff.mpr hMinv
  have hinv_inv : ((complexOrasInv R D B)⁻¹)⁻¹ = complexOrasInv R D B :=
    nonsing_inv_nonsing_inv _ ((complexOrasInv R D B).isUnit_iff_isUnit_det.mp hMinv)
  have hiff := isUnit_adaptedDeflationPrecond_iff hM hZ hE
  rwa [hinv_inv] at hiff

/-- **Combined ORAS + adapted deflation nonsingularity theorem**: when `A` and
`M_oras⁻¹ = complexOrasInv R D B` are invertible and `Z` has full column rank, both
`E = deflationGram A Z` and `A * adaptedDeflationPrecond M_oras⁻¹ A Z` are invertible iff
`ker Zᴴ ⊓ range (A * Z) = ⊥` and `ker Zᴴ ⊓ range (M_oras⁻¹⁻¹ * Z) = ⊥`. -/
theorem isUnit_mul_adaptedDeflationPrecond_complexOrasInv_iff [Fintype I]
    [∀ s, DecidableEq (L s)] {J : Type*} [Fintype J] [DecidableEq J]
    {R : ∀ s, Matrix (L s) I ℝ} {D : ∀ s, Matrix (L s) (L s) ℝ}
    {B : ∀ s, Matrix (L s) (L s) ℂ} {A : Matrix I I ℂ} {Z : Matrix I J ℂ}
    (hA : IsUnit A) (hMinv : IsUnit (complexOrasInv R D B)) (hZ : Function.Injective Z.mulVec) :
    IsUnit (deflationGram A Z) ∧
        IsUnit (A * adaptedDeflationPrecond (complexOrasInv R D B) A Z) ↔
      LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (A * Z).mulVecLin = ⊥ ∧
        LinearMap.ker Zᴴ.mulVecLin ⊓
          LinearMap.range ((complexOrasInv R D B)⁻¹ * Z).mulVecLin = ⊥ := by
  have hM : IsUnit (complexOrasInv R D B)⁻¹ := isUnit_nonsing_inv_iff.mpr hMinv
  have hinv_inv : ((complexOrasInv R D B)⁻¹)⁻¹ = complexOrasInv R D B :=
    nonsing_inv_nonsing_inv _ ((complexOrasInv R D B).isUnit_iff_isUnit_det.mp hMinv)
  have hiff := isUnit_mul_adaptedDeflationPrecond_iff hA hM hZ
  rwa [hinv_inv] at hiff

end PartitionOfUnity

/-! ### 5. Concrete Non-Hermitian Complex Witnesses and Sharpness Counterexample -/

section Witnesses

private def witnessR : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ
  | 0 => Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  | 1 => Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

private noncomputable def witnessD : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => diagonal fun i ↦ if i = 0 then (1 : ℝ) else (1 / 2 : ℝ)
  | 1 => diagonal fun i ↦ if i = 0 then (1 / 2 : ℝ) else (1 : ℝ)

private def witnessB : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then Complex.I else 0
  | 1 => Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then -Complex.I else 0

private def witnessBInv : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -Complex.I else 0
  | 1 => Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then Complex.I else 0

private def witnessA : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 + Complex.I
    else if i = 1 ∧ j = 1 then 2 + Complex.I
    else if i = 2 ∧ j = 1 then 1
    else if i = 2 ∧ j = 2 then 1 + Complex.I
    else 0

private def witnessZ : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then 1 else 0

private def witnessOrasInvExpected : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if i = 0 ∧ j = 1 then -Complex.I
    else if i = 2 ∧ j = 1 then Complex.I else 0

private def witnessOrasExpected : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if i = 0 ∧ j = 1 then Complex.I
    else if i = 2 ∧ j = 1 then -Complex.I else 0

private lemma complex_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) : z ≠ 0 :=
  fun h ↦ hz (by rw [h, Complex.zero_re])

/-- **Active non-Hermitian complex ORAS and eigenvector-deflation witness**: on `I = Fin 3` with
`S = Fin 2` overlapping subdomains (`L 0 = Fin 2`, `L 1 = Fin 2`), `(witnessR, witnessD)` is a
valid partition of unity, `witnessB s` are invertible non-Hermitian local impedance matrices,
`M_oras⁻¹ = complexOrasInv witnessR witnessD witnessB` is invertible and non-Hermitian, `witnessZ`
is a full-rank eigenvector matrix of non-Hermitian invertible `witnessA`, both kernel–range
intersections vanish, both `E` and `A * P_adef` are invertible, and `(A * P_adef) * Z = Z`. -/
theorem exists_nonHermitian_oras_adaptedDeflation_witness :
    ∃ (R : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ) (D : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ)
      (Z : Matrix (Fin 3) (Fin 2) ℂ) (lam : Fin 2 → ℂ),
      IsPartitionOfUnity R D ∧ (∀ s, IsUnit (B s) ∧ ¬ (B s).IsHermitian) ∧
      IsUnit A ∧ ¬ A.IsHermitian ∧
      IsUnit (complexOrasInv R D B) ∧ ¬ (complexOrasInv R D B).IsHermitian ∧
      Function.Injective Z.mulVec ∧ A * Z = Z * diagonal lam ∧
      LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (A * Z).mulVecLin = ⊥ ∧
      LinearMap.ker Zᴴ.mulVecLin ⊓
        LinearMap.range ((complexOrasInv R D B)⁻¹ * Z).mulVecLin = ⊥ ∧
      IsUnit (deflationGram A Z) ∧
      IsUnit (A * adaptedDeflationPrecond (complexOrasInv R D B) A Z) ∧
      (A * adaptedDeflationPrecond (complexOrasInv R D B) A Z) * Z = Z := by
  let lam : Fin 2 → ℂ := fun j ↦ if j = 0 then 1 + Complex.I else 2 + Complex.I
  -- Step 1: Verify the partition of unity and invertibility / non-Hermiticity of `B` and `A`.
  have hPOU : IsPartitionOfUnity witnessR witnessD := by
    refine ⟨fun s ↦ by fin_cases s <;> exact isDiag_diagonal _, ?_⟩
    rw [Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessR, witnessD, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hBmul : ∀ s, witnessB s * witnessBInv s = 1 := fun s ↦ by
    fin_cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [witnessB, witnessBInv, Matrix.mul_apply, Fin.sum_univ_two]
  have hBunit : ∀ s, IsUnit (witnessB s) := fun s ↦ isUnit_iff_exists_inv.mpr ⟨_, hBmul s⟩
  have hBnh : ∀ s, ¬ (witnessB s).IsHermitian := fun s hH ↦ by
    fin_cases s
    · have him := congr_arg Complex.im (congr_fun (congr_fun hH.eq 0) 1)
      simp [witnessB, conjTranspose_apply] at him
    · have him := congr_arg Complex.im (congr_fun (congr_fun hH.eq 1) 0)
      simp [witnessB, conjTranspose_apply] at him
  have hAunit : IsUnit witnessA := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact complex_re_ne_zero (z := witnessA.det) (by
      rw [det_succ_column_zero]
      simp [witnessA, det_fin_two, Matrix.submatrix_apply]
      norm_num)
  have hAnh : ¬ witnessA.IsHermitian := fun hH ↦ by
    have him := congr_arg Complex.im (congr_fun (congr_fun hH.eq 0) 0)
    simp only [witnessA, of_apply, and_self, ↓reduceIte, conjTranspose_apply, star_add, star_one,
      Complex.star_def, Complex.add_im, Complex.one_im, Complex.conj_im, Complex.I_im,
      zero_add] at him
    norm_num at him
  -- Step 2: Evaluate `complexOrasInv` and its explicit inverse `witnessOrasExpected`.
  have hOras_eq : complexOrasInv witnessR witnessD witnessB = witnessOrasInvExpected := by
    rw [complexOrasInv_def, Fin.sum_univ_two, inv_eq_right_inv (hBmul 0),
      inv_eq_right_inv (hBmul 1)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessR, witnessD, witnessBInv, witnessOrasInvExpected, Matrix.mul_apply,
        Fin.sum_univ_two]
    norm_num
  have hOras_mul : witnessOrasInvExpected * witnessOrasExpected = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessOrasInvExpected, witnessOrasExpected, Matrix.mul_apply,
        Fin.sum_univ_three]
  have hOras_unit : IsUnit (complexOrasInv witnessR witnessD witnessB) := by
    rw [hOras_eq]
    exact isUnit_iff_exists_inv.mpr ⟨witnessOrasExpected, hOras_mul⟩
  have hOras_inv : (complexOrasInv witnessR witnessD witnessB)⁻¹ = witnessOrasExpected := by
    rw [hOras_eq]
    exact inv_eq_right_inv hOras_mul
  have hOras_nh : ¬ (complexOrasInv witnessR witnessD witnessB).IsHermitian := fun hH ↦ by
    rw [hOras_eq] at hH
    have him := congr_arg Complex.im (congr_fun (congr_fun hH.eq 0) 1)
    simp [witnessOrasInvExpected, conjTranspose_apply] at him
  -- Step 3: Verify eigenvector deflation `A * Z = Z * diagonal lam` and Gram nonsingularity.
  have hZinj : Function.Injective witnessZ.mulVec := fun u v huv ↦ by
    ext j
    fin_cases j
    · simpa [witnessZ, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun huv 0
    · simpa [witnessZ, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun huv 1
  have heig : witnessA * witnessZ = witnessZ * diagonal lam := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessA, witnessZ, lam, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hkerAZ := ker_conjTranspose_inf_range_mul_eq_bot_of_mul_eq_mul_diagonal heig
  have hE := isUnit_deflationGram_of_mul_eq_mul_diagonal hAunit hZinj heig
  -- Step 4: Verify `ker Zᴴ ⊓ range (M_oras * Z) = ⊥` and conclude adapted-deflation invertibility.
  have hkerMZ : LinearMap.ker witnessZᴴ.mulVecLin ⊓
      LinearMap.range ((complexOrasInv witnessR witnessD witnessB)⁻¹ * witnessZ).mulVecLin = ⊥ := by
    rw [hOras_inv, Submodule.eq_bot_iff]
    rintro w ⟨hw_ker, y, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply] at hw_ker ⊢
    have hG : (witnessZᴴ * (witnessOrasExpected * witnessZ)) *ᵥ y = 0 := by
      rw [← mulVec_mulVec, hw_ker]
    have h1 := congr_fun hG 1
    have hy1 : y 1 = 0 := by
      simp only [mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply, witnessZ,
        witnessOrasExpected, Fin.sum_univ_three, Fin.sum_univ_two] at h1
      norm_num at h1
      rcases h1 with hbad | hy1
      · exact absurd (congr_arg Complex.re hbad) (by norm_num)
      · exact hy1
    have h0 := congr_fun hG 0
    have hy0 : y 0 = 0 := by
      simp only [mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply, witnessZ,
        witnessOrasExpected, Fin.sum_univ_three, Fin.sum_univ_two, hy1] at h0
      simpa using h0
    have hy : y = 0 := funext fun j ↦ by fin_cases j <;> [exact hy0; exact hy1]
    rw [hy, mulVec_zero]
  have hAP := ((isUnit_mul_adaptedDeflationPrecond_complexOrasInv_iff hAunit hOras_unit hZinj).mpr
    ⟨hkerAZ, hkerMZ⟩).2
  exact ⟨witnessR, witnessD, witnessB, witnessA, witnessZ, lam, hPOU,
    fun s ↦ ⟨hBunit s, hBnh s⟩, hAunit, hAnh, hOras_unit, hOras_nh, hZinj, heig,
    hkerAZ, hkerMZ, hE, hAP, mul_adaptedDeflationPrecond_mul_of_mul_eq_mul_diagonal _ hAunit hZinj
    heig⟩

/-- **Sharpness counterexample on `Fin 2`**: there exist non-Hermitian invertible `A, M` and
full-column-rank `Z` such that `ker Zᴴ ⊓ range (A * Z) = ⊥` (hence `IsUnit (deflationGram A Z)`),
yet `ker Zᴴ ⊓ range (M * Z) ≠ ⊥`, rendering `adaptedDeflationPrecond M⁻¹ A Z` and
`A * adaptedDeflationPrecond M⁻¹ A Z` singular with zero determinant. -/
theorem exists_adaptedDeflationPrecond_singular_of_isUnit_deflationGram_fin_two :
    ∃ (A M : Matrix (Fin 2) (Fin 2) ℂ) (Z : Matrix (Fin 2) (Fin 1) ℂ),
      IsUnit A ∧ ¬ A.IsHermitian ∧ IsUnit M ∧ ¬ M.IsHermitian ∧
      Function.Injective Z.mulVec ∧
      LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (A * Z).mulVecLin = ⊥ ∧
      IsUnit (deflationGram A Z) ∧
      LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (M * Z).mulVecLin ≠ ⊥ ∧
      ¬ IsUnit (adaptedDeflationPrecond M⁻¹ A Z) ∧
      (adaptedDeflationPrecond M⁻¹ A Z).det = 0 ∧
      (A * adaptedDeflationPrecond M⁻¹ A Z).det = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    diagonal fun i ↦ if i = 0 then 1 + Complex.I else 2 - Complex.I
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 1 + Complex.I else 0
  let Z : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  -- Step 1: Verify invertibility, non-Hermiticity, and full column rank of `A`, `M`, `Z`.
  have h1I : (1 + Complex.I : ℂ) ≠ 0 := complex_re_ne_zero (by norm_num)
  have h2I : (2 - Complex.I : ℂ) ≠ 0 := complex_re_ne_zero (by norm_num)
  have hAunit : IsUnit A := by
    rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
    simp only [Fin.prod_univ_two, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
    exact mul_ne_zero h1I h2I
  have hAnh : ¬ A.IsHermitian := fun hH ↦ by
    have him := congr_arg Complex.im (congr_fun (congr_fun hH.eq 0) 0)
    simp only [A, conjTranspose_apply, diagonal_apply_eq, Fin.isValue, ↓reduceIte, star_add,
      star_one, Complex.star_def, Complex.add_im, Complex.one_im, Complex.conj_im, Complex.I_im,
      zero_add] at him
    norm_num at him
  have hMunit : IsUnit M := by
    rw [isUnit_iff_isUnit_det, det_fin_two, isUnit_iff_ne_zero]
    simp only [M, of_apply, Fin.isValue, Fin.reduceEq, and_false, and_self, ite_false,
      and_true, ite_true, mul_zero, one_mul, zero_sub, neg_ne_zero]
    exact h1I
  have hMnh : ¬ M.IsHermitian := fun hH ↦ by
    have him := congr_arg Complex.im (congr_fun (congr_fun hH.eq 0) 1)
    simp [M, conjTranspose_apply] at him
  have hZinj : Function.Injective Z.mulVec := fun u v huv ↦ by
    ext j
    fin_cases j
    simpa [Z, mulVec, dotProduct] using congr_fun huv 0
  -- Step 2: Check `ker Zᴴ ⊓ range (A * Z) = ⊥` and `IsUnit (deflationGram A Z)`.
  have heig : A * Z = Z * diagonal (fun _ ↦ 1 + Complex.I) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Z, Matrix.mul_apply]
  have hkerAZ := ker_conjTranspose_inf_range_mul_eq_bot_of_mul_eq_mul_diagonal heig
  have hE : IsUnit (deflationGram A Z) :=
    isUnit_deflationGram_of_mul_eq_mul_diagonal hAunit hZinj heig
  -- Step 3: Exhibit `(0, 1 + I) ∈ ker Zᴴ ⊓ range (M * Z)` and conclude singularity.
  have hkerMZ : LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (M * Z).mulVecLin ≠ ⊥ := by
    intro hbot
    have hmem : (M * Z) *ᵥ (fun _ ↦ (1 : ℂ)) ∈
        LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (M * Z).mulVecLin := by
      refine ⟨?_, ⟨fun _ ↦ 1, rfl⟩⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply]
      ext j
      fin_cases j
      simp [Z, M, mulVec, dotProduct, Matrix.mul_apply]
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congr_fun hmem 1
    simp [Z, M, mulVec, dotProduct, Matrix.mul_apply, h1I] at h1
  have hnot : ¬ IsUnit (adaptedDeflationPrecond M⁻¹ A Z) := by
    rw [isUnit_adaptedDeflationPrecond_iff hMunit hZinj hE]
    exact hkerMZ
  have hdet0 : (adaptedDeflationPrecond M⁻¹ A Z).det = 0 := by
    by_contra hne
    exact hnot ((adaptedDeflationPrecond M⁻¹ A Z).isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr hne))
  refine ⟨A, M, Z, hAunit, hAnh, hMunit, hMnh, hZinj, hkerAZ, hE, hkerMZ, hnot, hdet0, ?_⟩
  rw [det_mul, hdet0, mul_zero]

end Witnesses

end Matrix
