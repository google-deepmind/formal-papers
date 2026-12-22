/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Conic.HermitianSemidefinite

/-!
# Hermitian Positive Semidefinite Spectral Projections and Frobenius Optimality

Building on `Matrix.HermFrobenius` and `ProperCone.hermPsdCone`, this module develops the
Moreau–Eckart–Young spectral projection theory onto the complex Hermitian positive semidefinite
cone:

1. **Spectral absolute value and positive/negative parts**: `Matrix.HermFrobenius.absHerm`,
   `Matrix.HermFrobenius.posPart`, and `Matrix.HermFrobenius.negPart`, together with commutativity,
   square identity $|A|^2 = A^2$, cone membership $A_+ \in \mathbb{H}_+^n$ and
   $-A_- \in \mathbb{H}_+^n$, matrix product orthogonality $A_+ A_- = A_- A_+ = 0$, and Frobenius
   inner-product orthogonality $\langle A_+, A_- \rangle_{\mathbb{H}} = 0$.
2. **Moreau–Eckart–Young projection and Frobenius variational optimality**: exact metric
   projection formulas `ProperCone.hermPsdCone_proj_eq_posPart` and
   `ProperCone.polar_hermPsdCone_proj_eq_negPart`, Pythagorean norm decomposition, the direct
   quadratic-excess identity, global minimization of $\frac{1}{2} \|X - A\|_F^2$ over
   $\mathbb{H}_+^n$ (`ProperCone.isMinOn_half_norm_sq_posPart`), uniqueness
   (`ProperCone.eq_posPart_of_norm_sub_le`), and the matrix-level Frobenius corollary
   `Matrix.IsHermitian.isMinOn_frobenius_posPart`.
3. **Unitary eigendecomposition projection formulas**: for any unitary diagonalization
   $A = U \mathrm{diag}(d) U^*$ with $d : n \to \mathbb{R}$, exact truncation formulas
   `Matrix.HermFrobenius.posPart_toMatrix_eq_unitary_mul_diagonal`,
   `Matrix.HermFrobenius.negPart_toMatrix_eq_unitary_mul_diagonal`, and
   `Matrix.HermFrobenius.absHerm_toMatrix_eq_unitary_mul_diagonal`, together with their
   specializations to `eigenvectorUnitary` and `eigenvalues`.
4. **Concrete complex `Fin 2` Pauli-$Y$ witness**: `ProperCone.pauliYHerm` with strictly non-real
   off-diagonal entries $\pm i$, proving indefiniteness, exact positive and negative spectral
   parts, and unit Frobenius projection distance.

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.HermFrobenius.absHerm`: spectral absolute value $|A| = (A^2)^{1/2} \in \mathbb{H}_+^n$.
* `Matrix.HermFrobenius.posPart`: positive spectral part $A_+ = \frac{1}{2}(A + |A|)$.
* `Matrix.HermFrobenius.negPart`: negative spectral part $A_- = \frac{1}{2}(A - |A|)$.
* `ProperCone.pauliYHerm`: concrete complex `Fin 2` Pauli-$Y$ Hermitian witness.

## Main results

* `ProperCone.mem_polar_hermPsdCone_iff`.
* `Matrix.HermFrobenius.posPart_add_negPart`, `Matrix.HermFrobenius.posPart_mem_hermPsdCone`,
  `Matrix.HermFrobenius.neg_negPart_mem_hermPsdCone`,
  `Matrix.HermFrobenius.toMatrix_posPart_mul_toMatrix_negPart`,
  `Matrix.HermFrobenius.inner_posPart_negPart`.
* `ProperCone.hermPsdCone_proj_eq_posPart`, `ProperCone.polar_hermPsdCone_proj_eq_negPart`,
  `ProperCone.norm_sub_hermPsdCone_proj`,
  `ProperCone.norm_sq_eq_norm_posPart_sq_add_norm_negPart_sq`,
  `ProperCone.norm_sub_sq_eq_norm_sub_posPart_sq_add`,
  `ProperCone.isMinOn_half_norm_sq_posPart`, `ProperCone.eq_posPart_of_norm_sub_le`,
  `ProperCone.half_norm_sq_sub_eq_iff_eq_posPart`,
  `Matrix.IsHermitian.isMinOn_frobenius_posPart`.
* `Matrix.HermFrobenius.posPart_toMatrix_eq_unitary_mul_diagonal`,
  `Matrix.HermFrobenius.negPart_toMatrix_eq_unitary_mul_diagonal`,
  `Matrix.HermFrobenius.absHerm_toMatrix_eq_unitary_mul_diagonal`,
  `Matrix.HermFrobenius.posPart_toMatrix_eq_eigenvectorUnitary_diagonal`,
  `Matrix.HermFrobenius.negPart_toMatrix_eq_eigenvectorUnitary_diagonal`.
* `ProperCone.pauliYHerm_not_mem_hermPsdCone`,
  `ProperCone.neg_pauliYHerm_not_mem_hermPsdCone`, `ProperCone.toMatrix_posPart_pauliYHerm`,
  `ProperCone.toMatrix_negPart_pauliYHerm`, `ProperCone.norm_sub_hermPsdCone_proj_pauliYHerm`.

## References

* N. J. Higham, *Computing a nearest symmetric positive semidefinite matrix*, Linear Algebra
  Appl. **103** (1988), 103–118, `doi:10.1016/0024-3795(88)90223-6`.
* J.-J. Moreau, *Proximité et dualité dans un espace hilbertien*, Bull. Soc. Math. France **93**
  (1965), 273–299, `doi:10.24033/bsmf.1625`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  Cambridge, 2013, `doi:10.1017/cbo9781139020411`, ISBN `978-0-521-54823-6`.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017,
  `doi:10.1007/978-3-319-48311-5`, ISBN `978-3-319-48310-8`.
* Huibin Chang, Li Yang, Stefano Marchesini, *Fast Iterative Algorithms for Blind Phase
  Retrieval: A survey*, arXiv:2211.06619 (2022) (source licensed under CC BY 4.0).

## Tags

Hermitian matrix, positive semidefinite cone, spectral projection, Moreau decomposition,
Eckart-Young, Frobenius norm
-/

public section

open scoped ComplexOrder

/-! ### Polar cone characterization of `ProperCone.hermPsdCone` -/

namespace ProperCone

section PolarHermPsd
variable {n : Type*} [Fintype n]

/-- Membership in the polar cone `(ProperCone.hermPsdCone n).polar` is equivalent to
`-Y ∈ ProperCone.hermPsdCone n`. -/
theorem mem_polar_hermPsdCone_iff {Y : Matrix.HermFrobenius n} :
    Y ∈ (hermPsdCone n).polar ↔ -Y ∈ hermPsdCone n := by
  rw [mem_polar_iff_neg_mem_innerDual, innerDual_hermPsdCone]

end PolarHermPsd

end ProperCone

/-! ### Spectral absolute value and positive/negative parts on `Matrix.HermFrobenius` -/

namespace Matrix.HermFrobenius

section SpectralParts
variable {n : Type*} [Fintype n]

/-- Spectral absolute value $|A| = (A^2)^{1/2} \in \mathbb{H}_+^n$ of
`A : Matrix.HermFrobenius n`. -/
@[expose] noncomputable def absHerm (A : HermFrobenius n) : HermFrobenius n := by
  classical
  open scoped MatrixOrder in
  exact ofIsHermitian (CFC.sqrt (A.toMatrix * A.toMatrix))
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (A.toMatrix * A.toMatrix))).isHermitian

open scoped MatrixOrder in
/-- Underlying matrix of `A.absHerm` equals `CFC.sqrt (A.toMatrix * A.toMatrix)`. -/
theorem toMatrix_absHerm (A : HermFrobenius n) :
    let _ := Classical.decEq n
    A.absHerm.toMatrix = CFC.sqrt (A.toMatrix * A.toMatrix) := by
  classical
  dsimp only [absHerm]
  convert toMatrix_ofIsHermitian (CFC.sqrt (A.toMatrix * A.toMatrix)) _

open scoped MatrixOrder in
/-- Definitional characterization of `Matrix.HermFrobenius.absHerm` via `ofIsHermitian` and
`CFC.sqrt`. -/
lemma absHerm_def (A : HermFrobenius n) :
    let _ := Classical.decEq n
    A.absHerm = ofIsHermitian (CFC.sqrt (A.toMatrix * A.toMatrix))
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (A.toMatrix * A.toMatrix))).isHermitian :=
  toMatrix_injective (A.toMatrix_absHerm.trans (toMatrix_ofIsHermitian _ _).symm)

/-- Positive spectral part $A_+ = \frac{1}{2}(A + |A|)$ of `A : Matrix.HermFrobenius n`. -/
@[expose] noncomputable def posPart (A : HermFrobenius n) : HermFrobenius n :=
  (1 / 2 : ℝ) • (A + A.absHerm)

/-- Definitional formula for `Matrix.HermFrobenius.posPart`. -/
lemma posPart_def (A : HermFrobenius n) : A.posPart = (1 / 2 : ℝ) • (A + A.absHerm) := rfl

/-- Negative spectral part $A_- = \frac{1}{2}(A - |A|)$ of `A : Matrix.HermFrobenius n` (with
$A = A_+ + A_-$ and $-A_- \in \mathbb{H}_+^n$). -/
@[expose] noncomputable def negPart (A : HermFrobenius n) : HermFrobenius n :=
  (1 / 2 : ℝ) • (A - A.absHerm)

/-- Definitional formula for `Matrix.HermFrobenius.negPart`. -/
lemma negPart_def (A : HermFrobenius n) : A.negPart = (1 / 2 : ℝ) • (A - A.absHerm) := rfl

private lemma cfcAbs_spec_aux (A : HermFrobenius n) :
    Commute A.absHerm.toMatrix A.toMatrix ∧
      A.posPart.toMatrix.PosSemidef ∧ (-A.negPart).toMatrix.PosSemidef := by
  classical
  open scoped MatrixOrder in
  have habs : A.absHerm.toMatrix = CFC.abs A.toMatrix := by
    rw [A.toMatrix_absHerm, CFC.abs, Matrix.star_eq_conjTranspose, A.conjTranspose_toMatrix]
  refine ⟨?_, ?_, ?_⟩
  · rw [habs]
    have hN : IsStarNormal A.toMatrix :=
      ⟨by rw [Matrix.star_eq_conjTranspose, A.conjTranspose_toMatrix]⟩
    exact CFC.commute_abs_self A.toMatrix
  · have h2 : CFC.abs A.toMatrix + A.toMatrix = 2 • (A.toMatrix)⁺ :=
      CFC.abs_add_self A.toMatrix A.isHermitian_toMatrix.isSelfAdjoint
    have hpos : A.posPart.toMatrix = (A.toMatrix)⁺ := calc
      A.posPart.toMatrix = (1 / 2 : ℝ) • (A.toMatrix + CFC.abs A.toMatrix) := by
        rw [posPart_def, map_smul, map_add, habs]
      _ = (1 / 2 : ℝ) • (2 • (A.toMatrix)⁺) := by rw [add_comm, h2]
      _ = (A.toMatrix)⁺ := by module
    rw [hpos]
    exact Matrix.LE.le.posSemidef (CFC.posPart_nonneg A.toMatrix)
  · have h2 : CFC.abs A.toMatrix - A.toMatrix = 2 • (A.toMatrix)⁻ :=
      CFC.abs_sub_self A.toMatrix A.isHermitian_toMatrix.isSelfAdjoint
    have hneg : (-A.negPart).toMatrix = (A.toMatrix)⁻ := calc
      (-A.negPart).toMatrix = -((1 / 2 : ℝ) • (A.toMatrix - CFC.abs A.toMatrix)) := by
        rw [map_neg, negPart_def, map_smul, map_sub, habs]
      _ = (1 / 2 : ℝ) • (CFC.abs A.toMatrix - A.toMatrix) := by module
      _ = (1 / 2 : ℝ) • (2 • (A.toMatrix)⁻) := by rw [h2]
      _ = (A.toMatrix)⁻ := by module
    rw [hneg]
    exact Matrix.LE.le.posSemidef (CFC.negPart_nonneg A.toMatrix)

/-- The spectral absolute value `A.absHerm` belongs to `ProperCone.hermPsdCone n`. -/
theorem absHerm_mem_hermPsdCone (A : HermFrobenius n) :
    A.absHerm ∈ ProperCone.hermPsdCone n := by
  classical
  open scoped MatrixOrder in
  rw [ProperCone.mem_hermPsdCone_iff, A.toMatrix_absHerm]
  exact Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (A.toMatrix * A.toMatrix))

/-- `A.absHerm.toMatrix` commutes with `A.toMatrix`. -/
theorem commute_toMatrix_absHerm (A : HermFrobenius n) :
    Commute A.absHerm.toMatrix A.toMatrix :=
  (A.cfcAbs_spec_aux).1

/-- $|A|^2 = A^2$ in product form
`A.absHerm.toMatrix * A.absHerm.toMatrix = A.toMatrix * A.toMatrix`. -/
@[simp] theorem toMatrix_absHerm_mul_self (A : HermFrobenius n) :
    A.absHerm.toMatrix * A.absHerm.toMatrix = A.toMatrix * A.toMatrix := by
  classical
  open scoped MatrixOrder in
  have hnn : 0 ≤ A.toMatrix * A.toMatrix := by
    simpa only [Matrix.nonneg_iff_posSemidef, A.conjTranspose_toMatrix] using
      Matrix.posSemidef_conjTranspose_mul_self A.toMatrix
  rw [A.toMatrix_absHerm, CFC.sqrt_mul_sqrt_self _ hnn]

/-- Decomposition `A.posPart + A.negPart = A`. -/
@[simp] theorem posPart_add_negPart (A : HermFrobenius n) :
    A.posPart + A.negPart = A := by
  rw [posPart_def, negPart_def]
  module

/-- Difference identity `A.posPart - A.negPart = A.absHerm`. -/
theorem posPart_sub_negPart (A : HermFrobenius n) :
    A.posPart - A.negPart = A.absHerm := by
  rw [posPart_def, negPart_def]
  module

/-- The positive spectral part `A.posPart` belongs to `ProperCone.hermPsdCone n`. -/
theorem posPart_mem_hermPsdCone (A : HermFrobenius n) :
    A.posPart ∈ ProperCone.hermPsdCone n :=
  ProperCone.mem_hermPsdCone_iff.mpr (A.cfcAbs_spec_aux).2.1

/-- The negated negative spectral part `-A.negPart` belongs to `ProperCone.hermPsdCone n`. -/
theorem neg_negPart_mem_hermPsdCone (A : HermFrobenius n) :
    -A.negPart ∈ ProperCone.hermPsdCone n :=
  ProperCone.mem_hermPsdCone_iff.mpr (A.cfcAbs_spec_aux).2.2

/-- `A.negPart` belongs to the polar cone `(ProperCone.hermPsdCone n).polar`. -/
theorem negPart_mem_polar_hermPsdCone (A : HermFrobenius n) :
    A.negPart ∈ (ProperCone.hermPsdCone n).polar :=
  ProperCone.mem_polar_hermPsdCone_iff.mpr A.neg_negPart_mem_hermPsdCone

/-- Matrix product orthogonality `A.posPart.toMatrix * A.negPart.toMatrix = 0`. -/
@[simp] theorem toMatrix_posPart_mul_toMatrix_negPart (A : HermFrobenius n) :
    A.posPart.toMatrix * A.negPart.toMatrix = 0 := by
  rw [posPart_def, negPart_def, map_smul, map_smul, map_add, map_sub,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmul : (A.toMatrix + A.absHerm.toMatrix) * (A.toMatrix - A.absHerm.toMatrix) = 0 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, A.commute_toMatrix_absHerm.eq,
      A.toMatrix_absHerm_mul_self]
    abel
  rw [hmul, smul_zero]

/-- Reversed matrix product orthogonality `A.negPart.toMatrix * A.posPart.toMatrix = 0`. -/
@[simp] theorem toMatrix_negPart_mul_toMatrix_posPart (A : HermFrobenius n) :
    A.negPart.toMatrix * A.posPart.toMatrix = 0 := by
  calc A.negPart.toMatrix * A.posPart.toMatrix
    _ = A.negPart.toMatrixᴴ * A.posPart.toMatrixᴴ := by
        rw [conjTranspose_toMatrix, conjTranspose_toMatrix]
    _ = (A.posPart.toMatrix * A.negPart.toMatrix)ᴴ := (Matrix.conjTranspose_mul _ _).symm
    _ = 0 := by rw [toMatrix_posPart_mul_toMatrix_negPart, Matrix.conjTranspose_zero]

/-- Real Frobenius inner-product orthogonality `inner ℝ A.posPart A.negPart = 0`. -/
@[simp] theorem inner_posPart_negPart (A : HermFrobenius n) :
    inner ℝ A.posPart A.negPart = 0 := by
  rw [inner_eq_re_trace_mul, toMatrix_posPart_mul_toMatrix_negPart, Matrix.trace_zero,
    Complex.zero_re]

/-- On `ProperCone.hermPsdCone n`, `absHerm` acts as the identity. -/
theorem absHerm_of_mem_hermPsdCone {A : HermFrobenius n} (hA : A ∈ ProperCone.hermPsdCone n) :
    A.absHerm = A := by
  classical
  open scoped MatrixOrder in
  apply toMatrix_injective
  rw [A.toMatrix_absHerm]
  exact CFC.sqrt_mul_self A.toMatrix (ProperCone.mem_hermPsdCone_iff.mp hA).nonneg

/-- On `ProperCone.hermPsdCone n`, `posPart` acts as the identity. -/
theorem posPart_of_mem_hermPsdCone {A : HermFrobenius n} (hA : A ∈ ProperCone.hermPsdCone n) :
    A.posPart = A := by
  rw [posPart_def, absHerm_of_mem_hermPsdCone hA]
  module

/-- On `ProperCone.hermPsdCone n`, `negPart` vanishes. -/
theorem negPart_of_mem_hermPsdCone {A : HermFrobenius n} (hA : A ∈ ProperCone.hermPsdCone n) :
    A.negPart = 0 := by
  rw [negPart_def, absHerm_of_mem_hermPsdCone hA]
  module

/-- The spectral absolute value of `0` is `0`. -/
@[simp] lemma absHerm_zero : (0 : HermFrobenius n).absHerm = 0 :=
  absHerm_of_mem_hermPsdCone (ProperCone.hermPsdCone n).zero_mem

/-- The positive spectral part of `0` is `0`. -/
@[simp] lemma posPart_zero : (0 : HermFrobenius n).posPart = 0 := by
  simp [posPart_def]

/-- The negative spectral part of `0` is `0`. -/
@[simp] lemma negPart_zero : (0 : HermFrobenius n).negPart = 0 := by
  simp [negPart_def]

end SpectralParts

end Matrix.HermFrobenius

/-! ### Moreau–Eckart–Young projection and Frobenius variational optimality -/

namespace ProperCone

section SpectralProjectionMoreau
variable {n : Type*} [Fintype n]

/-- **Moreau–Eckart–Young Hermitian PSD projection theorem**: the metric projection of
`A : Matrix.HermFrobenius n` onto `ProperCone.hermPsdCone n` is its positive spectral part
`A.posPart`. -/
@[simp] theorem hermPsdCone_proj_eq_posPart (A : Matrix.HermFrobenius n) :
    (hermPsdCone n).proj A = A.posPart :=
  ((eq_proj_and_polar_proj_iff (K := hermPsdCone n) (z := A) (x := A.posPart)
    (y := A.negPart)).mpr ⟨A.posPart_mem_hermPsdCone, A.negPart_mem_polar_hermPsdCone,
      A.inner_posPart_negPart, A.posPart_add_negPart.symm⟩).1.symm

/-- Metric projection of `A : Matrix.HermFrobenius n` onto the polar cone
`(ProperCone.hermPsdCone n).polar` is its negative spectral part `A.negPart`. -/
@[simp] theorem polar_hermPsdCone_proj_eq_negPart (A : Matrix.HermFrobenius n) :
    (hermPsdCone n).polar.proj A = A.negPart :=
  ((eq_proj_and_polar_proj_iff (K := hermPsdCone n) (z := A) (x := A.posPart)
    (y := A.negPart)).mpr ⟨A.posPart_mem_hermPsdCone, A.negPart_mem_polar_hermPsdCone,
      A.inner_posPart_negPart, A.posPart_add_negPart.symm⟩).2.symm

/-- Frobenius distance from `A` to `ProperCone.hermPsdCone n` equals `‖A.negPart‖`. -/
theorem norm_sub_hermPsdCone_proj (A : Matrix.HermFrobenius n) :
    ‖A - (hermPsdCone n).proj A‖ = ‖A.negPart‖ := by
  rw [hermPsdCone_proj_eq_posPart, eq_sub_of_add_eq' A.posPart_add_negPart]

/-- Pythagorean Frobenius norm identity `‖A‖ ^ 2 = ‖A.posPart‖ ^ 2 + ‖A.negPart‖ ^ 2`. -/
theorem norm_sq_eq_norm_posPart_sq_add_norm_negPart_sq (A : Matrix.HermFrobenius n) :
    ‖A‖ ^ 2 = ‖A.posPart‖ ^ 2 + ‖A.negPart‖ ^ 2 := by
  simpa only [hermPsdCone_proj_eq_posPart, polar_hermPsdCone_proj_eq_negPart] using
    (hermPsdCone n).norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq A

/-- Direct quadratic-excess identity around `A.posPart`: for all `A, X : Matrix.HermFrobenius n`,
`‖X - A‖ ^ 2 = ‖X - A.posPart‖ ^ 2 + ‖A.posPart - A‖ ^ 2 + 2 * inner ℝ X (-A.negPart)`. -/
theorem norm_sub_sq_eq_norm_sub_posPart_sq_add (A X : Matrix.HermFrobenius n) :
    ‖X - A‖ ^ 2 =
      ‖X - A.posPart‖ ^ 2 + ‖A.posPart - A‖ ^ 2 + 2 * inner ℝ X (-A.negPart) := by
  have hsub : A.posPart - A = -A.negPart := by
    rw [sub_eq_iff_eq_add, eq_neg_add_iff_add_eq, add_comm, A.posPart_add_negPart]
  have hdecomp : X - A = (X - A.posPart) + (A.posPart - A) := by abel
  rw [hdecomp, norm_add_sq_real, hsub, inner_sub_left, inner_neg_right, inner_neg_right,
    A.inner_posPart_negPart, neg_zero, sub_zero, ← inner_neg_right, ← hsub]
  ring

/-- **Frobenius variational optimality of `A.posPart`**: `A.posPart` minimizes
`X ↦ (1 / 2) * ‖X - A‖ ^ 2` over `ProperCone.hermPsdCone n`. -/
theorem isMinOn_half_norm_sq_posPart (A : Matrix.HermFrobenius n) :
    IsMinOn (fun X ↦ (1 / 2 : ℝ) * ‖X - A‖ ^ 2)
      (hermPsdCone n : Set (Matrix.HermFrobenius n)) A.posPart := by
  intro X hX
  change (1 / 2 : ℝ) * ‖A.posPart - A‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖X - A‖ ^ 2
  have hq := norm_sub_sq_eq_norm_sub_posPart_sq_add A X
  have hnn : 0 ≤ inner ℝ X (-A.negPart) :=
    inner_nonneg_of_mem_hermPsdCone hX A.neg_negPart_mem_hermPsdCone
  nlinarith [sq_nonneg ‖X - A.posPart‖]

/-- **Uniqueness of nearest Hermitian PSD matrix in Frobenius norm**: if `X ∈ hermPsdCone n` and
`‖X - A‖ ≤ ‖A.posPart - A‖`, then `X = A.posPart`. -/
theorem eq_posPart_of_norm_sub_le {A X : Matrix.HermFrobenius n}
    (hX : X ∈ hermPsdCone n) (hle : ‖X - A‖ ≤ ‖A.posPart - A‖) :
    X = A.posPart := by
  have hsq : ‖X - A‖ ^ 2 ≤ ‖A.posPart - A‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (X - A), norm_nonneg (A.posPart - A)]) hle
  have hq := norm_sub_sq_eq_norm_sub_posPart_sq_add A X
  have hnn : 0 ≤ inner ℝ X (-A.negPart) :=
    inner_nonneg_of_mem_hermPsdCone hX A.neg_negPart_mem_hermPsdCone
  have hzero : ‖X - A.posPart‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖X - A.posPart‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Equality characterization in the half-squared Frobenius objective over
`ProperCone.hermPsdCone n`: for `X ∈ hermPsdCone n`,
`(1 / 2) * ‖X - A‖ ^ 2 = (1 / 2) * ‖A.posPart - A‖ ^ 2` iff `X = A.posPart`. -/
theorem half_norm_sq_sub_eq_iff_eq_posPart {A X : Matrix.HermFrobenius n}
    (hX : X ∈ hermPsdCone n) :
    (1 / 2 : ℝ) * ‖X - A‖ ^ 2 = (1 / 2 : ℝ) * ‖A.posPart - A‖ ^ 2 ↔ X = A.posPart := by
  refine ⟨fun heq ↦ eq_posPart_of_norm_sub_le hX ?_, fun h ↦ by rw [h]⟩
  have hsq : ‖X - A‖ ^ 2 = ‖A.posPart - A‖ ^ 2 := by linarith
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le

end SpectralProjectionMoreau

end ProperCone

/-! ### Matrix-level Frobenius variational optimality corollary -/

namespace Matrix

open scoped Matrix.Norms.Frobenius in
/-- **Matrix-level Frobenius variational optimality and uniqueness** for Hermitian PSD projection:
for any Hermitian `H : Matrix n n ℂ` and any positive semidefinite `X : Matrix n n ℂ`,
`(1 / 2) * ‖(ofIsHermitian H hH).posPart.toMatrix - H‖ ^ 2 ≤ (1 / 2) * ‖X - H‖ ^ 2`, with equality
if and only if `X = (ofIsHermitian H hH).posPart.toMatrix`. -/
theorem IsHermitian.isMinOn_frobenius_posPart {n : Type*} [Fintype n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (1 / 2 : ℝ) * ‖(HermFrobenius.ofIsHermitian H hH).posPart.toMatrix - H‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖X - H‖ ^ 2 ∧
      ((1 / 2 : ℝ) * ‖(HermFrobenius.ofIsHermitian H hH).posPart.toMatrix - H‖ ^ 2 =
          (1 / 2 : ℝ) * ‖X - H‖ ^ 2 ↔
        X = (HermFrobenius.ofIsHermitian H hH).posPart.toMatrix) := by
  let A : HermFrobenius n := HermFrobenius.ofIsHermitian H hH
  let Xh : HermFrobenius n := HermFrobenius.ofIsHermitian X hX.isHermitian
  have hXh : Xh ∈ ProperCone.hermPsdCone n := hX
  have hnormA : ‖A.posPart - A‖ = ‖A.posPart.toMatrix - H‖ := rfl
  have hnormX : ‖Xh - A‖ = ‖X - H‖ := rfl
  refine ⟨?_, ?_⟩
  · rw [← hnormA, ← hnormX]
    exact ProperCone.isMinOn_half_norm_sq_posPart A hXh
  · rw [← hnormA, ← hnormX, eq_comm, ProperCone.half_norm_sq_sub_eq_iff_eq_posPart hXh,
      ← HermFrobenius.toMatrix_inj]
    rfl

end Matrix

/-! ### Unitary eigendecomposition formulas for Hermitian spectral parts -/

namespace Matrix.HermFrobenius

section SpectralEigendecomposition
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma posPart_and_negPart_toMatrix_eq_unitary_mul_diagonal (A : HermFrobenius n)
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A.toMatrix =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) :
    A.posPart.toMatrix =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ ((max (d i) 0 : ℝ) : ℂ)) *
          (U : Matrix n n ℂ)ᴴ ∧
      A.negPart.toMatrix =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ ((min (d i) 0 : ℝ) : ℂ)) *
          (U : Matrix n n ℂ)ᴴ := by
  let U₀ : Matrix n n ℂ := (U : Matrix n n ℂ)
  let dPos : n → ℂ := fun i ↦ ((max (d i) 0 : ℝ) : ℂ)
  let dNeg : n → ℂ := fun i ↦ ((min (d i) 0 : ℝ) : ℂ)
  let Pmat : Matrix n n ℂ := U₀ * Matrix.diagonal dPos * U₀ᴴ
  let Nmat : Matrix n n ℂ := U₀ * Matrix.diagonal dNeg * U₀ᴴ
  have hPpsd : Pmat.PosSemidef := by
    have hd : (Matrix.diagonal dPos).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i ↦
        Complex.zero_le_real.mpr (le_max_right (d i) 0)
    exact hd.mul_mul_conjTranspose_same U₀
  have hNpsd : (-Nmat).PosSemidef := by
    have hdiag : -Matrix.diagonal dNeg = Matrix.diagonal (fun i ↦ ((-min (d i) 0 : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [dNeg]
      · simp [hij]
    have hneg : -Nmat = U₀ * Matrix.diagonal (fun i ↦ ((-min (d i) 0 : ℝ) : ℂ)) * U₀ᴴ := by
      calc -Nmat = -(U₀ * Matrix.diagonal dNeg) * U₀ᴴ := by simp only [Nmat, Matrix.neg_mul]
        _ = U₀ * (-Matrix.diagonal dNeg) * U₀ᴴ := by rw [Matrix.mul_neg]
        _ = U₀ * Matrix.diagonal (fun i ↦ ((-min (d i) 0 : ℝ) : ℂ)) * U₀ᴴ := by rw [hdiag]
    rw [hneg]
    have hd : (Matrix.diagonal (fun i ↦ ((-min (d i) 0 : ℝ) : ℂ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i ↦
        Complex.zero_le_real.mpr (neg_nonneg.mpr (min_le_right (d i) 0))
    exact hd.mul_mul_conjTranspose_same U₀
  have hNherm : Nmat.IsHermitian := by
    simpa only [neg_neg] using hNpsd.isHermitian.neg
  let P : HermFrobenius n := ofIsHermitian Pmat hPpsd.isHermitian
  let N : HermFrobenius n := ofIsHermitian Nmat hNherm
  have hPN_sum : P + N = A := by
    apply toMatrix_injective
    rw [map_add, toMatrix_ofIsHermitian, toMatrix_ofIsHermitian, hA]
    have hdiag : Matrix.diagonal dPos + Matrix.diagonal dNeg =
        Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, dPos, dNeg, ← Complex.ofReal_add,
          max_add_min, add_zero]
      · simp [hij]
    calc Pmat + Nmat
      _ = U₀ * (Matrix.diagonal dPos + Matrix.diagonal dNeg) * U₀ᴴ := by
          simp only [Pmat, Nmat, Matrix.mul_add, Matrix.add_mul]
      _ = U₀ * Matrix.diagonal (fun i ↦ (d i : ℂ)) * U₀ᴴ := by rw [hdiag]
  have hPN_mul : Pmat * Nmat = 0 := by
    have hU : U₀ᴴ * U₀ = 1 := by
      simpa only [U₀, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
    have hdiag : Matrix.diagonal dPos * Matrix.diagonal dNeg = 0 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, dPos, dNeg, ← Complex.ofReal_mul]
        rcases le_total (d i) 0 with h | h <;> simp [h]
      · simp [hij]
    calc Pmat * Nmat
      _ = U₀ * Matrix.diagonal dPos * (U₀ᴴ * U₀) * Matrix.diagonal dNeg * U₀ᴴ := by
          simp only [Pmat, Nmat, Matrix.mul_assoc]
      _ = U₀ * (Matrix.diagonal dPos * Matrix.diagonal dNeg) * U₀ᴴ := by
          simp only [hU, Matrix.mul_one, Matrix.mul_assoc]
      _ = 0 := by rw [hdiag, Matrix.mul_zero, Matrix.zero_mul]
  have hinner : inner ℝ P N = 0 := by
    rw [inner_eq_re_trace_mul, toMatrix_ofIsHermitian, toMatrix_ofIsHermitian, hPN_mul,
      Matrix.trace_zero, Complex.zero_re]
  have hmoreau :=
    (ProperCone.eq_proj_and_polar_proj_iff (K := ProperCone.hermPsdCone n) (z := A) (x := P)
      (y := N)).mpr ⟨hPpsd, ProperCone.mem_polar_hermPsdCone_iff.mpr (by
        change (-N).toMatrix.PosSemidef
        rwa [map_neg, toMatrix_ofIsHermitian]), hinner, hPN_sum.symm⟩
  rw [ProperCone.hermPsdCone_proj_eq_posPart, ProperCone.polar_hermPsdCone_proj_eq_negPart]
    at hmoreau
  exact ⟨by rw [← hmoreau.1]; rfl, by rw [← hmoreau.2]; rfl⟩

/-- **Unitary eigendecomposition of the positive spectral part**: whenever `A : HermFrobenius n`
admits a unitary diagonalization `A.toMatrix = U * diagonal (d · : ℂ) * Uᴴ` with `d : n → ℝ`,
its positive spectral part is obtained by clamping eigenvalues via `r ↦ max r 0`. -/
theorem posPart_toMatrix_eq_unitary_mul_diagonal (A : HermFrobenius n)
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A.toMatrix =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) :
    A.posPart.toMatrix =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ ((max (d i) 0 : ℝ) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ :=
  (posPart_and_negPart_toMatrix_eq_unitary_mul_diagonal A U d hA).1

/-- **Unitary eigendecomposition of the negative spectral part**: whenever `A : HermFrobenius n`
admits a unitary diagonalization `A.toMatrix = U * diagonal (d · : ℂ) * Uᴴ` with `d : n → ℝ`,
its negative spectral part is obtained by clamping eigenvalues via `r ↦ min r 0`. -/
theorem negPart_toMatrix_eq_unitary_mul_diagonal (A : HermFrobenius n)
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A.toMatrix =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) :
    A.negPart.toMatrix =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ ((min (d i) 0 : ℝ) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ :=
  (posPart_and_negPart_toMatrix_eq_unitary_mul_diagonal A U d hA).2

/-- **Unitary eigendecomposition of the spectral absolute value**: whenever `A : HermFrobenius n`
admits a unitary diagonalization `A.toMatrix = U * diagonal (d · : ℂ) * Uᴴ` with `d : n → ℝ`,
its spectral modulus satisfies `A.absHerm.toMatrix = U * diagonal (|d ·| : ℂ) * Uᴴ`. -/
theorem absHerm_toMatrix_eq_unitary_mul_diagonal (A : HermFrobenius n)
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A.toMatrix =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) :
    A.absHerm.toMatrix =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ ((|d i| : ℝ) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ := by
  have ⟨hpos, hneg⟩ := posPart_and_negPart_toMatrix_eq_unitary_mul_diagonal A U d hA
  rw [← A.posPart_sub_negPart, map_sub, hpos, hneg]
  have hdiag :
      Matrix.diagonal (fun i ↦ ((max (d i) 0 : ℝ) : ℂ)) -
          Matrix.diagonal (fun i ↦ ((min (d i) 0 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i ↦ ((|d i| : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_sub]
      congr 1
      rcases le_total (d i) 0 with h | h
      · simp [h, abs_of_nonpos h]
      · simp [h, abs_of_nonneg h]
    · simp [hij]
  calc (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ ((max (d i) 0 : ℝ) : ℂ)) *
          (U : Matrix n n ℂ)ᴴ -
        (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ ((min (d i) 0 : ℝ) : ℂ)) *
          (U : Matrix n n ℂ)ᴴ
    _ = (U : Matrix n n ℂ) *
          (Matrix.diagonal (fun i ↦ ((max (d i) 0 : ℝ) : ℂ)) -
            Matrix.diagonal (fun i ↦ ((min (d i) 0 : ℝ) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]
    _ = (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ ((|d i| : ℝ) : ℂ)) *
          (U : Matrix n n ℂ)ᴴ := by
        rw [hdiag]

private lemma toMatrix_eq_eigenvectorUnitary_mul_diagonal (A : HermFrobenius n) :
    A.toMatrix =
      (A.isHermitian_toMatrix.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i ↦ (A.isHermitian_toMatrix.eigenvalues i : ℂ)) *
        (A.isHermitian_toMatrix.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have hspec := A.isHermitian_toMatrix.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
  exact hspec

/-- Spectral eigendecomposition of `A.posPart.toMatrix` via `eigenvectorUnitary` and
`eigenvalues` of `A.isHermitian_toMatrix`. -/
theorem posPart_toMatrix_eq_eigenvectorUnitary_diagonal (A : HermFrobenius n) :
    A.posPart.toMatrix =
      (A.isHermitian_toMatrix.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i ↦ ((max (A.isHermitian_toMatrix.eigenvalues i) 0 : ℝ) : ℂ)) *
        (A.isHermitian_toMatrix.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
  A.posPart_toMatrix_eq_unitary_mul_diagonal
    A.isHermitian_toMatrix.eigenvectorUnitary A.isHermitian_toMatrix.eigenvalues
    A.toMatrix_eq_eigenvectorUnitary_mul_diagonal

/-- Spectral eigendecomposition of `A.negPart.toMatrix` via `eigenvectorUnitary` and
`eigenvalues` of `A.isHermitian_toMatrix`. -/
theorem negPart_toMatrix_eq_eigenvectorUnitary_diagonal (A : HermFrobenius n) :
    A.negPart.toMatrix =
      (A.isHermitian_toMatrix.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i ↦ ((min (A.isHermitian_toMatrix.eigenvalues i) 0 : ℝ) : ℂ)) *
        (A.isHermitian_toMatrix.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
  A.negPart_toMatrix_eq_unitary_mul_diagonal
    A.isHermitian_toMatrix.eigenvectorUnitary A.isHermitian_toMatrix.eigenvalues
    A.toMatrix_eq_eigenvectorUnitary_mul_diagonal

end SpectralEigendecomposition

end Matrix.HermFrobenius

/-! ### Concrete complex `Fin 2` Pauli-$Y$ witness -/

namespace ProperCone

/-- The complex Pauli-$Y$ matrix $\sigma_y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ in
`Matrix.HermFrobenius (Fin 2)`, with strictly non-real off-diagonal entries. -/
@[expose] def pauliYHerm : Matrix.HermFrobenius (Fin 2) :=
  Matrix.HermFrobenius.ofIsHermitian
    (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (0 : ℂ)
      | 0, 1 => -Complex.I
      | 1, 0 => Complex.I
      | 1, 1 => (0 : ℂ))
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply])

/-- Definitional formula for `ProperCone.pauliYHerm`. -/
lemma pauliYHerm_def :
    pauliYHerm.toMatrix =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (0 : ℂ)
        | 0, 1 => -Complex.I
        | 1, 0 => Complex.I
        | 1, 1 => (0 : ℂ) := rfl

/-- The `(0, 0)` entry of `pauliYHerm.toMatrix` is `0`. -/
@[simp, grind =] lemma toMatrix_pauliYHerm_zero_zero : pauliYHerm.toMatrix 0 0 = 0 := rfl

/-- The `(0, 1)` entry of `pauliYHerm.toMatrix` is `-Complex.I`. -/
@[simp, grind =] lemma toMatrix_pauliYHerm_zero_one : pauliYHerm.toMatrix 0 1 = -Complex.I := rfl

/-- The `(1, 0)` entry of `pauliYHerm.toMatrix` is `Complex.I`. -/
@[simp, grind =] lemma toMatrix_pauliYHerm_one_zero : pauliYHerm.toMatrix 1 0 = Complex.I := rfl

/-- The `(1, 1)` entry of `pauliYHerm.toMatrix` is `0`. -/
@[simp, grind =] lemma toMatrix_pauliYHerm_one_one : pauliYHerm.toMatrix 1 1 = 0 := rfl

/-- `pauliYHerm` is not positive semidefinite (attaining quadratic form `-2` on `(1, -i)`). -/
theorem pauliYHerm_not_mem_hermPsdCone : pauliYHerm ∉ hermPsdCone (Fin 2) := by
  intro hpsd
  let v : Fin 2 → ℂ := ![1, -Complex.I]
  have hnn : 0 ≤ (star v ⬝ᵥ pauliYHerm.toMatrix.mulVec v).re := hpsd.re_dotProduct_nonneg v
  have hval : (star v ⬝ᵥ pauliYHerm.toMatrix.mulVec v).re = -2 := by
    simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      toMatrix_pauliYHerm_zero_zero, toMatrix_pauliYHerm_zero_one, toMatrix_pauliYHerm_one_zero,
      toMatrix_pauliYHerm_one_one, RCLike.star_def, map_one, map_neg, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
  linarith

/-- `-pauliYHerm` is not positive semidefinite (attaining quadratic form `-2` on `(1, i)`). -/
theorem neg_pauliYHerm_not_mem_hermPsdCone : -pauliYHerm ∉ hermPsdCone (Fin 2) := by
  intro hpsd
  let v : Fin 2 → ℂ := ![1, Complex.I]
  have hnn : 0 ≤ (star v ⬝ᵥ (-pauliYHerm).toMatrix.mulVec v).re := hpsd.re_dotProduct_nonneg v
  have hval : (star v ⬝ᵥ (-pauliYHerm).toMatrix.mulVec v).re = -2 := by
    simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg,
      Matrix.neg_apply, toMatrix_pauliYHerm_zero_zero, toMatrix_pauliYHerm_zero_one,
      toMatrix_pauliYHerm_one_zero, toMatrix_pauliYHerm_one_one, RCLike.star_def, map_one,
      Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
  linarith

private lemma pauliYHerm_posPart_and_negPart :
    pauliYHerm.posPart.toMatrix =
        (Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, 0 => (1 / 2 : ℂ)
          | 0, 1 => -Complex.I / 2
          | 1, 0 => Complex.I / 2
          | 1, 1 => (1 / 2 : ℂ)) ∧
      pauliYHerm.negPart.toMatrix =
        (Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, 0 => -(1 / 2 : ℂ)
          | 0, 1 => -Complex.I / 2
          | 1, 0 => Complex.I / 2
          | 1, 1 => -(1 / 2 : ℂ)) := by
  let vp : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]
  let vm : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -Complex.I]
  let P : Matrix.HermFrobenius (Fin 2) := (1 / 2 : ℝ) • Matrix.HermFrobenius.outerSelf vp
  let N : Matrix.HermFrobenius (Fin 2) := -((1 / 2 : ℝ) • Matrix.HermFrobenius.outerSelf vm)
  have hPmat : P.toMatrix =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (1 / 2 : ℂ)
        | 0, 1 => -Complex.I / 2
        | 1, 0 => Complex.I / 2
        | 1, 1 => (1 / 2 : ℂ) := by
    ext i j
    rw [show P.toMatrix i j = (1 / 2 : ℝ) • (vp.ofLp i * star (vp.ofLp j)) by
      simp [P, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]]
    fin_cases i <;> fin_cases j <;>
      simp [vp, Complex.real_smul] <;> ring
  have hNmat : N.toMatrix =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -(1 / 2 : ℂ)
        | 0, 1 => -Complex.I / 2
        | 1, 0 => Complex.I / 2
        | 1, 1 => -(1 / 2 : ℂ) := by
    ext i j
    rw [show N.toMatrix i j = -((1 / 2 : ℝ) • (vm.ofLp i * star (vm.ofLp j))) by
      simp [N, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]]
    fin_cases i <;> fin_cases j <;>
      simp [vm, Complex.real_smul] <;> ring
  have hPmem : P ∈ hermPsdCone (Fin 2) :=
    (hermPsdCone (Fin 2)).smul_mem (Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf vp)
      (by norm_num)
  have hNmem : N ∈ (hermPsdCone (Fin 2)).polar := by
    rw [mem_polar_hermPsdCone_iff,
      show -N = (1 / 2 : ℝ) • Matrix.HermFrobenius.outerSelf vm from neg_neg _]
    exact (hermPsdCone (Fin 2)).smul_mem (Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf vm)
      (by norm_num)
  have hsum : P + N = pauliYHerm := by
    ext i j
    rw [map_add, Matrix.add_apply, hPmat, hNmat]
    fin_cases i <;> fin_cases j <;> simp
  have hmul : P.toMatrix * N.toMatrix = 0 := by
    rw [hPmat, hNmat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]
  have hinner : inner ℝ P N = 0 := by
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, hmul, Matrix.trace_zero, Complex.zero_re]
  have hmoreau :=
    (eq_proj_and_polar_proj_iff (K := hermPsdCone (Fin 2)) (z := pauliYHerm) (x := P)
      (y := N)).mpr ⟨hPmem, hNmem, hinner, hsum.symm⟩
  rw [hermPsdCone_proj_eq_posPart, polar_hermPsdCone_proj_eq_negPart] at hmoreau
  exact ⟨by rw [← hmoreau.1, hPmat], by rw [← hmoreau.2, hNmat]⟩

/-- Explicit entrywise formula for the positive spectral part `pauliYHerm.posPart.toMatrix`:
entries `1 / 2, -I / 2; I / 2, 1 / 2`. -/
theorem toMatrix_posPart_pauliYHerm :
    pauliYHerm.posPart.toMatrix =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (1 / 2 : ℂ)
        | 0, 1 => -Complex.I / 2
        | 1, 0 => Complex.I / 2
        | 1, 1 => (1 / 2 : ℂ) :=
  pauliYHerm_posPart_and_negPart.1

/-- Explicit entrywise formula for the negative spectral part `pauliYHerm.negPart.toMatrix`:
entries `-1 / 2, -I / 2; I / 2, -1 / 2`. -/
theorem toMatrix_negPart_pauliYHerm :
    pauliYHerm.negPart.toMatrix =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -(1 / 2 : ℂ)
        | 0, 1 => -Complex.I / 2
        | 1, 0 => Complex.I / 2
        | 1, 1 => -(1 / 2 : ℂ) :=
  pauliYHerm_posPart_and_negPart.2

/-- Exact Frobenius distance from `pauliYHerm` to `ProperCone.hermPsdCone (Fin 2)` equals `1`. -/
theorem norm_sub_hermPsdCone_proj_pauliYHerm :
    ‖pauliYHerm - (hermPsdCone (Fin 2)).proj pauliYHerm‖ = 1 := by
  rw [norm_sub_hermPsdCone_proj]
  have hsq : ‖pauliYHerm.negPart‖ ^ 2 = 1 ^ 2 := by
    rw [Matrix.HermFrobenius.norm_sq_eq_sum_normSq, toMatrix_negPart_pauliYHerm, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Complex.normSq_neg, Complex.normSq_div,
      Complex.normSq_one, Complex.normSq_I, Complex.normSq_ofNat]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

end ProperCone

