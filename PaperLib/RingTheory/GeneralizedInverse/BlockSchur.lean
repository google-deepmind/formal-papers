/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent

import Mathlib.Algebra.Ring.Action.ConjAct
import PaperLib.Analysis.Matrix.OrderedSchur
import PaperLib.RingTheory.GeneralizedInverse.PolynomialIndex
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Block-Diagonal and Ordered-Schur Drazin Inverses and Pencil Commutativity

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module extends
`PaperLib.RingTheory.GeneralizedInverse.Drazin` and
`PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent` with algebraic pencil preconditioning
commutativity, block-diagonal and block upper-triangular core–nilpotent Drazin inverse formulas, the
complex ordered-Schur core–nilpotent decomposition, and concrete $3 \times 3$ verification and
sharpness witnesses:

1. **Pencil left-preconditioning commutativity**: for any associative $R$-algebra $A$ over a
   commutative ring $R$ and any unit $u \in A^\times$ satisfying $u = a \cdot A_0 - H_0$, left
   multiplication by $u^{-1}$ produces commuting elements $\bar{A} = u^{-1} A_0$ and
   $\bar{H} = u^{-1} H_0$ obeying $a \cdot \bar{A} - \bar{H} = 1$, whence $\bar{A}^d$ also
   commutes with $\bar{H}$.
2. **Block-diagonal core–nilpotent Drazin formula**: over any semiring $S$, a block-diagonal
   matrix `fromBlocks R 0 0 N` with `IsUnit R` and `IsNilpotent N` is Drazin invertible with
   `drazinInverse` equal to `fromBlocks (↑hR.unit⁻¹) 0 0 0`, spectral idempotent
   `fromBlocks 0 0 0 1` (over a ring), and index equal to `drazinIndex N`, together with
   similarity and permutation reindexing invariants.
3. **Sylvester decoupling and complex ordered-Schur core–nilpotent form**: for any unit
   $u \in M_m(R)^\times$ and nilpotent $N \in M_n(R)$ ($N^k = 0$), the finite Sylvester sum
   `Matrix.nilpotentSylvesterElim u B N k` solves $u Y - Y N = -B$, conjugating
   `fromBlocks u B 0 N` to `fromBlocks u 0 0 N` via the unitriangular matrix `fromBlocks 1 Y 0 1`
   and yielding the closed-form formula `Matrix.drazinInverse_fromBlocks_zero₂₁`. Combining this
   decoupling with predicate-partitioned ordered Schur triangularization proves
   `Matrix.exists_coreNilpotent_schur_complex` for every complex square matrix.
4. **Concrete `Fin 3` witnesses**: a non-normal upper-triangular $3 \times 3$ complex matrix with
   nonzero off-diagonal coupling and index-$2$ nilpotent block (`Matrix.blockSchurWitness`), and a
   singular-core sharpness witness (`Matrix.singularCoreDiagThree`,
   `Matrix.singularCoreUpperThree`) demonstrating failure of the block formulas and index bound when
   the core block is singular.

## Main definitions

- `Matrix.nilpotentSylvesterElim`: finite Sylvester decoupling matrix solving $u Y - Y N = -B$ when
  $N^k = 0$.
- `Matrix.blockSchurWitnessB`, `Matrix.blockSchurWitnessN`, `Matrix.blockSchurWitnessBlock`,
  `Matrix.blockSchurWitness`: non-normal $3 \times 3$ complex block upper-triangular witness of
  Drazin index $2$.
- `Matrix.singularCoreWitnessR`, `Matrix.singularCoreWitnessB`, `Matrix.singularCoreBlockDiag`,
  `Matrix.singularCoreUpperTri`, `Matrix.singularCoreDiagThree`,
  `Matrix.singularCoreUpperThree`: $3 \times 3$ singular-core sharpness witnesses.

## Main results

- `Commute.drazinInverse_left`, `Commute.drazinInverse_right`,
  `GeneralizedInverse.smul_inv_mul_sub_inv_mul_eq_one`,
  `GeneralizedInverse.commute_inv_mul_of_unit_eq_smul_sub`,
  `GeneralizedInverse.commute_drazinInverse_inv_mul_of_unit_eq_smul_sub`,
  `GeneralizedInverse.pencil_left_precondition`, `Matrix.pencil_left_precondition`
- `Matrix.isDrazinInverseOf_fromBlocks_zero_offDiag`,
  `Matrix.isDrazinInvertible_fromBlocks_zero_offDiag`,
  `Matrix.drazinInverse_fromBlocks_zero_offDiag`,
  `Matrix.drazinSpectralIdempotent_fromBlocks_zero_offDiag`,
  `Matrix.drazinIndex_fromBlocks_zero_offDiag_le`, `Matrix.drazinIndex_fromBlocks_zero_offDiag`,
  `Matrix.isDrazinInvertible_conj_fromBlocks_zero_offDiag`,
  `Matrix.drazinInverse_conj_fromBlocks_zero_offDiag`,
  `Matrix.drazinInverse_eq_conj_fromBlocks_zero_offDiag`,
  `Matrix.drazinInverse_conj_reindex_fromBlocks_zero_offDiag`,
  `Matrix.drazinInverse_eq_conj_reindex_fromBlocks_zero_offDiag`
- `Matrix.mul_nilpotentSylvesterElim_sub_mul`, `Matrix.fromBlocks_one_sylvester_conj`,
  `Matrix.isUnit_det_fromBlocks_one`, `Matrix.isDrazinInverseOf_fromBlocks_zero₂₁`,
  `Matrix.isDrazinInvertible_fromBlocks_zero₂₁`, `Matrix.drazinIndex_fromBlocks_zero₂₁_le`,
  `Matrix.drazinIndex_fromBlocks_zero₂₁`, `Matrix.drazinInverse_fromBlocks_zero₂₁`,
  `Matrix.drazinInverse_fromBlocks_zero₂₁_eq_sylvesterElim`,
  `Matrix.drazinSpectralIdempotent_fromBlocks_zero₂₁`, `Matrix.exists_coreNilpotent_schur_complex`
- `Matrix.not_isStarNormal_blockSchurWitness`, `Matrix.drazinInverse_blockSchurWitness`,
  `Matrix.drazinIndex_blockSchurWitness`, `Matrix.not_isUnit_singularCoreWitnessR`,
  `Matrix.drazinInverse_singularCoreDiagThree_ne_inv`,
  `Matrix.drazinInverse_singularCoreUpperThree_ne_inv`,
  `Matrix.drazinIndex_singularCoreUpperThree`

## Implementation notes

Public declarations are contained in a plain `public section`, with `@[expose]` placed only on
public definitions whose bodies may be unfolded by callers, keeping theorem proofs opaque. All
proofs rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

- S. L. Campbell and C. D. Meyer, *Generalized Inverses of Linear Transformations*, Classics in
  Applied Mathematics 56, SIAM, Philadelphia, PA, 2009, doi:10.1137/1.9780898719048.
- A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  CMS Books in Mathematics 15, Springer, New York, NY, 2003, doi:10.1007/b97366.
- M. P. Drazin, *Pseudo-Inverses in Associative Rings and Semigroups*, The American Mathematical
  Monthly 65 (1958), 506–514, doi:10.1080/00029890.1958.11991949.
* Alexander Schütz, Fabia Bayer, Remco I. Leine, *Koopman-based stability analysis of
  differential-algebraic equations with applications to frictional multibody systems*,
  arXiv:2607.17339 (2026) (source licensed under CC BY 4.0).

## Tags

Drazin inverse, block matrix, Schur decomposition, core-nilpotent decomposition, Sylvester equation
-/

public section

/-! ### Pencil Left-Preconditioning Commutativity -/

section CommuteDrazin

namespace Commute

variable {A : Type*} [MonoidWithZero A]

/-- Unconditional double-commutant property for `drazinInverse`: if `a` commutes with `y` in a
monoid with zero, then `drazinInverse a` commutes with `y`. -/
theorem drazinInverse_left {a y : A} (hy : Commute a y) : Commute (drazinInverse a) y := by
  by_cases ha : IsDrazinInvertible a
  · exact ha.commute_drazinInverse_of_commute hy
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible ha]
    exact Commute.zero_left y

/-- Symmetric double-commutant property for `drazinInverse`: if `a` commutes with `y` in a
monoid with zero, then `a` commutes with `drazinInverse y`. -/
theorem drazinInverse_right {a y : A} (hy : Commute a y) : Commute a (drazinInverse y) :=
  (hy.symm.drazinInverse_left).symm

end Commute

end CommuteDrazin

namespace GeneralizedInverse

section PencilPrecondition

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- If `(u : A) = a • A₀ - H₀` for a unit `u : Aˣ`, left-preconditioning by `u⁻¹` satisfies
`a • ((↑u⁻¹ : A) * A₀) - (↑u⁻¹ : A) * H₀ = 1`. -/
theorem smul_inv_mul_sub_inv_mul_eq_one {u : Aˣ} {a : R} {A₀ H₀ : A}
    (hu : (u : A) = a • A₀ - H₀) :
    a • ((↑u⁻¹ : A) * A₀) - (↑u⁻¹ : A) * H₀ = 1 := by
  calc a • ((↑u⁻¹ : A) * A₀) - (↑u⁻¹ : A) * H₀
      = (↑u⁻¹ : A) * (a • A₀) - (↑u⁻¹ : A) * H₀ := by rw [mul_smul_comm]
    _ = (↑u⁻¹ : A) * (a • A₀ - H₀) := (mul_sub _ _ _).symm
    _ = (↑u⁻¹ : A) * (u : A) := by rw [hu]
    _ = 1 := Units.inv_mul u

/-- Left-preconditioning a regular pencil `(u : A) = a • A₀ - H₀` by `u⁻¹` produces commuting
elements `(↑u⁻¹ : A) * A₀` and `(↑u⁻¹ : A) * H₀`. -/
theorem commute_inv_mul_of_unit_eq_smul_sub {u : Aˣ} {a : R} {A₀ H₀ : A}
    (hu : (u : A) = a • A₀ - H₀) :
    Commute ((↑u⁻¹ : A) * A₀) ((↑u⁻¹ : A) * H₀) := by
  have hsub : (↑u⁻¹ : A) * H₀ = a • ((↑u⁻¹ : A) * A₀) - 1 := by
    rw [← smul_inv_mul_sub_inv_mul_eq_one hu, sub_sub_cancel]
  rw [hsub]
  exact ((Commute.refl ((↑u⁻¹ : A) * A₀)).smul_right a).sub_right (Commute.one_right _)

/-- Under `(u : A) = a • A₀ - H₀`, the Drazin inverse of the left-preconditioned element
`drazinInverse ((↑u⁻¹ : A) * A₀)` commutes with `(↑u⁻¹ : A) * H₀`. -/
theorem commute_drazinInverse_inv_mul_of_unit_eq_smul_sub {u : Aˣ} {a : R} {A₀ H₀ : A}
    (hu : (u : A) = a • A₀ - H₀) :
    Commute (drazinInverse ((↑u⁻¹ : A) * A₀)) ((↑u⁻¹ : A) * H₀) :=
  (commute_inv_mul_of_unit_eq_smul_sub hu).drazinInverse_left

/-- **Pencil left-preconditioning commutativity**: for `(u : A) = a • A₀ - H₀` in an associative
$R$-algebra $A$, preconditioning by `u⁻¹` satisfies $a \bar{A} - \bar{H} = 1$, commutativity of
$\bar{A}$ and $\bar{H}$, commutativity of $\bar{A}^d$ and $\bar{H}$, and left recovery
$u \bar{A} = A_0$ and $u \bar{H} = H_0$. -/
theorem pencil_left_precondition (u : Aˣ) (a : R) (A₀ H₀ : A) (hu : (u : A) = a • A₀ - H₀) :
    a • ((↑u⁻¹ : A) * A₀) - (↑u⁻¹ : A) * H₀ = 1 ∧
      Commute ((↑u⁻¹ : A) * A₀) ((↑u⁻¹ : A) * H₀) ∧
      Commute (drazinInverse ((↑u⁻¹ : A) * A₀)) ((↑u⁻¹ : A) * H₀) ∧
      (u : A) * ((↑u⁻¹ : A) * A₀) = A₀ ∧
      (u : A) * ((↑u⁻¹ : A) * H₀) = H₀ :=
  ⟨smul_inv_mul_sub_inv_mul_eq_one hu, commute_inv_mul_of_unit_eq_smul_sub hu,
    commute_drazinInverse_inv_mul_of_unit_eq_smul_sub hu, Units.mul_inv_cancel_left u A₀,
    Units.mul_inv_cancel_left u H₀⟩

end PencilPrecondition

end GeneralizedInverse

namespace Matrix

/-- Matrix specialization of pencil left-preconditioning commutativity using determinant
invertibility of $T = a A_0 - H_0$ and Mathlib's nonsingular matrix inverse `T⁻¹`. -/
theorem pencil_left_precondition {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (a : R) (A₀ H₀ : Matrix n n R) (hT : IsUnit (a • A₀ - H₀).det) :
    a • ((a • A₀ - H₀)⁻¹ * A₀) - (a • A₀ - H₀)⁻¹ * H₀ = 1 ∧
      Commute ((a • A₀ - H₀)⁻¹ * A₀) ((a • A₀ - H₀)⁻¹ * H₀) ∧
      Commute (drazinInverse ((a • A₀ - H₀)⁻¹ * A₀)) ((a • A₀ - H₀)⁻¹ * H₀) ∧
      (a • A₀ - H₀) * ((a • A₀ - H₀)⁻¹ * A₀) = A₀ ∧
      (a • A₀ - H₀) * ((a • A₀ - H₀)⁻¹ * H₀) = H₀ := by
  let u := Matrix.nonsingInvUnit (a • A₀ - H₀) hT
  have hu_val : (u : Matrix n n R) = a • A₀ - H₀ := rfl
  have hu_inv : (↑u⁻¹ : Matrix n n R) = (a • A₀ - H₀)⁻¹ :=
    Units.inv_eq_of_mul_eq_one_right (Matrix.mul_nonsing_inv _ hT)
  simpa only [hu_val, hu_inv] using
    GeneralizedInverse.pencil_left_precondition u a A₀ H₀ rfl

/-! ### Block-Diagonal Core–Nilpotent Drazin Formula -/

private lemma pow_drazinIndex_eq_zero_of_isNilpotent {S : Type*} [Semiring S] {a : S}
    (ha : IsNilpotent a) : a ^ drazinIndex a = 0 := by
  have hd := ha.isDrazinInvertible.isDrazinInverseOf_drazinInverse
  rw [drazinInverse_of_isNilpotent ha] at hd
  simpa using hd.pow_mul_self.symm

section BlockDiagonalDrazin

variable {S m n : Type*} [Semiring S] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Block-diagonal core–nilpotent Drazin inverse relation**: for a unit $u \in M_m(S)^\times$
and nilpotent $N \in M_n(S)$ with $N^k = 0$, `fromBlocks (↑u⁻¹) 0 0 0` is an index-$k$ Drazin
inverse of `fromBlocks (u : Matrix m m S) 0 0 N`. -/
theorem isDrazinInverseOf_fromBlocks_zero_offDiag (u : (Matrix m m S)ˣ)
    {N : Matrix n n S} {k : ℕ} (hN : N ^ k = 0) :
    IsDrazinInverseOf (fromBlocks (u : Matrix m m S) 0 0 N)
      (fromBlocks (↑u⁻¹ : Matrix m m S) 0 0 0) k := by
  have hAX : fromBlocks (u : Matrix m m S) 0 0 N * fromBlocks (↑u⁻¹ : Matrix m m S) 0 0 0 =
      fromBlocks 1 0 0 0 := by
    rw [fromBlocks_multiply]
    simp [Units.mul_inv]
  have hXA : fromBlocks (↑u⁻¹ : Matrix m m S) 0 0 0 * fromBlocks (u : Matrix m m S) 0 0 N =
      fromBlocks 1 0 0 0 := by
    rw [fromBlocks_multiply]
    simp [Units.inv_mul]
  refine isDrazinInverseOf_iff.mpr ⟨hAX.trans hXA.symm, ?_, ?_⟩
  · rw [hXA, fromBlocks_multiply]
    simp
  · rw [mul_assoc, hXA, fromBlocks_diagonal_pow, hN, fromBlocks_multiply]
    simp

/-- A block-diagonal matrix `fromBlocks R 0 0 N` with `IsUnit R` and `IsNilpotent N` is Drazin
invertible over any semiring $S$. -/
theorem isDrazinInvertible_fromBlocks_zero_offDiag {R : Matrix m m S} {N : Matrix n n S}
    (hR : IsUnit R) (hN : IsNilpotent N) : IsDrazinInvertible (fromBlocks R 0 0 N) := by
  rcases hR with ⟨u, rfl⟩
  rcases hN with ⟨k, hk⟩
  exact ⟨_, k, isDrazinInverseOf_fromBlocks_zero_offDiag u hk⟩

/-- **Block-diagonal core–nilpotent Drazin formula**: over any semiring $S$, if `IsUnit R` and
`IsNilpotent N`, then `drazinInverse (fromBlocks R 0 0 N) = fromBlocks (↑hR.unit⁻¹) 0 0 0`. -/
theorem drazinInverse_fromBlocks_zero_offDiag {R : Matrix m m S} {N : Matrix n n S}
    (hR : IsUnit R) (hN : IsNilpotent N) :
    drazinInverse (fromBlocks R 0 0 N) = fromBlocks (↑hR.unit⁻¹ : Matrix m m S) 0 0 0 := by
  rcases hN with ⟨k, hk⟩
  have h := isDrazinInverseOf_fromBlocks_zero_offDiag hR.unit hk
  rw [hR.unit_spec] at h
  exact h.eq_drazinInverse.symm

/-- If `IsUnit R` and `N ^ k = 0`, then `drazinIndex (fromBlocks R 0 0 N) ≤ k`. -/
theorem drazinIndex_fromBlocks_zero_offDiag_le {R : Matrix m m S} {N : Matrix n n S} {k : ℕ}
    (hR : IsUnit R) (hN : N ^ k = 0) : drazinIndex (fromBlocks R 0 0 N) ≤ k := by
  rcases hR with ⟨u, rfl⟩
  exact (isDrazinInverseOf_fromBlocks_zero_offDiag u hN).drazinIndex_le

/-- Over any semiring $S$, if `IsUnit R` and `IsNilpotent N`, then
`drazinIndex (fromBlocks R 0 0 N) = drazinIndex N`. -/
theorem drazinIndex_fromBlocks_zero_offDiag {R : Matrix m m S} {N : Matrix n n S}
    (hR : IsUnit R) (hN : IsNilpotent N) :
    drazinIndex (fromBlocks R 0 0 N) = drazinIndex N := by
  refine le_antisymm ?_ ?_
  · exact drazinIndex_fromBlocks_zero_offDiag_le hR (pow_drazinIndex_eq_zero_of_isNilpotent hN)
  · have hbd := (isDrazinInvertible_fromBlocks_zero_offDiag hR hN).isDrazinInverseOf_drazinInverse
    rw [drazinInverse_fromBlocks_zero_offDiag hR hN] at hbd
    have hpow := hbd.pow_mul_self
    rw [fromBlocks_diagonal_pow, fromBlocks_multiply, fromBlocks_multiply] at hpow
    have h22 := congrArg toBlocks₂₂ hpow
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, toBlocks_fromBlocks₂₂] at h22
    exact (IsDrazinInverseOf.zero_of_pow_eq_zero h22.symm).drazinIndex_le

end BlockDiagonalDrazin

/-- Over any ring $S$, the Drazin spectral idempotent of a block-diagonal core–nilpotent matrix
`fromBlocks R 0 0 N` (`IsUnit R`, `IsNilpotent N`) equals `fromBlocks 0 0 0 1`. -/
theorem drazinSpectralIdempotent_fromBlocks_zero_offDiag {S m n : Type*} [Ring S]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {R : Matrix m m S} {N : Matrix n n S} (hR : IsUnit R) (hN : IsNilpotent N) :
    drazinSpectralIdempotent (fromBlocks R 0 0 N) =
      fromBlocks (0 : Matrix m m S) 0 0 (1 : Matrix n n S) := by
  rw [drazinSpectralIdempotent_def, drazinInverse_fromBlocks_zero_offDiag hR hN,
    fromBlocks_multiply]
  have h11 : R * (↑hR.unit⁻¹ : Matrix m m S) = 1 := hR.mul_val_inv
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, h11]
  rw [← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp

section BlockDiagonalSimilarity

variable {S m n p : Type*} [CommRing S] [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

/-- Similarity by an invertible matrix `T` preserves Drazin invertibility of
`fromBlocks R 0 0 N`. -/
theorem isDrazinInvertible_conj_fromBlocks_zero_offDiag
    {T : Matrix (m ⊕ n) (m ⊕ n) S} (hT : IsUnit T.det)
    {R : Matrix m m S} {N : Matrix n n S} (hR : IsUnit R) (hN : IsNilpotent N) :
    IsDrazinInvertible (T * fromBlocks R 0 0 N * T⁻¹) :=
  (Matrix.isDrazinInvertible_conj hT _).mpr (isDrazinInvertible_fromBlocks_zero_offDiag hR hN)

/-- **Similarity form of the block-diagonal core–nilpotent Drazin formula**: over a commutative
ring $S$, if $\det(T) \in S^\times$, `IsUnit R`, and `IsNilpotent N`, then
`drazinInverse (T * fromBlocks R 0 0 N * T⁻¹) = T * fromBlocks (↑hR.unit⁻¹) 0 0 0 * T⁻¹`. -/
theorem drazinInverse_conj_fromBlocks_zero_offDiag
    {T : Matrix (m ⊕ n) (m ⊕ n) S} (hT : IsUnit T.det)
    {R : Matrix m m S} {N : Matrix n n S} (hR : IsUnit R) (hN : IsNilpotent N) :
    drazinInverse (T * fromBlocks R 0 0 N * T⁻¹) =
      T * fromBlocks (↑hR.unit⁻¹ : Matrix m m S) 0 0 0 * T⁻¹ := by
  rw [Matrix.drazinInverse_conj hT, drazinInverse_fromBlocks_zero_offDiag hR hN]

/-- Equational similarity form of the block-diagonal core–nilpotent Drazin formula. -/
theorem drazinInverse_eq_conj_fromBlocks_zero_offDiag
    {X T : Matrix (m ⊕ n) (m ⊕ n) S} (hT : IsUnit T.det)
    {R : Matrix m m S} {N : Matrix n n S} (hR : IsUnit R) (hN : IsNilpotent N)
    (hX : X = T * fromBlocks R 0 0 N * T⁻¹) :
    drazinInverse X = T * fromBlocks (↑hR.unit⁻¹ : Matrix m m S) 0 0 0 * T⁻¹ :=
  hX ▸ drazinInverse_conj_fromBlocks_zero_offDiag hT hR hN

/-- **Reindexed similarity form of the block-diagonal core–nilpotent Drazin formula**: for any
index bijection `e : m ⊕ n ≃ p`, similarity by `T` with `IsUnit T.det` maps `fromBlocks R 0 0 N`
reindexed along `e` compatibly through `drazinInverse`. -/
theorem drazinInverse_conj_reindex_fromBlocks_zero_offDiag (e : m ⊕ n ≃ p)
    {T : Matrix p p S} (hT : IsUnit T.det)
    {R : Matrix m m S} {N : Matrix n n S} (hR : IsUnit R) (hN : IsNilpotent N) :
    drazinInverse (T * (fromBlocks R 0 0 N).reindex e e * T⁻¹) =
      T * (fromBlocks (↑hR.unit⁻¹ : Matrix m m S) 0 0 0).reindex e e * T⁻¹ := by
  rw [Matrix.drazinInverse_conj hT, Matrix.drazinInverse_reindex,
    drazinInverse_fromBlocks_zero_offDiag hR hN]

/-- Equational reindexed similarity form of the block-diagonal core–nilpotent Drazin formula. -/
theorem drazinInverse_eq_conj_reindex_fromBlocks_zero_offDiag (e : m ⊕ n ≃ p)
    {X T : Matrix p p S} (hT : IsUnit T.det)
    {R : Matrix m m S} {N : Matrix n n S} (hR : IsUnit R) (hN : IsNilpotent N)
    (hX : X = T * (fromBlocks R 0 0 N).reindex e e * T⁻¹) :
    drazinInverse X = T * (fromBlocks (↑hR.unit⁻¹ : Matrix m m S) 0 0 0).reindex e e * T⁻¹ :=
  hX ▸ drazinInverse_conj_reindex_fromBlocks_zero_offDiag e hT hR hN

end BlockDiagonalSimilarity

/-! ### Nilpotent Sylvester Decoupling and Complex Ordered-Schur Core–Nilpotent Form -/

section SylvesterDecoupling

variable {S m n : Type*} [Ring S] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Finite Sylvester decoupling matrix
$Y = -\sum_{j=0}^{k-1} u^{-(j+1)} B N^j \in M_{m, n}(S)$ solving $u Y - Y N = -B$ whenever
$N^k = 0$. -/
@[expose] def nilpotentSylvesterElim (u : (Matrix m m S)ˣ) (B : Matrix m n S) (N : Matrix n n S)
    (k : ℕ) : Matrix m n S :=
  -(∑ j ∈ Finset.range k, (↑u⁻¹ : Matrix m m S) ^ (j + 1) * B * N ^ j)

/-- Definitional unfolding of `Matrix.nilpotentSylvesterElim`. -/
theorem nilpotentSylvesterElim_def (u : (Matrix m m S)ˣ) (B : Matrix m n S) (N : Matrix n n S)
    (k : ℕ) :
    nilpotentSylvesterElim u B N k =
      -(∑ j ∈ Finset.range k, (↑u⁻¹ : Matrix m m S) ^ (j + 1) * B * N ^ j) := by rfl

/-- At truncation index `0`, `nilpotentSylvesterElim` vanishes. -/
@[simp, grind =] theorem nilpotentSylvesterElim_zero_right (u : (Matrix m m S)ˣ)
    (B : Matrix m n S) (N : Matrix n n S) :
    nilpotentSylvesterElim u B N 0 = 0 := by
  simp [nilpotentSylvesterElim]

/-- When the coupling block $B = 0$, `nilpotentSylvesterElim` vanishes. -/
@[simp, grind =] theorem nilpotentSylvesterElim_zero_mid (u : (Matrix m m S)ˣ)
    (N : Matrix n n S) (k : ℕ) :
    nilpotentSylvesterElim u (0 : Matrix m n S) N k = 0 := by
  simp [nilpotentSylvesterElim]

/-- Step recurrence for `nilpotentSylvesterElim`. -/
theorem nilpotentSylvesterElim_succ (u : (Matrix m m S)ˣ) (B : Matrix m n S)
    (N : Matrix n n S) (k : ℕ) :
    nilpotentSylvesterElim u B N (k + 1) =
      nilpotentSylvesterElim u B N k - (↑u⁻¹ : Matrix m m S) ^ (k + 1) * B * N ^ k := by
  rw [nilpotentSylvesterElim_def, nilpotentSylvesterElim_def, Finset.sum_range_succ, neg_add,
    sub_eq_add_neg]

/-- **Nilpotent Sylvester equation**: if $N^k = 0$ and
$Y = \mathrm{nilpotentSylvesterElim}\ u\ B\ N\ k$, then $u Y - Y N = -B$. -/
theorem mul_nilpotentSylvesterElim_sub_mul (u : (Matrix m m S)ˣ) (B : Matrix m n S)
    {N : Matrix n n S} {k : ℕ} (hN : N ^ k = 0) :
    (u : Matrix m m S) * nilpotentSylvesterElim u B N k -
        nilpotentSylvesterElim u B N k * N = -B := by
  let f : ℕ → Matrix m n S := fun j ↦ (↑u⁻¹ : Matrix m m S) ^ j * B * N ^ j
  have h1 : (u : Matrix m m S) * (-nilpotentSylvesterElim u B N k) = ∑ j ∈ Finset.range k, f j := by
    rw [nilpotentSylvesterElim_def, neg_neg, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, pow_succ', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (u : Matrix m m S) (↑u⁻¹ : Matrix m m S), Units.mul_inv, Matrix.one_mul]
  have h2 : (-nilpotentSylvesterElim u B N k) * N = ∑ j ∈ Finset.range k, f (j + 1) := by
    rw [nilpotentSylvesterElim_def, neg_neg, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, pow_succ, Matrix.mul_assoc]
  have htel : (u : Matrix m m S) * (-nilpotentSylvesterElim u B N k) -
      (-nilpotentSylvesterElim u B N k) * N = B := by
    rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_range_sub' f k]
    simp only [f, pow_zero, Matrix.one_mul, Matrix.mul_one, hN, Matrix.mul_zero, sub_zero]
  calc (u : Matrix m m S) * nilpotentSylvesterElim u B N k -
        nilpotentSylvesterElim u B N k * N
      = -((u : Matrix m m S) * (-nilpotentSylvesterElim u B N k) -
          (-nilpotentSylvesterElim u B N k) * N) := by
          simp [Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg, add_comm]
    _ = -B := by rw [htel]

/-- **Sylvester block upper-triangular decoupling**: with
$Y = \mathrm{nilpotentSylvesterElim}\ u\ B\ N\ k$ ($N^k = 0$),
$S = \mathrm{fromBlocks}\ 1\ Y\ 0\ 1$ and $S' = \mathrm{fromBlocks}\ 1\ (-Y)\ 0\ 1$ are two-sided
inverses satisfying $S' \cdot \mathrm{fromBlocks}\ u\ B\ 0\ N \cdot S =
\mathrm{fromBlocks}\ u\ 0\ 0\ N$. -/
theorem fromBlocks_one_sylvester_conj (u : (Matrix m m S)ˣ) (B : Matrix m n S)
    {N : Matrix n n S} {k : ℕ} (hN : N ^ k = 0) :
    let Y := nilpotentSylvesterElim u B N k
    let S_mat := fromBlocks (1 : Matrix m m S) Y 0 (1 : Matrix n n S)
    let S_mat' := fromBlocks (1 : Matrix m m S) (-Y) 0 (1 : Matrix n n S)
    S_mat * S_mat' = 1 ∧ S_mat' * S_mat = 1 ∧
      S_mat' * fromBlocks (u : Matrix m m S) B 0 N * S_mat =
        fromBlocks (u : Matrix m m S) 0 0 N := by
  intro Y S_mat S_mat'
  have hSS' : S_mat * S_mat' = 1 := by
    simp only [S_mat, S_mat', fromBlocks_multiply, ← fromBlocks_one]
    simp
  have hS'S : S_mat' * S_mat = 1 := by
    simp only [S_mat, S_mat', fromBlocks_multiply, ← fromBlocks_one]
    simp
  have hsylv : (u : Matrix m m S) * Y - Y * N = -B :=
    mul_nilpotentSylvesterElim_sub_mul u B hN
  refine ⟨hSS', hS'S, ?_⟩
  simp only [S_mat, S_mat', fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul,
    add_zero, zero_add]
  congr 1
  calc (u : Matrix m m S) * Y + (B + -(Y * N))
      = ((u : Matrix m m S) * Y - Y * N) + B := by
          rw [sub_eq_add_neg, add_assoc, add_comm (-(Y * N)) B, ← add_assoc]
    _ = -B + B := by rw [hsylv]
    _ = 0 := neg_add_cancel B

private noncomputable def sylvesterUnit (u : (Matrix m m S)ˣ) (B : Matrix m n S)
    {N : Matrix n n S} {k : ℕ} (hN : N ^ k = 0) :
    (Matrix (m ⊕ n) (m ⊕ n) S)ˣ where
  val := fromBlocks (1 : Matrix m m S) (nilpotentSylvesterElim u B N k) 0 (1 : Matrix n n S)
  inv := fromBlocks (1 : Matrix m m S) (-nilpotentSylvesterElim u B N k) 0 (1 : Matrix n n S)
  val_inv := (fromBlocks_one_sylvester_conj u B hN).1
  inv_val := (fromBlocks_one_sylvester_conj u B hN).2.1

private theorem conj_sylvesterUnit (u : (Matrix m m S)ˣ) (B : Matrix m n S)
    {N : Matrix n n S} {k : ℕ} (hN : N ^ k = 0) :
    (sylvesterUnit u B hN : Matrix (m ⊕ n) (m ⊕ n) S) *
        fromBlocks (u : Matrix m m S) 0 0 N *
        (↑(sylvesterUnit u B hN)⁻¹ : Matrix (m ⊕ n) (m ⊕ n) S) =
      fromBlocks (u : Matrix m m S) B 0 N := by
  have hconj := (fromBlocks_one_sylvester_conj u B hN).2.2
  calc (sylvesterUnit u B hN : Matrix (m ⊕ n) (m ⊕ n) S) *
        fromBlocks (u : Matrix m m S) 0 0 N *
        (↑(sylvesterUnit u B hN)⁻¹ : Matrix (m ⊕ n) (m ⊕ n) S)
      = (sylvesterUnit u B hN : Matrix (m ⊕ n) (m ⊕ n) S) *
          ((↑(sylvesterUnit u B hN)⁻¹ : Matrix (m ⊕ n) (m ⊕ n) S) *
            fromBlocks (u : Matrix m m S) B 0 N *
            (sylvesterUnit u B hN : Matrix (m ⊕ n) (m ⊕ n) S)) *
          (↑(sylvesterUnit u B hN)⁻¹ : Matrix (m ⊕ n) (m ⊕ n) S) := by
          rw [← hconj]; rfl
    _ = ((sylvesterUnit u B hN : Matrix (m ⊕ n) (m ⊕ n) S) *
            (↑(sylvesterUnit u B hN)⁻¹ : Matrix (m ⊕ n) (m ⊕ n) S)) *
          fromBlocks (u : Matrix m m S) B 0 N *
          ((sylvesterUnit u B hN : Matrix (m ⊕ n) (m ⊕ n) S) *
            (↑(sylvesterUnit u B hN)⁻¹ : Matrix (m ⊕ n) (m ⊕ n) S)) := by
          simp only [Matrix.mul_assoc]
    _ = fromBlocks (u : Matrix m m S) B 0 N := by
          rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

/-- Index-$k$ Drazin inverse relation for a block upper-triangular matrix `fromBlocks R B 0 N`
with `IsUnit R` and `N ^ k = 0`. -/
theorem isDrazinInverseOf_fromBlocks_zero₂₁ {R : Matrix m m S} (B : Matrix m n S)
    {N : Matrix n n S} {k : ℕ} (hR : IsUnit R) (hN : N ^ k = 0) :
    IsDrazinInverseOf (fromBlocks R B 0 N)
      (fromBlocks (↑hR.unit⁻¹ : Matrix m m S)
        (∑ j ∈ Finset.range k, (↑hR.unit⁻¹ : Matrix m m S) ^ (j + 2) * B * N ^ j) 0 0) k := by
  let u := hR.unit
  have hu : (u : Matrix m m S) = R := hR.unit_spec
  let s := sylvesterUnit u B hN
  have hdiag := isDrazinInverseOf_fromBlocks_zero_offDiag u hN
  let e := MulSemiringAction.toRingEquiv (ConjAct (Matrix (m ⊕ n) (m ⊕ n) S)ˣ)
    (Matrix (m ⊕ n) (m ⊕ n) S) (ConjAct.toConjAct s)
  have hmap := hdiag.map e
  have hblock : e (fromBlocks (u : Matrix m m S) 0 0 N) = fromBlocks R B 0 N := by
    change (s : Matrix (m ⊕ n) (m ⊕ n) S) * fromBlocks (u : Matrix m m S) 0 0 N *
        (↑s⁻¹ : Matrix (m ⊕ n) (m ⊕ n) S) = _
    rw [conj_sylvesterUnit u B hN, hu]
  have hinv_block : e (fromBlocks (↑u⁻¹ : Matrix m m S) 0 0 0) =
      fromBlocks (↑u⁻¹ : Matrix m m S)
        (∑ j ∈ Finset.range k, (↑u⁻¹ : Matrix m m S) ^ (j + 2) * B * N ^ j) 0 0 := by
    change fromBlocks (1 : Matrix m m S) (nilpotentSylvesterElim u B N k) 0 (1 : Matrix n n S) *
        fromBlocks (↑u⁻¹ : Matrix m m S) 0 0 0 *
        fromBlocks (1 : Matrix m m S) (-nilpotentSylvesterElim u B N k) 0 (1 : Matrix n n S) = _
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    congr 1
    rw [nilpotentSylvesterElim_def, neg_neg, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ']
  rw [hblock, hinv_block] at hmap
  exact hmap

/-- Any block upper-triangular matrix `fromBlocks R B 0 N` with `IsUnit R` and `N ^ k = 0` is
Drazin invertible over any ring $S$. -/
theorem isDrazinInvertible_fromBlocks_zero₂₁ {R : Matrix m m S} (B : Matrix m n S)
    {N : Matrix n n S} {k : ℕ} (hR : IsUnit R) (hN : N ^ k = 0) :
    IsDrazinInvertible (fromBlocks R B 0 N) :=
  ⟨_, k, isDrazinInverseOf_fromBlocks_zero₂₁ B hR hN⟩

/-- If `IsUnit R` and `N ^ k = 0`, then `drazinIndex (fromBlocks R B 0 N) ≤ k`. -/
theorem drazinIndex_fromBlocks_zero₂₁_le {R : Matrix m m S} (B : Matrix m n S)
    {N : Matrix n n S} {k : ℕ} (hR : IsUnit R) (hN : N ^ k = 0) :
    drazinIndex (fromBlocks R B 0 N) ≤ k :=
  (isDrazinInverseOf_fromBlocks_zero₂₁ B hR hN).drazinIndex_le

/-- **Closed-form block upper-triangular Drazin inverse**: over any ring $S$, if `IsUnit R` and
$N^k = 0$, then
`(fromBlocks R B 0 N)^d = fromBlocks (↑hR.unit⁻¹) (∑ j < k, (↑hR.unit⁻¹)^(j+2) * B * N^j) 0 0`. -/
theorem drazinInverse_fromBlocks_zero₂₁ {R : Matrix m m S} (B : Matrix m n S)
    {N : Matrix n n S} {k : ℕ} (hR : IsUnit R) (hN : N ^ k = 0) :
    drazinInverse (fromBlocks R B 0 N) =
      fromBlocks (↑hR.unit⁻¹ : Matrix m m S)
        (∑ j ∈ Finset.range k, (↑hR.unit⁻¹ : Matrix m m S) ^ (j + 2) * B * N ^ j) 0 0 :=
  (isDrazinInverseOf_fromBlocks_zero₂₁ B hR hN).eq_drazinInverse.symm

/-- Over any ring $S$, if `IsUnit R` and `IsNilpotent N`, then
`drazinIndex (fromBlocks R B 0 N) = drazinIndex N`. -/
theorem drazinIndex_fromBlocks_zero₂₁ {R : Matrix m m S} (B : Matrix m n S)
    {N : Matrix n n S} (hR : IsUnit R) (hN : IsNilpotent N) :
    drazinIndex (fromBlocks R B 0 N) = drazinIndex N := by
  rcases hN with ⟨k, hk⟩
  have hNnil : IsNilpotent N := ⟨k, hk⟩
  refine le_antisymm ?_ ?_
  · exact drazinIndex_fromBlocks_zero₂₁_le B hR (pow_drazinIndex_eq_zero_of_isNilpotent hNnil)
  · have hinv := isDrazinInvertible_fromBlocks_zero₂₁ B hR hk
    have hbd := hinv.isDrazinInverseOf_drazinInverse
    rw [drazinInverse_fromBlocks_zero₂₁ B hR hk] at hbd
    have hpow := hbd.pow_mul_self
    rw [fromBlocks_zero₂₁_pow, fromBlocks_multiply, fromBlocks_multiply] at hpow
    have h22 := congrArg toBlocks₂₂ hpow
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, toBlocks_fromBlocks₂₂] at h22
    exact (IsDrazinInverseOf.zero_of_pow_eq_zero h22.symm).drazinIndex_le

/-- Sylvester-elimination form of `Matrix.drazinInverse_fromBlocks_zero₂₁`. -/
theorem drazinInverse_fromBlocks_zero₂₁_eq_sylvesterElim {R : Matrix m m S} (B : Matrix m n S)
    {N : Matrix n n S} {k : ℕ} (hR : IsUnit R) (hN : N ^ k = 0) :
    drazinInverse (fromBlocks R B 0 N) =
      fromBlocks (↑hR.unit⁻¹ : Matrix m m S)
        (-((↑hR.unit⁻¹ : Matrix m m S) * nilpotentSylvesterElim hR.unit B N k)) 0 0 := by
  rw [drazinInverse_fromBlocks_zero₂₁ B hR hN]
  congr 1
  rw [nilpotentSylvesterElim_def, Matrix.mul_neg, neg_neg, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ']

/-- Spectral idempotent of a block upper-triangular matrix `fromBlocks R B 0 N` with `IsUnit R`
and $N^k = 0$. -/
theorem drazinSpectralIdempotent_fromBlocks_zero₂₁ {R : Matrix m m S} (B : Matrix m n S)
    {N : Matrix n n S} {k : ℕ} (hR : IsUnit R) (hN : N ^ k = 0) :
    drazinSpectralIdempotent (fromBlocks R B 0 N) =
      fromBlocks (0 : Matrix m m S) (nilpotentSylvesterElim hR.unit B N k) 0
        (1 : Matrix n n S) := by
  rw [drazinSpectralIdempotent_def, drazinInverse_fromBlocks_zero₂₁_eq_sylvesterElim B hR hN,
    fromBlocks_multiply]
  have h11 : R * (↑hR.unit⁻¹ : Matrix m m S) = 1 := hR.mul_val_inv
  have hmul : R * -((↑hR.unit⁻¹ : Matrix m m S) * nilpotentSylvesterElim hR.unit B N k) =
      -nilpotentSylvesterElim hR.unit B N k := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, h11, Matrix.one_mul]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, hmul, h11]
  rw [← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp

end SylvesterDecoupling

/-- Over any commutative ring $R$, the upper unitriangular block matrix `fromBlocks 1 Y 0 1` has
determinant $1$, hence unit determinant. -/
theorem isUnit_det_fromBlocks_one {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Y : Matrix m n R) :
    IsUnit (fromBlocks (1 : Matrix m m R) Y 0 (1 : Matrix n n R)).det := by
  rw [det_fromBlocks_zero₂₁, det_one, det_one, one_mul]
  exact isUnit_one

section ComplexOrderedSchurCoreNilpotent

private lemma mem_iff_val_lt_card_of_downward {d : ℕ} (s : Finset (Fin d))
    (hs : ∀ i j : Fin d, j ∈ s → i ≤ j → i ∈ s) (i : Fin d) :
    i ∈ s ↔ i.val < s.card := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ s := fun j hj ↦ hs j i hi (Finset.mem_Iic.mp hj)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    exact hcard
  · intro hlt
    by_contra hi
    have hsub : s ⊆ Finset.Iio i := by
      intro j hj
      refine Finset.mem_Iio.mpr (lt_of_not_ge fun hij ↦ hi (hs i j hj hij))
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega

/-- **Complex ordered-Schur core–nilpotent decomposition**: every complex square matrix
$X \in M_d(\mathbb{C})$ is similar via an invertible matrix $T$ (`IsUnit T.det`) to a reindexed
block-diagonal matrix `(fromBlocks R 0 0 N).reindex e e`
(`r ≤ d`, `e : Fin r ⊕ Fin (d - r) ≃ Fin d`),
where $R \in M_r(\mathbb{C})$ is upper triangular and invertible (`IsUnit R`) and
$N \in M_{d - r}(\mathbb{C})$ is strictly upper triangular (`N.IsUpperTriangular`, `∀ i, N i i = 0`,
`IsNilpotent N`); consequently,
`drazinInverse X = T * (fromBlocks (↑hR.unit⁻¹) 0 0 0).reindex e e * T⁻¹`. -/
theorem exists_coreNilpotent_schur_complex {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    ∃ (r : ℕ), r ≤ d ∧
      ∃ (e : Fin r ⊕ Fin (d - r) ≃ Fin d)
        (R : Matrix (Fin r) (Fin r) ℂ) (hR : IsUnit R)
        (N : Matrix (Fin (d - r)) (Fin (d - r)) ℂ)
        (T : Matrix (Fin d) (Fin d) ℂ),
        R.IsUpperTriangular ∧
        N.IsUpperTriangular ∧
        (∀ i : Fin (d - r), N i i = 0) ∧
        _root_.IsNilpotent N ∧
        IsUnit T.det ∧
        X = T * (fromBlocks R 0 0 N).reindex e e * T⁻¹ ∧
        drazinInverse X =
          T * (fromBlocks (↑hR.unit⁻¹ : Matrix (Fin r) (Fin r) ℂ) 0 0 0).reindex e e * T⁻¹ := by
  classical
  -- Step 1: Ordered Schur decomposition placing nonzero eigenvalues first.
  obtain ⟨U, hU, htri, hord⟩ :=
    exists_mem_unitaryGroup_isUpperTriangular_of_pred (IsAlgClosed.splits X.charpoly)
      (fun z : ℂ ↦ z ≠ 0)
  let M : Matrix (Fin d) (Fin d) ℂ := star U * X * U
  have hM_tri : M.IsUpperTriangular := htri
  -- Step 2: Partition the index set into invertible core `R` and strictly upper-triangular `N`.
  let s : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ M i i ≠ 0)
  have hs_down : ∀ i j : Fin d, j ∈ s → i ≤ j → i ∈ s := by
    intro i j hj hij
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ i, fun hi0 ↦ ?_⟩
    have hji : j < i := hord i j hj.2 (not_not.mpr hi0)
    exact (lt_of_le_of_lt hij hji).false
  let r : ℕ := s.card
  have hr : r ≤ d := (Finset.card_le_univ s).trans_eq (Fintype.card_fin d)
  have hmem : ∀ i : Fin d, M i i ≠ 0 ↔ i.val < r := fun i ↦ by
    simpa [s, Finset.mem_filter] using mem_iff_val_lt_card_of_downward s hs_down i
  let e : Fin r ⊕ Fin (d - r) ≃ Fin d := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  have he_inl_val : ∀ i : Fin r, (e (Sum.inl i)).val = i.val := fun i ↦ by
    simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd]
  have he_inr_val : ∀ j : Fin (d - r), (e (Sum.inr j)).val = r + j.val := fun j ↦ by
    simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd]
  have he_inl_mono : StrictMono (e ∘ Sum.inl) := fun i₁ i₂ hij ↦ by
    simp only [Function.comp_apply, Fin.lt_def, he_inl_val]
    exact hij
  have he_inr_mono : StrictMono (e ∘ Sum.inr) := fun j₁ j₂ hij ↦ by
    simp only [Function.comp_apply, Fin.lt_def, he_inr_val]
    omega
  let M' : Matrix (Fin r ⊕ Fin (d - r)) (Fin r ⊕ Fin (d - r)) ℂ := M.reindex e.symm e.symm
  let R : Matrix (Fin r) (Fin r) ℂ := M'.toBlocks₁₁
  let B : Matrix (Fin r) (Fin (d - r)) ℂ := M'.toBlocks₁₂
  let N : Matrix (Fin (d - r)) (Fin (d - r)) ℂ := M'.toBlocks₂₂
  have hR_tri : R.IsUpperTriangular := by
    intro i₁ i₂ hlt
    exact hM_tri (he_inl_mono hlt)
  have hR_diag : ∀ i : Fin r, R i i ≠ 0 := fun i ↦ by
    change M (e (Sum.inl i)) (e (Sum.inl i)) ≠ 0
    rw [hmem, he_inl_val]
    exact i.isLt
  have hR_det : IsUnit R.det := by
    rw [det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    exact hR_diag i
  have hR : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr hR_det
  have hN_tri : N.IsUpperTriangular := by
    intro j₁ j₂ hlt
    exact hM_tri (he_inr_mono hlt)
  have hN_diag : ∀ j : Fin (d - r), N j j = 0 := fun j ↦ by
    change M (e (Sum.inr j)) (e (Sum.inr j)) = 0
    by_contra hne
    have hlt := (hmem _).mp hne
    rw [he_inr_val] at hlt
    omega
  have hN_pow : N ^ (d - r) = 0 := by
    simpa only [Fintype.card_fin] using
      pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero hN_tri hN_diag
  have hN_nil : _root_.IsNilpotent N := ⟨d - r, hN_pow⟩
  have hM'_21 : M'.toBlocks₂₁ = 0 := by
    ext j i
    change M (e (Sum.inr j)) (e (Sum.inl i)) = 0
    apply hM_tri
    change (e (Sum.inl i)).val < (e (Sum.inr j)).val
    rw [he_inl_val, he_inr_val]
    omega
  have hM'_eq : M' = fromBlocks R B 0 N := by
    rw [← M'.fromBlocks_toBlocks, hM'_21]
  have hM_eq : M = (fromBlocks R B 0 N).reindex e e := by
    rw [← hM'_eq]
    ext a b
    simp [M']
  -- Step 3: Sylvester decoupling via an upper-unitriangular unit conjugation.
  let uR := hR.unit
  have huR : (uR : Matrix (Fin r) (Fin r) ℂ) = R := hR.unit_spec
  let sUnit := sylvesterUnit uR B hN_pow
  let S_fin : Matrix (Fin d) (Fin d) ℂ :=
    (sUnit : Matrix (Fin r ⊕ Fin (d - r)) (Fin r ⊕ Fin (d - r)) ℂ).reindex e e
  let S'_fin : Matrix (Fin d) (Fin d) ℂ :=
    (↑sUnit⁻¹ : Matrix (Fin r ⊕ Fin (d - r)) (Fin r ⊕ Fin (d - r)) ℂ).reindex e e
  have hSS'_fin : S_fin * S'_fin = 1 := by
    change (Matrix.reindexRingEquiv ℂ e) (sUnit : _) *
        (Matrix.reindexRingEquiv ℂ e) (↑sUnit⁻¹ : _) = 1
    rw [← map_mul, Units.mul_inv, map_one]
  have hS_conj : S_fin * (fromBlocks R 0 0 N).reindex e e * S'_fin = M := by
    rw [hM_eq]
    simp only [S_fin, S'_fin, ← huR]
    change (Matrix.reindexRingEquiv ℂ e) (sUnit : _) *
        (Matrix.reindexRingEquiv ℂ e) (fromBlocks (uR : _) 0 0 N) *
        (Matrix.reindexRingEquiv ℂ e) (↑sUnit⁻¹ : _) =
      (Matrix.reindexRingEquiv ℂ e) (fromBlocks (uR : _) B 0 N)
    rw [← map_mul, ← map_mul, conj_sylvesterUnit uR B hN_pow]
  -- Step 4: Assemble similarity matrix `T = U * S_fin` and apply block-diagonal Drazin formula.
  let T : Matrix (Fin d) (Fin d) ℂ := U * S_fin
  have hU_mul_star : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hT_right_inv : T * (S'_fin * star U) = 1 := by
    calc (U * S_fin) * (S'_fin * star U)
        = U * (S_fin * S'_fin) * star U := by simp only [Matrix.mul_assoc]
      _ = U * 1 * star U := by rw [hSS'_fin]
      _ = 1 := by rw [Matrix.mul_one, hU_mul_star]
  have hT_inv : T⁻¹ = S'_fin * star U := Matrix.inv_eq_right_inv hT_right_inv
  have hT_det : IsUnit T.det := by
    have hdet1 : T.det * (S'_fin * star U).det = 1 := by
      rw [← det_mul, hT_right_inv, det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet1)
  have hX_eq : X = T * (fromBlocks R 0 0 N).reindex e e * T⁻¹ := by
    rw [hT_inv]
    calc X = (U * star U) * X * (U * star U) := by rw [hU_mul_star, Matrix.one_mul, Matrix.mul_one]
      _ = U * M * star U := by simp only [M, Matrix.mul_assoc]
      _ = U * (S_fin * (fromBlocks R 0 0 N).reindex e e * S'_fin) * star U := by rw [hS_conj]
      _ = (U * S_fin) * (fromBlocks R 0 0 N).reindex e e * (S'_fin * star U) := by
          simp only [Matrix.mul_assoc]
  refine ⟨r, hr, e, R, hR, N, T, hR_tri, hN_tri, hN_diag, hN_nil, hT_det, hX_eq, ?_⟩
  exact drazinInverse_eq_conj_reindex_fromBlocks_zero_offDiag e hT_det hR hN_nil hX_eq

end ComplexOrderedSchurCoreNilpotent

/-! ### Concrete `Fin 3` Verification and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Off-diagonal coupling block $B = [1, 0] \in M_{1, 2}(\mathbb{C})$ for the non-normal
upper-triangular $3 \times 3$ witness. -/
@[expose] def blockSchurWitnessB : Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional unfolding of `Matrix.blockSchurWitnessB`. -/
theorem blockSchurWitnessB_def :
    blockSchurWitnessB = Matrix.of fun _ j ↦ if j = 0 then (1 : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `Matrix.blockSchurWitnessB`. -/
@[simp] theorem blockSchurWitnessB_apply (i : Fin 1) (j : Fin 2) :
    blockSchurWitnessB i j = if j = 0 then 1 else 0 := by rfl

/-- Nontrivial $2 \times 2$ nilpotent block $\begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ over
$\mathbb{C}$. -/
@[expose] def blockSchurWitnessN : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional unfolding of `Matrix.blockSchurWitnessN`. -/
theorem blockSchurWitnessN_def :
    blockSchurWitnessN = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `Matrix.blockSchurWitnessN`. -/
@[simp] theorem blockSchurWitnessN_apply (i j : Fin 2) :
    blockSchurWitnessN i j = if i = 0 ∧ j = 1 then 1 else 0 := by rfl

/-- Non-normal upper-triangular block matrix `fromBlocks 1 blockSchurWitnessB 0 blockSchurWitnessN`
on `Fin 1 ⊕ Fin 2`. -/
@[expose] def blockSchurWitnessBlock : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℂ :=
  fromBlocks 1 blockSchurWitnessB 0 blockSchurWitnessN

/-- Definitional unfolding of `Matrix.blockSchurWitnessBlock`. -/
theorem blockSchurWitnessBlock_def :
    blockSchurWitnessBlock = fromBlocks 1 blockSchurWitnessB 0 blockSchurWitnessN := by rfl

/-- Reindexing `Matrix.blockSchurWitnessBlock` to `Matrix (Fin 3) (Fin 3) ℂ`. -/
@[expose] def blockSchurWitness : Matrix (Fin 3) (Fin 3) ℂ :=
  blockSchurWitnessBlock.reindex finSumFinEquiv finSumFinEquiv

/-- Definitional unfolding of `Matrix.blockSchurWitness`. -/
theorem blockSchurWitness_def :
    blockSchurWitness = blockSchurWitnessBlock.reindex finSumFinEquiv finSumFinEquiv := by rfl

/-- The off-diagonal coupling block `blockSchurWitnessB` is nonzero. -/
theorem blockSchurWitnessB_ne_zero : blockSchurWitnessB ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

/-- The nilpotent $2 \times 2$ block `blockSchurWitnessN` is nonzero. -/
theorem blockSchurWitnessN_ne_zero : blockSchurWitnessN ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp at h01

/-- The nilpotent $2 \times 2$ block `blockSchurWitnessN` satisfies $N^2 = 0$. -/
@[simp] theorem blockSchurWitnessN_sq : blockSchurWitnessN ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma finSumFinEquiv12_symm_0 :
    (finSumFinEquiv (m := 1) (n := 2)).symm 0 = Sum.inl 0 := by rfl

private lemma finSumFinEquiv12_symm_1 :
    (finSumFinEquiv (m := 1) (n := 2)).symm 1 = Sum.inr 0 := by rfl

private lemma finSumFinEquiv12_symm_2 :
    (finSumFinEquiv (m := 1) (n := 2)).symm 2 = Sum.inr 1 := by rfl

/-- `blockSchurWitness` is upper triangular in `Matrix (Fin 3) (Fin 3) ℂ`. -/
theorem isUpperTriangular_blockSchurWitness : blockSchurWitness.IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact absurd hij (by decide)
    | simp [blockSchurWitness_def, blockSchurWitnessBlock_def,
        finSumFinEquiv12_symm_0, finSumFinEquiv12_symm_1, finSumFinEquiv12_symm_2]

/-- `blockSchurWitness` is non-normal (`¬ IsStarNormal blockSchurWitness`). -/
theorem not_isStarNormal_blockSchurWitness : ¬ IsStarNormal blockSchurWitness := by
  intro h
  have hcomm : blockSchurWitnessᴴ * blockSchurWitness = blockSchurWitness * blockSchurWitnessᴴ := by
    simpa [star_eq_conjTranspose] using star_comm_self' blockSchurWitness
  have h00 := congrFun (congrFun hcomm 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply] at h00
  simp [blockSchurWitness_def, blockSchurWitnessBlock_def,
    finSumFinEquiv12_symm_0, finSumFinEquiv12_symm_1, finSumFinEquiv12_symm_2] at h00

/-- Exact Drazin inverse of `blockSchurWitnessBlock` via
`Matrix.drazinInverse_fromBlocks_zero₂₁`. -/
theorem drazinInverse_blockSchurWitnessBlock :
    drazinInverse blockSchurWitnessBlock =
      fromBlocks 1 (Matrix.of fun _ _ ↦ (1 : ℂ)) 0 0 := by
  rw [blockSchurWitnessBlock_def,
    drazinInverse_fromBlocks_zero₂₁ blockSchurWitnessB isUnit_one blockSchurWitnessN_sq]
  have hunit : (isUnit_one (M := Matrix (Fin 1) (Fin 1) ℂ)).unit = 1 :=
    Units.ext rfl
  simp only [hunit, inv_one, Units.val_one, one_pow, Matrix.one_mul, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, Matrix.mul_one, pow_one]
  congr 1
  ext i j
  fin_cases i
  fin_cases j <;> simp [Matrix.mul_apply]

/-- Exact Drazin inverse of `blockSchurWitness : Matrix (Fin 3) (Fin 3) ℂ`. -/
theorem drazinInverse_blockSchurWitness :
    drazinInverse blockSchurWitness = Matrix.of fun i _ : Fin 3 ↦ if i = 0 then 1 else 0 := by
  rw [blockSchurWitness_def, Matrix.drazinInverse_reindex, drazinInverse_blockSchurWitnessBlock]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [finSumFinEquiv12_symm_0, finSumFinEquiv12_symm_1, finSumFinEquiv12_symm_2]

/-- `blockSchurWitnessBlock` has exact Drazin index $2$. -/
theorem drazinIndex_blockSchurWitnessBlock : drazinIndex blockSchurWitnessBlock = 2 := by
  refine le_antisymm
    (by
      rw [blockSchurWitnessBlock_def]
      exact drazinIndex_fromBlocks_zero₂₁_le blockSchurWitnessB isUnit_one blockSchurWitnessN_sq)
    ?_
  by_contra! hlt
  have hinv := isDrazinInvertible_fromBlocks_zero₂₁ blockSchurWitnessB isUnit_one
    blockSchurWitnessN_sq
  rw [← blockSchurWitnessBlock_def] at hinv
  have h1 := hinv.isDrazinInverseOf_drazinInverse.mono (Nat.lt_succ_iff.mp hlt)
  have hpow := h1.pow_mul_self
  rw [pow_one, drazinInverse_blockSchurWitnessBlock, blockSchurWitnessBlock_def,
    fromBlocks_multiply, fromBlocks_multiply] at hpow
  have h22 := congrFun (congrFun (congrArg toBlocks₂₂ hpow) 0) 1
  simp at h22

/-- `blockSchurWitness` has exact Drazin index $2$. -/
theorem drazinIndex_blockSchurWitness : drazinIndex blockSchurWitness = 2 := by
  rw [blockSchurWitness_def, Matrix.drazinIndex_reindex]
  exact drazinIndex_blockSchurWitnessBlock

/-- Singular $2 \times 2$ diagonal idempotent $\mathrm{diag}(1, 0)$ used for the sharpness
witness. -/
@[expose] def singularCoreWitnessR : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `Matrix.singularCoreWitnessR`. -/
theorem singularCoreWitnessR_def :
    singularCoreWitnessR = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `Matrix.singularCoreWitnessR`. -/
@[simp] theorem singularCoreWitnessR_apply (i j : Fin 2) :
    singularCoreWitnessR i j = if i = 0 ∧ j = 0 then 1 else 0 := by rfl

/-- Off-diagonal coupling block $\begin{bmatrix} 0 \\ 1 \end{bmatrix}$ pairing the zero mode of
`singularCoreWitnessR` with the $1 \times 1$ zero block. -/
@[expose] def singularCoreWitnessB : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Definitional unfolding of `Matrix.singularCoreWitnessB`. -/
theorem singularCoreWitnessB_def :
    singularCoreWitnessB = Matrix.of fun i _ ↦ if i = 1 then (1 : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `Matrix.singularCoreWitnessB`. -/
@[simp] theorem singularCoreWitnessB_apply (i : Fin 2) (j : Fin 1) :
    singularCoreWitnessB i j = if i = 1 then 1 else 0 := by rfl

/-- Singular-core block-diagonal matrix `fromBlocks singularCoreWitnessR 0 0 0` on
`Fin 2 ⊕ Fin 1`. -/
@[expose] def singularCoreBlockDiag : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
  fromBlocks singularCoreWitnessR 0 0 0

/-- Definitional unfolding of `Matrix.singularCoreBlockDiag`. -/
theorem singularCoreBlockDiag_def :
    singularCoreBlockDiag = fromBlocks singularCoreWitnessR 0 0 0 := by rfl

/-- Singular-core block upper-triangular matrix `fromBlocks singularCoreWitnessR
singularCoreWitnessB 0 0` on `Fin 2 ⊕ Fin 1`. -/
@[expose] def singularCoreUpperTri : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
  fromBlocks singularCoreWitnessR singularCoreWitnessB 0 0

/-- Definitional unfolding of `Matrix.singularCoreUpperTri`. -/
theorem singularCoreUpperTri_def :
    singularCoreUpperTri = fromBlocks singularCoreWitnessR singularCoreWitnessB 0 0 := by rfl

/-- Reindexing `Matrix.singularCoreBlockDiag` to `Matrix (Fin 3) (Fin 3) ℂ`. -/
@[expose] def singularCoreDiagThree : Matrix (Fin 3) (Fin 3) ℂ :=
  singularCoreBlockDiag.reindex finSumFinEquiv finSumFinEquiv

/-- Definitional unfolding of `Matrix.singularCoreDiagThree`. -/
theorem singularCoreDiagThree_def :
    singularCoreDiagThree = singularCoreBlockDiag.reindex finSumFinEquiv finSumFinEquiv := by rfl

/-- Reindexing `Matrix.singularCoreUpperTri` to `Matrix (Fin 3) (Fin 3) ℂ`. -/
@[expose] def singularCoreUpperThree : Matrix (Fin 3) (Fin 3) ℂ :=
  singularCoreUpperTri.reindex finSumFinEquiv finSumFinEquiv

/-- Definitional unfolding of `Matrix.singularCoreUpperThree`. -/
theorem singularCoreUpperThree_def :
    singularCoreUpperThree = singularCoreUpperTri.reindex finSumFinEquiv finSumFinEquiv := by rfl

/-- `singularCoreWitnessR` is singular (not a unit) and satisfies `singularCoreWitnessR⁻¹ = 0`. -/
theorem not_isUnit_singularCoreWitnessR :
    ¬ IsUnit singularCoreWitnessR ∧ singularCoreWitnessR⁻¹ = 0 := by
  have hdet : singularCoreWitnessR.det = 0 := by
    rw [Matrix.det_fin_two]
    simp
  have hnu : ¬ IsUnit singularCoreWitnessR := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  have hinv : singularCoreWitnessR⁻¹ = 0 := by
    rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]
  exact ⟨hnu, hinv⟩

/-- `singularCoreBlockDiag` is idempotent, so its Drazin inverse is itself. -/
theorem drazinInverse_singularCoreBlockDiag :
    drazinInverse singularCoreBlockDiag = fromBlocks singularCoreWitnessR 0 0 0 := by
  have hidem : IsIdempotentElem singularCoreBlockDiag := by
    rw [IsIdempotentElem, singularCoreBlockDiag_def, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  simpa [singularCoreBlockDiag_def] using hidem.drazinInverse_eq_self

/-- Sharpness on `Fin 2 ⊕ Fin 1`: because `singularCoreWitnessR` is singular,
`drazinInverse singularCoreBlockDiag ≠ fromBlocks singularCoreWitnessR⁻¹ 0 0 0`. -/
theorem drazinInverse_singularCoreBlockDiag_ne_inv :
    drazinInverse singularCoreBlockDiag ≠ fromBlocks singularCoreWitnessR⁻¹ 0 0 0 := by
  rw [drazinInverse_singularCoreBlockDiag, not_isUnit_singularCoreWitnessR.2, fromBlocks_zero]
  intro h
  have h00 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
  simp at h00

/-- Sharpness for the spectral idempotent: `drazinSpectralIdempotent singularCoreBlockDiag ≠
fromBlocks 0 0 0 1` when the core block is singular. -/
theorem drazinSpectralIdempotent_singularCoreBlockDiag_ne :
    drazinSpectralIdempotent singularCoreBlockDiag ≠ fromBlocks 0 0 0 1 := by
  rw [drazinSpectralIdempotent_def, drazinInverse_singularCoreBlockDiag, singularCoreBlockDiag_def]
  intro h
  have h11 := congrFun (congrFun h (Sum.inl 1)) (Sum.inl 1)
  simp [Matrix.mul_apply] at h11

/-- Sharpness on `Fin 3` for the block-diagonal formula when `R` is singular. -/
theorem drazinInverse_singularCoreDiagThree_ne_inv :
    drazinInverse singularCoreDiagThree ≠
      (fromBlocks singularCoreWitnessR⁻¹ (0 : Matrix (Fin 2) (Fin 1) ℂ)
        (0 : Matrix (Fin 1) (Fin 2) ℂ) (0 : Matrix (Fin 1) (Fin 1) ℂ)).reindex
        finSumFinEquiv finSumFinEquiv := by
  rw [singularCoreDiagThree_def, Matrix.drazinInverse_reindex]
  intro h
  exact drazinInverse_singularCoreBlockDiag_ne_inv ((Matrix.reindex _ _).injective h)

private lemma singularCoreWitnessR_mul_self :
    singularCoreWitnessR * singularCoreWitnessR = singularCoreWitnessR := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma singularCoreWitnessR_mul_B :
    singularCoreWitnessR * singularCoreWitnessB = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma singularCoreUpperTri_mul_diag :
    singularCoreUpperTri * fromBlocks singularCoreWitnessR 0 0 0 =
      fromBlocks singularCoreWitnessR 0 0 0 := by
  rw [singularCoreUpperTri_def, fromBlocks_multiply]
  simp [singularCoreWitnessR_mul_self]

private lemma diag_mul_singularCoreUpperTri :
    fromBlocks singularCoreWitnessR 0 0 0 * singularCoreUpperTri =
      fromBlocks singularCoreWitnessR 0 0 0 := by
  rw [singularCoreUpperTri_def, fromBlocks_multiply]
  simp [singularCoreWitnessR_mul_self, singularCoreWitnessR_mul_B]

private lemma isDrazinInverseOf_singularCoreUpperTri :
    IsDrazinInverseOf singularCoreUpperTri (fromBlocks singularCoreWitnessR 0 0 0) 2 := by
  refine isDrazinInverseOf_iff.mpr
    ⟨singularCoreUpperTri_mul_diag.trans diag_mul_singularCoreUpperTri.symm, ?_, ?_⟩
  · rw [diag_mul_singularCoreUpperTri, fromBlocks_multiply]
    simp [singularCoreWitnessR_mul_self]
  · rw [sq, Matrix.mul_assoc, diag_mul_singularCoreUpperTri, Matrix.mul_assoc,
      singularCoreUpperTri_mul_diag, singularCoreUpperTri_mul_diag, singularCoreUpperTri_def,
      fromBlocks_multiply]
    simp [singularCoreWitnessR_mul_self, singularCoreWitnessR_mul_B]

/-- Sharpness on `Fin 3` for the block upper-triangular formula when `R` is singular:
`drazinInverse singularCoreUpperThree` disagrees with the `R⁻¹` block formula. -/
theorem drazinInverse_singularCoreUpperThree_ne_inv :
    drazinInverse singularCoreUpperThree ≠
      (fromBlocks singularCoreWitnessR⁻¹
        (singularCoreWitnessR⁻¹ ^ 2 * singularCoreWitnessB) 0
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).reindex finSumFinEquiv finSumFinEquiv := by
  rw [singularCoreUpperThree_def, Matrix.drazinInverse_reindex,
    ← isDrazinInverseOf_singularCoreUpperTri.eq_drazinInverse, not_isUnit_singularCoreWitnessR.2]
  intro h
  have h00 := congrFun (congrFun ((Matrix.reindex _ _).injective h) (Sum.inl 0)) (Sum.inl 0)
  simp at h00

/-- Sharpness of the Drazin index bound when `R` is singular: even though the bottom-right block
$N = 0$ satisfies $N^1 = 0$, `singularCoreUpperThree` has Drazin index $2 > 1$. -/
theorem drazinIndex_singularCoreUpperThree : drazinIndex singularCoreUpperThree = 2 := by
  have hx := isDrazinInverseOf_singularCoreUpperTri
  rw [singularCoreUpperThree_def, Matrix.drazinIndex_reindex]
  refine le_antisymm hx.drazinIndex_le ?_
  by_contra! hlt
  have hinv : IsDrazinInvertible singularCoreUpperTri := ⟨_, 2, hx⟩
  have h1 := hinv.isDrazinInverseOf_drazinInverse.mono (Nat.lt_succ_iff.mp hlt)
  have hpow := h1.pow_mul_self
  rw [pow_one, ← hx.eq_drazinInverse, mul_assoc, diag_mul_singularCoreUpperTri,
    singularCoreUpperTri_mul_diag] at hpow
  have h12 := congrFun (congrFun hpow (Sum.inl 1)) (Sum.inr 0)
  simp [singularCoreUpperTri_def] at h12

end ConcreteWitnesses

end Matrix
