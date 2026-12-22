module

public import PaperLib.InformationTheory.Coding.LCD
public import PaperLib.InformationTheory.Coding.SingletonDefect
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned

/-!
# Hulls of Linear Codes, One-Dimensional Hulls, Almost MDS Codes, and Systematic Hull Criteria

This module develops the Euclidean hull of linear codes, one-dimensional hull codes, Almost
Maximum Distance Separable (`IsAlmostMDS`) codes, spectral and characteristic-polynomial hull
criteria for systematic generator matrices `[I | P]`, and concrete quinary witnesses:

1. **Euclidean hull (`Submodule.hull`)**: over any commutative semiring `R` and finite coordinate
   type `ι`, `Submodule.hull C = C ⊓ euclideanDual C` measures the intersection of a code with
   its Euclidean dual, interpolating between LCD codes (`hull C = ⊥`) and self-orthogonal codes
   (`hull C = C`), with self-duality equivalence `hull C = C ∧ hull C = euclideanDual C` and
   duality invariance `hull (euclideanDual C) = hull C` over any field.
2. **One-dimensional hull codes (`Submodule.IsOneDimHull`)**: over any field `K` and finite
   coordinate type `ι`, `Submodule.IsOneDimHull C` asserts `Module.finrank K (hull C) = 1`,
   equipped with Euclidean-duality invariance, boundary non-membership (`⊥` and `⊤`),
   disjointness from `Submodule.IsLCD`, and permutation-equivalence and reindexing invariance.
3. **Almost MDS codes (`Submodule.IsAlmostMDS`)**: compatibility alias and lemmas factored onto
   `InformationTheory.IsAlmostMDS` from `PaperLib.InformationTheory.Coding.SingletonDefect`,
   asserting `C ≠ ⊥` and `Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι`,
   with exact minimum distance, incompatibility with `IsMDS`, and equivalence/reindexing invariance.
4. **Systematic generator matrix hull criteria**: for `G = Matrix.fromCols (1 : Matrix κ κ F) P`
   with `P : Matrix κ τ F`, the code `G.generatedBy` has dimension `Fintype.card κ`, Gram matrix
   `G * Gᵀ = 1 + P * Pᵀ`, hull linearly equivalent to `LinearMap.ker (1 + P * Pᵀ).mulVecLin`,
   and hull dimension equal to the geometric multiplicity of `-1` as an eigenvalue of `P * Pᵀ`.
   Consequently `G.generatedBy` is LCD if and only if `1 + P * Pᵀ` is a unit, has nonzero
   determinant, or `-1` is not an eigenvalue of `P * Pᵀ` (over `F` or any extension field `K`),
   and `G.generatedBy` has a one-dimensional hull whenever `-1` has algebraic multiplicity `1`
   in `(P * Pᵀ).charpoly` (over `F` or any extension field `K`), with explicit eigenvector-basis
   specializations.
5. **Concrete witnesses over `ZMod 5`**: a `[4, 2, 2]_5` systematic code that is both
   one-dimensional hull and Almost MDS (together with its `Fin 4` reindexing), alongside `[4, 2]_5`
   LCD/MDS (zero-dimensional hull) and self-dual (two-dimensional hull) negative witnesses.

## Main declarations

* `Submodule.hull`, `Submodule.hull_def`, `Submodule.mem_hull_iff`, `Submodule.hull_le_left`,
  `Submodule.hull_le_right`, `Submodule.isSelfOrthogonal_hull`, `Submodule.hull_bot`,
  `Submodule.hull_top`, `Submodule.hull_euclideanDual`, `Submodule.isLCD_iff_hull_eq_bot`,
  `Submodule.isSelfOrthogonal_iff_hull_eq_left`,
  `Submodule.isSelfDual_iff_hull_eq_and_hull_eq_euclideanDual`: Euclidean hull of a submodule and
  its lattice and duality characterizations.
* `Submodule.IsOneDimHull`, `Submodule.isOneDimHull_def`,
  `Submodule.isOneDimHull_euclideanDual_iff`, `Submodule.IsOneDimHull.euclideanDual`,
  `Submodule.not_isOneDimHull_bot`, `Submodule.not_isOneDimHull_top`,
  `Submodule.IsOneDimHull.not_isLCD`, `Submodule.IsOneDimHull.ne_bot`,
  `Submodule.IsOneDimHull.ne_top`, `TauCeti.IsPermutationEquivalent.hull`,
  `Submodule.hull_reindex`, `TauCeti.IsPermutationEquivalent.isOneDimHull_iff`,
  `Submodule.isOneDimHull_reindex_iff`:
  one-dimensional hull codes and permutation/reindexing invariance.
* `Submodule.IsAlmostMDS`, `Submodule.isAlmostMDS_def`, `Submodule.isAlmostMDS_iff_of_ne_bot`,
  `Submodule.not_isAlmostMDS_bot`, `Submodule.not_isAlmostMDS_top`,
  `Submodule.IsAlmostMDS.ne_bot`, `Submodule.IsAlmostMDS.ne_top`,
  `Submodule.IsAlmostMDS.finrank_add_hammingMinDist`, `Submodule.IsAlmostMDS.hammingMinDist_eq`,
  `Submodule.IsAlmostMDS.not_isMDS`, `TauCeti.IsMonomialEquivalent.isAlmostMDS_iff`,
  `TauCeti.IsPermutationEquivalent.isAlmostMDS_iff`, `Submodule.isAlmostMDS_reindex_iff`:
  Almost MDS linear codes and equivalence invariance.
* `Matrix.finrank_generatedBy_one_fromCols`, `Matrix.one_fromCols_mul_transpose`,
  `Matrix.vecMul_one_fromCols_mem_hull_iff`,
  `Matrix.kerOneAddMulTransposeLinearEquivHull`,
  `Matrix.coe_kerOneAddMulTransposeLinearEquivHull_apply`,
  `Matrix.finrank_hull_generatedBy_one_fromCols`, `Matrix.eigenspace_mul_transpose_neg_one`,
  `Matrix.finrank_hull_generatedBy_one_fromCols_eq_finrank_eigenspace`,
  `Matrix.generatedBy_one_fromCols_isLCD_iff_isUnit`,
  `Matrix.generatedBy_one_fromCols_isLCD_iff_det_ne_zero`,
  `Matrix.generatedBy_one_fromCols_isLCD_iff_not_hasEigenvalue`,
  `Matrix.generatedBy_one_fromCols_isLCD_iff_not_hasEigenvalue_map`,
  `Matrix.generatedBy_one_fromCols_isOneDimHull_of_rootMultiplicity_charpoly_eq_one`,
  `Matrix.generatedBy_one_fromCols_isOneDimHull_of_rootMultiplicity_charpoly_map_eq_one`:
  systematic generator matrix hull isomorphism, LCD equivalences, and algebraic-multiplicity
  criteria for one-dimensional hulls.
* `Matrix.charpoly_eq_prod_of_linearIndependent_mulVec`,
  `Matrix.generatedBy_one_fromCols_isLCD_of_eigenvector_basis`,
  `Matrix.generatedBy_one_fromCols_isOneDimHull_of_eigenvector_basis`: characteristic polynomial
  factorization and LCD / one-dimensional hull criteria for diagonalizable `P * Pᵀ`.
* `Coding.SmallHull.oneDimHullParityZModFive`, `Coding.SmallHull.lcdParityZModFive`,
  `Coding.SmallHull.selfDualParityZModFive`, `Coding.SmallHull.oneDimHullCodeZModFive`,
  `Coding.SmallHull.lcdCodeZModFive`, `Coding.SmallHull.selfDualCodeZModFive`,
  `Coding.SmallHull.isOneDimHull_oneDimHullCodeZModFive`,
  `Coding.SmallHull.isOneDimHull_reindex_oneDimHullCodeZModFive`,
  `Coding.SmallHull.isAlmostMDS_oneDimHullCodeZModFive`,
  `Coding.SmallHull.not_isOneDimHull_lcdCodeZModFive`,
  `Coding.SmallHull.isMDS_lcdCodeZModFive`,
  `Coding.SmallHull.not_isOneDimHull_selfDualCodeZModFive`: concrete quinary positive and negative
  witnesses.

## References

* Liqin Qian, Xiwang Cao, Wei Lu, Patrick Sole, *A new method for constructing linear codes with
  small hulls*, arXiv:2103.10874 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

/-! ### Euclidean hull and one-dimensional hull codes -/

namespace Submodule

section CommSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- The *Euclidean hull* of a submodule `C ≤ (ι → R)` is its intersection `C ⊓ euclideanDual C`
with its Euclidean dual. -/
@[expose] def hull (C : Submodule R (ι → R)) : Submodule R (ι → R) :=
  C ⊓ euclideanDual C

/-- Definitional characterization of `Submodule.hull` as `C ⊓ euclideanDual C`. -/
theorem hull_def (C : Submodule R (ι → R)) :
    hull C = C ⊓ euclideanDual C :=
  rfl

/-- Membership in `Submodule.hull C` is simultaneous membership in `C` and `euclideanDual C`. -/
@[simp, grind =]
theorem mem_hull_iff {C : Submodule R (ι → R)} {x : ι → R} :
    x ∈ hull C ↔ x ∈ C ∧ x ∈ euclideanDual C :=
  Iff.rfl

/-- The Euclidean hull of `C` is a subcode of `C`. -/
theorem hull_le_left (C : Submodule R (ι → R)) : hull C ≤ C :=
  inf_le_left

/-- The Euclidean hull of `C` is contained in `euclideanDual C`. -/
theorem hull_le_right (C : Submodule R (ι → R)) : hull C ≤ euclideanDual C :=
  inf_le_right

/-- The Euclidean hull of any submodule is self-orthogonal. -/
theorem isSelfOrthogonal_hull (C : Submodule R (ι → R)) :
    IsSelfOrthogonal (hull C) :=
  isSelfOrthogonal_iff_le.mpr ((hull_le_right C).trans (euclideanDual_antitone (hull_le_left C)))

/-- The Euclidean hull of the zero submodule is `⊥`. -/
@[simp]
theorem hull_bot : hull (⊥ : Submodule R (ι → R)) = ⊥ := by
  rw [hull_def, bot_inf_eq]

/-- The Euclidean hull of the ambient word space is `⊥`. -/
@[simp]
theorem hull_top : hull (⊤ : Submodule R (ι → R)) = ⊥ := by
  rw [hull_def, euclideanDual_top_eq_bot, inf_bot_eq]

/-- A submodule is LCD if and only if its Euclidean hull is `⊥`. -/
theorem isLCD_iff_hull_eq_bot {C : Submodule R (ι → R)} :
    IsLCD C ↔ hull C = ⊥ :=
  isLCD_iff_inf_eq_bot

/-- A submodule is self-orthogonal if and only if its Euclidean hull equals itself. -/
theorem isSelfOrthogonal_iff_hull_eq_left {C : Submodule R (ι → R)} :
    IsSelfOrthogonal C ↔ hull C = C := by
  rw [isSelfOrthogonal_iff_le, hull_def, inf_eq_left]

/-- A submodule is self-dual if and only if its Euclidean hull equals both itself and its
Euclidean dual. -/
theorem isSelfDual_iff_hull_eq_and_hull_eq_euclideanDual {C : Submodule R (ι → R)} :
    IsSelfDual C ↔ hull C = C ∧ hull C = euclideanDual C := by
  rw [isSelfDual_iff, hull_def]
  constructor
  · intro h
    rw [← h, inf_idem]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact h1.symm.trans h2

end CommSemiring

section Field

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Over a field, the Euclidean dual of `C` has the same Euclidean hull as `C`. -/
@[simp]
theorem hull_euclideanDual (C : Submodule K (ι → K)) :
    hull (euclideanDual C) = hull C := by
  rw [hull_def, hull_def, euclideanDual_euclideanDual, inf_comm]

/-- A linear code `C ≤ (ι → K)` over a field has a *one-dimensional hull* when
`Module.finrank K (hull C) = 1`. -/
@[expose] def IsOneDimHull (C : Submodule K (ι → K)) : Prop :=
  Module.finrank K (hull C) = 1

/-- Definitional characterization of `Submodule.IsOneDimHull`. -/
theorem isOneDimHull_def {C : Submodule K (ι → K)} :
    IsOneDimHull C ↔ Module.finrank K (hull C) = 1 :=
  Iff.rfl

/-- Over a field, `euclideanDual C` has a one-dimensional hull if and only if `C` does. -/
@[simp]
theorem isOneDimHull_euclideanDual_iff {C : Submodule K (ι → K)} :
    IsOneDimHull (euclideanDual C) ↔ IsOneDimHull C := by
  rw [isOneDimHull_def, isOneDimHull_def, hull_euclideanDual]

/-- Over a field, the Euclidean dual of a code with a one-dimensional hull also has a
one-dimensional hull. -/
theorem IsOneDimHull.euclideanDual {C : Submodule K (ι → K)} (hC : IsOneDimHull C) :
    IsOneDimHull (euclideanDual C) :=
  isOneDimHull_euclideanDual_iff.mpr hC

/-- The zero code does not have a one-dimensional hull. -/
@[simp]
theorem not_isOneDimHull_bot : ¬ IsOneDimHull (⊥ : Submodule K (ι → K)) := by
  rw [isOneDimHull_def, hull_bot, finrank_bot]
  exact zero_ne_one

/-- The ambient word space does not have a one-dimensional hull. -/
@[simp]
theorem not_isOneDimHull_top : ¬ IsOneDimHull (⊤ : Submodule K (ι → K)) := by
  rw [isOneDimHull_def, hull_top, finrank_bot]
  exact zero_ne_one

/-- A code with a one-dimensional hull cannot be LCD. -/
theorem IsOneDimHull.not_isLCD {C : Submodule K (ι → K)} (hC : IsOneDimHull C) :
    ¬ IsLCD C := by
  intro hLCD
  rw [isLCD_iff_hull_eq_bot] at hLCD
  rw [isOneDimHull_def, hLCD, finrank_bot] at hC
  exact zero_ne_one hC

/-- Every code with a one-dimensional hull is nonzero. -/
theorem IsOneDimHull.ne_bot {C : Submodule K (ι → K)} (hC : IsOneDimHull C) : C ≠ ⊥ := by
  rintro rfl
  exact not_isOneDimHull_bot hC

/-- Every code with a one-dimensional hull is proper. -/
theorem IsOneDimHull.ne_top {C : Submodule K (ι → K)} (hC : IsOneDimHull C) : C ≠ ⊤ := by
  rintro rfl
  exact not_isOneDimHull_top hC

end Field

end Submodule

/-! ### Permutation invariance of hulls and Almost MDS linear codes -/

namespace TauCeti.IsPermutationEquivalent

section HullEquivalence

variable {R K ι κ : Type*}

/-- Permutation-equivalent submodules have permutation-equivalent Euclidean hulls. -/
theorem hull [CommSemiring R] [Fintype ι] [Fintype κ]
    {C : Submodule R (ι → R)} {D : Submodule R (κ → R)} (h : IsPermutationEquivalent C D) :
    IsPermutationEquivalent C.hull D.hull := by
  obtain ⟨e, rfl⟩ := isPermutationEquivalent_iff.mp h
  refine isPermutationEquivalent_iff.mpr ⟨e, ?_⟩
  have hdual := euclideanDual_map_monomialEquiv (1 : ι → Rˣ) e C
  rw [inv_one, monomialEquiv_one] at hdual
  rw [Submodule.hull_def, Submodule.hull_def, hdual,
    ← Submodule.map_inf _ (LinearEquiv.funCongrLeft R R e.symm).injective]

/-- Permutation equivalence preserves the one-dimensional hull property. -/
theorem isOneDimHull_iff [Field K] [Fintype ι] [Fintype κ]
    {C : LinearCode K ι} {D : LinearCode K κ} (h : IsPermutationEquivalent C D) :
    C.IsOneDimHull ↔ D.IsOneDimHull := by
  rw [Submodule.isOneDimHull_def, Submodule.isOneDimHull_def, h.hull.finrank_eq]

end HullEquivalence

end TauCeti.IsPermutationEquivalent

namespace Submodule

section HullReindex

variable {F K ι κ : Type*}

/-- Reindexing coordinates commutes with taking the Euclidean hull. -/
@[simp]
theorem hull_reindex [Field F] [Fintype ι] [Fintype κ] (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) :
    (TauCeti.reindex C e).hull = TauCeti.reindex C.hull e := by
  rw [Submodule.hull_def, TauCeti.euclideanDual_reindex, ← TauCeti.reindex_inf,
    ← Submodule.hull_def]

/-- Reindexing coordinates preserves the one-dimensional hull property. -/
@[simp]
theorem isOneDimHull_reindex_iff [Field K] [Fintype ι] [Fintype κ]
    (C : TauCeti.LinearCode K ι) (e : κ ≃ ι) :
    (TauCeti.reindex C e).IsOneDimHull ↔ C.IsOneDimHull :=
  (TauCeti.isPermutationEquivalent_reindex C e).isOneDimHull_iff

end HullReindex

section AlmostMDS

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- A linear code `C ≤ ι → F` is *Almost Maximum Distance Separable* (*Almost MDS*) if it is
nonzero (`C ≠ ⊥`) and has Singleton defect `1`:
`Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι`.
This is a compatibility alias for `InformationTheory.IsAlmostMDS`. -/
abbrev IsAlmostMDS (C : TauCeti.LinearCode F ι) : Prop :=
  _root_.InformationTheory.IsAlmostMDS C

/-- Defining conjunction for `Submodule.IsAlmostMDS`. -/
theorem isAlmostMDS_def (C : TauCeti.LinearCode F ι) :
    IsAlmostMDS C ↔
      C ≠ ⊥ ∧ Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι :=
  _root_.InformationTheory.isAlmostMDS_iff

/-- For a nonzero linear code `C`, `IsAlmostMDS C` holds if and only if
`Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι`. -/
theorem isAlmostMDS_iff_of_ne_bot {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    IsAlmostMDS C ↔ Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι :=
  _root_.InformationTheory.isAlmostMDS_iff_of_ne_bot hC

/-- The zero code is never Almost MDS. -/
theorem not_isAlmostMDS_bot : ¬ IsAlmostMDS (⊥ : TauCeti.LinearCode F ι) :=
  _root_.InformationTheory.not_isAlmostMDS_bot

/-- The ambient word space is never Almost MDS. -/
theorem not_isAlmostMDS_top : ¬ IsAlmostMDS (⊤ : TauCeti.LinearCode F ι) :=
  _root_.InformationTheory.not_isAlmostMDS_top

/-- Every Almost MDS code is nonzero. -/
theorem IsAlmostMDS.ne_bot {C : TauCeti.LinearCode F ι} (h : IsAlmostMDS C) : C ≠ ⊥ :=
  _root_.InformationTheory.IsAlmostMDS.ne_bot h

/-- Every Almost MDS code is a proper subcode of the ambient space. -/
theorem IsAlmostMDS.ne_top {C : TauCeti.LinearCode F ι} (h : IsAlmostMDS C) : C ≠ ⊤ :=
  _root_.InformationTheory.IsAlmostMDS.ne_top h

/-- Every Almost MDS code satisfies `Module.finrank F C + d = Fintype.card ι`. -/
theorem IsAlmostMDS.finrank_add_hammingMinDist {C : TauCeti.LinearCode F ι}
    (h : IsAlmostMDS C) :
    Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι :=
  _root_.InformationTheory.IsAlmostMDS.finrank_add_hammingMinDist h

/-- Exact minimum distance formula `n - k` for an Almost MDS code. -/
theorem IsAlmostMDS.hammingMinDist_eq {C : TauCeti.LinearCode F ι} (h : IsAlmostMDS C) :
    (C : Set (ι → F)).hammingMinDist = Fintype.card ι - Module.finrank F C :=
  _root_.InformationTheory.IsAlmostMDS.hammingMinDist_eq h

/-- An Almost MDS code is never MDS. -/
theorem IsAlmostMDS.not_isMDS {C : TauCeti.LinearCode F ι} (h : IsAlmostMDS C) :
    ¬ TauCeti.IsMDS C :=
  _root_.InformationTheory.IsAlmostMDS.not_isMDS h

end AlmostMDS

end Submodule

namespace TauCeti.IsMonomialEquivalent

/-- Monomial equivalence preserves the `Submodule.IsAlmostMDS` property. -/
theorem isAlmostMDS_iff {F ι κ : Type*} [Field F] [DecidableEq F] [Fintype ι] [Fintype κ]
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) :
    C.IsAlmostMDS ↔ D.IsAlmostMDS :=
  _root_.InformationTheory.isAlmostMDS_iff_of_isMonomialEquivalent h

end TauCeti.IsMonomialEquivalent

namespace TauCeti.IsPermutationEquivalent

/-- Permutation equivalence preserves the `Submodule.IsAlmostMDS` property. -/
theorem isAlmostMDS_iff {F ι κ : Type*} [Field F] [DecidableEq F] [Fintype ι] [Fintype κ]
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsPermutationEquivalent C D) :
    C.IsAlmostMDS ↔ D.IsAlmostMDS :=
  _root_.InformationTheory.isAlmostMDS_iff_of_isPermutationEquivalent h

end TauCeti.IsPermutationEquivalent

namespace Submodule

/-- Reindexing coordinates preserves `Submodule.IsAlmostMDS`. -/
theorem isAlmostMDS_reindex_iff {F ι κ : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype κ] (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) :
    (TauCeti.reindex C e).IsAlmostMDS ↔ C.IsAlmostMDS :=
  _root_.InformationTheory.isAlmostMDS_reindex_iff C e

end Submodule

/-! ### Systematic generator matrices and spectral hull criteria -/

namespace Matrix

open Polynomial TauCeti

section SystematicGram

variable {R F κ τ : Type*} [Fintype κ] [DecidableEq κ]

/-- The linear code generated by a systematic matrix `Matrix.fromCols (1 : Matrix κ κ F) P` has
dimension `Fintype.card κ`. -/
theorem finrank_generatedBy_one_fromCols [Field F] (P : Matrix κ τ F) :
    Module.finrank F (fromCols (1 : Matrix κ κ F) P).generatedBy = Fintype.card κ := by
  rw [generatedBy_eq_span_rows, finrank_span_eq_card (linearIndependent_row_one_fromCols P)]

variable [Fintype τ]

/-- Gram matrix identity for a systematic matrix `G = [I | P]`: `G * Gᵀ = 1 + P * Pᵀ`. -/
theorem one_fromCols_mul_transpose [Semiring R] (P : Matrix κ τ R) :
    fromCols (1 : Matrix κ κ R) P * (fromCols (1 : Matrix κ κ R) P)ᵀ = 1 + P * Pᵀ := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

variable [Field F]

/-- Membership of a systematic codeword `a ᵥ* [I | P]` in the Euclidean hull is equivalent to
`(1 + P * Pᵀ) *ᵥ a = 0`. -/
theorem vecMul_one_fromCols_mem_hull_iff (P : Matrix κ τ F) (a : κ → F) :
    a ᵥ* fromCols (1 : Matrix κ κ F) P ∈ (fromCols (1 : Matrix κ κ F) P).generatedBy.hull ↔
      (1 + P * Pᵀ) *ᵥ a = 0 := by
  let G := fromCols (1 : Matrix κ κ F) P
  rw [Submodule.mem_hull_iff, and_iff_right (mem_generatedBy_iff.mpr ⟨a, rfl⟩),
    ← checkedBy_eq_euclideanDual_generatedBy, mem_checkedBy_iff, ← mulVec_transpose G a,
    mulVec_mulVec, one_fromCols_mul_transpose]

/-- Explicit `F`-linear equivalence identifying `LinearMap.ker (1 + P * Pᵀ).mulVecLin` with the
Euclidean hull of `(Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy` via message encoding
`a ↦ a ᵥ* [I | P]`. -/
@[expose] noncomputable def kerOneAddMulTransposeLinearEquivHull (P : Matrix κ τ F) :
    LinearMap.ker (1 + P * Pᵀ).mulVecLin ≃ₗ[F]
      (fromCols (1 : Matrix κ κ F) P).generatedBy.hull where
  toFun a := ⟨a.val ᵥ* fromCols (1 : Matrix κ κ F) P,
    (vecMul_one_fromCols_mem_hull_iff P a.val).mpr ((LinearMap.mem_ker.mp a.property))⟩
  invFun x :=
    let G := fromCols (1 : Matrix κ κ F) P
    let enc :=
      (isGeneratorMatrix_generatedBy G).encodingEquiv (linearIndependent_row_one_fromCols P)
    ⟨enc.symm ⟨x.val, x.property.1⟩, by
      rw [LinearMap.mem_ker, mulVecLin_apply, ← vecMul_one_fromCols_mem_hull_iff P]
      have hmul : enc.symm ⟨x.val, x.property.1⟩ ᵥ* G = x.val :=
        LinearCode.IsGeneratorMatrix.vecMul_encodingEquiv_symm_apply _ _ ⟨x.val, x.property.1⟩
      rw [hmul]
      exact x.property⟩
  left_inv a := by
    let G := fromCols (1 : Matrix κ κ F) P
    let enc :=
      (isGeneratorMatrix_generatedBy G).encodingEquiv (linearIndependent_row_one_fromCols P)
    have hcoe : (⟨a.val ᵥ* G, mem_generatedBy_iff.mpr ⟨a.val, rfl⟩⟩ : G.generatedBy) = enc a.val :=
      Subtype.ext (LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply _ _ a.val).symm
    exact Subtype.ext ((congrArg enc.symm hcoe).trans (enc.symm_apply_apply a.val))
  right_inv x := by
    let G := fromCols (1 : Matrix κ κ F) P
    let enc :=
      (isGeneratorMatrix_generatedBy G).encodingEquiv (linearIndependent_row_one_fromCols P)
    exact Subtype.ext
      (LinearCode.IsGeneratorMatrix.vecMul_encodingEquiv_symm_apply _ _ ⟨x.val, x.property.1⟩)
  map_add' a b := Subtype.ext (add_vecMul _ _ _)
  map_smul' c a := Subtype.ext (smul_vecMul _ _ _)

/-- Evaluation of `Matrix.kerOneAddMulTransposeLinearEquivHull` as right multiplication by
`[I | P]`. -/
@[simp]
theorem coe_kerOneAddMulTransposeLinearEquivHull_apply (P : Matrix κ τ F)
    (a : LinearMap.ker (1 + P * Pᵀ).mulVecLin) :
    (kerOneAddMulTransposeLinearEquivHull P a : κ ⊕ τ → F) =
      (a : κ → F) ᵥ* fromCols (1 : Matrix κ κ F) P :=
  rfl

/-- The Euclidean hull of `(Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy` has dimension equal
to `Module.finrank F (LinearMap.ker (1 + P * Pᵀ).mulVecLin)`. -/
theorem finrank_hull_generatedBy_one_fromCols (P : Matrix κ τ F) :
    Module.finrank F (fromCols (1 : Matrix κ κ F) P).generatedBy.hull =
      Module.finrank F (LinearMap.ker (1 + P * Pᵀ).mulVecLin) :=
  (kerOneAddMulTransposeLinearEquivHull P).finrank_eq.symm

/-- The `(-1)`-eigenspace of `(P * Pᵀ).toLin'` coincides with
`LinearMap.ker (1 + P * Pᵀ).mulVecLin`. -/
theorem eigenspace_mul_transpose_neg_one (P : Matrix κ τ F) :
    Module.End.eigenspace (P * Pᵀ).toLin' (-1) =
      LinearMap.ker (1 + P * Pᵀ).mulVecLin := by
  ext v
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, toLin'_apply', mulVecLin_apply,
    mulVecLin_apply, neg_one_smul, add_mulVec, one_mulVec, eq_neg_iff_add_eq_zero, add_comm]

/-- The dimension of the Euclidean hull of `(Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy`
equals the geometric multiplicity of `-1` as an eigenvalue of `(P * Pᵀ).toLin'`. -/
theorem finrank_hull_generatedBy_one_fromCols_eq_finrank_eigenspace (P : Matrix κ τ F) :
    Module.finrank F (fromCols (1 : Matrix κ κ F) P).generatedBy.hull =
      Module.finrank F (Module.End.eigenspace (P * Pᵀ).toLin' (-1)) := by
  rw [finrank_hull_generatedBy_one_fromCols, eigenspace_mul_transpose_neg_one]

/-- Systematic LCD criterion (unit form): `(Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy`
is LCD if and only if `1 + P * Pᵀ` is a unit in `Matrix κ κ F`. -/
theorem generatedBy_one_fromCols_isLCD_iff_isUnit (P : Matrix κ τ F) :
    (fromCols (1 : Matrix κ κ F) P).generatedBy.IsLCD ↔ IsUnit (1 + P * Pᵀ) := by
  rw [generatedBy_isLCD_iff_isUnit_mul_transpose (linearIndependent_row_one_fromCols P),
    one_fromCols_mul_transpose]

/-- Systematic LCD criterion (determinant form):
`(Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy` is LCD if and only if
`(1 + P * Pᵀ).det ≠ 0`. -/
theorem generatedBy_one_fromCols_isLCD_iff_det_ne_zero (P : Matrix κ τ F) :
    (fromCols (1 : Matrix κ κ F) P).generatedBy.IsLCD ↔ (1 + P * Pᵀ).det ≠ 0 := by
  rw [generatedBy_isLCD_iff_det_mul_transpose_ne_zero (linearIndependent_row_one_fromCols P),
    one_fromCols_mul_transpose]

/-- Systematic LCD criterion (eigenvalue form over `F`):
`(Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy` is LCD if and only if `-1` is not an
eigenvalue of `(P * Pᵀ).toLin'`. -/
theorem generatedBy_one_fromCols_isLCD_iff_not_hasEigenvalue (P : Matrix κ τ F) :
    (fromCols (1 : Matrix κ κ F) P).generatedBy.IsLCD ↔
      ¬ Module.End.HasEigenvalue (P * Pᵀ).toLin' (-1) := by
  rw [Submodule.isLCD_iff_hull_eq_bot, Module.End.hasEigenvalue_iff,
    eigenspace_mul_transpose_neg_one, ← Submodule.finrank_eq_zero,
    finrank_hull_generatedBy_one_fromCols, Submodule.finrank_eq_zero, not_not]

/-- Systematic LCD criterion (eigenvalue form over an arbitrary extension field `K` of `F`):
`(Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy` is LCD if and only if `-1` is not an
eigenvalue of `((P * Pᵀ).map (algebraMap F K)).toLin'`. -/
theorem generatedBy_one_fromCols_isLCD_iff_not_hasEigenvalue_map
    {K : Type*} [Field K] [Algebra F K] (P : Matrix κ τ F) :
    (fromCols (1 : Matrix κ κ F) P).generatedBy.IsLCD ↔
      ¬ Module.End.HasEigenvalue ((P * Pᵀ).map (algebraMap F K)).toLin' (-1) := by
  rw [generatedBy_one_fromCols_isLCD_iff_not_hasEigenvalue]
  refine not_congr ?_
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    toLin'_apply', toLin'_apply', charpoly_mulVecLin, charpoly_mulVecLin, charpoly_map,
    IsRoot.def, IsRoot.def, eval_map, ← map_one (algebraMap F K), ← map_neg (algebraMap F K),
    eval₂_hom, map_eq_zero_iff _ (algebraMap F K).injective]

/-- If `-1` has multiplicity `1` as a root of the characteristic polynomial of `P * Pᵀ` over `F`,
then `(Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy` has a one-dimensional hull. -/
theorem generatedBy_one_fromCols_isOneDimHull_of_rootMultiplicity_charpoly_eq_one
    (P : Matrix κ τ F) (hmult : (P * Pᵀ).charpoly.rootMultiplicity (-1) = 1) :
    (fromCols (1 : Matrix κ κ F) P).generatedBy.IsOneDimHull := by
  have hp0 : (P * Pᵀ).charpoly ≠ 0 := (charpoly_monic _).ne_zero
  have hroot : (P * Pᵀ).charpoly.IsRoot (-1) :=
    (rootMultiplicity_pos hp0).mp (by omega)
  have heig : Module.End.HasEigenvalue (P * Pᵀ).toLin' (-1) :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      (by rwa [toLin'_apply', charpoly_mulVecLin])
  have hnt : Nontrivial (Module.End.eigenspace (P * Pᵀ).toLin' (-1)) :=
    Submodule.nontrivial_iff_ne_bot.mpr ((Module.End.hasEigenvalue_iff).mp heig)
  have hpos : 0 < Module.finrank F (Module.End.eigenspace (P * Pᵀ).toLin' (-1)) :=
    Module.finrank_pos
  have hle : Module.finrank F (Module.End.eigenspace (P * Pᵀ).toLin' (-1)) ≤ 1 := by
    have hle' := LinearMap.finrank_eigenspace_le (P * Pᵀ).toLin' (-1)
    rw [toLin'_apply', charpoly_mulVecLin, hmult] at hle'
    exact hle'
  rw [Submodule.isOneDimHull_def, finrank_hull_generatedBy_one_fromCols_eq_finrank_eigenspace]
  omega

/-- If `-1` has multiplicity `1` as a root of the characteristic polynomial of
`(P * Pᵀ).map (algebraMap F K)` over an extension field `K` of `F`, then
`(Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy` has a one-dimensional hull. -/
theorem generatedBy_one_fromCols_isOneDimHull_of_rootMultiplicity_charpoly_map_eq_one
    {K : Type*} [Field K] [Algebra F K] (P : Matrix κ τ F)
    (hmult : ((P * Pᵀ).map (algebraMap F K)).charpoly.rootMultiplicity (-1) = 1) :
    (fromCols (1 : Matrix κ κ F) P).generatedBy.IsOneDimHull := by
  rw [charpoly_map, ← map_one (algebraMap F K), ← map_neg (algebraMap F K),
    ← eq_rootMultiplicity_map (algebraMap F K).injective] at hmult
  exact generatedBy_one_fromCols_isOneDimHull_of_rootMultiplicity_charpoly_eq_one P hmult

end SystematicGram

section Diagonalizable

/-- If `b : κ → (κ → K)` is a linearly independent family of eigenvectors of `M : Matrix κ κ K`
with eigenvalues `μ : κ → K`, then `M.charpoly = ∏ i : κ, (Polynomial.X - Polynomial.C (μ i))`. -/
theorem charpoly_eq_prod_of_linearIndependent_mulVec
    {K κ : Type*} [Field K] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ K) (b : κ → (κ → K)) (μ : κ → K)
    (hb : LinearIndependent K b) (heig : ∀ i, M *ᵥ (b i) = (μ i) • (b i)) :
    M.charpoly = ∏ i : κ, (X - C (μ i)) := by
  let bas : Module.Basis κ K (κ → K) :=
    Module.Basis.mk hb (hb.span_eq_top_of_card_eq_finrank'
      (Module.finrank_fintype_fun_eq_card K).symm).ge
  have hbas : (bas : κ → (κ → K)) = b := Module.Basis.coe_mk _ _
  have hmat : LinearMap.toMatrix bas bas M.mulVecLin = diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, mulVecLin_apply, congrFun hbas j, heig j, ← congrFun hbas j,
      map_smul, smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
      diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [← charpoly_mulVecLin M, ← LinearMap.charpoly_toMatrix M.mulVecLin bas, hmat,
    charpoly_diagonal]

/-- If `(P * Pᵀ).map (algebraMap F K)` admits an eigenvector basis in `κ → K` (in particular, over
`K = F` when `P * Pᵀ` is diagonalizable over `F`) with no eigenvalue equal to `-1`, then
`(Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy` is LCD. -/
theorem generatedBy_one_fromCols_isLCD_of_eigenvector_basis
    {F K κ τ : Type*} [Field F] [Field K] [Algebra F K] [Fintype κ] [Fintype τ] [DecidableEq κ]
    (P : Matrix κ τ F) (b : κ → (κ → K)) (μ : κ → K)
    (hb : LinearIndependent K b)
    (heig : ∀ i, (P * Pᵀ).map (algebraMap F K) *ᵥ (b i) = (μ i) • (b i))
    (hne : ∀ i, μ i ≠ -1) :
    (fromCols (1 : Matrix κ κ F) P).generatedBy.IsLCD := by
  rw [generatedBy_one_fromCols_isLCD_iff_not_hasEigenvalue_map (K := K) P,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, toLin'_apply', charpoly_mulVecLin,
    charpoly_eq_prod_of_linearIndependent_mulVec _ b μ hb heig, IsRoot.def, eval_prod]
  simp only [eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    not_exists]
  intro i hi
  exact hne i (by linear_combination -hi)

/-- If `(P * Pᵀ).map (algebraMap F K)` admits an eigenvector basis in `κ → K` (in particular, over
`K = F` when `P * Pᵀ` is diagonalizable over `F`) with a unique index `i` having eigenvalue `-1`,
then `(Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy` has a one-dimensional hull. -/
theorem generatedBy_one_fromCols_isOneDimHull_of_eigenvector_basis
    {F K κ τ : Type*} [Field F] [Field K] [Algebra F K] [Fintype κ] [Fintype τ] [DecidableEq κ]
    (P : Matrix κ τ F) (b : κ → (κ → K)) (μ : κ → K)
    (hb : LinearIndependent K b)
    (heig : ∀ i, (P * Pᵀ).map (algebraMap F K) *ᵥ (b i) = (μ i) • (b i))
    (huniq : ∃! i, μ i = -1) :
    (fromCols (1 : Matrix κ κ F) P).generatedBy.IsOneDimHull := by
  apply generatedBy_one_fromCols_isOneDimHull_of_rootMultiplicity_charpoly_map_eq_one (K := K) P
  rw [charpoly_eq_prod_of_linearIndependent_mulVec _ b μ hb heig]
  obtain ⟨i₀, hi₀, hunique⟩ := huniq
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ X - C (μ i)) (Finset.mem_univ i₀), hi₀]
  have hp1 : (X - C (-1 : K)) ≠ 0 := X_sub_C_ne_zero (-1)
  have hp2 : (∏ i ∈ Finset.univ.erase i₀, (X - C (μ i))) ≠ 0 :=
    (monic_prod_X_sub_C μ (Finset.univ.erase i₀)).ne_zero
  rw [rootMultiplicity_mul (mul_ne_zero hp1 hp2), rootMultiplicity_X_sub_C_self]
  have hnotroot : ¬ (∏ i ∈ Finset.univ.erase i₀, (X - C (μ i))).IsRoot (-1) := by
    rw [IsRoot.def, eval_prod]
    simp only [eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_erase, ne_eq]
    rintro ⟨i, hine, hi⟩
    exact hine.1 (hunique i (by linear_combination -hi))
  rw [rootMultiplicity_eq_zero hnotroot, add_zero]

end Diagonalizable

end Matrix

/-! ### Concrete quinary witnesses -/

namespace Coding.SmallHull

open TauCeti

section Witnesses

/-- Primality witness for `ZMod 5` used in the concrete quinary code examples. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- All-ones `2 × 2` parity matrix over `ZMod 5` yielding a one-dimensional hull `[4, 2]_5`
code. -/
@[expose] def oneDimHullParityZModFive : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun _ _ ↦ 1

/-- Parity matrix over `ZMod 5` yielding a `[4, 2]_5` LCD and MDS code. -/
@[expose] def lcdParityZModFive : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 2 else 1

/-- Diagonal `2 * I₂` parity matrix over `ZMod 5` yielding a `[4, 2]_5` self-dual code. -/
@[expose] def selfDualParityZModFive : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun i j ↦ if i = j then 2 else 0

/-- Systematic `[4, 2]_5` linear code over `ZMod 5` with all-ones parity block, which has a
one-dimensional Euclidean hull and is Almost MDS. -/
@[expose] def oneDimHullCodeZModFive : LinearCode (ZMod 5) (Fin 2 ⊕ Fin 2) :=
  (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) oneDimHullParityZModFive).generatedBy

/-- Systematic `[4, 2]_5` linear code over `ZMod 5` whose Gram matrix `1 + P * Pᵀ` is invertible,
providing a zero-dimensional hull (LCD) and MDS witness. -/
@[expose] def lcdCodeZModFive : LinearCode (ZMod 5) (Fin 2 ⊕ Fin 2) :=
  (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) lcdParityZModFive).generatedBy

/-- Systematic `[4, 2]_5` self-dual linear code over `ZMod 5`, providing a two-dimensional hull
negative witness. -/
@[expose] def selfDualCodeZModFive : LinearCode (ZMod 5) (Fin 2 ⊕ Fin 2) :=
  (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) selfDualParityZModFive).generatedBy

/-- Positive witness: `oneDimHullCodeZModFive` has a one-dimensional Euclidean hull. -/
theorem isOneDimHull_oneDimHullCodeZModFive :
    oneDimHullCodeZModFive.IsOneDimHull := by
  let b : Fin 2 → (Fin 2 → ZMod 5) := fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 4
  let μ : Fin 2 → ZMod 5 := fun i ↦ if i = 0 then 4 else 0
  have hb : LinearIndependent (ZMod 5) b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : g 0 + g 1 = 0 := by simpa [b, Fin.sum_univ_two] using congrFun hg 0
    have h1 : g 0 + 4 * g 1 = 0 := by
      simpa [b, Fin.sum_univ_two, mul_comm] using congrFun hg 1
    have h4 : (4 : ZMod 5) = -1 := by decide
    have h6 : (6 : ZMod 5) = 1 := by decide
    rw [h4] at h1
    fin_cases i
    · calc g 0 = g 0 * 6 := by rw [h6, mul_one]
        _ = 0 := by linear_combination (3 : ZMod 5) * (h0 + h1)
    · calc g 1 = g 1 * 6 := by rw [h6, mul_one]
        _ = 0 := by linear_combination (3 : ZMod 5) * (h0 - h1)
  have heig : ∀ i, (oneDimHullParityZModFive * oneDimHullParityZModFiveᵀ) *ᵥ (b i) =
      (μ i) • (b i) := fun i ↦ by fin_cases i <;> decide
  have huniq : ∃! i, μ i = -1 :=
    ⟨0, by decide, fun i hi ↦ by fin_cases i <;> [rfl; (revert hi; decide)]⟩
  exact Matrix.generatedBy_one_fromCols_isOneDimHull_of_eigenvector_basis
    oneDimHullParityZModFive b μ hb heig huniq

/-- Reindexed positive witness: transporting `oneDimHullCodeZModFive` to `Fin 4` yields a
`[4, 2]_5` linear code on `Fin 4` with a one-dimensional Euclidean hull. -/
theorem isOneDimHull_reindex_oneDimHullCodeZModFive :
    (reindex oneDimHullCodeZModFive finSumFinEquiv.symm).IsOneDimHull := by
  rw [Submodule.isOneDimHull_reindex_iff]
  exact isOneDimHull_oneDimHullCodeZModFive

private lemma two_le_hammingNorm {ι F : Type*} [Fintype ι] [Zero F] [DecidableEq F]
    {x : ι → F} (i j : ι) (hij : i ≠ j) (hi : x i ≠ 0) (hj : x j ≠ 0) :
    2 ≤ hammingNorm x := by
  classical
  have hsub : ({i, j} : Finset ι) ⊆ Finset.univ.filter (x · ≠ 0) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [hi, hj]
  simpa [hammingNorm, hij] using Finset.card_le_card hsub

private lemma three_le_hammingNorm {ι F : Type*} [Fintype ι] [Zero F] [DecidableEq F]
    {x : ι → F} (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : x i ≠ 0) (hj : x j ≠ 0) (hk : x k ≠ 0) :
    3 ≤ hammingNorm x := by
  classical
  have hsub : ({i, j, k} : Finset ι) ⊆ Finset.univ.filter (x · ≠ 0) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> simp [hi, hj, hk]
  have hi_notMem : i ∉ ({j, k} : Finset ι) := by simp [hij, hik]
  simpa [hammingNorm, hi_notMem, hjk] using Finset.card_le_card hsub

private lemma snd_ne_zero_of_vecMul_one_fromCols_ne_zero {F : Type*} [Field F]
    (P : Matrix (Fin 2) (Fin 2) F) {a : Fin 2 → F}
    (hx0 : a ᵥ* Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) P ≠ 0) (ha0 : a 0 = 0) :
    a 1 ≠ 0 := by
  intro ha1
  have ha : a = 0 := by ext i; fin_cases i <;> simp [ha0, ha1]
  exact hx0 (by rw [ha, Matrix.zero_vecMul])

private lemma le_hammingMinDist_one_fromCols_zmod_five (P : Matrix (Fin 2) (Fin 2) (ZMod 5))
    {d : ℕ} (hd : ∀ a : Fin 2 → ZMod 5,
      a ᵥ* Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) P ≠ 0 →
      d ≤ hammingNorm (a ᵥ* Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) P)) :
    d ≤ ((Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) P).generatedBy :
      Set (Fin 2 ⊕ Fin 2 → ZMod 5)).hammingMinDist := by
  have hdim : Module.finrank (ZMod 5)
      (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) P).generatedBy = 2 := by
    rw [Matrix.finrank_generatedBy_one_fromCols, Fintype.card_fin]
  have hne : (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) P).generatedBy ≠ ⊥ :=
    fun h ↦ by rw [h, finrank_bot] at hdim; omega
  have hne' : (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) P).generatedBy.toAddSubgroup ≠
      ⊥ := fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hne']
  intro x hx hx0
  rw [Submodule.mem_toAddSubgroup] at hx
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
  exact hd a hx0

/-- Almost MDS witness: `oneDimHullCodeZModFive` is a `[4, 2, 2]_5` Almost MDS code and is not
MDS. -/
theorem isAlmostMDS_oneDimHullCodeZModFive :
    oneDimHullCodeZModFive.IsAlmostMDS ∧ ¬ IsMDS oneDimHullCodeZModFive := by
  have hdim : Module.finrank (ZMod 5) oneDimHullCodeZModFive = 2 := by
    rw [oneDimHullCodeZModFive, Matrix.finrank_generatedBy_one_fromCols, Fintype.card_fin]
  have hne : oneDimHullCodeZModFive ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  let a₀ : Fin 2 → ZMod 5 := fun i ↦ if i = 0 then 1 else 4
  let x₀ : Fin 2 ⊕ Fin 2 → ZMod 5 :=
    a₀ ᵥ* Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) oneDimHullParityZModFive
  have hd_le : (oneDimHullCodeZModFive : Set (Fin 2 ⊕ Fin 2 → ZMod 5)).hammingMinDist ≤ 2 :=
    calc (oneDimHullCodeZModFive : Set (Fin 2 ⊕ Fin 2 → ZMod 5)).hammingMinDist
        ≤ hammingNorm x₀ := Set.hammingMinDist_le_hammingNorm
          oneDimHullCodeZModFive.zero_mem (Matrix.mem_generatedBy_iff.mpr ⟨a₀, rfl⟩) (by decide)
      _ = 2 := by decide
  have hd_ge : 2 ≤ (oneDimHullCodeZModFive : Set (Fin 2 ⊕ Fin 2 → ZMod 5)).hammingMinDist := by
    refine le_hammingMinDist_one_fromCols_zmod_five oneDimHullParityZModFive fun a hx0 ↦ ?_
    have hval2 : (a ᵥ* oneDimHullParityZModFive) 0 = a 0 + a 1 := by
      simp [Matrix.vecMul_apply, dotProduct, oneDimHullParityZModFive, Fin.sum_univ_two]
    rw [Matrix.vecMul_fromCols, Matrix.vecMul_one]
    by_cases ha0 : a 0 = 0
    · have ha1 := snd_ne_zero_of_vecMul_one_fromCols_ne_zero oneDimHullParityZModFive hx0 ha0
      exact two_le_hammingNorm (Sum.inl 1) (Sum.inr 0) (by decide) ha1
        (by simpa [hval2, ha0] using ha1)
    · by_cases ha1 : a 1 = 0
      · exact two_le_hammingNorm (Sum.inl 0) (Sum.inr 0) (by decide) ha0
          (by simpa [hval2, ha1] using ha0)
      · exact two_le_hammingNorm (Sum.inl 0) (Sum.inl 1) (by decide) ha0 ha1
  have hamds : oneDimHullCodeZModFive.IsAlmostMDS := by
    rw [Submodule.isAlmostMDS_iff_of_ne_bot hne, hdim, le_antisymm hd_le hd_ge]
    decide
  exact ⟨hamds, hamds.not_isMDS⟩

/-- Negative witness (zero-dimensional hull): `lcdCodeZModFive` is LCD, hence does not have a
one-dimensional hull. -/
theorem not_isOneDimHull_lcdCodeZModFive :
    lcdCodeZModFive.IsLCD ∧ ¬ lcdCodeZModFive.IsOneDimHull := by
  have hLCD : lcdCodeZModFive.IsLCD := by
    rw [lcdCodeZModFive, Matrix.generatedBy_one_fromCols_isLCD_iff_det_ne_zero]
    decide
  exact ⟨hLCD, fun h1 ↦ h1.not_isLCD hLCD⟩

/-- MDS witness: `lcdCodeZModFive` is a `[4, 2, 3]_5` MDS code and is not Almost MDS. -/
theorem isMDS_lcdCodeZModFive :
    IsMDS lcdCodeZModFive ∧ ¬ lcdCodeZModFive.IsAlmostMDS := by
  have hdim : Module.finrank (ZMod 5) lcdCodeZModFive = 2 := by
    rw [lcdCodeZModFive, Matrix.finrank_generatedBy_one_fromCols, Fintype.card_fin]
  have hne : lcdCodeZModFive ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  let a₀ : Fin 2 → ZMod 5 := fun i ↦ if i = 0 then 1 else 0
  let x₀ : Fin 2 ⊕ Fin 2 → ZMod 5 :=
    a₀ ᵥ* Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) lcdParityZModFive
  have hd_le : (lcdCodeZModFive : Set (Fin 2 ⊕ Fin 2 → ZMod 5)).hammingMinDist ≤ 3 :=
    calc (lcdCodeZModFive : Set (Fin 2 ⊕ Fin 2 → ZMod 5)).hammingMinDist
        ≤ hammingNorm x₀ := Set.hammingMinDist_le_hammingNorm
          lcdCodeZModFive.zero_mem (Matrix.mem_generatedBy_iff.mpr ⟨a₀, rfl⟩) (by decide)
      _ = 3 := by decide
  have hd_ge : 3 ≤ (lcdCodeZModFive : Set (Fin 2 ⊕ Fin 2 → ZMod 5)).hammingMinDist := by
    refine le_hammingMinDist_one_fromCols_zmod_five lcdParityZModFive fun a hx0 ↦ ?_
    have hval2 : (a ᵥ* lcdParityZModFive) 0 = a 0 + a 1 := by
      simp [Matrix.vecMul_apply, dotProduct, lcdParityZModFive, Fin.sum_univ_two]
    have hval3 : (a ᵥ* lcdParityZModFive) 1 = a 0 + 2 * a 1 := by
      simp [Matrix.vecMul_apply, dotProduct, lcdParityZModFive, Fin.sum_univ_two, mul_comm]
    rw [Matrix.vecMul_fromCols, Matrix.vecMul_one]
    by_cases ha0 : a 0 = 0
    · have ha1 := snd_ne_zero_of_vecMul_one_fromCols_ne_zero lcdParityZModFive hx0 ha0
      have h2a1 : 2 * a 1 ≠ 0 := mul_ne_zero (by decide) ha1
      exact three_le_hammingNorm (Sum.inl 1) (Sum.inr 0) (Sum.inr 1)
        (by decide) (by decide) (by decide) ha1
        (by simpa [hval2, ha0] using ha1) (by simpa [hval3, ha0] using h2a1)
    · by_cases ha1 : a 1 = 0
      · exact three_le_hammingNorm (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)
          (by decide) (by decide) (by decide) ha0
          (by simpa [hval2, ha1] using ha0) (by simpa [hval3, ha1] using ha0)
      · by_cases hsum : a 0 + a 1 = 0
        · have h2 : a 0 + 2 * a 1 ≠ 0 := fun h2 ↦ ha1 (by linear_combination h2 - hsum)
          exact three_le_hammingNorm (Sum.inl 0) (Sum.inl 1) (Sum.inr 1)
            (by decide) (by decide) (by decide) ha0 ha1 (by simpa [hval3] using h2)
        · exact three_le_hammingNorm (Sum.inl 0) (Sum.inl 1) (Sum.inr 0)
            (by decide) (by decide) (by decide) ha0 ha1 (by simpa [hval2] using hsum)
  have hmds : IsMDS lcdCodeZModFive := by
    rw [isMDS_iff_of_ne_bot hne, hdim, le_antisymm hd_le hd_ge]
    decide
  exact ⟨hmds, fun hamds ↦ hamds.not_isMDS hmds⟩

/-- Negative witness (two-dimensional self-dual hull): `selfDualCodeZModFive` has a
two-dimensional Euclidean hull, hence is neither one-dimensional hull nor LCD. -/
theorem not_isOneDimHull_selfDualCodeZModFive :
    ¬ selfDualCodeZModFive.IsOneDimHull ∧ ¬ selfDualCodeZModFive.IsLCD := by
  have hgram : 1 + selfDualParityZModFive * selfDualParityZModFiveᵀ = 0 := by decide
  have hdim : Module.finrank (ZMod 5) selfDualCodeZModFive.hull = 2 := by
    rw [selfDualCodeZModFive, Matrix.finrank_hull_generatedBy_one_fromCols, hgram,
      Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · rw [Submodule.isOneDimHull_def]
    omega
  · rw [Submodule.isLCD_iff_hull_eq_bot, ← Submodule.finrank_eq_zero]
    omega

end Witnesses

end Coding.SmallHull
