/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Coprime.Basic

/-!
# Row-Thin Matrices, Thin Linear Combinations, and Compactness

Purely algebraic theory of infinite linear equation systems with finite row supports, thin families
of functions, thin linear independence, and the Cowen–Emerson compactness theorem:

1. **Row-thin and column-thin matrices (`Matrix.IsRowThin`, `Matrix.IsColThin`)**: finite row and
   column supports, zero-matrix instances, transpose duality, automatic thinness on finite index
   types, and submatrix preservation under injective column/row reindexing.
2. **Thin matrix-vector multiplication (`Matrix.thinMulVec`, `Matrix.IsRowThin.thinMulVecLin`)**:
   guarded reduction to explicit finite sums, algebraic laws, bundled `R`-linear map over
   commutative semirings, and compatibility with `Matrix.mulVec` when `J` is a `Fintype`.
3. **Cowen–Emerson compactness (`Matrix.IsThinSolvable`,
   `Matrix.IsRowThin.exists_thinMulVec_eq_iff_forall_finset`)**: over any division ring `K`, a
   row-thin system `A x = b` is globally solvable iff every finite subsystem `F : Finset I` is
   solvable, via `Matrix.IsRowThin.ker_rowCombination_le_ker` and subspace functional extension.
4. **Thin families and thin linear independence (`IsThinFamily`, `thinLinearCombination`,
   `IsThinlyIndependent`)**: matrix row/column duality, implication to finitary `LinearIndependent`
   over rings, and equivalence when `J` is finite.
5. **Infinite witnesses and hypothesis-sharpness counterexamples**:
   `Matrix.natDiffMatrix` over `ℚ`, `Matrix.bezoutThinMatrix` over `ℤ`, and `zmod2UnitOnesFamily`
   over `ZMod 2`.

## Main declarations

* `Matrix.IsRowThin`, `Matrix.IsColThin`, `Matrix.isRowThin_zero`, `Matrix.isColThin_zero`,
  `Matrix.isRowThin_transpose_iff`, `Matrix.isColThin_transpose_iff`, `Matrix.IsRowThin.of_finite`,
  `Matrix.IsColThin.of_finite`, `Matrix.IsRowThin.submatrix`, `Matrix.IsColThin.submatrix`.
* `Matrix.thinMulVec`, `Matrix.thinMulVec_eq_sum_of_support_subset`,
  `Matrix.IsRowThin.thinMulVec_eq_sum`, `Matrix.thinMulVec_zero`, `Matrix.zero_thinMulVec`,
  `Matrix.thinMulVec_single`, `Matrix.IsRowThin.thinMulVec_add`, `Matrix.IsRowThin.thinMulVec_neg`,
  `Matrix.IsRowThin.thinMulVec_sub`, `Matrix.IsRowThin.thinMulVec_smul`,
  `Matrix.IsRowThin.thinMulVecLin`, `Matrix.thinMulVec_eq_mulVec`.
* `Matrix.IsThinSolvable`, `Matrix.IsRowThin.rowFinsupp`,
  `Matrix.IsRowThin.ker_rowCombination_le_ker`,
  `Matrix.IsRowThin.exists_thinMulVec_eq_iff_forall_finset`,
  `Matrix.IsRowThin.isThinSolvable_iff_forall_finset`,
  `Matrix.IsRowThin.exists_finset_not_solvable_of_not_exists`.
* `IsThinFamily`, `thinLinearCombination`, `IsThinlyIndependent`, `Matrix.isThinFamily_cols_iff`,
  `Matrix.isThinFamily_rows_iff`, `Matrix.isThinlyIndependent_cols_iff`,
  `Matrix.isThinlyIndependent_rows_iff`, `IsThinlyIndependent.linearIndependent`,
  `isThinlyIndependent_iff_linearIndependent_of_finite`.
* `Matrix.natDiffMatrix`, `Matrix.isThinSolvable_natDiffMatrix_rat`, `Matrix.bezoutThinMatrix`,
  `Matrix.bezoutThinMatrix_compactness_counterexample`, `zmod2UnitOnesFamily`,
  `zmod2UnitOnesFamily_thin_linearIndependent_not_thinlyIndependent`.

## References

* J. Pascal Gollin, Attila Joó, *Matching variables to equations in infinite linear equation
  systems*, arXiv:2211.12917 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

universe u v w u' v'

namespace Matrix

/-! ### Row-thin and column-thin matrices -/

section ThinPredicates

variable {I : Type u} {J : Type v} {R : Type w} [Zero R]

/-- A matrix `A : Matrix I J R` is *row-thin* if every row `A i : J → R` has finite support. -/
def IsRowThin (A : Matrix I J R) : Prop :=
  ∀ i : I, (Function.support (A i)).Finite

/-- Definitional characterization of `Matrix.IsRowThin`. -/
theorem isRowThin_def (A : Matrix I J R) :
    A.IsRowThin ↔ ∀ i : I, (Function.support (A i)).Finite := Iff.rfl

/-- A matrix `A : Matrix I J R` is *column-thin* if every column `i ↦ A i j` has finite support. -/
def IsColThin (A : Matrix I J R) : Prop :=
  ∀ j : J, (Function.support fun i ↦ A i j).Finite

/-- Definitional characterization of `Matrix.IsColThin`. -/
theorem isColThin_def (A : Matrix I J R) :
    A.IsColThin ↔ ∀ j : J, (Function.support fun i ↦ A i j).Finite := Iff.rfl

/-- The zero matrix is row-thin. -/
@[simp]
theorem isRowThin_zero : (0 : Matrix I J R).IsRowThin := fun _ ↦ by simp [Function.support]

/-- The zero matrix is column-thin. -/
@[simp]
theorem isColThin_zero : (0 : Matrix I J R).IsColThin := fun _ ↦ by simp [Function.support]

/-- The transpose `Aᵀ` of a matrix `A` is row-thin if and only if `A` is column-thin. -/
@[simp]
theorem isRowThin_transpose_iff {A : Matrix I J R} : Aᵀ.IsRowThin ↔ A.IsColThin := Iff.rfl

/-- The transpose `Aᵀ` of a matrix `A` is column-thin if and only if `A` is row-thin. -/
@[simp]
theorem isColThin_transpose_iff {A : Matrix I J R} : Aᵀ.IsColThin ↔ A.IsRowThin := Iff.rfl

/-- Every matrix with finitely many columns is row-thin. -/
theorem IsRowThin.of_finite [Finite J] (A : Matrix I J R) : A.IsRowThin := fun i ↦
  Set.toFinite (Function.support (A i))

/-- Every matrix with finitely many rows is column-thin. -/
theorem IsColThin.of_finite [Finite I] (A : Matrix I J R) : A.IsColThin := fun j ↦
  Set.toFinite (Function.support fun i ↦ A i j)

/-- Row-thinness is preserved under arbitrary row reindexing and injective column reindexing. -/
theorem IsRowThin.submatrix {I' : Type u'} {J' : Type v'} {A : Matrix I J R}
    (r : I' → I) {c : J' → J} (hc : Function.Injective c) (hA : A.IsRowThin) :
    (A.submatrix r c).IsRowThin := fun i' ↦
  (hA (r i')).preimage hc.injOn

/-- Column-thinness is preserved under injective row reindexing and arbitrary column reindexing. -/
theorem IsColThin.submatrix {I' : Type u'} {J' : Type v'} {A : Matrix I J R}
    {r : I' → I} (hr : Function.Injective r) (c : J' → J) (hA : A.IsColThin) :
    (A.submatrix r c).IsColThin := by
  rw [← isRowThin_transpose_iff, transpose_submatrix]
  exact (isRowThin_transpose_iff.mpr hA).submatrix c hr

/-- The `i`-th row of a row-thin matrix `A` packaged as a finitely supported function `J →₀ R`. -/
noncomputable def IsRowThin.rowFinsupp {A : Matrix I J R} (hA : A.IsRowThin) (i : I) : J →₀ R :=
  Finsupp.ofSupportFinite (A i) (hA i)

/-- Coordinate evaluation of `Matrix.IsRowThin.rowFinsupp`. -/
@[simp]
theorem IsRowThin.rowFinsupp_apply {A : Matrix I J R} (hA : A.IsRowThin) (i : I) (j : J) :
    hA.rowFinsupp i j = A i j := rfl

/-- Support of `Matrix.IsRowThin.rowFinsupp` equals `(hA i).toFinset`. -/
@[simp]
theorem IsRowThin.support_rowFinsupp {A : Matrix I J R} (hA : A.IsRowThin) (i : I) :
    (hA.rowFinsupp i).support = (hA i).toFinset :=
  Finsupp.ofSupportFinite_support (hA i)

end ThinPredicates

/-! ### Thin matrix-vector multiplication -/

section ThinMulVecSemiring

variable {I : Type u} {J : Type v} {R : Type w} [Semiring R]

/-- Coordinatewise *thin matrix-vector product* `(A.thinMulVec x) i = ∑ᶠ j : J, A i j * x j`.
When `A` is row-thin, each coordinate sum ranges over the finite support of `A i`. -/
noncomputable def thinMulVec (A : Matrix I J R) (x : J → R) : I → R :=
  fun i ↦ ∑ᶠ j : J, A i j * x j

/-- Definitional expansion of `Matrix.thinMulVec`. -/
theorem thinMulVec_def (A : Matrix I J R) (x : J → R) :
    A.thinMulVec x = fun i ↦ ∑ᶠ j : J, A i j * x j := rfl

/-- Evaluation of `Matrix.thinMulVec` at a row index `i : I`. -/
theorem thinMulVec_apply (A : Matrix I J R) (x : J → R) (i : I) :
    A.thinMulVec x i = ∑ᶠ j : J, A i j * x j := rfl

/-- If a finite set `s : Finset J` contains the support of row `A i`, then `A.thinMulVec x i`
equals the finite sum `∑ j ∈ s, A i j * x j`. -/
theorem thinMulVec_eq_sum_of_support_subset {A : Matrix I J R} (x : J → R) {i : I}
    {s : Finset J} (hs : Function.support (A i) ⊆ s) :
    A.thinMulVec x i = ∑ j ∈ s, A i j * x j :=
  finsum_eq_sum_of_support_subset (fun j ↦ A i j * x j) fun _ hj ↦
    hs fun hzero ↦ hj (by simp [hzero])

/-- For a row-thin matrix `A`, `A.thinMulVec x i = ∑ j ∈ (hA i).toFinset, A i j * x j`. -/
theorem IsRowThin.thinMulVec_eq_sum {A : Matrix I J R} (hA : A.IsRowThin) (x : J → R) (i : I) :
    A.thinMulVec x i = ∑ j ∈ (hA i).toFinset, A i j * x j :=
  thinMulVec_eq_sum_of_support_subset x (by simp)

/-- Thin matrix-vector multiplication annihilates the zero vector. -/
@[simp]
theorem thinMulVec_zero (A : Matrix I J R) : A.thinMulVec 0 = 0 := by ext i; simp [thinMulVec_apply]

/-- The zero matrix annihilates every vector under `Matrix.thinMulVec`. -/
@[simp]
theorem zero_thinMulVec (x : J → R) : (0 : Matrix I J R).thinMulVec x = 0 := by
  ext i; simp [thinMulVec_apply]

/-- Evaluating `Matrix.thinMulVec` on `Pi.single j r` extracts column `j` multiplied by `r`. -/
@[simp]
theorem thinMulVec_single [DecidableEq J] (A : Matrix I J R) (j : J) (r : R) :
    A.thinMulVec (Pi.single j r) = fun i ↦ A i j * r := by
  ext i
  have hsub : Function.support (fun k : J ↦ A i k * (Pi.single j r : J → R) k) ⊆ ({j} : Finset J) :=
    fun k hk ↦ Finset.mem_coe.mpr <| Finset.mem_singleton.mpr <| by
      by_contra hkj; exact hk (by simp [Pi.single_eq_of_ne hkj])
  rw [thinMulVec_apply, finsum_eq_sum_of_support_subset _ hsub, Finset.sum_singleton,
    Pi.single_eq_same]

/-- For a row-thin matrix `A`, `Matrix.thinMulVec` is additive in the vector argument. -/
theorem IsRowThin.thinMulVec_add {A : Matrix I J R} (hA : A.IsRowThin) (x y : J → R) :
    A.thinMulVec (x + y) = A.thinMulVec x + A.thinMulVec y := by
  ext i; simp only [Pi.add_apply, hA.thinMulVec_eq_sum, mul_add, Finset.sum_add_distrib]

/-- When `J` is a `Fintype`, `Matrix.thinMulVec` agrees with standard `Matrix.mulVec`. -/
theorem thinMulVec_eq_mulVec [Fintype J] (A : Matrix I J R) (x : J → R) :
    A.thinMulVec x = A.mulVec x := by
  ext i; rw [thinMulVec_eq_sum_of_support_subset x (fun j _ ↦ Finset.mem_univ j)]; rfl

/-- A thin linear equation system `A x = b` is *thinly solvable* if `A` is row-thin and there
exists `x : J → R` satisfying `A.thinMulVec x = b`. -/
def IsThinSolvable (A : Matrix I J R) (b : I → R) : Prop :=
  A.IsRowThin ∧ ∃ x : J → R, A.thinMulVec x = b

/-- Definitional characterization of `Matrix.IsThinSolvable`. -/
theorem isThinSolvable_def (A : Matrix I J R) (b : I → R) :
    A.IsThinSolvable b ↔ A.IsRowThin ∧ ∃ x : J → R, A.thinMulVec x = b := Iff.rfl

/-- The homogeneous system `(A, 0)` is thinly solvable if and only if `A` is row-thin. -/
@[simp]
theorem isThinSolvable_zero_iff {A : Matrix I J R} : A.IsThinSolvable 0 ↔ A.IsRowThin :=
  ⟨fun h ↦ h.1, fun hA ↦ ⟨hA, 0, A.thinMulVec_zero⟩⟩

/-- Evaluating `Finsupp.linearCombination R x` on `hA.rowFinsupp i` computes `A.thinMulVec x i`. -/
theorem IsRowThin.linearCombination_rowFinsupp {A : Matrix I J R} (hA : A.IsRowThin)
    (x : J → R) (i : I) :
    Finsupp.linearCombination R x (hA.rowFinsupp i) = A.thinMulVec x i := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, hA.support_rowFinsupp, hA.thinMulVec_eq_sum]
  rfl

end ThinMulVecSemiring

section ThinMulVecRing

variable {I : Type u} {J : Type v} {R : Type w} [Ring R]

/-- Over a ring, `Matrix.thinMulVec` commutes with negation for row-thin matrices. -/
theorem IsRowThin.thinMulVec_neg {A : Matrix I J R} (hA : A.IsRowThin) (x : J → R) :
    A.thinMulVec (-x) = -A.thinMulVec x := by
  ext i; simp only [Pi.neg_apply, hA.thinMulVec_eq_sum, mul_neg, Finset.sum_neg_distrib]

/-- Over a ring, `Matrix.thinMulVec` preserves subtraction for row-thin matrices. -/
theorem IsRowThin.thinMulVec_sub {A : Matrix I J R} (hA : A.IsRowThin) (x y : J → R) :
    A.thinMulVec (x - y) = A.thinMulVec x - A.thinMulVec y := by
  rw [sub_eq_add_neg, hA.thinMulVec_add, hA.thinMulVec_neg, ← sub_eq_add_neg]

/-- Row-combination kernel criterion: if every finite subsystem `F : Finset I` of a row-thin system
`A x = b` over a ring `R` is solvable, then every finitely supported left `R`-linear relation among
the rows of `A` also annihilates `b`. -/
theorem IsRowThin.ker_rowCombination_le_ker {A : Matrix I J R} (hA : A.IsRowThin) {b : I → R}
    (hfin : ∀ F : Finset I, ∃ x : J → R, ∀ i ∈ F, A.thinMulVec x i = b i) :
    LinearMap.ker (Finsupp.linearCombination R hA.rowFinsupp) ≤
      LinearMap.ker (Finsupp.linearCombination R b) := by
  intro c hc; rw [LinearMap.mem_ker] at hc ⊢
  obtain ⟨x, hx⟩ := hfin c.support
  let Φx : (J →₀ R) →ₗ[R] R := Finsupp.linearCombination R x
  have hΦc : Φx (Finsupp.linearCombination R hA.rowFinsupp c) = 0 := by rw [hc, map_zero]
  rw [Finsupp.apply_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum] at hΦc
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ← hΦc]
  exact Finset.sum_congr rfl fun i hi ↦ by
    simp only [Function.comp_apply, Φx, hA.linearCombination_rowFinsupp, hx i hi, smul_eq_mul]

end ThinMulVecRing

section ThinMulVecCommSemiring

variable {I : Type u} {J : Type v} {R : Type w} [CommSemiring R]

/-- Over a commutative semiring, `Matrix.thinMulVec` is homogeneous with respect to scalar
multiplication for row-thin matrices. -/
theorem IsRowThin.thinMulVec_smul {A : Matrix I J R} (hA : A.IsRowThin) (c : R) (x : J → R) :
    A.thinMulVec (c • x) = c • A.thinMulVec x := by
  ext i; simp only [Pi.smul_apply, smul_eq_mul, hA.thinMulVec_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bundled `R`-linear map `(J → R) →ₗ[R] (I → R)` induced by `Matrix.thinMulVec` for a row-thin
matrix over a commutative semiring. -/
noncomputable def IsRowThin.thinMulVecLin {A : Matrix I J R} (hA : A.IsRowThin) :
    (J → R) →ₗ[R] (I → R) where
  toFun := A.thinMulVec
  map_add' := hA.thinMulVec_add
  map_smul' := hA.thinMulVec_smul

/-- Applying `Matrix.IsRowThin.thinMulVecLin` evaluates `Matrix.thinMulVec`. -/
@[simp]
theorem IsRowThin.thinMulVecLin_apply {A : Matrix I J R} (hA : A.IsRowThin) (x : J → R) :
    hA.thinMulVecLin x = A.thinMulVec x := rfl

end ThinMulVecCommSemiring

/-! ### Cowen–Emerson compactness theorem over division rings -/

section CowenEmerson

variable {I : Type u} {J : Type v} {K : Type w} [DivisionRing K]

/-- **Cowen–Emerson Compactness Theorem** over an arbitrary division ring `K`: a row-thin linear
equation system `A x = b` has a global solution `x : J → K` if and only if every finite subsystem
`F : Finset I` admits a partial solution `x : J → K`. -/
theorem IsRowThin.exists_thinMulVec_eq_iff_forall_finset {A : Matrix I J K} (hA : A.IsRowThin)
    (b : I → K) :
    (∃ x : J → K, A.thinMulVec x = b) ↔
      ∀ F : Finset I, ∃ x : J → K, ∀ i ∈ F, A.thinMulVec x i = b i := by
  refine ⟨fun ⟨x, hx⟩ F ↦ ⟨x, fun i _ ↦ congr_fun hx i⟩, fun hfin ↦ ?_⟩
  let rowComb : (I →₀ K) →ₗ[K] (J →₀ K) := Finsupp.linearCombination K hA.rowFinsupp
  let rhsComb : (I →₀ K) →ₗ[K] K := Finsupp.linearCombination K b
  have hker : LinearMap.ker rowComb ≤ LinearMap.ker rhsComb :=
    hA.ker_rowCombination_le_ker hfin
  let barB : LinearMap.range rowComb →ₗ[K] K :=
    { toFun := fun y ↦ rhsComb y.property.choose
      map_add' := fun y₁ y₂ ↦ by
        have hzero : rowComb (y₁.property.choose + y₂.property.choose - (y₁ + y₂).property.choose) =
          0 := by
          simp [map_sub, map_add, y₁.property.choose_spec, y₂.property.choose_spec, (y₁ +
            y₂).property.choose_spec]
        have hb0 : rhsComb (y₁.property.choose + y₂.property.choose - (y₁ + y₂).property.choose) =
          0 :=
          LinearMap.mem_ker.mp (hker (LinearMap.mem_ker.mpr hzero))
        rw [map_sub] at hb0
        exact (sub_eq_zero.mp hb0).symm.trans (map_add rhsComb _ _)
      map_smul' := fun a y ↦ by
        have hzero : rowComb (a • y.property.choose - (a • y).property.choose) = 0 := by
          simp [map_sub, map_smul, y.property.choose_spec, (a • y).property.choose_spec]
        have hb0 : rhsComb (a • y.property.choose - (a • y).property.choose) = 0 :=
          LinearMap.mem_ker.mp (hker (LinearMap.mem_ker.mpr hzero))
        rw [map_sub] at hb0
        exact (sub_eq_zero.mp hb0).symm.trans (map_smul rhsComb _ _) }
  obtain ⟨Φ, hΦ⟩ := barB.exists_extend
  have hΦ_row : ∀ c : I →₀ K, Φ (rowComb c) = rhsComb c := fun c ↦ by
    let yc : LinearMap.range rowComb := ⟨rowComb c, LinearMap.mem_range_self rowComb c⟩
    have hcomp : Φ (rowComb c) = barB yc := DFunLike.congr_fun hΦ yc
    have hzero : rowComb (yc.property.choose - c) = 0 := by
      simp [map_sub, yc.property.choose_spec, yc]
    have hb0 : rhsComb (yc.property.choose - c) = 0 :=
      LinearMap.mem_ker.mp (hker (LinearMap.mem_ker.mpr hzero))
    rw [map_sub] at hb0
    exact hcomp.trans (sub_eq_zero.mp hb0)
  refine ⟨fun j ↦ Φ (Finsupp.single j 1), ?_⟩
  ext i
  have hrow_expand :
      hA.rowFinsupp i = ∑ j ∈ (hA i).toFinset, A i j • Finsupp.single j (1 : K) := by
    conv_lhs => rw [← Finsupp.sum_single (hA.rowFinsupp i)]
    rw [Finsupp.sum, hA.support_rowFinsupp]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  calc
    A.thinMulVec (fun j ↦ Φ (Finsupp.single j 1)) i
        = ∑ j ∈ (hA i).toFinset, A i j * Φ (Finsupp.single j 1) := hA.thinMulVec_eq_sum _ i
    _ = Φ (∑ j ∈ (hA i).toFinset, A i j • Finsupp.single j (1 : K)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    _ = Φ (hA.rowFinsupp i) := by rw [← hrow_expand]
    _ = Φ (rowComb (Finsupp.single i 1)) := by simp [rowComb]
    _ = rhsComb (Finsupp.single i 1) := hΦ_row (Finsupp.single i 1)
    _ = b i := by simp [rhsComb]

/-- For a row-thin matrix `A` over a division ring `K`, `(A, b)` is thinly solvable if and only if
every finite subsystem `F : Finset I` is solvable. -/
theorem IsRowThin.isThinSolvable_iff_forall_finset {A : Matrix I J K} (hA : A.IsRowThin)
    (b : I → K) :
    A.IsThinSolvable b ↔
      ∀ F : Finset I, ∃ x : J → K, ∀ i ∈ F, A.thinMulVec x i = b i := by
  rw [isThinSolvable_def, and_iff_right hA, hA.exists_thinMulVec_eq_iff_forall_finset]

/-- Contrapositive form of Cowen–Emerson compactness: if a row-thin system `A x = b` over a
division ring `K` has no global solution, then there exists a finite subset `F : Finset I` of
equations that already admits no solution. -/
theorem IsRowThin.exists_finset_not_solvable_of_not_exists {A : Matrix I J K} (hA : A.IsRowThin)
    {b : I → K} (hb : ¬ ∃ x : J → K, A.thinMulVec x = b) :
    ∃ F : Finset I, ¬ ∃ x : J → K, ∀ i ∈ F, A.thinMulVec x i = b i := by
  rw [hA.exists_thinMulVec_eq_iff_forall_finset] at hb
  push Not at hb ⊢
  exact hb

end CowenEmerson

end Matrix

/-! ### Thin families, thin linear combinations, and thin linear independence -/

section ThinFamiliesZero

variable {I : Type u} {J : Type v} {R : Type w} [Zero R]

/-- A family `f : J → I → R` of functions in `I → R` is a *thin family* if for every coordinate
`i : I`, only finitely many indices `j : J` satisfy `f j i ≠ 0`. -/
def IsThinFamily (f : J → I → R) : Prop :=
  ∀ i : I, (Function.support fun j ↦ f j i).Finite

/-- Definitional characterization of `IsThinFamily`. -/
theorem isThinFamily_def (f : J → I → R) :
    IsThinFamily f ↔ ∀ i : I, (Function.support fun j ↦ f j i).Finite := Iff.rfl

/-- The zero family is a thin family. -/
@[simp]
theorem isThinFamily_zero : IsThinFamily (0 : J → I → R) := fun _ ↦ by simp [Function.support]

/-- Every family indexed by a finite type `J` is a thin family. -/
theorem IsThinFamily.of_finite [Finite J] (f : J → I → R) : IsThinFamily f := fun i ↦
  Set.toFinite (Function.support fun j ↦ f j i)

/-- Precomposing a thin family with an injective index map preserves thinness. -/
theorem IsThinFamily.comp_injective {J' : Type v'} {f : J → I → R} (hf : IsThinFamily f)
    {g : J' → J} (hg : Function.Injective g) : IsThinFamily (f ∘ g) := fun i ↦
  (hf i).preimage hg.injOn

end ThinFamiliesZero

section ThinFamiliesSemiring

variable {I : Type u} {J : Type v} {R : Type w} [Semiring R]

/-- Coordinatewise *thin linear combination* `thinLinearCombination f c i = ∑ᶠ j : J, c j * f j i`
of a family `f : J → I → R` with coefficients `c : J → R`. -/
noncomputable def thinLinearCombination (f : J → I → R) (c : J → R) : I → R :=
  fun i ↦ ∑ᶠ j : J, c j * f j i

/-- Definitional expansion of `thinLinearCombination`. -/
theorem thinLinearCombination_def (f : J → I → R) (c : J → R) :
    thinLinearCombination f c = fun i ↦ ∑ᶠ j : J, c j * f j i := rfl

/-- Coordinate evaluation of `thinLinearCombination`. -/
theorem thinLinearCombination_apply (f : J → I → R) (c : J → R) (i : I) :
    thinLinearCombination f c i = ∑ᶠ j : J, c j * f j i := rfl

/-- If a finite set `s : Finset J` contains `{j | f j i ≠ 0}`, then `thinLinearCombination f c i`
reduces to `∑ j ∈ s, c j * f j i`. -/
theorem thinLinearCombination_eq_sum_of_support_subset {f : J → I → R} (c : J → R) {i : I}
    {s : Finset J} (hs : (Function.support fun j ↦ f j i) ⊆ s) :
    thinLinearCombination f c i = ∑ j ∈ s, c j * f j i :=
  finsum_eq_sum_of_support_subset (fun j ↦ c j * f j i) fun _ hj ↦
    hs fun hzero ↦ hj (by simp [hzero])

/-- For a thin family `f`, `thinLinearCombination f c i` equals `∑ j ∈ (hf i).toFinset, c j * f j i`
at each coordinate `i : I`. -/
theorem IsThinFamily.thinLinearCombination_eq_sum {f : J → I → R} (hf : IsThinFamily f)
    (c : J → R) (i : I) :
    thinLinearCombination f c i = ∑ j ∈ (hf i).toFinset, c j * f j i :=
  thinLinearCombination_eq_sum_of_support_subset c (by simp)

/-- Thin linear combination with zero coefficients is zero. -/
@[simp]
theorem thinLinearCombination_zero (f : J → I → R) : thinLinearCombination f 0 = 0 := by
  ext i; simp [thinLinearCombination_apply]

/-- Thin linear combination of the zero family is zero. -/
@[simp]
theorem zero_thinLinearCombination (c : J → R) : thinLinearCombination (0 : J → I → R) c = 0 := by
  ext i; simp [thinLinearCombination_apply]

/-- Thin linear combination with `Pi.single j r` evaluates to `r • f j`. -/
@[simp]
theorem thinLinearCombination_single [DecidableEq J] (f : J → I → R) (j : J) (r : R) :
    thinLinearCombination f (Pi.single j r) = r • f j := by
  ext i
  have hsub : Function.support (fun k : J ↦ (Pi.single j r : J → R) k * f k i) ⊆ ({j} : Finset J) :=
    fun k hk ↦ Finset.mem_coe.mpr <| Finset.mem_singleton.mpr <| by
      by_contra hkj; exact hk (by simp [Pi.single_eq_of_ne hkj])
  rw [thinLinearCombination_apply, finsum_eq_sum_of_support_subset _ hsub, Finset.sum_singleton,
    Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]

/-- For any `l : J →₀ R`, `thinLinearCombination f l` agrees with `Finsupp.linearCombination R f l`.
-/
theorem thinLinearCombination_coe_finsupp (f : J → I → R) (l : J →₀ R) :
    thinLinearCombination f l = Finsupp.linearCombination R f l := by
  ext i
  have hsub : Function.support (fun j : J ↦ l j * f j i) ⊆ l.support := fun j hj ↦
    Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr fun hlj ↦ hj (by simp [hlj]))
  rw [thinLinearCombination_apply, finsum_eq_sum_of_support_subset _ hsub,
    Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end ThinFamiliesSemiring

/-- A family `f : J → I → R` in `I → R` is *thinly linearly independent* over `R` if `f` is a thin
family and every thin linear relation `thinLinearCombination f c = 0` forces `c = 0`. -/
def IsThinlyIndependent (R : Type w) [Semiring R] {I : Type u} {J : Type v}
    (f : J → I → R) : Prop :=
  IsThinFamily f ∧ ∀ c : J → R, thinLinearCombination f c = 0 → c = 0

/-- Definitional characterization of `IsThinlyIndependent`. -/
theorem isThinlyIndependent_def (R : Type w) [Semiring R] {I : Type u} {J : Type v}
    (f : J → I → R) :
    IsThinlyIndependent R f ↔
      IsThinFamily f ∧ ∀ c : J → R, thinLinearCombination f c = 0 → c = 0 := Iff.rfl

/-- Every thinly linearly independent family is a thin family. -/
theorem IsThinlyIndependent.isThinFamily {I : Type u} {J : Type v} {R : Type w} [Semiring R]
    {f : J → I → R} (hf : IsThinlyIndependent R f) : IsThinFamily f := hf.1

/-- For a thinly linearly independent family `f`, `thinLinearCombination f c = 0` implies `c = 0`.
-/
theorem IsThinlyIndependent.eq_zero_of_thinLinearCombination_eq_zero {I : Type u} {J : Type v}
    {R : Type w} [Semiring R] {f : J → I → R} (hf : IsThinlyIndependent R f) {c : J → R}
    (hc : thinLinearCombination f c = 0) : c = 0 := hf.2 c hc

section ThinFamiliesRing

variable {I : Type u} {J : Type v} {R : Type w} [Ring R]

/-- Over a ring `R`, thin linear independence implies standard finitary `LinearIndependent`. -/
theorem IsThinlyIndependent.linearIndependent {f : J → I → R} (hf : IsThinlyIndependent R f) :
    LinearIndependent R f := by
  rw [linearIndependent_iff]
  intro l hl
  have hcoe : (l : J → R) = 0 := hf.eq_zero_of_thinLinearCombination_eq_zero
    ((thinLinearCombination_coe_finsupp f l).trans hl)
  ext j; exact congr_fun hcoe j

/-- Over a ring `R` and a finite index type `J`, thin linear independence is equivalent to standard
`LinearIndependent`. -/
theorem isThinlyIndependent_iff_linearIndependent_of_finite [Finite J] {f : J → I → R} :
    IsThinlyIndependent R f ↔ LinearIndependent R f := by
  refine ⟨IsThinlyIndependent.linearIndependent, fun hlin ↦ ⟨IsThinFamily.of_finite f, ?_⟩⟩
  intro c hc
  let l : J →₀ R := Finsupp.equivFunOnFinite.symm c
  have hl0 : l = 0 := linearIndependent_iff.mp hlin l
    ((thinLinearCombination_coe_finsupp f l).symm.trans hc)
  ext j; simpa [l] using congr_arg (fun g : J →₀ R ↦ g j) hl0

end ThinFamiliesRing

namespace Matrix

/-! ### Row/column duality between matrices and thin families -/

section MatrixThinFamilyDuality

variable {I : Type u} {J : Type v} {R : Type w}

/-- The column family `j ↦ (i ↦ A i j)` of `A` is a thin family if and only if `A` is row-thin. -/
theorem isThinFamily_cols_iff [Zero R] {A : Matrix I J R} :
    IsThinFamily (fun j i ↦ A i j) ↔ A.IsRowThin := Iff.rfl

/-- The row family `i ↦ (j ↦ A i j)` of `A` is a thin family if and only if `A` is column-thin. -/
theorem isThinFamily_rows_iff [Zero R] {A : Matrix I J R} :
    IsThinFamily (fun i j ↦ A i j) ↔ A.IsColThin := Iff.rfl

/-- Over a commutative semiring, the thin linear combination of the columns of `A` with
coefficients `x` equals `A.thinMulVec x`. -/
theorem thinLinearCombination_cols [CommSemiring R] (A : Matrix I J R) (x : J → R) :
    thinLinearCombination (fun j i ↦ A i j) x = A.thinMulVec x := by
  ext i; simp only [thinLinearCombination_apply, thinMulVec_apply, mul_comm]

/-- Over a commutative semiring, the thin linear combination of the rows of `A` with coefficients
`y` equals `Aᵀ.thinMulVec y`. -/
theorem thinLinearCombination_rows [CommSemiring R] (A : Matrix I J R) (y : I → R) :
    thinLinearCombination (fun i j ↦ A i j) y = Aᵀ.thinMulVec y :=
  thinLinearCombination_cols Aᵀ y

/-- Over a commutative semiring, the column family of `A` is thinly linearly independent iff `A` is
row-thin and the homogeneous system `A.thinMulVec x = 0` has only the trivial solution `x = 0`. -/
theorem isThinlyIndependent_cols_iff [CommSemiring R] {A : Matrix I J R} :
    IsThinlyIndependent R (fun j i ↦ A i j) ↔
      A.IsRowThin ∧ ∀ x : J → R, A.thinMulVec x = 0 → x = 0 := by
  simp only [isThinlyIndependent_def, isThinFamily_cols_iff, thinLinearCombination_cols]

/-- Over a commutative semiring, the row family of `A` is thinly linearly independent iff `Aᵀ` is
row-thin (equivalently `A` is column-thin) and `Aᵀ.thinMulVec y = 0` implies `y = 0`. -/
theorem isThinlyIndependent_rows_iff [CommSemiring R] {A : Matrix I J R} :
    IsThinlyIndependent R (fun i j ↦ A i j) ↔
      Aᵀ.IsRowThin ∧ ∀ y : I → R, Aᵀ.thinMulVec y = 0 → y = 0 :=
  isThinlyIndependent_cols_iff (A := Aᵀ)

end MatrixThinFamilyDuality

/-! ### Concrete witnesses and sharpness counterexamples -/

section NatDiffWitness

/-- Infinite bidiagonal difference matrix `D : Matrix ℕ ℕ R` with `D n n = 1`, `D n (n + 1) = -1`,
and `0` elsewhere, encoding the infinite difference system `x n - x (n + 1) = b n`. -/
def natDiffMatrix (R : Type w) [Ring R] : Matrix ℕ ℕ R :=
  fun n m ↦ if m = n then 1 else if m = n + 1 then -1 else 0

private lemma support_natDiffMatrix_row_subset (R : Type w) [Ring R] (n : ℕ) :
    Function.support (natDiffMatrix R n) ⊆ ({n, n + 1} : Finset ℕ) := fun m hm ↦ by
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  by_contra hmn
  push Not at hmn
  exact hm (by simp [natDiffMatrix, hmn.1, hmn.2])

/-- The infinite difference matrix `Matrix.natDiffMatrix R` is row-thin. -/
theorem isRowThin_natDiffMatrix (R : Type w) [Ring R] : (natDiffMatrix R).IsRowThin := fun n ↦
  ({n, n + 1} : Finset ℕ).finite_toSet.subset (support_natDiffMatrix_row_subset R n)

/-- The infinite difference matrix `Matrix.natDiffMatrix R` is column-thin. -/
theorem isColThin_natDiffMatrix (R : Type w) [Ring R] : (natDiffMatrix R).IsColThin := fun m ↦ by
  refine ({m, m - 1} : Finset ℕ).finite_toSet.subset fun n hn ↦ ?_
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_contra hnm; push Not at hnm
  exact hn (by simp [natDiffMatrix, Ne.symm hnm.1, show m ≠ n + 1 by omega])

/-- Evaluating `Matrix.natDiffMatrix R` on `x : ℕ → R` yields `(D x) n = x n - x (n + 1)`. -/
theorem thinMulVec_natDiffMatrix (R : Type w) [Ring R] (x : ℕ → R) (n : ℕ) :
    (natDiffMatrix R).thinMulVec x n = x n - x (n + 1) := by
  rw [thinMulVec_eq_sum_of_support_subset x (support_natDiffMatrix_row_subset R n),
    Finset.sum_pair (by omega)]
  simp [natDiffMatrix, sub_eq_add_neg]

/-- The infinite difference system `x n - x (n + 1) = 1` (`n : ℕ`) over `ℚ` is thinly solvable,
witnessed globally by `x n = -(n : ℚ)`. -/
theorem isThinSolvable_natDiffMatrix_rat :
    (natDiffMatrix ℚ).IsThinSolvable (fun _ : ℕ ↦ (1 : ℚ)) :=
  ⟨isRowThin_natDiffMatrix ℚ, fun n : ℕ ↦ -(n : ℚ), by
    ext n; rw [thinMulVec_natDiffMatrix]; push_cast; ring⟩

end NatDiffWitness

section BezoutIntSharpness

/-- Coefficient matrix `Matrix ℕ (ℕ ⊕ ℕ) ℤ` for the Bézout `(2^n, 3^n)` row-thin system over `ℤ`:
row `0` encodes `x_0 + y_0`, row `2 n + 1` encodes `x_n - 2 x_{n+1}`, and row `2 n + 2` encodes
`y_n - 3 y_{n+1}`. -/
def bezoutThinMatrix : Matrix ℕ (ℕ ⊕ ℕ) ℤ
  | 0, Sum.inl 0 => 1
  | 0, Sum.inr 0 => 1
  | 0, _ => 0
  | i + 1, j =>
    if i % 2 = 0 then
      match j with
      | Sum.inl m => if m = i / 2 then 1 else if m = i / 2 + 1 then -2 else 0
      | Sum.inr _ => 0
    else
      match j with
      | Sum.inl _ => 0
      | Sum.inr m => if m = i / 2 then 1 else if m = i / 2 + 1 then -3 else 0

private lemma support_bezoutThinMatrix_zero_subset :
    Function.support (bezoutThinMatrix 0) ⊆ ({Sum.inl 0, Sum.inr 0} : Finset (ℕ ⊕ ℕ)) := by
  intro j hj
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  rcases j with (_ | _) | (_ | _) <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact (hj rfl).elim

private lemma support_bezoutThinMatrix_odd_subset (n : ℕ) :
    Function.support (bezoutThinMatrix (2 * n + 1)) ⊆
      ({Sum.inl n, Sum.inl (n + 1)} : Finset (ℕ ⊕ ℕ)) := by
  intro j hj
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  rcases j with m | m
  · by_contra hmn
    push Not at hmn
    exact hj (by simp [bezoutThinMatrix, hmod, hdiv, Sum.inl_injective.ne_iff.mp hmn.1,
      Sum.inl_injective.ne_iff.mp hmn.2])
  · exact (hj (by simp [bezoutThinMatrix, hmod])).elim

private lemma support_bezoutThinMatrix_even_succ_subset (n : ℕ) :
    Function.support (bezoutThinMatrix (2 * n + 2)) ⊆
      ({Sum.inr n, Sum.inr (n + 1)} : Finset (ℕ ⊕ ℕ)) := by
  intro j hj
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rcases j with m | m
  · exact (hj (by simp [bezoutThinMatrix])).elim
  · by_contra hmn
    push Not at hmn
    exact hj (by simp [bezoutThinMatrix, hdiv, Sum.inr_injective.ne_iff.mp hmn.1,
      Sum.inr_injective.ne_iff.mp hmn.2])

/-- The Bézout matrix `Matrix.bezoutThinMatrix` is row-thin. -/
theorem isRowThin_bezoutThinMatrix : bezoutThinMatrix.IsRowThin := fun i ↦ by
  rcases i with _ | i
  · exact (Finset.finite_toSet _).subset support_bezoutThinMatrix_zero_subset
  · by_cases h : i % 2 = 0
    · rw [show i + 1 = 2 * (i / 2) + 1 by omega]
      exact (Finset.finite_toSet _).subset (support_bezoutThinMatrix_odd_subset (i / 2))
    · rw [show i + 1 = 2 * (i / 2) + 2 by omega]
      exact (Finset.finite_toSet _).subset (support_bezoutThinMatrix_even_succ_subset (i / 2))

private lemma thinMulVec_bezoutThinMatrix_zero (z : ℕ ⊕ ℕ → ℤ) :
    bezoutThinMatrix.thinMulVec z 0 = z (Sum.inl 0) + z (Sum.inr 0) := by
  rw [thinMulVec_eq_sum_of_support_subset z support_bezoutThinMatrix_zero_subset,
    Finset.sum_pair Sum.inl_ne_inr]
  simp [bezoutThinMatrix]

private lemma thinMulVec_bezoutThinMatrix_odd (z : ℕ ⊕ ℕ → ℤ) (n : ℕ) :
    bezoutThinMatrix.thinMulVec z (2 * n + 1) = z (Sum.inl n) - 2 * z (Sum.inl (n + 1)) := by
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  rw [thinMulVec_eq_sum_of_support_subset z (support_bezoutThinMatrix_odd_subset n),
    Finset.sum_pair (Sum.inl_injective.ne (by omega))]
  simp [bezoutThinMatrix, hmod, hdiv]; ring

private lemma thinMulVec_bezoutThinMatrix_even_succ (z : ℕ ⊕ ℕ → ℤ) (n : ℕ) :
    bezoutThinMatrix.thinMulVec z (2 * n + 2) = z (Sum.inr n) - 3 * z (Sum.inr (n + 1)) := by
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [thinMulVec_eq_sum_of_support_subset z (support_bezoutThinMatrix_even_succ_subset n),
    Finset.sum_pair (Sum.inr_injective.ne (by omega))]
  simp [bezoutThinMatrix, hdiv]; ring

private lemma int_eq_zero_of_forall_pow_dvd {a : ℤ} {k : ℕ} (hk : 2 ≤ k)
    (hdvd : ∀ N : ℕ, ∃ q : ℤ, a = (k : ℤ) ^ N * q) : a = 0 := by
  by_contra ha
  obtain ⟨q, hq⟩ := hdvd a.natAbs
  have hq0 : q ≠ 0 := by rintro rfl; exact ha (by rw [hq, mul_zero])
  have hq_pos : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq0
  have habs : a.natAbs = k ^ a.natAbs * q.natAbs := by
    conv_lhs => rw [hq]
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hpow_le : 2 ^ a.natAbs ≤ k ^ a.natAbs := Nat.pow_le_pow_left hk a.natAbs
  have hlt : a.natAbs < 2 ^ a.natAbs := Nat.lt_two_pow_self
  have hle : k ^ a.natAbs ≤ k ^ a.natAbs * q.natAbs := Nat.le_mul_of_pos_right _ hq_pos
  omega

/-- Every finite subsystem `F : Finset ℕ` of `bezoutThinMatrix z = Pi.single 0 1` is solvable over
`ℤ` via Bézout's identity for `gcd(2^N, 3^N) = 1`. -/
theorem forall_finset_exists_thinMulVec_bezoutThinMatrix (F : Finset ℕ) :
    ∃ z : ℕ ⊕ ℕ → ℤ,
      ∀ i ∈ F, bezoutThinMatrix.thinMulVec z i = (Pi.single 0 1 : ℕ → ℤ) i := by
  let N : ℕ := F.sup id + 1
  have hcop : Nat.Coprime (2 ^ N) (3 ^ N) := (by decide : Nat.Coprime 2 3).pow N N
  have hbezout :
      ((2 ^ N : ℕ) : ℤ) * Nat.gcdA (2 ^ N) (3 ^ N) +
        ((3 ^ N : ℕ) : ℤ) * Nat.gcdB (2 ^ N) (3 ^ N) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one]; rfl
  let u : ℤ := Nat.gcdA (2 ^ N) (3 ^ N)
  let v : ℤ := Nat.gcdB (2 ^ N) (3 ^ N)
  refine ⟨fun j ↦ match j with
    | Sum.inl m => if m ≤ N then u * (2 : ℤ) ^ (N - m) else 0
    | Sum.inr m => if m ≤ N then v * (3 : ℤ) ^ (N - m) else 0, ?_⟩
  intro i hi
  have hi_lt : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  rcases i with _ | i
  · rw [thinMulVec_bezoutThinMatrix_zero, Pi.single_eq_same]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    push_cast at hbezout
    exact (by ring : u * (2 : ℤ) ^ N + v * (3 : ℤ) ^ N =
      (2 : ℤ) ^ N * u + (3 : ℤ) ^ N * v).trans hbezout
  · let n : ℕ := i / 2
    have hn_le : n ≤ N := by omega
    have hn1_le : n + 1 ≤ N := by omega
    have hsub_exp : N - n = N - (n + 1) + 1 := by omega
    by_cases hpar : i % 2 = 0
    · rw [show i + 1 = 2 * n + 1 by omega, thinMulVec_bezoutThinMatrix_odd,
        Pi.single_eq_of_ne (by omega)]
      simp only [hn_le, hn1_le, ↓reduceIte, hsub_exp, pow_succ]; ring
    · rw [show i + 1 = 2 * n + 2 by omega, thinMulVec_bezoutThinMatrix_even_succ,
        Pi.single_eq_of_ne (by omega)]
      simp only [hn_le, hn1_le, ↓reduceIte, hsub_exp, pow_succ]; ring

/-- The full row-thin system `bezoutThinMatrix z = Pi.single 0 1` has no global solution in `ℤ`. -/
theorem not_exists_thinMulVec_bezoutThinMatrix :
    ¬ ∃ z : ℕ ⊕ ℕ → ℤ, bezoutThinMatrix.thinMulVec z = Pi.single 0 1 := by
  rintro ⟨z, hz⟩
  have hz0 : z (Sum.inl 0) + z (Sum.inr 0) = 1 := by
    have h0 := congr_fun hz 0
    rwa [thinMulVec_bezoutThinMatrix_zero, Pi.single_eq_same] at h0
  have hx_pow : ∀ N : ℕ, ∃ q : ℤ, z (Sum.inl 0) = ((2 : ℕ) : ℤ) ^ N * q := fun N ↦
    ⟨z (Sum.inl N), by
      induction N with
      | zero => simp
      | succ N ih =>
        have hrow := congr_fun hz (2 * N + 1)
        rw [thinMulVec_bezoutThinMatrix_odd, Pi.single_eq_of_ne (by omega)] at hrow
        rw [ih, sub_eq_zero.mp hrow, pow_succ]; push_cast; ring⟩
  have hy_pow : ∀ N : ℕ, ∃ q : ℤ, z (Sum.inr 0) = ((3 : ℕ) : ℤ) ^ N * q := fun N ↦
    ⟨z (Sum.inr N), by
      induction N with
      | zero => simp
      | succ N ih =>
        have hrow := congr_fun hz (2 * N + 2)
        rw [thinMulVec_bezoutThinMatrix_even_succ, Pi.single_eq_of_ne (by omega)] at hrow
        rw [ih, sub_eq_zero.mp hrow, pow_succ]; push_cast; ring⟩
  have hx0 : z (Sum.inl 0) = 0 := int_eq_zero_of_forall_pow_dvd (k := 2) (by omega) hx_pow
  have hy0 : z (Sum.inr 0) = 0 := int_eq_zero_of_forall_pow_dvd (k := 3) (by omega) hy_pow
  omega

/-- Sharpness of the division-ring hypothesis in the Cowen–Emerson compactness theorem: over `ℤ`,
`Matrix.bezoutThinMatrix` is row-thin and solvable on every finite subset of equations, yet admits
no global solution in `ℤ`. -/
theorem bezoutThinMatrix_compactness_counterexample :
    bezoutThinMatrix.IsRowThin ∧
      (∀ F : Finset ℕ, ∃ z : ℕ ⊕ ℕ → ℤ,
        ∀ i ∈ F, bezoutThinMatrix.thinMulVec z i = (Pi.single 0 1 : ℕ → ℤ) i) ∧
      ¬ ∃ z : ℕ ⊕ ℕ → ℤ, bezoutThinMatrix.thinMulVec z = Pi.single 0 1 :=
  ⟨isRowThin_bezoutThinMatrix, forall_finset_exists_thinMulVec_bezoutThinMatrix,
    not_exists_thinMulVec_bezoutThinMatrix⟩

end BezoutIntSharpness

end Matrix

section ZMod2ThinIndependenceSeparation

/-- Family of functions in `ℕ → ZMod 2` indexed by `Option ℕ`, mapping `none` to the constant-`1`
sequence and `some n` to the `n`-th standard unit vector `Pi.single n 1`. -/
def zmod2UnitOnesFamily : Option ℕ → ℕ → ZMod 2
  | none => fun _ ↦ 1
  | some n => Pi.single n 1

private lemma support_zmod2UnitOnesFamily_subset (i : ℕ) :
    (Function.support fun j : Option ℕ ↦ zmod2UnitOnesFamily j i) ⊆
      ({none, some i} : Finset (Option ℕ)) := by
  intro j hj
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  rcases j with _ | n
  · exact Or.inl rfl
  · refine Or.inr (congr_arg some ?_)
    by_contra hni
    exact hj (by simp [zmod2UnitOnesFamily, Pi.single_eq_of_ne (Ne.symm hni)])

/-- The family `zmod2UnitOnesFamily` in `ℕ → ZMod 2` is a thin family. -/
theorem isThinFamily_zmod2UnitOnesFamily : IsThinFamily zmod2UnitOnesFamily := fun i ↦
  (Finset.finite_toSet _).subset (support_zmod2UnitOnesFamily_subset i)

/-- The family `zmod2UnitOnesFamily` in `ℕ → ZMod 2` is finitarily linearly independent over
`ZMod 2`. -/
theorem linearIndependent_zmod2UnitOnesFamily :
    LinearIndependent (ZMod 2) zmod2UnitOnesFamily := by
  rw [linearIndependent_iff]
  intro l hl
  let S : Finset ℕ := l.support.biUnion fun j ↦ match j with | none => ∅ | some n => {n}
  let m : ℕ := S.sup id + 1
  have hm_notMem : some m ∉ l.support := fun hm ↦ by
    have hm_le : m ≤ S.sup id :=
      Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨some m, hm, Finset.mem_singleton_self m⟩)
    omega
  have hnone : l none = 0 := by
    have heval := congr_fun hl m
    rw [← thinLinearCombination_coe_finsupp,
      thinLinearCombination_eq_sum_of_support_subset _ (support_zmod2UnitOnesFamily_subset m),
      Finset.sum_pair (by simp)] at heval
    simpa [zmod2UnitOnesFamily, Finsupp.notMem_support_iff.mp hm_notMem] using heval
  ext (_ | n)
  · exact hnone
  · have heval := congr_fun hl n
    rw [← thinLinearCombination_coe_finsupp,
      thinLinearCombination_eq_sum_of_support_subset _ (support_zmod2UnitOnesFamily_subset n),
      Finset.sum_pair (by simp)] at heval
    simpa [zmod2UnitOnesFamily, hnone] using heval

/-- The family `zmod2UnitOnesFamily` in `ℕ → ZMod 2` is not thinly linearly independent over
`ZMod 2`. -/
theorem not_isThinlyIndependent_zmod2UnitOnesFamily :
    ¬ IsThinlyIndependent (ZMod 2) zmod2UnitOnesFamily := by
  intro hthin
  let c : Option ℕ → ZMod 2 := fun _ ↦ 1
  have hc_comb : thinLinearCombination zmod2UnitOnesFamily c = 0 := by
    ext i
    rw [thinLinearCombination_eq_sum_of_support_subset c (support_zmod2UnitOnesFamily_subset i),
      Finset.sum_pair (by simp)]
    simp only [c, zmod2UnitOnesFamily, Pi.single_eq_same, Pi.zero_apply, one_mul]
    decide
  exact one_ne_zero (congr_fun (hthin.eq_zero_of_thinLinearCombination_eq_zero hc_comb) none)

/-- Separation between finitary linear independence and thin linear independence on infinite thin
families: `zmod2UnitOnesFamily` is a thin family and finitarily linearly independent over `ZMod 2`,
yet fails to be thinly linearly independent. -/
theorem zmod2UnitOnesFamily_thin_linearIndependent_not_thinlyIndependent :
    IsThinFamily zmod2UnitOnesFamily ∧
      LinearIndependent (ZMod 2) zmod2UnitOnesFamily ∧
      ¬ IsThinlyIndependent (ZMod 2) zmod2UnitOnesFamily :=
  ⟨isThinFamily_zmod2UnitOnesFamily, linearIndependent_zmod2UnitOnesFamily,
    not_isThinlyIndependent_zmod2UnitOnesFamily⟩

end ZMod2ThinIndependenceSeparation
