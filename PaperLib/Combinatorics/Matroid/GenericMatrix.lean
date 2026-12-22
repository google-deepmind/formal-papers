module

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.SetFamily.Shifting
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Column Matroids of Generic Matrices, Transversal Representability, and Column Shifting

This module develops column matroids of matrices via `Matroid.vectorMatroid`, support patterns and
algebraically independent (generic) matrices over commutative rings and fields, canonical generic
polynomial and rational-function matrices, the Mirsky–Perfect generic transversal matroid theorem
(including `[A | I]` and `[I | A]` block variants), and matrix column shifting together with the
generic matrix shift containment theorem and its strict-containment sharpness counterexamples.

## Main declarations

- `Matrix.colMatroid`, `Matrix.colMatroid_ground`, `Matrix.colMatroid_indep_iff`,
  `Matrix.colMatroid_indep_range_iff_det_ne_zero`, `Matrix.colMatroid_isBase_iff_det_ne_zero`,
  `Matrix.colMatroid_isBase_coe_finset_iff_det_ne_zero`, `Matrix.fullRankBases`,
  `Matrix.colMatroid_mul_of_isUnit_det`, `Matrix.colMatroid_submatrix_row_equiv`,
  `Matrix.colMatroid_submatrix_col_equiv`, `Matrix.colMatroidSubmatrixEquivIso`:
  column matroids of matrices, determinant characterization of full-rank bases, and invariance
  under left multiplication by invertible matrices and row/column permutations.
- `Matrix.HasSupportPattern`, `Matrix.IsGenericForSupport`, `Matrix.genericPolyMatrix`,
  `Matrix.isGenericForSupport_genericPolyMatrix`, `Matrix.genericFracMatrix`,
  `Matrix.isGenericForSupport_genericFracMatrix`: support patterns, generic matrices, canonical
  polynomial and fraction-field realizations, and nontrivial positive/negative witnesses.
- `Matrix.IsGenericForSupport.submatrix_det_ne_zero_iff`,
  `Matrix.IsGenericForSupport.colMatroid_indep_iff_isPartialTransversal`,
  `Matrix.IsGenericForSupport.colMatroid_eq_transversalMatroid`,
  `Matroid.transversalMatroid_isRepresentableOver_fractionRing`,
  `Matroid.exists_field_transversalMatroid_isRepresentableOver`,
  `Matrix.IsGenericForSupport.fromCols_one_colMatroid_eq_transversalMatroid`,
  `Matrix.IsGenericForSupport.one_fromCols_colMatroid_eq_transversalMatroid`:
  the Mirsky–Perfect generic transversal matroid theorem, representability of finite transversal
  matroids over extensions of any integral domain, and `[A | I]` / `[I | A]` block variants.
- `Matroid.IsFullTransversal`, `Matroid.fullTransversalsFinset`, `Matroid.supportShift`,
  `Matrix.colShift`, `Matrix.IsGenericForSupport.colShift`,
  `Matroid.fullTransversalsFinset_supportShift_subset_coordShift`,
  `Matrix.IsGenericForSupport.fullRankBases_colShift_subset_coordShift`,
  `Matrix.IsGenericForSupport.mem_coordShift_of_isBase_colShift`,
  `Matrix.genericFracMatrix_colShift_fullRankBases_ne_coordShift`,
  `Matrix.one_colShift_fullRankBases_ne_coordShift`:
  matrix and support column shifting, preservation of genericity, generic shift containment into
  `Finset.coordShift`, and strict-containment counterexamples.
-/

@[expose] public section

open Set Function

/-! ### 1. Column Matroids of Matrices and Linear Invariance -/

namespace Matrix

section ColMatroidBasic

variable {K : Type*} [DivisionRing K] {m n m' n' : Type*}

/-- The column matroid of a matrix `M : Matrix m n K` over a division ring `K`, defined as the
vector matroid on `Set.univ : Set n` of the column family `fun j i ↦ M i j`. -/
def colMatroid (M : Matrix m n K) : Matroid n :=
  Matroid.vectorMatroid K (fun j i ↦ M i j) Set.univ

/-- Definitional unfolding of `Matrix.colMatroid`. -/
theorem colMatroid_def (M : Matrix m n K) :
    M.colMatroid = Matroid.vectorMatroid K (fun j i ↦ M i j) Set.univ := rfl

/-- The ground set of `M.colMatroid` is `Set.univ`. -/
@[simp, grind =]
theorem colMatroid_ground (M : Matrix m n K) : M.colMatroid.E = Set.univ := rfl

/-- A set of column indices `I : Set n` is independent in `M.colMatroid` iff the corresponding
columns of `M` are `K`-linearly independent. -/
@[simp, grind =]
theorem colMatroid_indep_iff (M : Matrix m n K) {I : Set n} :
    M.colMatroid.Indep I ↔ LinearIndependent K (fun j : I ↦ fun i ↦ M i j) := by
  rw [colMatroid_def, Matroid.vectorMatroid_indep_iff, and_iff_right (subset_univ I)]

/-- Every column matroid over a division ring is finitary. -/
instance instFinitaryColMatroid (M : Matrix m n K) : M.colMatroid.Finitary := by
  dsimp [colMatroid]; infer_instance

/-- Every column matroid of a matrix with finitely many rows has finite rank. -/
instance instRankFiniteColMatroid [Finite m] (M : Matrix m n K) : M.colMatroid.RankFinite := by
  dsimp [colMatroid]; infer_instance

/-- Every column matroid of a matrix with finitely many columns is finite. -/
instance instFiniteColMatroid [Finite n] (M : Matrix m n K) : M.colMatroid.Finite :=
  ⟨Set.finite_univ⟩

/-- Every column matroid `M.colMatroid` is linearly representable over `K`. -/
theorem colMatroid_isRepresentableOver (M : Matrix m n K) : M.colMatroid.IsRepresentableOver K :=
  Matroid.vectorMatroid_isRepresentableOver K (fun j i ↦ M i j) Set.univ

/-- For finitely many rows `m`, the matroid subset rank `M.colMatroid.rk X` equals the `K`-finrank
of the span of the columns of `M` indexed by `X`. -/
theorem colMatroid_rk_eq_finrank [Finite m] (M : Matrix m n K) (X : Set n) :
    M.colMatroid.rk X = Module.finrank K ↥(Submodule.span K ((fun j i ↦ M i j) '' X)) := by
  have h := Matroid.vectorMatroid_rk_eq_finrank K (fun j i ↦ M i j) Set.univ X
  rw [inter_univ] at h
  exact h

/-- For `[Fintype m]`, the rank of `M.colMatroid` is at most `Fintype.card m`. -/
theorem colMatroid_rank_le [Fintype m] (M : Matrix m n K) :
    M.colMatroid.rank ≤ Fintype.card m := by
  rw [← Matroid.rk_ground, colMatroid_ground, colMatroid_rk_eq_finrank]
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_pi K)

/-- Permuting the rows of `M` by an equivalence `e : m' ≃ m` leaves `M.colMatroid` unchanged. -/
theorem colMatroid_submatrix_row_equiv (M : Matrix m n K) (e : m' ≃ m) :
    (M.submatrix e id).colMatroid = M.colMatroid :=
  Matroid.vectorMatroid_comp_of_injective (LinearEquiv.funCongrLeft K K e).toLinearMap
    (LinearEquiv.funCongrLeft K K e).injective (fun j i ↦ M i j) Set.univ

/-- Permuting the columns of `M` by an equivalence `e : n' ≃ n` transports the column matroid along
`e`: `(M.submatrix id e).colMatroid.mapEquiv e = M.colMatroid`. -/
theorem colMatroid_submatrix_col_equiv (M : Matrix m n K) (e : n' ≃ n) :
    (M.submatrix id e).colMatroid.mapEquiv e = M.colMatroid := by
  refine Matroid.ext_indep (by simp) fun I _ ↦ ?_
  rw [Matroid.mapEquiv_indep_iff, colMatroid_indep_iff, colMatroid_indep_iff]
  let g : ↑(e.symm '' I) ≃ I :=
    { toFun := fun x ↦ ⟨e x.val, by
        obtain ⟨y, hy, hxy⟩ := x.property
        rwa [← hxy, e.apply_symm_apply]⟩
      invFun := fun y ↦ ⟨e.symm y.val, mem_image_of_mem e.symm y.property⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  exact linearIndependent_equiv g (f := fun j : I ↦ fun i ↦ M i j.val)

/-- Bundled matroid isomorphism `(M.submatrix id e).colMatroid ≃ M.colMatroid` induced by a column
equivalence `e : n' ≃ n`. -/
def colMatroidSubmatrixEquivIso (M : Matrix m n K) (e : n' ≃ n) :
    (M.submatrix id e).colMatroid.Iso M.colMatroid :=
  Matroid.Iso.ofEquiv (colMatroid_submatrix_col_equiv M e)

/-- The underlying map of `colMatroidSubmatrixEquivIso M e` acts as `e` on column indices. -/
theorem colMatroidSubmatrixEquivIso_toEquiv_val (M : Matrix m n K) (e : n' ≃ n)
    (x : (M.submatrix id e).colMatroid.E) :
    ((M.colMatroidSubmatrixEquivIso e).toEquiv x : n) = e x.val := rfl

/-- Simultaneously permuting rows by `e₁ : m' ≃ m` and columns by `e₂ : n' ≃ n` transports the
column matroid along `e₂`. -/
theorem colMatroid_submatrix_equiv (M : Matrix m n K) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (M.submatrix e₁ e₂).colMatroid.mapEquiv e₂ = M.colMatroid := by
  change ((M.submatrix e₁ id).submatrix id e₂).colMatroid.mapEquiv e₂ = M.colMatroid
  rw [colMatroid_submatrix_col_equiv, colMatroid_submatrix_row_equiv]

/-- Any identity-augmented block matrix `Matrix.fromCols A 1` has full row rank `Fintype.card m`. -/
theorem fromCols_one_colMatroid_rank [Fintype m] [DecidableEq m] (A : Matrix m n K) :
    (Matrix.fromCols A (1 : Matrix m m K)).colMatroid.rank = Fintype.card m := by
  refine le_antisymm (colMatroid_rank_le _) ?_
  have hind : (Matrix.fromCols A (1 : Matrix m m K)).colMatroid.Indep (Set.range Sum.inr) := by
    rw [colMatroid_indep_iff]
    let e : m ≃ Set.range (Sum.inr : m → n ⊕ m) := Equiv.ofInjective Sum.inr Sum.inr_injective
    have hfun : (fun x : Set.range (Sum.inr : m → n ⊕ m) ↦
        fun i : m ↦ (Matrix.fromCols A (1 : Matrix m m K)) i x.val) ∘ e = Pi.basisFun K m := by
      ext r i
      change (Matrix.fromCols A (1 : Matrix m m K)) i (Sum.inr r) = Pi.basisFun K m r i
      simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
    exact (linearIndependent_equiv e).mp (by rw [hfun]; exact (Pi.basisFun K m).linearIndependent)
  have hle := hind.encard_le_eRank
  rw [← (Matrix.fromCols A (1 : Matrix m m K)).colMatroid.cast_rank_eq,
    ← (Set.finite_range Sum.inr).cast_ncard_eq, Set.ncard_range_of_injective Sum.inr_injective,
    Nat.card_eq_fintype_card] at hle
  exact Nat.cast_le.mp hle

end ColMatroidBasic

section ColMatroidField

variable {K : Type*} [Field K] {m n : Type*}

/-- Left multiplication by an invertible square matrix `U` (`IsUnit U.det`) leaves `M.colMatroid`
invariant. -/
theorem colMatroid_mul_of_isUnit_det [Fintype m] [DecidableEq m] {U : Matrix m m K}
    (hU : IsUnit U.det) (M : Matrix m n K) : (U * M).colMatroid = M.colMatroid := by
  have hinj : Injective U.mulVecLin := fun x y hxy ↦ by
    have hmul := congr_arg (U⁻¹ *ᵥ ·) hxy
    simpa [mulVecLin_apply, mulVec_mulVec, nonsing_inv_mul U hU] using hmul
  have hcomp : (fun j i ↦ (U * M) i j) = U.mulVecLin ∘ (fun j i ↦ M i j) := by
    ext j i; exact Matrix.mul_apply
  rw [colMatroid_def, colMatroid_def, hcomp]
  exact Matroid.vectorMatroid_comp_of_injective U.mulVecLin hinj (fun j i ↦ M i j) Set.univ

/-- For an injective map `f : m → n`, the column set `Set.range f` is independent in `M.colMatroid`
iff the square submatrix `M.submatrix id f` has nonzero determinant. -/
theorem colMatroid_indep_range_iff_det_ne_zero [Fintype m] [DecidableEq m] (M : Matrix m n K)
    {f : m → n} (hf : Injective f) :
    M.colMatroid.Indep (Set.range f) ↔ (M.submatrix id f).det ≠ 0 := by
  rw [colMatroid_indep_iff, ← nonsingular_iff_det_ne_zero, ← linearIndependent_col_iff]
  exact (linearIndependent_equiv (Equiv.ofInjective f hf)
    (f := fun j : Set.range f ↦ fun i ↦ M i j.val)).symm

/-- If the square submatrix `M.submatrix id f` has nonzero determinant, then `Set.range f` is a
base of `M.colMatroid`. -/
theorem colMatroid_isBase_of_det_ne_zero [Fintype m] [DecidableEq m] (M : Matrix m n K)
    {f : m → n} (hdet : (M.submatrix id f).det ≠ 0) : M.colMatroid.IsBase (Set.range f) := by
  have hcol : LinearIndependent K (M.submatrix id f).col :=
    (nonsingular_iff_det_ne_zero.mpr hdet).linearIndependent_col
  have hf : Injective f := fun j₁ j₂ h12 ↦
    hcol.injective (funext fun i ↦ by simp [Matrix.col, h12])
  have hind : M.colMatroid.Indep (Set.range f) :=
    (colMatroid_indep_range_iff_det_ne_zero M hf).mpr hdet
  refine hind.isBase_of_forall_insert fun e he ↦ ?_
  by_contra hins
  have hle := hins.encard_le_eRank
  have hrank : M.colMatroid.eRank ≤ Fintype.card m := by
    rw [← M.colMatroid.cast_rank_eq]
    exact Nat.cast_le.mpr (colMatroid_rank_le M)
  have hcard : (insert e (Set.range f)).encard = (Fintype.card m : ℕ∞) + 1 := by
    rw [Set.encard_insert_of_notMem he.2, ← (Set.finite_range f).cast_ncard_eq,
      Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card]
  have hlt : (Fintype.card m : ℕ∞) < (Fintype.card m : ℕ∞) + 1 := by
    exact_mod_cast Nat.lt_succ_self (Fintype.card m)
  exact not_lt_of_ge (hle.trans hrank) (hcard ▸ hlt)

/-- For any column subset `B : Set n` equipped with an equivalence `e : m ≃ B`, `B` is a base of
`M.colMatroid` iff the corresponding `m × m` submatrix has nonzero determinant. -/
theorem colMatroid_isBase_iff_det_ne_zero [Fintype m] [DecidableEq m] (M : Matrix m n K)
    {B : Set n} (e : m ≃ B) :
    M.colMatroid.IsBase B ↔ (M.submatrix id (fun j ↦ (e j : n))).det ≠ 0 := by
  have hrange : Set.range (fun j : m ↦ (e j : n)) = B := by
    ext x; refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hinj : Injective (fun j : m ↦ (e j : n)) := Subtype.val_injective.comp e.injective
  refine ⟨fun hB ↦ (colMatroid_indep_range_iff_det_ne_zero M hinj).mp (hrange.symm ▸ hB.indep),
    fun hdet ↦ hrange ▸ colMatroid_isBase_of_det_ne_zero M hdet⟩

/-- When `M` has full row rank (`M.colMatroid.rank = Fintype.card m`), a finite column subset
`B : Finset n` is a base of `M.colMatroid` iff `B.card = Fintype.card m` and every square
submatrix on columns `B` has nonzero determinant. -/
theorem colMatroid_isBase_coe_finset_iff_det_ne_zero [Fintype m] [DecidableEq m]
    (M : Matrix m n K) (hrk : M.colMatroid.rank = Fintype.card m) (B : Finset n) :
    M.colMatroid.IsBase (B : Set n) ↔
      B.card = Fintype.card m ∧ ∀ e : m ≃ B, (M.submatrix id (fun j ↦ (e j : n))).det ≠ 0 := by
  refine ⟨fun hB ↦ ⟨?_, fun e ↦ (colMatroid_isBase_iff_det_ne_zero M e).mp hB⟩, ?_⟩
  · have hnc : (B : Set n).ncard = M.colMatroid.rank := hB.ncard_eq_rank
    rwa [Set.ncard_coe_finset, hrk] at hnc
  · rintro ⟨hcard, hall⟩
    obtain ⟨e⟩ := Fintype.card_eq.mp (show Fintype.card m = Fintype.card B by
      rw [Fintype.card_coe, hcard])
    exact (colMatroid_isBase_iff_det_ne_zero M e).mpr (hall e)

/-- The finite set of `Nat.card m`-element column subsets `B : Finset n` whose columns in `M` are
linearly independent (equivalently, yield a nonsingular `m × m` submatrix). When `M` has full row
rank, this is the collection of all bases of `M.colMatroid`; otherwise it is empty. -/
noncomputable def fullRankBases [Fintype n] (M : Matrix m n K) :
    Finset (Finset n) :=
  @Finset.filter (Finset n) (fun B ↦ M.colMatroid.Indep (B : Set n) ∧ B.card = Nat.card m)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Matrix.fullRankBases`. -/
theorem fullRankBases_def [Fintype n] (M : Matrix m n K) :
    M.fullRankBases =
      @Finset.filter (Finset n) (fun B ↦ M.colMatroid.Indep (B : Set n) ∧ B.card = Nat.card m)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `Matrix.fullRankBases`. -/
@[simp, grind =]
theorem mem_fullRankBases_iff [Fintype n] (M : Matrix m n K)
    {B : Finset n} :
    B ∈ M.fullRankBases ↔ M.colMatroid.Indep (B : Set n) ∧ B.card = Nat.card m := by
  classical
  simp [fullRankBases]

/-- Determinant characterization of membership in `Matrix.fullRankBases`. -/
theorem mem_fullRankBases_iff_exists_det_ne_zero [Fintype m] [DecidableEq m] [Fintype n]
    (M : Matrix m n K) {B : Finset n} :
    B ∈ M.fullRankBases ↔ ∃ e : m ≃ B, (M.submatrix id (fun j ↦ (e j : n))).det ≠ 0 := by
  rw [mem_fullRankBases_iff, Nat.card_eq_fintype_card]
  refine ⟨fun ⟨hind, hcard⟩ ↦ ?_, fun ⟨e, hdet⟩ ↦ ?_⟩
  · obtain ⟨e⟩ := Fintype.card_eq.mp (show Fintype.card m = Fintype.card B by
      rw [Fintype.card_coe, hcard])
    have hrange : Set.range (fun j : m ↦ (e j : n)) = (B : Set n) := by
      ext x; refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    exact ⟨e, (colMatroid_indep_range_iff_det_ne_zero M
      (Subtype.val_injective.comp e.injective)).mp (hrange.symm ▸ hind)⟩
  · have hB := (colMatroid_isBase_iff_det_ne_zero M e).mpr hdet
    exact ⟨hB.indep, by simpa [Fintype.card_coe] using (Fintype.card_congr e).symm⟩

/-- When `M` has full row rank (`M.colMatroid.rank = Nat.card m`), `M.fullRankBases` consists
precisely of the bases of `M.colMatroid`. -/
theorem mem_fullRankBases_iff_isBase [Finite m] [Fintype n] (M : Matrix m n K)
    (hrk : M.colMatroid.rank = Nat.card m) {B : Finset n} :
    B ∈ M.fullRankBases ↔ M.colMatroid.IsBase (B : Set n) := by
  classical
  cases nonempty_fintype m
  rw [mem_fullRankBases_iff_exists_det_ne_zero]
  refine ⟨fun ⟨e, hdet⟩ ↦ (colMatroid_isBase_iff_det_ne_zero M e).mpr hdet, fun hB ↦ ?_⟩
  have hcard : B.card = Fintype.card m := by
    have hnc : (B : Set n).ncard = M.colMatroid.rank := hB.ncard_eq_rank
    rwa [Set.ncard_coe_finset, hrk, Nat.card_eq_fintype_card] at hnc
  obtain ⟨e⟩ := Fintype.card_eq.mp (show Fintype.card m = Fintype.card B by
    rw [Fintype.card_coe, hcard])
  exact ⟨e, (colMatroid_isBase_iff_det_ne_zero M e).mp hB⟩

end ColMatroidField

/-! ### 2. Support Patterns and Generic Matrices -/

section SupportPattern

variable {R : Type*} [Zero R] {m n m' n' : Type*}

/-- A matrix `M : Matrix m n R` has support pattern `A : m → Set n` if its nonzero entries occur
precisely at positions `(i, j)` with `j ∈ A i`. -/
def HasSupportPattern (A : m → Set n) (M : Matrix m n R) : Prop :=
  ∀ i j, M i j ≠ 0 ↔ j ∈ A i

/-- Definitional unfolding of `Matrix.HasSupportPattern`. -/
theorem hasSupportPattern_def (A : m → Set n) (M : Matrix m n R) :
    M.HasSupportPattern A = (∀ i j, M i j ≠ 0 ↔ j ∈ A i) := rfl

/-- Entrywise characterization of `Matrix.HasSupportPattern`. -/
@[grind =]
theorem hasSupportPattern_iff {A : m → Set n} {M : Matrix m n R} :
    M.HasSupportPattern A ↔ ∀ i j, M i j ≠ 0 ↔ j ∈ A i := Iff.rfl

/-- An entry of a matrix with support pattern `A` vanishes iff its column lies outside `A i`. -/
theorem HasSupportPattern.apply_eq_zero_iff {A : m → Set n} {M : Matrix m n R}
    (hM : M.HasSupportPattern A) (i : m) (j : n) : M i j = 0 ↔ j ∉ A i :=
  not_iff_not.mp (by simpa using hM i j)

/-- Restricting a matrix with support pattern `A` along `f` and `g` yields support pattern
`fun i ↦ g ⁻¹' A (f i)`. -/
theorem HasSupportPattern.submatrix {A : m → Set n} {M : Matrix m n R}
    (hM : M.HasSupportPattern A) (f : m' → m) (g : n' → n) :
    (M.submatrix f g).HasSupportPattern (fun i ↦ g ⁻¹' A (f i)) :=
  fun i j ↦ hM (f i) (g j)

end SupportPattern

section GenericMatrixDef

/-- A matrix `M : Matrix m n R` over a `k`-algebra `R` is *`k`-generic for support pattern `A`* if
it has support pattern `A` and its nonzero entries `{M i j | j ∈ A i}` are algebraically
independent over `k`. -/
def IsGenericForSupport (k : Type*) {R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {m n : Type*} (A : m → Set n) (M : Matrix m n R) : Prop :=
  M.HasSupportPattern A ∧
    AlgebraicIndependent k (fun p : {p : m × n // p.2 ∈ A p.1} ↦ M p.val.1 p.val.2)

/-- Definitional unfolding of `Matrix.IsGenericForSupport`. -/
theorem isGenericForSupport_def (k : Type*) {R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {m n : Type*} (A : m → Set n) (M : Matrix m n R) :
    M.IsGenericForSupport k A =
      (M.HasSupportPattern A ∧
        AlgebraicIndependent k (fun p : {p : m × n // p.2 ∈ A p.1} ↦ M p.val.1 p.val.2)) := rfl

end GenericMatrixDef

section GenericMatrixLemmas

variable {k R S : Type*} [CommRing k] [CommRing R] [Algebra k R] {m n m' n' : Type*}

/-- Characterization of `Matrix.IsGenericForSupport`. -/
@[grind =]
theorem isGenericForSupport_iff {A : m → Set n} {M : Matrix m n R} :
    M.IsGenericForSupport k A ↔
      M.HasSupportPattern A ∧
        AlgebraicIndependent k (fun p : {p : m × n // p.2 ∈ A p.1} ↦ M p.val.1 p.val.2) := Iff.rfl

/-- Applying an injective `k`-algebra homomorphism entrywise preserves `IsGenericForSupport k A`. -/
theorem IsGenericForSupport.map_algHom [CommRing S] [Algebra k S] {A : m → Set n}
    {M : Matrix m n R} (hM : M.IsGenericForSupport k A) (φ : R →ₐ[k] S) (hφ : Injective φ) :
    (M.map φ).IsGenericForSupport k A :=
  ⟨fun i j ↦ by rw [map_apply, ← map_zero φ, hφ.ne_iff]; exact hM.1 i j, hM.2.map' hφ⟩

/-- Restricting a `k`-generic matrix along injective row and column maps preserves genericity for
the pulled-back support pattern. -/
theorem IsGenericForSupport.submatrix_injective {A : m → Set n} {M : Matrix m n R}
    (hM : M.IsGenericForSupport k A) {f : m' → m} {g : n' → n}
    (hf : Injective f) (hg : Injective g) :
    (M.submatrix f g).IsGenericForSupport k (fun i ↦ g ⁻¹' A (f i)) := by
  refine ⟨hM.1.submatrix f g, ?_⟩
  let ι : {p : m' × n' // p.2 ∈ g ⁻¹' A (f p.1)} → {p : m × n // p.2 ∈ A p.1} :=
    fun p ↦ ⟨(f p.val.1, g p.val.2), p.property⟩
  have hι : Injective ι := fun p q hpq ↦ Subtype.ext <| Prod.ext
    (hf (congr_arg (fun x ↦ x.val.1) hpq)) (hg (congr_arg (fun x ↦ x.val.2) hpq))
  exact hM.2.comp ι hι

/-- Restricting a `k`-generic matrix along an injective row map preserves genericity. -/
theorem IsGenericForSupport.submatrix_row_injective {A : m → Set n} {M : Matrix m n R}
    (hM : M.IsGenericForSupport k A) {f : m' → m} (hf : Injective f) :
    (M.submatrix f id).IsGenericForSupport k (fun i ↦ A (f i)) :=
  hM.submatrix_injective hf injective_id

end GenericMatrixLemmas

section GenericMatrixConstructions

/-- The canonical generic polynomial matrix for support pattern `A : m → Set n` over a commutative
ring `k`, placing the indeterminate `MvPolynomial.X ⟨(i, j), h⟩` at `(i, j)` when `j ∈ A i` and `0`
otherwise. -/
noncomputable def genericPolyMatrix (k : Type*) [CommRing k] {m n : Type*} (A : m → Set n)
    [∀ i, DecidablePred (· ∈ A i)] :
    Matrix m n (MvPolynomial {p : m × n // p.2 ∈ A p.1} k) :=
  Matrix.of fun i j ↦ if h : j ∈ A i then MvPolynomial.X ⟨(i, j), h⟩ else 0

/-- Definitional unfolding of `Matrix.genericPolyMatrix`. -/
theorem genericPolyMatrix_def (k : Type*) [CommRing k] {m n : Type*} (A : m → Set n)
    [∀ i, DecidablePred (· ∈ A i)] :
    genericPolyMatrix k A =
      Matrix.of (fun i j ↦ if h : j ∈ A i then MvPolynomial.X ⟨(i, j), h⟩ else 0) := rfl

/-- Evaluation of `genericPolyMatrix k A` on a position in the support `j ∈ A i`. -/
@[simp]
theorem genericPolyMatrix_apply_of_mem (k : Type*) [CommRing k] {m n : Type*} (A : m → Set n)
    [∀ i, DecidablePred (· ∈ A i)] {i : m} {j : n} (h : j ∈ A i) :
    genericPolyMatrix k A i j = MvPolynomial.X ⟨(i, j), h⟩ := by
  simp [genericPolyMatrix, h]

/-- Evaluation of `genericPolyMatrix k A` on a position outside the support `j ∉ A i`. -/
@[simp]
theorem genericPolyMatrix_apply_of_notMem (k : Type*) [CommRing k] {m n : Type*} (A : m → Set n)
    [∀ i, DecidablePred (· ∈ A i)] {i : m} {j : n} (h : j ∉ A i) :
    genericPolyMatrix k A i j = 0 := by
  simp [genericPolyMatrix, h]

/-- Over any nontrivial commutative ring `k`, `genericPolyMatrix k A` is `k`-generic for `A`. -/
theorem isGenericForSupport_genericPolyMatrix (k : Type*) [CommRing k] [Nontrivial k]
    {m n : Type*} (A : m → Set n) [∀ i, DecidablePred (· ∈ A i)] :
    (genericPolyMatrix k A).IsGenericForSupport k A := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · by_cases h : j ∈ A i <;> simp [h, MvPolynomial.X_ne_zero]
  · have hfun : (fun p : {p : m × n // p.2 ∈ A p.1} ↦ genericPolyMatrix k A p.val.1 p.val.2) =
        MvPolynomial.X := funext fun p ↦ genericPolyMatrix_apply_of_mem k A p.property
    rw [hfun]
    exact MvPolynomial.algebraicIndependent_X _ k

/-- The canonical generic matrix over the total ring of fractions
`FractionRing (MvPolynomial {p : m × n // p.2 ∈ A p.1} k)` for a commutative ring `k`. -/
noncomputable def genericFracMatrix (k : Type*) [CommRing k] {m n : Type*}
    (A : m → Set n) [∀ i, DecidablePred (· ∈ A i)] :
    Matrix m n (FractionRing (MvPolynomial {p : m × n // p.2 ∈ A p.1} k)) :=
  (genericPolyMatrix k A).map
    (algebraMap (MvPolynomial {p : m × n // p.2 ∈ A p.1} k)
      (FractionRing (MvPolynomial {p : m × n // p.2 ∈ A p.1} k)))

/-- Definitional unfolding of `Matrix.genericFracMatrix`. -/
theorem genericFracMatrix_def (k : Type*) [CommRing k] {m n : Type*}
    (A : m → Set n) [∀ i, DecidablePred (· ∈ A i)] :
    genericFracMatrix k A =
      (genericPolyMatrix k A).map
        (algebraMap (MvPolynomial {p : m × n // p.2 ∈ A p.1} k)
          (FractionRing (MvPolynomial {p : m × n // p.2 ∈ A p.1} k))) := rfl

/-- Evaluation of `genericFracMatrix k A` on a position in the support `j ∈ A i`. -/
@[simp]
theorem genericFracMatrix_apply_of_mem (k : Type*) [CommRing k] {m n : Type*}
    (A : m → Set n) [∀ i, DecidablePred (· ∈ A i)] {i : m} {j : n} (h : j ∈ A i) :
    genericFracMatrix k A i j =
      algebraMap (MvPolynomial {p : m × n // p.2 ∈ A p.1} k)
        (FractionRing (MvPolynomial {p : m × n // p.2 ∈ A p.1} k))
        (MvPolynomial.X ⟨(i, j), h⟩) := by
  simp [genericFracMatrix, h]

/-- Evaluation of `genericFracMatrix k A` on a position outside the support `j ∉ A i`. -/
@[simp]
theorem genericFracMatrix_apply_of_notMem (k : Type*) [CommRing k] {m n : Type*}
    (A : m → Set n) [∀ i, DecidablePred (· ∈ A i)] {i : m} {j : n} (h : j ∉ A i) :
    genericFracMatrix k A i j = 0 := by
  simp [genericFracMatrix, h]

/-- Over any integral domain `k`, `genericFracMatrix k A` is `k`-generic for `A`. -/
theorem isGenericForSupport_genericFracMatrix (k : Type*) [CommRing k] [IsDomain k]
    {m n : Type*} (A : m → Set n) [∀ i, DecidablePred (· ∈ A i)] :
    (genericFracMatrix k A).IsGenericForSupport k A := by
  let P := MvPolynomial {p : m × n // p.2 ∈ A p.1} k
  exact (isGenericForSupport_genericPolyMatrix k A).map_algHom
    (IsScalarTower.toAlgHom k P (FractionRing P)) (IsFractionRing.injective P (FractionRing P))

/-- Positive and negative witnesses for `Matrix.HasSupportPattern` on any nontrivial semiring. -/
theorem exists_hasSupportPattern_and_not_hasSupportPattern (R : Type*) [Semiring R] [Nontrivial R] :
    (∃ (A : Fin 2 → Set (Fin 2)) (M : Matrix (Fin 2) (Fin 2) R), M.HasSupportPattern A) ∧
      (∃ (A : Fin 2 → Set (Fin 2)) (M : Matrix (Fin 2) (Fin 2) R), ¬ M.HasSupportPattern A) := by
  refine ⟨⟨fun i ↦ {i}, (1 : Matrix (Fin 2) (Fin 2) R), fun i j ↦ ?_⟩,
    ⟨fun _ ↦ Set.univ, (0 : Matrix (Fin 2) (Fin 2) R), fun h ↦ (h 0 0).mpr (mem_univ 0) rfl⟩⟩
  by_cases hij : i = j
  · subst hij; simp
  · simp [one_apply_ne hij, eq_comm, hij]

/-- Positive and negative witnesses for `Matrix.IsGenericForSupport` over any nontrivial commutative
ring `k`. -/
theorem exists_isGenericForSupport_and_not_isGenericForSupport (k : Type*) [CommRing k]
    [Nontrivial k] :
    (∃ (A : Fin 2 → Set (Fin 2)) (_ : ∀ i, DecidablePred (· ∈ A i)),
      (genericPolyMatrix k A).IsGenericForSupport k A) ∧
    (∃ (A : Fin 2 → Set (Fin 2)) (M : Matrix (Fin 2) (Fin 2) k),
      M.HasSupportPattern A ∧ ¬ M.IsGenericForSupport k A) := by
  refine ⟨⟨fun i ↦ {i}, inferInstance,
      isGenericForSupport_genericPolyMatrix k (fun i : Fin 2 ↦ {i})⟩,
    ⟨fun i ↦ {i}, (1 : Matrix (Fin 2) (Fin 2) k), ?_, ?_⟩⟩
  · intro i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [one_apply_ne hij, eq_comm, hij]
  · rintro ⟨_, hind⟩
    let p₀ : {p : Fin 2 × Fin 2 // p.2 ∈ ({p.1} : Set (Fin 2))} := ⟨(0, 0), rfl⟩
    let p₁ : {p : Fin 2 × Fin 2 // p.2 ∈ ({p.1} : Set (Fin 2))} := ⟨(1, 1), rfl⟩
    have hne : p₀ ≠ p₁ := fun h ↦ zero_ne_one (congr_arg (fun x ↦ x.val.1) h)
    exact hne (hind.injective (by simp [p₀, p₁]))

end GenericMatrixConstructions

/-! ### 3. The Mirsky–Perfect Generic Transversal Matroid Theorem -/

section MirskyPerfect

private lemma prod_X_eq_monomial {k σ ι : Type*} [CommRing k] [Fintype ι] (g : ι → σ) :
    (∏ i : ι, MvPolynomial.X (R := k) (g i)) =
      MvPolynomial.monomial (∑ i : ι, Finsupp.single (g i) 1) (1 : k) := by
  classical
  have h : ∀ s : Finset ι,
      (∏ i ∈ s, MvPolynomial.X (R := k) (g i)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (g i) 1) (1 : k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  exact h Finset.univ

private lemma sum_single_eq_iff_of_perm {m n : Type*} [Fintype m]
    {A : m → Set n} {f : m → n} (hf : Injective f)
    {τ τ₀ : Equiv.Perm m} (hτ : ∀ i, f i ∈ A (τ i)) (hτ₀ : ∀ i, f i ∈ A (τ₀ i)) :
    (∑ i : m, Finsupp.single (⟨(τ i, f i), hτ i⟩ : {p : m × n // p.2 ∈ A p.1}) (1 : ℕ)) =
      (∑ i : m, Finsupp.single (⟨(τ₀ i, f i), hτ₀ i⟩ : {p : m × n // p.2 ∈ A p.1}) 1) ↔
        τ = τ₀ := by
  classical
  refine ⟨fun heq ↦ Equiv.ext fun i ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hval := congr_arg
    (fun d : {p : m × n // p.2 ∈ A p.1} →₀ ℕ ↦ d ⟨(τ₀ i, f i), hτ₀ i⟩) heq
  simp only [sum_apply, Finsupp.single_apply] at hval
  have hrhs :
      (∑ j : m, if (⟨(τ₀ i, f i), hτ₀ i⟩ : {p : m × n // p.2 ∈ A p.1}) = ⟨(τ₀ j, f j), hτ₀ j⟩
        then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact ite_eq_right fun hsub ↦ hji (hf (congr_arg (fun x ↦ x.val.2) hsub)).symm
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hrhs] at hval
  have hex : ∃ j ∈ (Finset.univ : Finset m),
      (if (⟨(τ₀ i, f i), hτ₀ i⟩ : {p : m × n // p.2 ∈ A p.1}) = ⟨(τ j, f j), hτ j⟩
        then (1 : ℕ) else 0) ≠ 0 := by
    by_contra hnot; push Not at hnot
    rw [Finset.sum_eq_zero hnot] at hval; exact zero_ne_one hval
  obtain ⟨j, -, hj⟩ := hex
  have hsub : (⟨(τ₀ i, f i), hτ₀ i⟩ : {p : m × n // p.2 ∈ A p.1}) = ⟨(τ j, f j), hτ j⟩ := by
    by_contra hne; exact hj (ite_eq_right hne)
  have hji : j = i := hf (congr_arg (fun x ↦ x.val.2) hsub).symm
  subst hji
  exact (congr_arg (fun x ↦ x.val.1) hsub).symm

/-- **Generic Determinant Criterion**: for a `k`-generic matrix `M : Matrix m n R` with support
pattern `A` over a nontrivial commutative ring `k`, and an injective column selection `f : m → n`,
the square submatrix `M.submatrix id f` has nonzero determinant iff there exists a permutation
`σ : Equiv.Perm m` such that `f (σ i) ∈ A i` for all `i : m`. -/
theorem IsGenericForSupport.submatrix_det_ne_zero_iff {k R : Type*} [CommRing k] [Nontrivial k]
    [CommRing R] [Algebra k R] {m n : Type*} [Fintype m] [DecidableEq m]
    {A : m → Set n} {M : Matrix m n R} (hM : M.IsGenericForSupport k A)
    {f : m → n} (hf : Injective f) :
    (M.submatrix id f).det ≠ 0 ↔ ∃ σ : Equiv.Perm m, ∀ i, f (σ i) ∈ A i := by
  classical
  refine ⟨fun hdet ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno
    apply hdet
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    obtain ⟨i₀, hi₀⟩ := hno τ⁻¹
    have hzero : (M.submatrix id f) (τ (τ⁻¹ i₀)) (τ⁻¹ i₀) = 0 := by
      change M (τ (τ⁻¹ i₀)) (f (τ⁻¹ i₀)) = 0
      rw [show τ (τ⁻¹ i₀) = i₀ from τ.apply_symm_apply i₀]
      exact (hM.1.apply_eq_zero_iff i₀ (f (τ⁻¹ i₀))).mpr hi₀
    have hprod : (∏ i : m, (M.submatrix id f) (τ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (τ⁻¹ i₀)) hzero
    rw [hprod, smul_zero]
  · let τ₀ : Equiv.Perm m := σ⁻¹
    have hτ₀ : ∀ i, f i ∈ A (τ₀ i) := fun i ↦ by simpa [τ₀] using hσ (σ⁻¹ i)
    let P := ((genericPolyMatrix k A).submatrix id f).det
    let ev : MvPolynomial {p : m × n // p.2 ∈ A p.1} k →ₐ[k] R :=
      MvPolynomial.aeval fun p ↦ M p.val.1 p.val.2
    have hev_mat : ((genericPolyMatrix k A).submatrix id f).map ev = M.submatrix id f := by
      ext i j; simp only [map_apply, submatrix_apply, id_eq]
      by_cases h : f j ∈ A i
      · simp [ev, h]
      · simp [ev, h, (hM.1.apply_eq_zero_iff i (f j)).mpr h]
    have hevP : ev P = (M.submatrix id f).det := by
      rw [← hev_mat]; exact RingHom.map_det ev.toRingHom _
    rw [← hevP]
    intro hzero
    have hP0 : P = 0 :=
      (algebraicIndependent_iff_injective_aeval.mp hM.2) (hzero.trans (map_zero ev).symm)
    let d : {p : m × n // p.2 ∈ A p.1} →₀ ℕ :=
      ∑ i : m, Finsupp.single ⟨(τ₀ i, f i), hτ₀ i⟩ 1
    have hcoeff0 : P.coeff d = 0 := by rw [hP0]; simp
    have hcoeff_sum :
        P.coeff d =
          ∑ τ : Equiv.Perm m,
            Equiv.Perm.sign τ •
              (∏ i : m, (genericPolyMatrix k A) (τ i) (f i)).coeff d := by
      change (MvPolynomial.coeffAddMonoidHom d) P = _
      simp only [P, Matrix.det_apply, submatrix_apply, id_eq, map_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      change (Equiv.Perm.sign τ • ∏ i : m, (genericPolyMatrix k A) (τ i) (f i)).coeff d = _
      exact DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul (Equiv.Perm.sign τ) _) d
    have hcoeff_term : ∀ τ : Equiv.Perm m,
        (∏ i : m, (genericPolyMatrix k A) (τ i) (f i)).coeff d =
          if τ = τ₀ then (1 : k) else 0 := by
      intro τ
      by_cases hτ : ∀ i, f i ∈ A (τ i)
      · have hcongr : (∏ i : m, (genericPolyMatrix k A) (τ i) (f i)) =
            ∏ i : m, MvPolynomial.X (R := k)
              (⟨(τ i, f i), hτ i⟩ : {p : m × n // p.2 ∈ A p.1}) :=
          Finset.prod_congr rfl fun i _ ↦ genericPolyMatrix_apply_of_mem k A (hτ i)
        rw [hcongr, prod_X_eq_monomial, MvPolynomial.coeff_monomial]
        exact if_congr ((sum_single_eq_iff_of_perm hf hτ₀ hτ).trans eq_comm) rfl rfl
      · push Not at hτ; obtain ⟨i₀, hi₀⟩ := hτ
        have hprod0 : (∏ i : m, (genericPolyMatrix k A) (τ i) (f i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (genericPolyMatrix_apply_of_notMem k A hi₀)
        have hne : τ ≠ τ₀ := fun h ↦ hi₀ (h ▸ hτ₀ i₀)
        rw [hprod0, ite_eq_right hne]; simp
    rw [hcoeff_sum] at hcoeff0
    simp_rw [hcoeff_term] at hcoeff0
    rw [Finset.sum_eq_single τ₀ (fun τ _ hne ↦ by simp [hne])
      (fun h ↦ (h (Finset.mem_univ τ₀)).elim)] at hcoeff0
    simp only [↓reduceIte, Units.smul_def, zsmul_eq_mul, mul_one] at hcoeff0
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ₀) with h1 | hm1
    · rw [h1, Units.val_one, Int.cast_one] at hcoeff0; exact one_ne_zero hcoeff0
    · rw [hm1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_eq_zero] at hcoeff0
      exact one_ne_zero hcoeff0

/-- **Mirsky–Perfect Independence Criterion**: for a `k`-generic matrix `M : Matrix m n F` over a
field `F` extending a nontrivial commutative ring `k` with `[Finite m]`, a column subset `I` is
independent in `M.colMatroid` iff `I` is a partial transversal of its support pattern `A`. -/
theorem IsGenericForSupport.colMatroid_indep_iff_isPartialTransversal
    {k F : Type*} [CommRing k] [Nontrivial k] [Field F] [Algebra k F]
    {m n : Type*} [Finite m] {A : m → Set n} {M : Matrix m n F}
    (hM : M.IsGenericForSupport k A) (I : Set n) :
    M.colMatroid.Indep I ↔ Matroid.IsPartialTransversal A I := by
  classical
  cases nonempty_fintype m
  refine ⟨fun hind ↦ ?_, fun hpt ↦ ?_⟩
  · have hli : LinearIndependent F (fun x : I ↦ fun i : m ↦ M i x.val) :=
      (colMatroid_indep_iff M).mp hind
    have hIfin : Finite I := hli.finite
    let _ : Fintype I := Fintype.ofFinite I
    let N : Matrix m I F := M.submatrix id Subtype.val
    have hNrank : N.rank = Fintype.card I := by
      rw [← Matrix.finrank_range_mulVecLin,
        LinearMap.finrank_range_of_inj (mulVec_injective_iff.mpr hli), Module.finrank_pi]
    have hNTrank : Nᵀ.colMatroid.rank = Fintype.card I := by
      rw [← Matroid.rk_ground, colMatroid_ground, colMatroid_rk_eq_finrank]
      have hspan : Submodule.span F ((fun j i ↦ Nᵀ i j) '' Set.univ) =
          LinearMap.range Nᵀ.mulVecLin := by
        rw [image_univ, Matrix.range_mulVecLin]; rfl
      rw [hspan, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, hNrank]
    obtain ⟨S, hS⟩ := Nᵀ.colMatroid.exists_isBase
    let _ : Fintype S := (Set.toFinite S).fintype
    have hScard : Fintype.card S = Fintype.card I := by
      have hnc : S.ncard = Nᵀ.colMatroid.rank := hS.ncard_eq_rank
      rwa [hNTrank, Set.ncard_eq_toFinset_card' S, Set.toFinset_card] at hnc
    obtain ⟨e⟩ := Fintype.card_eq.mp hScard
    let M' : Matrix S n F := M.submatrix Subtype.val id
    have hM' : M'.IsGenericForSupport k (fun s : S ↦ A s.val) :=
      hM.submatrix_row_injective Subtype.val_injective
    let f : S → n := fun s ↦ (e s : n)
    have hf : Injective f := Subtype.val_injective.comp e.injective
    have hrow_li : LinearIndependent F (M'.submatrix id f).row := by
      have hSli : LinearIndependent F (fun s : S ↦ fun x : I ↦ M s.val x.val) :=
        (colMatroid_indep_iff Nᵀ).mp hS.indep
      let φ : (I → F) ≃ₗ[F] (S → F) := LinearEquiv.funCongrLeft F F e
      exact (LinearMap.linearIndependent_iff φ.toLinearMap
        (LinearMap.ker_eq_bot.mpr φ.injective)).mpr hSli
    have hdet : (M'.submatrix id f).det ≠ 0 :=
      nonsingular_iff_det_ne_zero.mp (linearIndependent_row_iff.mp hrow_li)
    obtain ⟨σ, hσ⟩ := (hM'.submatrix_det_ne_zero_iff hf).mp hdet
    refine ⟨fun x ↦ (σ⁻¹ (e.symm x)).val,
      Subtype.val_injective.comp (σ⁻¹.injective.comp e.symm.injective), fun x ↦ ?_⟩
    simpa [f] using hσ (σ⁻¹ (e.symm x))
  · obtain ⟨g, hg, hmem⟩ := hpt
    have hIfin : Finite I := Finite.of_injective g hg
    let _ : Fintype I := Fintype.ofFinite I
    let S : Finset m := Finset.univ.image g
    let e : I ≃ S :=
      { toFun := fun x ↦ ⟨g x, Finset.mem_image_of_mem g (Finset.mem_univ x)⟩
        invFun := fun s ↦ (Finset.mem_image.mp s.property).choose
        left_inv := fun x ↦
          hg (Finset.mem_image.mp (Finset.mem_image_of_mem g (Finset.mem_univ x))).choose_spec.2
        right_inv := fun s ↦ Subtype.ext (Finset.mem_image.mp s.property).choose_spec.2 }
    let M' : Matrix S n F := M.submatrix Subtype.val id
    have hM' : M'.IsGenericForSupport k (fun s : S ↦ A s.val) :=
      hM.submatrix_row_injective Subtype.val_injective
    let f : S → n := fun s ↦ (e.symm s : n)
    have hf : Injective f := Subtype.val_injective.comp e.symm.injective
    have hdet : (M'.submatrix id f).det ≠ 0 := by
      refine (hM'.submatrix_det_ne_zero_iff hf).mpr ⟨Equiv.refl S, fun s ↦ ?_⟩
      have hgs : g (e.symm s) = s.val := congr_arg Subtype.val (e.apply_symm_apply s)
      simpa [f, hgs] using hmem (e.symm s)
    have hcol_li : LinearIndependent F (M'.submatrix id f).col :=
      (nonsingular_iff_det_ne_zero.mpr hdet).linearIndependent_col
    rw [colMatroid_indep_iff]
    let proj : (m → F) →ₗ[F] (S → F) :=
      { toFun := fun v s ↦ v s.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hcomp : proj ∘ (fun x : I ↦ fun i : m ↦ M i x.val) = (M'.submatrix id f).col ∘ e := by
      ext x s; change M s.val x.val = M s.val (e.symm (e x)).val; rw [e.symm_apply_apply]
    exact LinearIndependent.of_comp proj (by rw [hcomp]; exact hcol_li.comp e e.injective)

/-- **Mirsky–Perfect Generic Transversal Matroid Theorem**: the column matroid of a `k`-generic
matrix `M : Matrix m n F` with support pattern `A` equals `Matroid.transversalMatroid Set.univ A`.
-/
theorem IsGenericForSupport.colMatroid_eq_transversalMatroid
    {k F : Type*} [CommRing k] [Nontrivial k] [Field F] [Algebra k F]
    {m n : Type*} [Finite m] {A : m → Set n} {M : Matrix m n F}
    (hM : M.IsGenericForSupport k A) :
    M.colMatroid = Matroid.transversalMatroid Set.univ A := by
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  rw [Matroid.transversalMatroid_indep_iff, and_iff_right (subset_univ I)]
  exact hM.colMatroid_indep_iff_isPartialTransversal I

/-- **Identity-Augmented Generic Block Matrix Theorem (`[A | I_m]`)**: if `A : Matrix m n F` is
`k`-generic for `S : m → Set n`, then the column matroid of `Matrix.fromCols A 1` is the
transversal matroid on `Set.univ : Set (n ⊕ m)` with support family
`fun i ↦ Sum.inl '' S i ∪ {Sum.inr i}`. -/
theorem IsGenericForSupport.fromCols_one_colMatroid_eq_transversalMatroid
    {k F : Type*} [CommRing k] [Nontrivial k] [Field F] [Algebra k F]
    {m n : Type*} [Finite m] [DecidableEq m] {S : m → Set n} {A : Matrix m n F}
    (hA : A.IsGenericForSupport k S) :
    (Matrix.fromCols A (1 : Matrix m m F)).colMatroid =
      Matroid.transversalMatroid Set.univ (fun i ↦ Sum.inl '' S i ∪ {Sum.inr i}) := by
  classical
  cases nonempty_fintype m
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  rw [Matroid.transversalMatroid_indep_iff, and_iff_right (subset_univ I)]
  let I₁ : Set n := {j : n | Sum.inl j ∈ I}
  let I₂ : Set m := {r : m | Sum.inr r ∈ I}
  let I₁_sum : Set (n ⊕ m) := Sum.inl '' I₁
  let I₂_sum : Set (n ⊕ m) := Sum.inr '' I₂
  let v : n ⊕ m → (m → F) := fun j i ↦ (Matrix.fromCols A (1 : Matrix m m F)) i j
  have hI_split : I = I₁_sum ∪ I₂_sum := by
    ext (j | r) <;> simp [I₁_sum, I₂_sum, I₁, I₂]
  have hdisj : Disjoint I₁_sum I₂_sum := by
    rw [Set.disjoint_left]; rintro _ ⟨j, _, rfl⟩ ⟨r, _, hEq⟩; exact Sum.inr_ne_inl hEq
  have hI₂_ind : (Matrix.fromCols A (1 : Matrix m m F)).colMatroid.Indep I₂_sum := by
    rw [colMatroid_indep_iff]
    let e₂ : I₂ ≃ I₂_sum := Equiv.Set.imageOfInjOn Sum.inr I₂ Sum.inr_injective.injOn
    have hfun : (fun x : I₂_sum ↦ fun i : m ↦ (Matrix.fromCols A (1 : Matrix m m F)) i x.val) ∘ e₂ =
        (Pi.basisFun F m) ∘ (Subtype.val : I₂ → m) := by
      ext r i
      change (Matrix.fromCols A (1 : Matrix m m F)) i (Sum.inr r.val) = Pi.basisFun F m r.val i
      simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
    exact (linearIndependent_equiv e₂).mp (by
      rw [hfun]; exact (Pi.basisFun F m).linearIndependent.comp Subtype.val Subtype.val_injective)
  let A' : Matrix {r : m // r ∉ I₂} n F := A.submatrix Subtype.val id
  have hA' : A'.IsGenericForSupport k (fun r : {r : m // r ∉ I₂} ↦ S r.val) :=
    hA.submatrix_row_injective Subtype.val_injective
  let W : Submodule F (m → F) := Submodule.span F (v '' I₂_sum)
  let π : (m → F) →ₗ[F] ({r : m // r ∉ I₂} → F) :=
    { toFun := fun u r ↦ u r.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hW_eq_ker : W = LinearMap.ker π := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun u hu ↦ ?_
    · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext q
      have hqr : q.val ≠ r := fun hEq ↦ q.property (hEq ▸ hr)
      simp [π, v, one_apply_ne hqr]
    · have hu_eq : u = ∑ r ∈ Finset.univ.filter (· ∈ I₂), u r • v (Sum.inr r) := by
        ext q
        rw [Finset.sum_apply]
        by_cases hq : q ∈ I₂
        · rw [Finset.sum_eq_single q]
          · simp [v]
          · intro r _ hrq; simp [v, one_apply_ne hrq.symm]
          · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)).elim
        · have huq : u q = 0 := congr_fun (LinearMap.mem_ker.mp hu) ⟨q, hq⟩
          rw [huq, eq_comm]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hqr : q ≠ r := fun hEq ↦ hq (hEq ▸ (Finset.mem_filter.mp hr).2)
          simp [v, one_apply_ne hqr]
      rw [hu_eq]
      exact Submodule.sum_mem W fun r hr ↦ Submodule.smul_mem W (u r)
        (Submodule.subset_span ⟨Sum.inr r, ⟨r, (Finset.mem_filter.mp hr).2, rfl⟩, rfl⟩)
  let qmap : ((m → F) ⧸ W) →ₗ[F] ({r : m // r ∉ I₂} → F) :=
    Submodule.liftQ W π hW_eq_ker.le
  have hqmap_inj : Injective qmap := LinearMap.ker_eq_bot.mp (by
    rw [Submodule.ker_liftQ, ← hW_eq_ker, Submodule.mkQ_map_self])
  have hind_iff :
      (Matrix.fromCols A (1 : Matrix m m F)).colMatroid.Indep I ↔ A'.colMatroid.Indep I₁ := by
    have hcon :
        ((Matrix.fromCols A (1 : Matrix m m F)).colMatroid.contract I₂_sum).Indep I₁_sum ↔
          (Matrix.fromCols A (1 : Matrix m m F)).colMatroid.Indep (I₁_sum ∪ I₂_sum) := by
      rw [hI₂_ind.contract_indep_iff, and_iff_right hdisj]
    rw [hI_split, ← hcon, colMatroid_def, Matroid.vectorMatroid_contract,
      Matroid.vectorMatroid_indep_iff, colMatroid_indep_iff]
    have hsub : I₁_sum ⊆ Set.univ \ I₂_sum := subset_sdiff.mpr ⟨subset_univ _, hdisj⟩
    rw [and_iff_right hsub, inter_univ]
    have hcomp : qmap ∘ (fun x : I₁_sum ↦ (Submodule.mkQ W ∘ v) x.val) =
        fun x : I₁_sum ↦ π (v x.val) :=
      rfl
    rw [← LinearMap.linearIndependent_iff qmap (LinearMap.ker_eq_bot.mpr hqmap_inj), hcomp]
    let e₁ : I₁ ≃ I₁_sum := Equiv.Set.imageOfInjOn Sum.inl I₁ Sum.inl_injective.injOn
    exact (linearIndependent_equiv e₁ (f := fun x : I₁_sum ↦ π (v x.val))).symm
  rw [hind_iff, hA'.colMatroid_indep_iff_isPartialTransversal I₁]
  refine ⟨fun ⟨g₁, hg₁, hmem₁⟩ ↦ ?_, fun ⟨g, hg, hmem⟩ ↦ ?_⟩
  · refine ⟨fun x ↦ match x with
        | ⟨Sum.inl j, hj⟩ => (g₁ ⟨j, hj⟩).val
        | ⟨Sum.inr r, _⟩ => r, ?_, ?_⟩
    · rintro ⟨j₁ | r₁, h₁⟩ ⟨j₂ | r₂, h₂⟩ hxy
      · exact Subtype.ext (congr_arg Sum.inl (congr_arg Subtype.val (hg₁ (Subtype.ext hxy))))
      · dsimp only at hxy; exact ((g₁ ⟨j₁, h₁⟩).property (hxy.symm ▸ h₂)).elim
      · dsimp only at hxy; exact ((g₁ ⟨j₂, h₂⟩).property (hxy ▸ h₁)).elim
      · exact Subtype.ext (congr_arg Sum.inr hxy)
    · rintro ⟨j | r, h⟩
      · exact Or.inl ⟨j, hmem₁ ⟨j, h⟩, rfl⟩
      · exact Or.inr rfl
  · have hgr : ∀ (r : m) (hr : Sum.inr r ∈ I), g ⟨Sum.inr r, hr⟩ = r := fun r hr ↦ by
      rcases hmem ⟨Sum.inr r, hr⟩ with ⟨_, _, hj⟩ | hEq
      · exact (Sum.inl_ne_inr hj).elim
      · exact (Sum.inr.inj hEq).symm
    refine ⟨fun y ↦ ⟨g ⟨Sum.inl y.val, y.property⟩, fun hr ↦ ?_⟩, ?_, fun y ↦ ?_⟩
    · exact Sum.inl_ne_inr (congr_arg Subtype.val (hg (hgr
        (g ⟨Sum.inl y.val, y.property⟩) hr).symm))
    · intro y₁ y₂ hy
      exact Subtype.ext (Sum.inl.inj (congr_arg Subtype.val (hg (congr_arg Subtype.val hy))))
    · rcases hmem ⟨Sum.inl y.val, y.property⟩ with ⟨j, hjS, hj⟩ | hEq
      · exact Sum.inl.inj hj ▸ hjS
      · exact (Sum.inl_ne_inr hEq).elim

/-- **Identity-Augmented Generic Block Matrix Theorem (`[I_m | A]`)**: the left-identity companion
of `fromCols_one_colMatroid_eq_transversalMatroid`. -/
theorem IsGenericForSupport.one_fromCols_colMatroid_eq_transversalMatroid
    {k F : Type*} [CommRing k] [Nontrivial k] [Field F] [Algebra k F]
    {m n : Type*} [Finite m] [DecidableEq m] {S : m → Set n} {A : Matrix m n F}
    (hA : A.IsGenericForSupport k S) :
    (Matrix.fromCols (1 : Matrix m m F) A).colMatroid =
      Matroid.transversalMatroid Set.univ (fun i ↦ {Sum.inl i} ∪ Sum.inr '' S i) := by
  have hsub : Matrix.fromCols (1 : Matrix m m F) A =
      (Matrix.fromCols A (1 : Matrix m m F)).submatrix id (Equiv.sumComm m n) := by
    ext i (j | j) <;> rfl
  rw [hsub]
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  have hmap := colMatroid_submatrix_col_equiv
    (Matrix.fromCols A (1 : Matrix m m F)) (Equiv.sumComm m n)
  have hind :
      ((Matrix.fromCols A (1 : Matrix m m F)).submatrix id (Equiv.sumComm m n)).colMatroid.Indep I ↔
        (Matrix.fromCols A (1 : Matrix m m F)).colMatroid.Indep (Equiv.sumComm m n '' I) := by
    have h1 := congr_arg (fun M : Matroid (n ⊕ m) ↦ M.Indep (Equiv.sumComm m n '' I)) hmap
    rw [Matroid.mapEquiv_indep_iff, Equiv.symm_image_image] at h1
    exact h1.to_iff
  rw [hind, hA.fromCols_one_colMatroid_eq_transversalMatroid,
    Matroid.transversalMatroid_indep_iff, Matroid.transversalMatroid_indep_iff,
    and_iff_right (subset_univ _), and_iff_right (subset_univ _)]
  let e : I ≃ ↑(Equiv.sumComm m n '' I) :=
    Equiv.Set.image (Equiv.sumComm m n) I (Equiv.sumComm m n).injective
  refine ⟨fun ⟨g, hg, hmem⟩ ↦ ⟨g ∘ e, hg.comp e.injective, ?_⟩,
    fun ⟨g, hg, hmem⟩ ↦ ⟨g ∘ e.symm, hg.comp e.symm.injective, ?_⟩⟩
  · rintro ⟨r | j, h⟩
    · rcases hmem (e ⟨Sum.inl r, h⟩) with ⟨_, _, hj⟩ | hEq
      · exact (Sum.inl_ne_inr hj).elim
      · exact Or.inl (congr_arg Sum.inl (Sum.inr.inj hEq))
    · rcases hmem (e ⟨Sum.inr j, h⟩) with ⟨j', hj'S, hj'⟩ | hEq
      · exact Or.inr ⟨j', hj'S, congr_arg Sum.inr (Sum.inl.inj hj')⟩
      · exact (Sum.inl_ne_inr hEq).elim
  · rintro ⟨j | r, h⟩
    · have hmem' := hmem (e.symm ⟨Sum.inl j, h⟩)
      have heval : (e.symm ⟨Sum.inl j, h⟩ : m ⊕ n) = Sum.inr j := by
        have h1 : (Equiv.sumComm m n) (e.symm ⟨Sum.inl j, h⟩ : m ⊕ n) = Sum.inl j :=
          congr_arg Subtype.val (e.apply_symm_apply ⟨Sum.inl j, h⟩)
        exact (Equiv.sumComm m n).injective (h1.trans rfl)
      rw [heval] at hmem'
      rcases hmem' with hEq | ⟨j', hj'S, hj'⟩
      · exact (Sum.inr_ne_inl hEq).elim
      · exact Or.inl ⟨j', hj'S, congr_arg Sum.inl (Sum.inr.inj hj')⟩
    · have hmem' := hmem (e.symm ⟨Sum.inr r, h⟩)
      have heval : (e.symm ⟨Sum.inr r, h⟩ : m ⊕ n) = Sum.inl r := by
        have h1 : (Equiv.sumComm m n) (e.symm ⟨Sum.inr r, h⟩ : m ⊕ n) = Sum.inr r :=
          congr_arg Subtype.val (e.apply_symm_apply ⟨Sum.inr r, h⟩)
        exact (Equiv.sumComm m n).injective (h1.trans rfl)
      rw [heval] at hmem'
      rcases hmem' with hEq | ⟨_, _, hj'⟩
      · exact Or.inr (congr_arg Sum.inr (Sum.inl.inj hEq))
      · exact (Sum.inr_ne_inl hj').elim

end MirskyPerfect

end Matrix

namespace Matroid

/-- Every transversal matroid on any ground set `E : Set n` indexed by a finite type `m` is
representable over the rational function field
`FractionRing (MvPolynomial {p : m × n // p.2 ∈ A p.1} k)` of any integral domain `k`. -/
theorem transversalMatroid_isRepresentableOver_fractionRing
    (k : Type*) [CommRing k] [IsDomain k] {m n : Type*} [Finite m]
    (E : Set n) (A : m → Set n) :
    (transversalMatroid E A).IsRepresentableOver
      (FractionRing (MvPolynomial {p : m × n // p.2 ∈ A p.1} k)) := by
  classical
  have hcol := (Matrix.isGenericForSupport_genericFracMatrix k A).colMatroid_eq_transversalMatroid
  have hrep := Matrix.colMatroid_isRepresentableOver (Matrix.genericFracMatrix k A)
  rw [hcol] at hrep
  have hrest : (transversalMatroid Set.univ A) ↾ E = transversalMatroid E A := by
    refine ext_indep (by simp) fun I hIE ↦ ?_
    rw [restrict_ground_eq] at hIE
    rw [restrict_indep_iff, transversalMatroid_indep_iff, transversalMatroid_indep_iff,
      and_iff_left hIE, and_iff_right (subset_univ I), and_iff_right hIE]
  rw [← hrest]
  exact hrep.restrict (subset_univ E)

/-- Every transversal matroid indexed by a finite type `m` is representable over a field extension
of any integral domain `k`. -/
theorem exists_field_transversalMatroid_isRepresentableOver.{u, v, w}
    (k : Type u) [CommRing k] [IsDomain k] {m : Type v} {n : Type w} [Finite m]
    (E : Set n) (A : m → Set n) :
    ∃ (F : Type (max u v w)) (_ : Field F) (_ : Algebra k F),
      (transversalMatroid E A).IsRepresentableOver F :=
  ⟨FractionRing (MvPolynomial {p : m × n // p.2 ∈ A p.1} k), inferInstance, inferInstance,
    transversalMatroid_isRepresentableOver_fractionRing k E A⟩

end Matroid

/-! ### 4. Full Transversals, Matrix Column Shifting, and Generic Shift Containment -/

namespace Matroid

section FullTransversalAndShift

variable {m n : Type*}

/-- A subset `B : Set n` is a *full transversal* of an indexed family `A : m → Set n` if there
exists a bijection `e : m ≃ B` such that `(e r : n) ∈ A r` for every `r : m`. -/
def IsFullTransversal (A : m → Set n) (B : Set n) : Prop :=
  ∃ e : m ≃ B, ∀ r : m, (e r : n) ∈ A r

/-- Definitional unfolding of `Matroid.IsFullTransversal`. -/
theorem isFullTransversal_def (A : m → Set n) (B : Set n) :
    IsFullTransversal A B = (∃ e : m ≃ B, ∀ r : m, (e r : n) ∈ A r) := rfl

/-- Characterization of `Matroid.IsFullTransversal`. -/
@[grind =]
theorem isFullTransversal_iff {A : m → Set n} {B : Set n} :
    IsFullTransversal A B ↔ ∃ e : m ≃ B, ∀ r : m, (e r : n) ∈ A r := Iff.rfl

/-- For `[Finite m]`, a finite set `B : Finset n` is a full transversal of `A` iff
`B.card = Nat.card m` and `(B : Set n)` is a partial transversal of `A`. -/
theorem isFullTransversal_iff_isPartialTransversal [Finite m] {A : m → Set n} {B : Finset n} :
    IsFullTransversal A (B : Set n) ↔
      B.card = Nat.card m ∧ IsPartialTransversal A (B : Set n) := by
  cases nonempty_fintype m
  rw [Nat.card_eq_fintype_card]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨by simpa [Fintype.card_coe] using (Fintype.card_congr e).symm,
      ⟨e.symm, e.symm.injective, fun x ↦ by simpa using he (e.symm x)⟩⟩, ?_⟩
  rintro ⟨hcard, g, hg, hmem⟩
  have hcard' : Fintype.card (B : Set n) = Fintype.card m := by
    rw [← Set.ncard_coe_finset B, Set.ncard_eq_toFinset_card' (B : Set n), Set.toFinset_card]
      at hcard
    exact hcard
  let e : (B : Set n) ≃ m :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, hcard'⟩)
  exact ⟨e.symm, fun r ↦ by
    have h := hmem (e.symm r)
    have hr : g (e.symm r) = r := e.apply_symm_apply r
    rwa [hr] at h⟩

/-- Positive and negative witnesses for `Matroid.IsFullTransversal` on `Fin 2`. -/
theorem exists_isFullTransversal_and_not_isFullTransversal :
    (∃ (A : Fin 2 → Set (Fin 2)) (B : Set (Fin 2)), IsFullTransversal A B) ∧
      (∃ (A : Fin 2 → Set (Fin 2)) (B : Set (Fin 2)), ¬ IsFullTransversal A B) := by
  refine ⟨⟨fun i ↦ {i}, Set.univ, (Equiv.Set.univ (Fin 2)).symm, fun _ ↦ rfl⟩,
    ⟨fun _ ↦ {0}, Set.univ, fun ⟨e, he⟩ ↦ ?_⟩⟩
  exact zero_ne_one (e.injective (Subtype.ext ((he 0).trans (he 1).symm)))

/-- The finite set of all finite subsets `B : Finset n` that are full transversals of `A`. -/
noncomputable def fullTransversalsFinset [Fintype n] (A : m → Set n) :
    Finset (Finset n) :=
  @Finset.filter (Finset n) (fun B ↦ IsFullTransversal A (B : Set n))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Matroid.fullTransversalsFinset`. -/
theorem fullTransversalsFinset_def [Fintype n] (A : m → Set n) :
    fullTransversalsFinset A =
      @Finset.filter (Finset n) (fun B ↦ IsFullTransversal A (B : Set n))
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `Matroid.fullTransversalsFinset`. -/
@[simp, grind =]
theorem mem_fullTransversalsFinset_iff [Fintype n] (A : m → Set n) {B : Finset n} :
    B ∈ fullTransversalsFinset A ↔ IsFullTransversal A (B : Set n) := by
  classical
  simp [fullTransversalsFinset]

/-- The `(i → j)` support shift of an indexed family `A : m → Set n`: in every row `p` where
`j ∉ A p` and `i ∈ A p`, replace `i` by `j`; leave all other rows unchanged. -/
noncomputable def supportShift (i j : n) (A : m → Set n) : m → Set n :=
  fun p ↦ @ite _ (j ∈ A p) (Classical.propDecidable _) (A p)
    (@ite _ (i ∈ A p) (Classical.propDecidable _) ((A p \ {i}) ∪ {j}) (A p))

/-- Definitional unfolding of `Matroid.supportShift`. -/
theorem supportShift_def (i j : n) (A : m → Set n) :
    supportShift i j A =
      fun p ↦ @ite _ (j ∈ A p) (Classical.propDecidable _) (A p)
        (@ite _ (i ∈ A p) (Classical.propDecidable _) ((A p \ {i}) ∪ {j}) (A p)) := rfl

/-- Shifting a support pattern from `i` to `i` leaves it unchanged. -/
@[simp]
theorem supportShift_self (i : n) (A : m → Set n) : supportShift i i A = A := by
  ext p q; simp only [supportShift]; split_ifs <;> simp

private lemma mem_of_mem_supportShift_of_ne {i j : n} {A : m → Set n} {p : m} {q : n}
    (hq : q ∈ supportShift i j A p) (hqj : q ≠ j) : q ∈ A p := by
  simp only [supportShift] at hq
  split_ifs at hq with hj hi
  · exact hq
  · exact hq.elim And.left fun hEq ↦ (hqj hEq).elim
  · exact hq

private lemma mem_and_mem_of_mem_supportShift_left {i j : n} (hij : i ≠ j) {A : m → Set n} {p : m}
    (hi : i ∈ supportShift i j A p) : i ∈ A p ∧ j ∈ A p := by
  simp only [supportShift] at hi
  split_ifs at hi with hj hia
  · exact ⟨hi, hj⟩
  · exact hi.elim (fun h ↦ (h.2 rfl).elim) fun hEq ↦ (hij hEq).elim
  · exact (hia hi).elim

private lemma mem_or_mem_of_mem_supportShift_right {i j : n} {A : m → Set n} {p : m}
    (hj : j ∈ supportShift i j A p) : j ∈ A p ∨ i ∈ A p := by
  simp only [supportShift] at hj
  split_ifs at hj with hja hia
  · exact Or.inl hja
  · exact Or.inr hia
  · exact Or.inl hj

private lemma isFullTransversal_insert_erase [DecidableEq n] {A : m → Set n} {B : Finset n}
    {a b : n} (haB : a ∈ B) (hbB : b ∉ B) (e : B ≃ m)
    (hother : ∀ x : B, (x : n) ≠ a → (x : n) ∈ A (e x))
    (hbA : b ∈ A (e ⟨a, haB⟩)) :
    IsFullTransversal A ((insert b (B.erase a) : Finset n) : Set n) := by
  let φ : (insert b (B.erase a) : Finset n) ≃ B :=
    { toFun := fun x ↦
        if hx : (x : n) = b then ⟨a, haB⟩
        else ⟨x.val, Finset.mem_of_mem_erase ((Finset.mem_insert.mp x.property).resolve_left hx)⟩
      invFun := fun y ↦
        if hy : (y : n) = a then ⟨b, Finset.mem_insert_self b _⟩
        else ⟨y.val, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hy, y.property⟩)⟩
      left_inv := fun x ↦ by
        dsimp only; split_ifs with hx h1 h2
        · exact Subtype.ext hx.symm
        · exact (h1 rfl).elim
        · exact (Finset.ne_of_mem_erase ((Finset.mem_insert.mp x.property).resolve_left hx) h2).elim
        · rfl
      right_inv := fun y ↦ by
        dsimp only; split_ifs with hy h1 h2
        · exact Subtype.ext hy.symm
        · exact (h1 rfl).elim
        · exact (hbB (h2 ▸ y.property)).elim
        · rfl }
  refine ⟨(φ.trans e).symm, fun r ↦ ?_⟩
  set y : (insert b (B.erase a) : Finset n) := (φ.trans e).symm r
  have hr : e (φ y) = r := by simp [y]
  rw [← hr]
  by_cases hyb : (y : n) = b
  · have hφy : φ y = ⟨a, haB⟩ := by simp [φ, hyb]
    rw [hφy, hyb]; exact hbA
  · have hφy_val : (φ y : n) = (y : n) := by simp [φ, hyb]
    have hya : (y : n) ≠ a :=
        Finset.ne_of_mem_erase ((Finset.mem_insert.mp y.property).resolve_left hyb)
    rw [← hφy_val]; exact hother (φ y) (hφy_val.symm ▸ hya)

/-- **Combinatorial Transversal Shift Containment**: every full transversal of `supportShift i j A`
belongs to the `(j, i)`-coordinate shift `Finset.coordShift j i (fullTransversalsFinset A)` (which
moves `i → j`). -/
theorem fullTransversalsFinset_supportShift_subset_coordShift
    [Fintype n] [DecidableEq n] (i j : n) (A : m → Set n) :
    fullTransversalsFinset (supportShift i j A) ⊆
      Finset.coordShift j i (fullTransversalsFinset A) := by
  by_cases hij : i = j
  · subst hij; simp
  intro B hB
  obtain ⟨e₀, he₀⟩ := (mem_fullTransversalsFinset_iff _).mp hB
  let e : B ≃ m := e₀.symm
  have he : ∀ x : B, (x : n) ∈ supportShift i j A (e x) := fun x ↦ by simpa [e] using he₀ (e x)
  rw [Finset.mem_coordShift]
  by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B
  · refine Or.inl ⟨(mem_fullTransversalsFinset_iff _).mpr ?_, fun hjnot _ ↦ (hjnot hjB).elim⟩
    have hiA := mem_and_mem_of_mem_supportShift_left hij (he ⟨i, hiB⟩)
    rcases mem_or_mem_of_mem_supportShift_right (he ⟨j, hjB⟩) with hjA | hiAj
    · refine ⟨e.symm, fun r ↦ ?_⟩
      set x : B := e.symm r
      have hr : e x = r := e.apply_symm_apply r
      rw [← hr]
      by_cases hxj : (x : n) = j
      · have hxEq : x = ⟨j, hjB⟩ := Subtype.ext hxj; rw [hxEq]; exact hjA
      · exact mem_of_mem_supportShift_of_ne (he x) hxj
    · let sw : B ≃ B := Equiv.swap (⟨i, hiB⟩ : B) ⟨j, hjB⟩
      refine ⟨(sw.trans e).symm, fun r ↦ ?_⟩
      set x : B := (sw.trans e).symm r
      have hr : e (sw x) = r := (sw.trans e).apply_symm_apply r
      rw [← hr]
      by_cases hxi : (x : n) = i
      · have hxEq : x = ⟨i, hiB⟩ := Subtype.ext hxi; rw [hxEq]; simpa [sw] using hiAj
      · by_cases hxj : (x : n) = j
        · have hxEq : x = ⟨j, hjB⟩ := Subtype.ext hxj; rw [hxEq]; simpa [sw] using hiA.2
        · rw [Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ hxi (congr_arg Subtype.val h)) (fun h ↦ hxj (congr_arg Subtype.val h))]
          exact mem_of_mem_supportShift_of_ne (he x) hxj
  · have hiA := mem_and_mem_of_mem_supportShift_left hij (he ⟨i, hiB⟩)
    have hother : ∀ x : B, (x : n) ≠ i → (x : n) ∈ A (e x) := fun x _ ↦
      mem_of_mem_supportShift_of_ne (he x) (fun hxj ↦ hjB (hxj ▸ x.property))
    refine Or.inl ⟨(mem_fullTransversalsFinset_iff _).mpr ⟨e.symm, fun r ↦ ?_⟩,
      fun _ _ ↦ (mem_fullTransversalsFinset_iff _).mpr
        (isFullTransversal_insert_erase hiB hjB e hother hiA.2)⟩
    set x : B := e.symm r
    have hr : e x = r := e.apply_symm_apply r
    rw [← hr]
    exact mem_of_mem_supportShift_of_ne (he x) (fun hxj ↦ hjB (hxj ▸ x.property))
  · have hother : ∀ x : B, (x : n) ≠ j → (x : n) ∈ A (e x) := fun x hxj ↦
      mem_of_mem_supportShift_of_ne (he x) hxj
    rcases mem_or_mem_of_mem_supportShift_right (he ⟨j, hjB⟩) with hjA | hiAj
    · refine Or.inl ⟨(mem_fullTransversalsFinset_iff _).mpr ⟨e.symm, fun r ↦ ?_⟩,
        fun hjnot _ ↦ (hjnot hjB).elim⟩
      set x : B := e.symm r
      have hr : e x = r := e.apply_symm_apply r
      rw [← hr]
      by_cases hxj : (x : n) = j
      · have hxEq : x = ⟨j, hjB⟩ := Subtype.ext hxj; rw [hxEq]; exact hjA
      · exact hother x hxj
    · by_cases hBin : B ∈ fullTransversalsFinset A
      · exact Or.inl ⟨hBin, fun hjnot _ ↦ (hjnot hjB).elim⟩
      · exact Or.inr ⟨hBin, hjB, hiB, (mem_fullTransversalsFinset_iff _).mpr
          (isFullTransversal_insert_erase hjB hiB e hother hiAj)⟩
  · refine Or.inl ⟨(mem_fullTransversalsFinset_iff _).mpr ⟨e.symm, fun r ↦ ?_⟩,
      fun _ hi ↦ (hiB hi).elim⟩
    set x : B := e.symm r
    have hr : e x = r := e.apply_symm_apply r
    rw [← hr]
    exact mem_of_mem_supportShift_of_ne (he x) (fun hxj ↦ hjB (hxj ▸ x.property))

end FullTransversalAndShift

end Matroid

namespace Matrix

section ColShift

variable {m n : Type*}

/-- The `(i → j)` column shift of a matrix `M : Matrix m n R`: in each row `p` where `M p j = 0`,
move the entry `M p i` into column `j` and zero out column `i`; leave all other rows unchanged. -/
def colShift {R : Type*} [Zero R] [DecidableEq n] [DecidableEq R]
    (i j : n) (M : Matrix m n R) : Matrix m n R :=
  Matrix.of fun p q ↦
    if M p j = 0 then
      if q = j then M p i else if q = i then 0 else M p q
    else M p q

/-- Definitional unfolding of `Matrix.colShift`. -/
theorem colShift_def {R : Type*} [Zero R] [DecidableEq n] [DecidableEq R]
    (i j : n) (M : Matrix m n R) :
    M.colShift i j =
      Matrix.of (fun p q ↦
        if M p j = 0 then
          if q = j then M p i else if q = i then 0 else M p q
        else M p q) := rfl

/-- Evaluation of `Matrix.colShift`. -/
@[simp, grind =]
theorem colShift_apply {R : Type*} [Zero R] [DecidableEq n] [DecidableEq R]
    (i j : n) (M : Matrix m n R) (p : m) (q : n) :
    M.colShift i j p q =
      if M p j = 0 then
        if q = j then M p i else if q = i then 0 else M p q
      else M p q := rfl

/-- Shifting a column onto itself leaves the matrix unchanged. -/
@[simp]
theorem colShift_self {R : Type*} [Zero R] [DecidableEq n] [DecidableEq R]
    (i : n) (M : Matrix m n R) : M.colShift i i = M := by
  ext p q; simp only [colShift_apply]
  split_ifs with h1 h2
  · subst h2; rfl
  · rfl
  · rfl

/-- Matrix column shifting transforms the support pattern `A` into `Matroid.supportShift i j A`. -/
theorem HasSupportPattern.colShift {R : Type*} [Zero R] [DecidableEq n] [DecidableEq R]
    {A : m → Set n} {M : Matrix m n R} (hM : M.HasSupportPattern A) (i j : n) :
    (M.colShift i j).HasSupportPattern (Matroid.supportShift i j A) := by
  intro p q
  simp only [colShift_apply, Matroid.supportShift]
  by_cases hj : j ∈ A p
  · simp [hj, (hM p j).mpr hj, hM p q]
  · have hzero : M p j = 0 := (hM.apply_eq_zero_iff p j).mpr hj
    by_cases hi : i ∈ A p
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [hzero, ↓reduceIte, hj, hi]
      split_ifs with hqj hqi
      · subst hqj; simp [(hM p i).mpr hi]
      · subst hqi; simp [hij]
      · simp [hM p q, hqi, hqj]
    · simp only [hzero, ↓reduceIte, hj, hi]
      split_ifs with hqj hqi
      · subst hqj; simp [(hM.apply_eq_zero_iff p i).mpr hi, hj]
      · subst hqi; simp [hi]
      · simp [hM p q]

/-- Matrix column shifting preserves `k`-genericity with respect to the shifted support pattern
`Matroid.supportShift i j A`. -/
theorem IsGenericForSupport.colShift {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [DecidableEq n] [DecidableEq R] {A : m → Set n} {M : Matrix m n R}
    (hM : M.IsGenericForSupport k A) (i j : n) :
    (M.colShift i j).IsGenericForSupport k (Matroid.supportShift i j A) := by
  classical
  refine ⟨hM.1.colShift i j, ?_⟩
  let toF : {p : m × n // p.2 ∈ Matroid.supportShift i j A p.1} → {p : m × n // p.2 ∈ A p.1} :=
    fun p ↦
      if h : j ∉ A p.val.1 ∧ i ∈ A p.val.1 ∧ p.val.2 = j then ⟨(p.val.1, i), h.2.1⟩
      else ⟨p.val, by
        have hp := p.property; simp only [Matroid.supportShift] at hp
        split_ifs at hp with hj hi
        · exact hp
        · exact hp.elim And.left fun hEq ↦ (h ⟨hj, hi, hEq⟩).elim
        · exact hp⟩
  have htoF_inj : Injective toF := fun p q hpq ↦ by
    dsimp only [toF] at hpq
    by_cases hp : j ∉ A p.val.1 ∧ i ∈ A p.val.1 ∧ p.val.2 = j <;>
      by_cases hq : j ∉ A q.val.1 ∧ i ∈ A q.val.1 ∧ q.val.2 = j <;>
      simp only [hp, hq, ↓reduceDIte] at hpq
    · exact Subtype.ext (Prod.ext (congr_arg (fun x ↦ x.val.1) hpq) (hp.2.2.trans hq.2.2.symm))
    · have hrow : p.val.1 = q.val.1 := congr_arg (fun x ↦ x.val.1) hpq
      have hcol : i = q.val.2 := congr_arg (fun x ↦ x.val.2) hpq
      have hqp := q.property
      simp only [Matroid.supportShift, ← hrow, hp.1, hp.2.1, ↓reduceIte] at hqp
      rcases hqp with ⟨_, hni⟩ | hqj
      · exact (hni hcol.symm).elim
      · exact (hp.1 ((hcol.trans hqj) ▸ hp.2.1)).elim
    · have hrow : q.val.1 = p.val.1 := (congr_arg (fun x ↦ x.val.1) hpq).symm
      have hcol : i = p.val.2 := (congr_arg (fun x ↦ x.val.2) hpq).symm
      have hpp := p.property
      simp only [Matroid.supportShift, ← hrow, hq.1, hq.2.1, ↓reduceIte] at hpp
      rcases hpp with ⟨_, hni⟩ | hpj
      · exact (hni hcol.symm).elim
      · exact (hq.1 ((hcol.trans hpj) ▸ hq.2.1)).elim
    · exact Subtype.ext (Subtype.mk.inj hpq)
  have hfun : (fun p : {p : m × n // p.2 ∈ Matroid.supportShift i j A p.1} ↦
        (M.colShift i j) p.val.1 p.val.2) =
      (fun p : {p : m × n // p.2 ∈ A p.1} ↦ M p.val.1 p.val.2) ∘ toF := by
    ext p
    dsimp only [comp_apply, toF]
    rw [colShift_apply]
    by_cases hj : j ∈ A p.val.1
    · simp [hj, (hM.1 p.val.1 j).mpr hj]
    · have hzero : M p.val.1 j = 0 := (hM.1.apply_eq_zero_iff p.val.1 j).mpr hj
      by_cases hi : i ∈ A p.val.1
      · by_cases hqj : p.val.2 = j
        · simp [hj, hi, hzero, hqj]
        · have hqi : p.val.2 ≠ i := by
            have hp := p.property; simp only [Matroid.supportShift, hj, hi, ↓reduceIte] at hp
            exact hp.elim And.right fun hEq ↦ (hqj hEq).elim
          simp [hj, hi, hzero, hqj, hqi]
      · have hpA : p.val.2 ∈ A p.val.1 := by
          have hp := p.property; simpa [Matroid.supportShift, hj, hi] using hp
        have hqj : p.val.2 ≠ j := fun hEq ↦ by rw [hEq] at hpA; exact hj hpA
        have hqi : p.val.2 ≠ i := fun hEq ↦ by rw [hEq] at hpA; exact hi hpA
        simp [hj, hi, hzero, hqj, hqi]
  rw [hfun]
  exact hM.2.comp toF htoF_inj

/-- For a `k`-generic matrix `M : Matrix m n F`, `M.fullRankBases` equals
`Matroid.fullTransversalsFinset A`. -/
theorem IsGenericForSupport.fullRankBases_eq_fullTransversalsFinset
    {k F : Type*} [CommRing k] [Nontrivial k] [Field F] [Algebra k F]
    [Finite m] [Fintype n]
    {A : m → Set n} {M : Matrix m n F} (hM : M.IsGenericForSupport k A) :
    M.fullRankBases = Matroid.fullTransversalsFinset A := by
  ext B
  rw [mem_fullRankBases_iff, Matroid.mem_fullTransversalsFinset_iff,
    hM.colMatroid_indep_iff_isPartialTransversal,
    Matroid.isFullTransversal_iff_isPartialTransversal, and_comm]

/-- **Generic Matrix Shift Containment**: for any `k`-generic matrix `M : Matrix m n F` over a
field `F` extending a nontrivial commutative ring `k`, every full-rank column basis of
`M.colShift i j` belongs to `Finset.coordShift j i M.fullRankBases` (shifting `i → j`). -/
theorem IsGenericForSupport.fullRankBases_colShift_subset_coordShift
    {k F : Type*} [CommRing k] [Nontrivial k] [Field F] [Algebra k F]
    [Finite m] [Fintype n] [DecidableEq n] [DecidableEq F]
    {A : m → Set n} {M : Matrix m n F} (hM : M.IsGenericForSupport k A) (i j : n) :
    (M.colShift i j).fullRankBases ⊆ Finset.coordShift j i M.fullRankBases := by
  rw [(hM.colShift i j).fullRankBases_eq_fullTransversalsFinset,
    hM.fullRankBases_eq_fullTransversalsFinset]
  exact Matroid.fullTransversalsFinset_supportShift_subset_coordShift i j A

/-- Basis-level form of Generic Matrix Shift Containment: if `B : Finset n` is a base of
`(M.colShift i j).colMatroid` and `M.colShift i j` has full row rank `Nat.card m`, then
`B ∈ Finset.coordShift j i M.fullRankBases`. -/
theorem IsGenericForSupport.mem_coordShift_of_isBase_colShift
    {k F : Type*} [CommRing k] [Nontrivial k] [Field F] [Algebra k F]
    [Finite m] [Fintype n] [DecidableEq n] [DecidableEq F]
    {A : m → Set n} {M : Matrix m n F} (hM : M.IsGenericForSupport k A) (i j : n)
    (hrk : (M.colShift i j).colMatroid.rank = Nat.card m) {B : Finset n}
    (hB : (M.colShift i j).colMatroid.IsBase (B : Set n)) :
    B ∈ Finset.coordShift j i M.fullRankBases :=
  hM.fullRankBases_colShift_subset_coordShift i j
    ((mem_fullRankBases_iff_isBase (M.colShift i j) hrk).mpr hB)

/-- **Strict containment counterexample (identity matrix)**: for the `2 × 2` identity matrix over
any field `F`, shifting column `1 → 0` destroys full rank (`fullRankBases = ∅`), whereas
`Finset.coordShift 0 1 (1 : Matrix (Fin 2) (Fin 2) F).fullRankBases` contains `Finset.univ`. -/
theorem one_colShift_fullRankBases_ne_coordShift (F : Type*) [Field F] [DecidableEq F] :
    ((1 : Matrix (Fin 2) (Fin 2) F).colShift 1 0).fullRankBases ≠
      Finset.coordShift 0 1 (1 : Matrix (Fin 2) (Fin 2) F).fullRankBases := by
  let eU : Fin 2 ≃ (Finset.univ : Finset (Fin 2)) :=
    { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have huniv_mem : (Finset.univ : Finset (Fin 2)) ∈
      (1 : Matrix (Fin 2) (Fin 2) F).fullRankBases := by
    rw [mem_fullRankBases_iff_exists_det_ne_zero]
    refine ⟨eU, ?_⟩
    have hsub : (1 : Matrix (Fin 2) (Fin 2) F).submatrix id (fun j ↦ (eU j : Fin 2)) = 1 := rfl
    rw [hsub, Matrix.det_one]
    exact one_ne_zero
  have huniv_shift : (Finset.univ : Finset (Fin 2)) ∈
      Finset.coordShift 0 1 (1 : Matrix (Fin 2) (Fin 2) F).fullRankBases := by
    rw [Finset.mem_coordShift]
    exact Or.inl ⟨huniv_mem, fun h0 _ ↦ (h0 (Finset.mem_univ 0)).elim⟩
  intro heq
  have hmem : (Finset.univ : Finset (Fin 2)) ∈
      ((1 : Matrix (Fin 2) (Fin 2) F).colShift 1 0).fullRankBases := by
    rw [heq]; exact huniv_shift
  obtain ⟨e, hdet⟩ := (mem_fullRankBases_iff_exists_det_ne_zero _).mp hmem
  apply hdet
  refine Matrix.det_eq_zero_of_column_eq_zero (e.symm ⟨1, Finset.mem_univ 1⟩) fun p ↦ ?_
  have he1 :
      ((e (e.symm ⟨1, Finset.mem_univ 1⟩) : (Finset.univ : Finset (Fin 2))) : Fin 2) = 1 := by
    simp
  simp only [submatrix_apply, id_eq, he1, colShift_apply]
  fin_cases p <;> simp

/-- **Strict containment counterexample (generic diagonal matrix)**: for any integral domain `k`,
the canonical `k`-generic `2 × 2` diagonal matrix `genericFracMatrix k (fun r : Fin 2 ↦ {r})`
satisfies `IsGenericForSupport k`, yet shifting column `1 → 0` yields strict containment
`fullRankBases (M.colShift 1 0) ≠ Finset.coordShift 0 1 M.fullRankBases`. -/
theorem genericFracMatrix_colShift_fullRankBases_ne_coordShift
    (k : Type*) [CommRing k] [IsDomain k]
    [DecidableEq
      (FractionRing (MvPolynomial {p : Fin 2 × Fin 2 // p.2 ∈ ({p.1} : Set (Fin 2))} k))] :
    let A : Fin 2 → Set (Fin 2) := fun r ↦ {r}
    let M := genericFracMatrix k A
    (M.colShift 1 0).fullRankBases ≠ Finset.coordShift 0 1 M.fullRankBases := by
  intro A M
  have hM : M.IsGenericForSupport k A := isGenericForSupport_genericFracMatrix k A
  let eU : Fin 2 ≃ ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) :=
    { toFun := fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have huniv_mem : (Finset.univ : Finset (Fin 2)) ∈ M.fullRankBases := by
    rw [hM.fullRankBases_eq_fullTransversalsFinset, Matroid.mem_fullTransversalsFinset_iff]
    exact ⟨eU, fun _ ↦ rfl⟩
  have huniv_shift : (Finset.univ : Finset (Fin 2)) ∈ Finset.coordShift 0 1 M.fullRankBases := by
    rw [Finset.mem_coordShift]
    exact Or.inl ⟨huniv_mem, fun h0 _ ↦ (h0 (Finset.mem_univ 0)).elim⟩
  intro heq
  have hmem : (Finset.univ : Finset (Fin 2)) ∈ (M.colShift 1 0).fullRankBases := by
    rw [heq]; exact huniv_shift
  rw [(hM.colShift 1 0).fullRankBases_eq_fullTransversalsFinset,
    Matroid.mem_fullTransversalsFinset_iff] at hmem
  obtain ⟨e, he⟩ := hmem
  have h0 : (e 0 : Fin 2) = 0 := by simpa [Matroid.supportShift, A] using he 0
  have h1 : (e 1 : Fin 2) = 0 := by simpa [Matroid.supportShift, A] using he 1
  exact zero_ne_one (e.injective (Subtype.ext (h0.trans h1.symm)))

end ColShift

end Matrix
