module

public import PaperLib.RingTheory.Nilpotent.UpperTriangular
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Matrix $RU$ Reduction, Lower-Left Rank Invariants, and Pairing Uniqueness

This module develops the field-linear-algebraic theory of column-reduced matrices, $RU$
decompositions, lower-left rank invariants, Cohen-Steiner--Edelsbrunner--Morozov pivot-pairing
uniqueness, and square-zero strictly upper-triangular birth--death disjointness under standard Lean
axioms.

Given an $n \times n$ matrix $A$ over a field $F$, `Matrix.colLow A j` records the greatest row
index `i : Fin n` with `A i j ≠ 0` (or `none` when column `j` vanishes), `Matrix.IsLowReduced R`
asserts injectivity of `R.colLow` on nonzero columns, and `Matrix.IsRUDecomposition A R U` packages
a factorization `A = R * U` with `R` column-reduced and `U` invertible upper-triangular. Every
square matrix over a field admits an $RU$ decomposition with unit upper-triangular `U`, and the
alternating difference `Matrix.lowerLeftRankDelta A i j` of lower-left submatrix ranks
`Matrix.lowerLeftRank A i c` equals `1` when `R.colLow j = some i` and `0` otherwise, forcing
`R₁.colLow = R₂.colLow` across all $RU$ decompositions of `A`. When `A` is strictly
upper-triangular and satisfies `A * A = 0`, `R` is strictly upper-triangular (`R.colLow j = some i`
implies `i < j`), `A * R = R * U * R = 0`, and every paired birth column vanishes (`R.colLow i =
none`).

## Main declarations

* `Matrix.vecLow`, `Matrix.vecLow_def`, `Matrix.vecLow_zero`, `Matrix.vecLow_eq_none_iff`,
  `Matrix.vecLow_eq_some_iff`, `Matrix.colLow`, `Matrix.colLow_def`, `Matrix.colLow_apply`,
  `Matrix.colLow_zero`, `Matrix.colLow_eq_none_iff`, `Matrix.colLow_eq_some_iff`: lowest nonzero
  row index operators for vectors and matrix columns.
* `Matrix.IsLowReduced`, `Matrix.isLowReduced_def`, `Matrix.isLowReduced_iff`,
  `Matrix.isLowReduced_zero`, `Matrix.isLowReduced_one`,
  `Matrix.IsLowReduced.vecLow_sum_mul_eq_some`, `Matrix.vecLow_sum_smul_of_isLowReduced`,
  `Matrix.IsLowReduced.eq_zero_of_sum_mul_eq_zero`,
  `Matrix.IsLowReduced.linearIndependent_cols`: column-reduced matrices, pivot domination of
  nonzero column combinations, and linear independence of nonzero columns.
* `Matrix.isUnit_iff_forall_diag_ne_zero`, `Matrix.IsUpperTriangular.nonsing_inv`,
  `Matrix.IsUpperTriangular.nonsing_inv_apply_diag`,
  `Matrix.IsUpperTriangular.isUnit_submatrix_castLE`,
  `Matrix.isUpperTriangular_and_isUnit_iff_isUpperUnitriangular`: invertibility and inverse
  triangularity over fields and unit-upper-triangular equivalence over `ZMod 2`.
* `Matrix.IsRUDecomposition`, `Matrix.isRUDecomposition_def`, `Matrix.isRUDecomposition_iff`,
  `Matrix.isRUDecomposition_zmodTwo_iff`, `Matrix.exists_isRUDecomposition`: $RU$ decompositions
  and existence of unit upper-triangular $RU$ factorizations by left-to-right column reduction.
* `Matrix.lowerLeftSubmatrix`, `Matrix.lowerLeftRank`, `Matrix.lowerLeftRankDelta`,
  `Matrix.IsRUDecomposition.lowerLeftRank_eq_card`,
  `Matrix.IsRUDecomposition.lowerLeftRankDelta_eq`, `Matrix.IsRUDecomposition.colLow_eq`:
  lower-left submatrix rank formula, alternating rank difference indicator, and the
  Cohen-Steiner--Edelsbrunner--Morozov Pairing Uniqueness Theorem.
* `Matrix.IsRUDecomposition.isStrictlyUpperTriangular_left`,
  `Matrix.IsRUDecomposition.colLow_lt`, `Matrix.IsRUDecomposition.mul_left_eq_zero`,
  `Matrix.IsRUDecomposition.mul_mul_left_eq_zero`,
  `Matrix.IsRUDecomposition.colLow_eq_none_of_colLow_eq_some`,
  `Matrix.IsRUDecomposition.col_eq_zero_of_colLow_eq_some`: strict upper-triangularity and
  positive--negative index disjointness for square-zero matrices.
* `Matrix.isRUDecomposition_zero_zero`, `Matrix.IsRUDecomposition.eq_zero_of_zero`,
  `Matrix.isRUDecomposition_one_one`, `Matrix.IsRUDecomposition.colLow_eq_some_of_one`,
  `Matrix.exists_ne_left_isRUDecomposition_one_fin_two`,
  `Matrix.exists_not_isUpperTriangular_colLow_ne_fin_two`,
  `Matrix.exists_not_isUnit_colLow_ne_fin_two`: base cases on `0` and `1`, non-uniqueness of `R`
  on `Fin 2`, and sharpness when `U` fails upper-triangularity or invertibility.

## References

* Abigail Hickok, *Computing Persistence Diagram Bundles*, arXiv:2210.06424 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Lowest nonzero row operators and column-reduced matrices -/

section Zero

variable {n : ℕ} {F : Type*} [Zero F]

/-- The greatest row index `i : Fin n` at which `v i ≠ 0`, or `none` when `v = 0`. -/
noncomputable def vecLow (v : Fin n → F) : Option (Fin n) :=
  WithBot.recBotCoe none some (Set.toFinite {i : Fin n | v i ≠ 0}).toFinset.max

/-- Definitional unfolding of `Matrix.vecLow`. -/
theorem vecLow_def (v : Fin n → F) :
    vecLow v =
      WithBot.recBotCoe none some (Set.toFinite {i : Fin n | v i ≠ 0}).toFinset.max := by
  rfl

/-- `vecLow v = none` if and only if every coordinate of `v` vanishes. -/
@[grind =]
theorem vecLow_eq_none_iff {v : Fin n → F} : vecLow v = none ↔ ∀ i : Fin n, v i = 0 := by
  rw [vecLow_def]
  set S : Finset (Fin n) := (Set.toFinite {i : Fin n | v i ≠ 0}).toFinset
  cases hmax : S.max using WithBot.recBotCoe with
  | bot =>
    simp only [WithBot.recBotCoe_bot, true_iff]
    have hemp : S = ∅ := Finset.max_eq_bot.mp hmax
    intro i
    by_contra hvi
    have hi : i ∈ S := (Set.Finite.mem_toFinset _).mpr hvi
    rw [hemp] at hi
    exact Finset.notMem_empty i hi
  | coe a =>
    simp only [WithBot.recBotCoe_coe]
    have ha : a ∈ S := Finset.mem_of_max hmax
    have hva : v a ≠ 0 := (Set.Finite.mem_toFinset _).mp ha
    exact ⟨fun h ↦ (by cases h), fun hall ↦ absurd (hall a) hva⟩

/-- The zero vector has `vecLow 0 = none`. -/
@[simp, grind =]
theorem vecLow_zero : vecLow (0 : Fin n → F) = none :=
  vecLow_eq_none_iff.mpr fun _ ↦ rfl

/-- The constant-zero function has `vecLow (fun _ ↦ 0) = none`. -/
@[simp, grind =]
theorem vecLow_const_zero : vecLow (fun _ : Fin n ↦ (0 : F)) = none :=
  vecLow_zero

/-- `vecLow v ≠ none` if and only if `v` has at least one nonzero entry. -/
theorem vecLow_ne_none_iff {v : Fin n → F} : vecLow v ≠ none ↔ ∃ i : Fin n, v i ≠ 0 := by
  rw [ne_eq, vecLow_eq_none_iff]
  push Not
  rfl

/-- `vecLow v = some i` if and only if `v i ≠ 0` and `v r = 0` for every `r > i`. -/
@[grind =]
theorem vecLow_eq_some_iff {v : Fin n → F} {i : Fin n} :
    vecLow v = some i ↔ v i ≠ 0 ∧ ∀ r : Fin n, i < r → v r = 0 := by
  rw [vecLow_def]
  set S : Finset (Fin n) := (Set.toFinite {k : Fin n | v k ≠ 0}).toFinset
  cases hmax : S.max using WithBot.recBotCoe with
  | bot =>
    simp only [WithBot.recBotCoe_bot]
    refine ⟨fun h ↦ (by cases h), ?_⟩
    rintro ⟨hvi, -⟩
    have hemp : S = ∅ := Finset.max_eq_bot.mp hmax
    have hi : i ∈ S := (Set.Finite.mem_toFinset _).mpr hvi
    rw [hemp] at hi
    exact (Finset.notMem_empty i hi).elim
  | coe a =>
    simp only [WithBot.recBotCoe_coe, Option.some.injEq]
    refine ⟨fun hai ↦ ?_, fun ⟨hvi, hgt⟩ ↦ ?_⟩
    · subst a
      have hiS : i ∈ S := Finset.mem_of_max hmax
      refine ⟨(Set.Finite.mem_toFinset _).mp hiS, fun r hir ↦ ?_⟩
      by_contra hvr
      exact Finset.notMem_of_max_lt hir hmax ((Set.Finite.mem_toFinset _).mpr hvr)
    · have hiS : i ∈ S := (Set.Finite.mem_toFinset _).mpr hvi
      have hle₁ : i ≤ a := Finset.le_max_of_eq hiS hmax
      have hle₂ : a ≤ i := by
        have haS : a ∈ S := Finset.mem_of_max hmax
        have hva : v a ≠ 0 := (Set.Finite.mem_toFinset _).mp haS
        by_contra hlt
        exact hva (hgt a (not_le.mp hlt))
      exact le_antisymm hle₂ hle₁

/-- If `vecLow v = some i`, then `v i ≠ 0`. -/
theorem ne_zero_of_vecLow_eq_some {v : Fin n → F} {i : Fin n} (h : vecLow v = some i) :
    v i ≠ 0 :=
  (vecLow_eq_some_iff.mp h).1

/-- If `vecLow v = some i` and `i < r`, then `v r = 0`. -/
theorem apply_eq_zero_of_vecLow_eq_some_of_lt {v : Fin n → F} {i r : Fin n}
    (h : vecLow v = some i) (hir : i < r) : v r = 0 :=
  (vecLow_eq_some_iff.mp h).2 r hir

/-- If `vecLow v = some i` and `v r ≠ 0`, then `r ≤ i`. -/
theorem le_of_vecLow_eq_some_of_ne_zero {v : Fin n → F} {i r : Fin n}
    (h : vecLow v = some i) (hr : v r ≠ 0) : r ≤ i := by
  by_contra hlt
  exact hr (apply_eq_zero_of_vecLow_eq_some_of_lt h (not_le.mp hlt))

/-- Lowest nonzero row index of column `j` of an `n × n` matrix `R`. -/
noncomputable def colLow (R : Matrix (Fin n) (Fin n) F) (j : Fin n) : Option (Fin n) :=
  vecLow fun i ↦ R i j

/-- Unapplied definitional unfolding of `Matrix.colLow`. -/
theorem colLow_def (R : Matrix (Fin n) (Fin n) F) :
    R.colLow = fun j ↦ vecLow fun i ↦ R i j := by
  rfl

/-- Column evaluation of `Matrix.colLow` in terms of `Matrix.vecLow`. -/
theorem colLow_apply (R : Matrix (Fin n) (Fin n) F) (j : Fin n) :
    R.colLow j = vecLow fun i ↦ R i j := by
  rfl

/-- Every column of the zero matrix has `colLow = none`. -/
@[simp, grind =]
theorem colLow_zero (j : Fin n) : (0 : Matrix (Fin n) (Fin n) F).colLow j = none := by
  rw [colLow_apply]
  exact vecLow_zero

/-- `R.colLow j = none` if and only if column `j` of `R` vanishes identically. -/
@[grind =]
theorem colLow_eq_none_iff {R : Matrix (Fin n) (Fin n) F} {j : Fin n} :
    R.colLow j = none ↔ ∀ i : Fin n, R i j = 0 := by
  rw [colLow_apply]
  exact vecLow_eq_none_iff

/-- `R.colLow j ≠ none` if and only if column `j` of `R` has a nonzero entry. -/
theorem colLow_ne_none_iff {R : Matrix (Fin n) (Fin n) F} {j : Fin n} :
    R.colLow j ≠ none ↔ ∃ i : Fin n, R i j ≠ 0 := by
  rw [colLow_apply]
  exact vecLow_ne_none_iff

/-- `R.colLow j = some i` iff `R i j ≠ 0` and `R r j = 0` for all `r > i`. -/
@[grind =]
theorem colLow_eq_some_iff {R : Matrix (Fin n) (Fin n) F} {j i : Fin n} :
    R.colLow j = some i ↔ R i j ≠ 0 ∧ ∀ r : Fin n, i < r → R r j = 0 := by
  rw [colLow_apply]
  exact vecLow_eq_some_iff

/-- An `n × n` matrix `R` is column-reduced if distinct nonzero columns have distinct lowest
nonzero row indices. -/
def IsLowReduced (R : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ ⦃j₁ j₂ i : Fin n⦄, R.colLow j₁ = some i → R.colLow j₂ = some i → j₁ = j₂

/-- Definitional unfolding of `Matrix.IsLowReduced`. -/
theorem isLowReduced_def (R : Matrix (Fin n) (Fin n) F) :
    R.IsLowReduced =
      ∀ ⦃j₁ j₂ i : Fin n⦄, R.colLow j₁ = some i → R.colLow j₂ = some i → j₁ = j₂ := by
  rfl

/-- Characterization of `Matrix.IsLowReduced`. -/
@[grind =]
theorem isLowReduced_iff {R : Matrix (Fin n) (Fin n) F} :
    R.IsLowReduced ↔
      ∀ ⦃j₁ j₂ i : Fin n⦄, R.colLow j₁ = some i → R.colLow j₂ = some i → j₁ = j₂ := by
  rfl

/-- The zero matrix is column-reduced. -/
@[simp]
theorem isLowReduced_zero : (0 : Matrix (Fin n) (Fin n) F).IsLowReduced := by
  intro j₁ _ i h₁ _
  simp at h₁

end Zero

section One

/-- Over any type with `0 ≠ 1`, column `j` of the identity matrix has `colLow = some j`. -/
@[simp, grind =]
theorem colLow_one {n : ℕ} {F : Type*} [Zero F] [One F] [NeZero (1 : F)] (j : Fin n) :
    (1 : Matrix (Fin n) (Fin n) F).colLow j = some j := by
  rw [colLow_eq_some_iff]
  refine ⟨by simp [one_ne_zero], fun r hjr ↦ ?_⟩
  exact Matrix.one_apply_ne (ne_of_gt hjr)

/-- The identity matrix is column-reduced. -/
@[simp]
theorem isLowReduced_one {n : ℕ} {F : Type*} [Zero F] [One F] :
    (1 : Matrix (Fin n) (Fin n) F).IsLowReduced := by
  classical
  by_cases h10 : (1 : F) = 0
  · have hone : (1 : Matrix (Fin n) (Fin n) F) = 0 := by
      ext i j
      simp [Matrix.one_apply, h10]
    rw [hone]
    exact isLowReduced_zero
  · let _ : NeZero (1 : F) := ⟨h10⟩
    intro j₁ j₂ i h₁ h₂
    rw [colLow_one, Option.some.injEq] at h₁ h₂
    exact h₁.trans h₂.symm

end One

/-! ### Lower-left submatrix carrier -/

section Submatrix

/-- The lower-left submatrix of `A` on rows `{r : Fin n // i ≤ r.1}` and columns
`{k : Fin n // k.1 < c}`. -/
def lowerLeftSubmatrix {n : ℕ} {F : Type*} (A : Matrix (Fin n) (Fin n) F) (i c : ℕ) :
    Matrix {r : Fin n // i ≤ r.val} {k : Fin n // k.val < c} F :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `Matrix.lowerLeftSubmatrix`. -/
theorem lowerLeftSubmatrix_def {n : ℕ} {F : Type*} (A : Matrix (Fin n) (Fin n) F) (i c : ℕ) :
    A.lowerLeftSubmatrix i c = A.submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `Matrix.lowerLeftSubmatrix`. -/
@[simp, grind =]
theorem lowerLeftSubmatrix_apply {n : ℕ} {F : Type*} (A : Matrix (Fin n) (Fin n) F) (i c : ℕ)
    (r : {r : Fin n // i ≤ r.val}) (k : {k : Fin n // k.val < c}) :
    A.lowerLeftSubmatrix i c r k = A r.val k.val := by
  rfl

end Submatrix

/-! ### Invertible upper-triangular matrices, reduced column independence, and $RU$ existence -/

section Field

variable {n : ℕ} {F : Type*} [Field F]

/-- Over a field `F`, an upper-triangular matrix `U` is invertible if and only if every diagonal
entry `U i i` is nonzero. -/
theorem isUnit_iff_forall_diag_ne_zero {U : Matrix (Fin n) (Fin n) F}
    (hU : U.IsUpperTriangular) :
    IsUnit U ↔ ∀ i : Fin n, U i i ≠ 0 := by
  simp [hU.isUnit_iff_forall_isUnit_diag, isUnit_iff_ne_zero]

/-- Over a field `F`, the nonsingular inverse `U⁻¹` of any upper-triangular matrix `U` is
upper-triangular. -/
theorem IsUpperTriangular.nonsing_inv {U : Matrix (Fin n) (Fin n) F}
    (hU : U.IsUpperTriangular) :
    U⁻¹.IsUpperTriangular := by
  by_cases hunit : IsUnit U
  · have hdiag : ∀ i : Fin n, IsUnit (U i i) := hU.isUnit_iff_forall_isUnit_diag.mp hunit
    obtain ⟨V, hV, hUV, -⟩ := hU.exists_blockTriangular_inv_iff_forall_diag.mpr hdiag
    have hinv : U⁻¹ = V := Matrix.inv_eq_right_inv hUV
    rwa [hinv]
  · have hdet : ¬ IsUnit U.det := mt (Matrix.isUnit_iff_isUnit_det U).mpr hunit
    rw [Matrix.nonsing_inv_apply_not_isUnit U hdet]
    exact BlockTriangular.zero

/-- Each diagonal entry of the inverse of an invertible upper-triangular matrix `U` is `(U i i)⁻¹`.
-/
theorem IsUpperTriangular.nonsing_inv_apply_diag {U : Matrix (Fin n) (Fin n) F}
    (hU : U.IsUpperTriangular) (hunit : IsUnit U) (i : Fin n) :
    U⁻¹ i i = (U i i)⁻¹ := by
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hunit
  have hmul : U⁻¹ i i * U i i = 1 := by
    rw [← mul_apply_diag_of_isUpperTriangular hU.nonsing_inv hU i, U.nonsing_inv_mul hdet,
      Matrix.one_apply_eq]
  have hne : U i i ≠ 0 := (isUnit_iff_forall_diag_ne_zero hU).mp hunit i
  exact mul_eq_one_iff_eq_inv₀ hne |>.mp hmul

/-- Every leading principal submatrix of an invertible upper-triangular matrix is invertible. -/
theorem IsUpperTriangular.isUnit_submatrix_castLE {m : ℕ} {U : Matrix (Fin n) (Fin n) F}
    (hU : U.IsUpperTriangular) (hunit : IsUnit U) (hm : m ≤ n) :
    IsUnit (U.submatrix (Fin.castLE hm) (Fin.castLE hm)) := by
  have htri : (U.submatrix (Fin.castLE hm) (Fin.castLE hm)).IsUpperTriangular :=
    hU.submatrix_of_strictMono (Fin.strictMono_castLE hm)
  rw [isUnit_iff_forall_diag_ne_zero htri]
  intro i
  exact (isUnit_iff_forall_diag_ne_zero hU).mp hunit (Fin.castLE hm i)

/-- If `R` is column-reduced and `cStar ∈ S` maximizes `R.colLow` among columns in `S` with
`R.colLow cStar = some iStar` and `lam cStar ≠ 0`, then `∑ c ∈ S, R · c * lam c` has `vecLow`
equal to `some iStar`. -/
theorem IsLowReduced.vecLow_sum_mul_eq_some {R : Matrix (Fin n) (Fin n) F}
    (hR : R.IsLowReduced) {S : Finset (Fin n)} {lam : Fin n → F}
    {cStar iStar : Fin n} (hcStar : cStar ∈ S) (hlowStar : R.colLow cStar = some iStar)
    (hmax : ∀ c ∈ S, ∀ i : Fin n, R.colLow c = some i → i ≤ iStar)
    (hlamStar : lam cStar ≠ 0) :
    vecLow (fun r ↦ ∑ c ∈ S, R r c * lam c) = some iStar := by
  rw [vecLow_eq_some_iff]
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [Finset.sum_eq_single cStar]
    · exact mul_ne_zero (colLow_eq_some_iff.mp hlowStar).1 hlamStar
    · intro c hc hne
      cases hlow : R.colLow c with
      | none => rw [colLow_eq_none_iff.mp hlow iStar, zero_mul]
      | some i =>
        have hle : i ≤ iStar := hmax c hc i hlow
        have hne_i : i ≠ iStar := fun heq ↦ hne (hR (heq ▸ hlow) hlowStar)
        rw [(colLow_eq_some_iff.mp hlow).2 iStar (lt_of_le_of_ne hle hne_i), zero_mul]
    · exact fun hc ↦ absurd hcStar hc
  · apply Finset.sum_eq_zero
    intro c hc
    cases hlow : R.colLow c with
    | none => rw [colLow_eq_none_iff.mp hlow r, zero_mul]
    | some i =>
      have hir : i < r := lt_of_le_of_lt (hmax c hc i hlow) hr
      rw [(colLow_eq_some_iff.mp hlow).2 r hir, zero_mul]

/-- **Pivot domination for nonzero combinations of reduced columns.** For a column-reduced matrix
`R`, any nonempty set `S` of nonzero columns and nonzero scalars `lam`, there is a unique column
`cStar ∈ S` maximizing `R.colLow`, and `vecLow (fun r ↦ ∑ c ∈ S, lam c • R r c)` equals
`R.colLow cStar`. -/
theorem vecLow_sum_smul_of_isLowReduced {R : Matrix (Fin n) (Fin n) F}
    (hR : R.IsLowReduced) {S : Finset (Fin n)} (hS : S.Nonempty)
    (hcol : ∀ c ∈ S, R.colLow c ≠ none) {lam : Fin n → F} (hlam : ∀ c ∈ S, lam c ≠ 0) :
    ∃! cStar : Fin n, cStar ∈ S ∧ ∃ iStar : Fin n, R.colLow cStar = some iStar ∧
      (∀ c ∈ S, ∀ i : Fin n, R.colLow c = some i → i ≤ iStar) ∧
      vecLow (fun r ↦ ∑ c ∈ S, lam c • R r c) = some iStar := by
  classical
  let imgs : Finset (Fin n) := S.biUnion fun c ↦ (R.colLow c).toFinset
  have himgs : imgs.Nonempty := by
    obtain ⟨c₀, hc₀⟩ := hS
    obtain ⟨i₀, hi₀⟩ := Option.ne_none_iff_exists'.mp (hcol c₀ hc₀)
    exact ⟨i₀, Finset.mem_biUnion.mpr ⟨c₀, hc₀, by simp [hi₀]⟩⟩
  let iStar : Fin n := imgs.max' himgs
  have hiStar_mem : iStar ∈ imgs := Finset.max'_mem imgs himgs
  obtain ⟨cStar, hcStar, hcStar_low⟩ := Finset.mem_biUnion.mp hiStar_mem
  have hlowStar : R.colLow cStar = some iStar := by simpa using hcStar_low
  have hmax : ∀ c ∈ S, ∀ i : Fin n, R.colLow c = some i → i ≤ iStar := by
    intro c hc i hci
    exact Finset.le_max' imgs i (Finset.mem_biUnion.mpr ⟨c, hc, by simp [hci]⟩)
  have hvec : vecLow (fun r ↦ ∑ c ∈ S, lam c • R r c) = some iStar := by
    have heq : (fun r ↦ ∑ c ∈ S, lam c • R r c) = fun r ↦ ∑ c ∈ S, R r c * lam c := by
      ext r
      exact Finset.sum_congr rfl fun c _ ↦ mul_comm (lam c) (R r c)
    rw [heq]
    exact hR.vecLow_sum_mul_eq_some hcStar hlowStar hmax (hlam cStar hcStar)
  refine ⟨cStar, ⟨hcStar, iStar, hlowStar, hmax, hvec⟩, ?_⟩
  rintro c' ⟨-, i', hlow', -, hvec'⟩
  have hi_eq : i' = iStar := Option.some.inj (hvec'.symm.trans hvec)
  exact hR (hi_eq ▸ hlow') hlowStar

/-- Adding two distinct nonzero columns of a column-reduced matrix produces a column whose `vecLow`
is the maximum of their `colLow` indices. -/
theorem IsLowReduced.vecLow_add_cols {R : Matrix (Fin n) (Fin n) F}
    (hR : R.IsLowReduced) {j₁ j₂ i₁ i₂ : Fin n} (h₁ : R.colLow j₁ = some i₁)
    (h₂ : R.colLow j₂ = some i₂) (hne : j₁ ≠ j₂) :
    vecLow (fun r ↦ R r j₁ + R r j₂) = some (max i₁ i₂) := by
  have heq : (fun r ↦ R r j₁ + R r j₂) =
      fun r ↦ ∑ c ∈ ({j₁, j₂} : Finset (Fin n)), R r c * (1 : F) := by
    ext r
    simp [Finset.sum_pair hne]
  rw [heq]
  rcases le_total i₁ i₂ with hle | hle
  · rw [max_eq_right hle]
    refine hR.vecLow_sum_mul_eq_some (by simp) h₂ ?_ one_ne_zero
    intro c hc i hci
    rcases Finset.mem_insert.mp hc with rfl | hc₂
    · exact Option.some.inj (h₁.symm.trans hci) ▸ hle
    · rw [Finset.mem_singleton.mp hc₂] at hci
      exact le_of_eq (Option.some.inj (hci.symm.trans h₂))
  · rw [max_eq_left hle]
    refine hR.vecLow_sum_mul_eq_some (by simp) h₁ ?_ one_ne_zero
    intro c hc i hci
    rcases Finset.mem_insert.mp hc with rfl | hc₂
    · exact le_of_eq (Option.some.inj (hci.symm.trans h₁))
    · rw [Finset.mem_singleton.mp hc₂] at hci
      exact Option.some.inj (h₂.symm.trans hci) ▸ hle

/-- **Right linear independence of nonzero columns of a column-reduced matrix.** If `R` is
column-reduced and `∑ c, R r c * w c = 0` for all rows `r`, then `w c = 0` for every nonzero column
`c`. -/
theorem IsLowReduced.eq_zero_of_sum_mul_eq_zero {R : Matrix (Fin n) (Fin n) F}
    (hR : R.IsLowReduced) {w : Fin n → F}
    (hw : ∀ r : Fin n, ∑ c : Fin n, R r c * w c = 0) {c : Fin n}
    (hc : R.colLow c ≠ none) :
    w c = 0 := by
  classical
  by_contra hwc
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ R.colLow k ≠ none ∧ w k ≠ 0
  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, hwc⟩
  obtain ⟨_, ⟨-, iStar, -, -, hvec⟩, -⟩ :=
    vecLow_sum_smul_of_isLowReduced hR ⟨c, hcS⟩
      (fun k hk ↦ (Finset.mem_filter.mp hk).2.1)
      (fun k hk ↦ (Finset.mem_filter.mp hk).2.2)
  have hsum_zero : (fun r ↦ ∑ k ∈ S, w k • R r k) = 0 := by
    ext r
    calc
      ∑ k ∈ S, w k • R r k = ∑ k ∈ S, R r k * w k :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm (w k) (R r k)
      _ = ∑ k : Fin n, R r k * w k := by
        refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_
        rw [Finset.mem_filter] at hk
        by_cases hlow : R.colLow k = none
        · rw [colLow_eq_none_iff.mp hlow r, zero_mul]
        · have hwk : w k = 0 := by
            by_contra hwk
            exact hk ⟨Finset.mem_univ k, hlow, hwk⟩
          rw [hwk, mul_zero]
      _ = 0 := hw r
  rw [hsum_zero, vecLow_zero] at hvec
  cases hvec

/-- The nonzero columns of a column-reduced matrix over `F` are `F`-linearly independent. -/
theorem IsLowReduced.linearIndependent_cols {R : Matrix (Fin n) (Fin n) F}
    (hR : R.IsLowReduced) :
    LinearIndependent F (fun c : {c : Fin n // R.colLow c ≠ none} ↦ fun r : Fin n ↦ R r c.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg c
  let emb : {k : Fin n // R.colLow k ≠ none} ↪ Fin n := Function.Embedding.subtype _
  let w : Fin n → F := fun k ↦ if hk : R.colLow k ≠ none then g ⟨k, hk⟩ else 0
  have hw : ∀ r : Fin n, ∑ k : Fin n, R r k * w k = 0 := by
    intro r
    have hsub : ∑ k : Fin n, R r k * w k = ∑ k ∈ Finset.univ.map emb, R r k * w k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      have hnot : ¬ R.colLow k ≠ none := by
        intro hne
        exact hk (Finset.mem_map.mpr ⟨⟨k, hne⟩, Finset.mem_univ _, rfl⟩)
      simp [w, hnot]
    rw [hsub, Finset.sum_map]
    have hr := congrFun hg r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
    rw [← hr]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [emb, w, d.property, mul_comm]
  have hwc : w c.val = 0 := hR.eq_zero_of_sum_mul_eq_zero hw c.property
  simpa [w, c.property] using hwc

/-- An $RU$ decomposition of `A` over a field `F` is a factorization `A = R * U` with `R`
column-reduced and `U` invertible upper-triangular. -/
def IsRUDecomposition (A R U : Matrix (Fin n) (Fin n) F) : Prop :=
  R.IsLowReduced ∧ U.IsUpperTriangular ∧ IsUnit U ∧ A = R * U

/-- Definitional unfolding of `Matrix.IsRUDecomposition`. -/
theorem isRUDecomposition_def (A R U : Matrix (Fin n) (Fin n) F) :
    A.IsRUDecomposition R U =
      (R.IsLowReduced ∧ U.IsUpperTriangular ∧ IsUnit U ∧ A = R * U) := by
  rfl

/-- Characterization of `Matrix.IsRUDecomposition`. -/
@[grind =]
theorem isRUDecomposition_iff {A R U : Matrix (Fin n) (Fin n) F} :
    A.IsRUDecomposition R U ↔
      R.IsLowReduced ∧ U.IsUpperTriangular ∧ IsUnit U ∧ A = R * U := by
  rfl

/-- Extract column-reducedness of `R` from `A.IsRUDecomposition R U`. -/
theorem IsRUDecomposition.isLowReduced {A R U : Matrix (Fin n) (Fin n) F}
    (h : A.IsRUDecomposition R U) : R.IsLowReduced :=
  h.1

/-- Extract upper-triangularity of `U` from `A.IsRUDecomposition R U`. -/
theorem IsRUDecomposition.isUpperTriangular {A R U : Matrix (Fin n) (Fin n) F}
    (h : A.IsRUDecomposition R U) : U.IsUpperTriangular :=
  h.2.1

/-- Extract invertibility of `U` from `A.IsRUDecomposition R U`. -/
theorem IsRUDecomposition.isUnit {A R U : Matrix (Fin n) (Fin n) F}
    (h : A.IsRUDecomposition R U) : IsUnit U :=
  h.2.2.1

/-- Extract the factorization `A = R * U` from `A.IsRUDecomposition R U`. -/
theorem IsRUDecomposition.eq_mul {A R U : Matrix (Fin n) (Fin n) F}
    (h : A.IsRUDecomposition R U) : A = R * U :=
  h.2.2.2

/-- In any $RU$ decomposition `A = R * U`, right-multiplying `A` by `U⁻¹` recovers `R`. -/
theorem IsRUDecomposition.mul_inv_eq {A R U : Matrix (Fin n) (Fin n) F}
    (h : A.IsRUDecomposition R U) : A * U⁻¹ = R := by
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp h.isUnit
  rw [h.eq_mul, Matrix.mul_assoc, U.mul_nonsing_inv hdet, Matrix.mul_one]

/-- Prefix column-reducedness on the first `m` columns, used in left-to-right column reduction. -/
private def IsPrefixColumnReduced (R : Matrix (Fin n) (Fin n) F) (m : ℕ) : Prop :=
  ∀ ⦃j₁ j₂ i : Fin n⦄, j₁.val < m → j₂.val < m → R.colLow j₁ = some i → R.colLow j₂ = some i →
    j₁ = j₂

/-- Numerical measure `0` (for zero column) or `i + 1` (for `colLow = some i`) decreasing under
elementary pivot elimination. -/
private noncomputable def colPivotHeight (R : Matrix (Fin n) (Fin n) F) (j : Fin n) : ℕ :=
  match R.colLow j with
  | none => 0
  | some i => i.val + 1

private lemma single_step_column_reduce {m : ℕ} (hm : m + 1 ≤ n) :
    ∀ (k : ℕ) (B : Matrix (Fin n) (Fin n) F),
      colPivotHeight B ⟨m, hm⟩ = k →
      IsPrefixColumnReduced B m →
      ∃ W : Matrix (Fin n) (Fin n) F, W.IsUpperUnitriangular ∧
        IsPrefixColumnReduced (B * W) (m + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro B hk hB
    let colM : Fin n := ⟨m, hm⟩
    cases hlowM : B.colLow colM with
    | none =>
      refine ⟨1, isUpperUnitriangular_one, ?_⟩
      rw [Matrix.mul_one]
      intro j₁ j₂ i hj₁ hj₂ h₁ h₂
      have hj₁_ne : j₁ ≠ colM := fun heq ↦ by rw [heq, hlowM] at h₁; cases h₁
      have hj₂_ne : j₂ ≠ colM := fun heq ↦ by rw [heq, hlowM] at h₂; cases h₂
      have hj₁' : j₁.val < m :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₁) (Fin.val_ne_of_ne hj₁_ne)
      have hj₂' : j₂.val < m :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₂) (Fin.val_ne_of_ne hj₂_ne)
      exact hB hj₁' hj₂' h₁ h₂
    | some i =>
      classical
      by_cases hcoll : ∃ s : Fin n, s.val < m ∧ B.colLow s = some i
      · obtain ⟨s, hs_lt, hs_low⟩ := hcoll
        have hs_colM : s < colM := hs_lt
        have hBs_ne : B i s ≠ 0 := (colLow_eq_some_iff.mp hs_low).1
        let α : F := -(B i s)⁻¹ * B i colM
        let E : Matrix (Fin n) (Fin n) F := 1 + Matrix.single s colM α
        have hE : E.IsUpperUnitriangular := by
          rw [← isStrictlyUpperTriangular_sub_one_iff_isUpperUnitriangular]
          have hsub : E - 1 = Matrix.single s colM α :=
            add_sub_cancel_left 1 (Matrix.single s colM α)
          rw [hsub]
          exact strictBlockTriangular_single (b := id) hs_colM α
        have hBE_other : ∀ r j : Fin n, j ≠ colM → (B * E) r j = B r j := by
          intro r j hj
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
          have hzero : ∑ l : Fin n, B r l * Matrix.single s colM α l j = 0 := by
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            have hs0 : Matrix.single s colM α l j = 0 :=
              Matrix.single_apply_of_ne s colM α l j fun h ↦ hj h.2.symm
            rw [hs0, mul_zero]
          rw [hzero, add_zero]
        have hBE_colLow_other : ∀ j : Fin n, j ≠ colM → (B * E).colLow j = B.colLow j := by
          intro j hj
          simp only [colLow_apply]
          congr 1
          ext r
          exact hBE_other r j hj
        have hBE_prefix : IsPrefixColumnReduced (B * E) m := by
          intro j₁ j₂ r₀ hj₁ hj₂ h₁ h₂
          have hj₁_ne : j₁ ≠ colM := fun heq ↦ by subst heq; exact Nat.lt_irrefl m hj₁
          have hj₂_ne : j₂ ≠ colM := fun heq ↦ by subst heq; exact Nat.lt_irrefl m hj₂
          rw [hBE_colLow_other j₁ hj₁_ne] at h₁
          rw [hBE_colLow_other j₂ hj₂_ne] at h₂
          exact hB hj₁ hj₂ h₁ h₂
        have hBE_colM_apply : ∀ r : Fin n, (B * E) r colM = B r colM + B r s * α := by
          intro r
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
            Finset.sum_eq_single s]
          · simp
          · intro l _ hls
            have hs0 : Matrix.single s colM α l colM = 0 :=
              Matrix.single_apply_of_ne s colM α l colM fun h ↦ hls h.1.symm
            rw [hs0, mul_zero]
          · exact fun hs_mem ↦ absurd (Finset.mem_univ s) hs_mem
        have hBE_ge_zero : ∀ r : Fin n, i ≤ r → (B * E) r colM = 0 := by
          intro r hir
          rw [hBE_colM_apply r]
          rcases eq_or_lt_of_le hir with heq | hlt
          · subst r
            simp only [α]
            calc
              B i colM + B i s * (-(B i s)⁻¹ * B i colM)
                  = B i colM - B i s * (B i s)⁻¹ * B i colM := by ring
              _ = B i colM - 1 * B i colM := by rw [mul_inv_cancel₀ hBs_ne]
              _ = 0 := by ring
          · rw [(colLow_eq_some_iff.mp hlowM).2 r hlt, (colLow_eq_some_iff.mp hs_low).2 r hlt,
              zero_mul, add_zero]
        have hk_eq : k = i.val + 1 := by
          rw [← hk]
          dsimp [colPivotHeight]
          change B.colLow colM = some i at hlowM
          rw [hlowM]
        have hheight_lt : colPivotHeight (B * E) colM < k := by
          rw [hk_eq]
          unfold colPivotHeight
          cases hlow' : (B * E).colLow colM with
          | none => exact Nat.succ_pos i.val
          | some i' =>
            have hne' : (B * E) i' colM ≠ 0 := (colLow_eq_some_iff.mp hlow').1
            have hlt' : i' < i := by
              by_contra hge
              exact hne' (hBE_ge_zero i' (not_lt.mp hge))
            exact Nat.succ_lt_succ hlt'
        obtain ⟨W', hW'_uni, hW'_red⟩ := ih _ hheight_lt (B * E) rfl hBE_prefix
        refine ⟨E * W', hE.mul hW'_uni, ?_⟩
        rwa [← Matrix.mul_assoc]
      · refine ⟨1, isUpperUnitriangular_one, ?_⟩
        rw [Matrix.mul_one]
        intro j₁ j₂ r₀ hj₁ hj₂ h₁ h₂
        by_cases hj₁M : j₁ = colM
        · by_cases hj₂M : j₂ = colM
          · exact hj₁M.trans hj₂M.symm
          · have hj₂' : j₂.val < m :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₂) (Fin.val_ne_of_ne hj₂M)
            subst hj₁M
            have hr₀ : r₀ = i := Option.some.inj (h₁.symm.trans hlowM)
            subst hr₀
            exact absurd ⟨j₂, hj₂', h₂⟩ hcoll
        · by_cases hj₂M : j₂ = colM
          · have hj₁' : j₁.val < m :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₁) (Fin.val_ne_of_ne hj₁M)
            subst hj₂M
            have hr₀ : r₀ = i := Option.some.inj (h₂.symm.trans hlowM)
            subst hr₀
            exact absurd ⟨j₁, hj₁', h₁⟩ hcoll
          · have hj₁' : j₁.val < m :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₁) (Fin.val_ne_of_ne hj₁M)
            have hj₂' : j₂.val < m :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₂) (Fin.val_ne_of_ne hj₂M)
            exact hB hj₁' hj₂' h₁ h₂

/-- **Existence of unit upper-triangular $RU$ decompositions.** Every `n × n` matrix `A` over a
field `F` admits an $RU$ decomposition `A = R * U` in which `U` is unit upper-triangular. -/
theorem exists_isRUDecomposition (A : Matrix (Fin n) (Fin n) F) :
    ∃ R U : Matrix (Fin n) (Fin n) F, U.IsUpperUnitriangular ∧ A.IsRUDecomposition R U := by
  have hprefix : ∀ m : ℕ, m ≤ n →
      ∃ V : Matrix (Fin n) (Fin n) F, V.IsUpperUnitriangular ∧
        IsPrefixColumnReduced (A * V) m := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, isUpperUnitriangular_one, ?_⟩
      intro j₁ _ _ hj₁
      exact absurd hj₁ (Nat.not_lt_zero j₁.val)
    | succ m ih =>
      intro hm
      obtain ⟨V₀, hV₀_uni, hV₀_red⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨W, hW_uni, hW_red⟩ := single_step_column_reduce hm _ (A * V₀) rfl hV₀_red
      refine ⟨V₀ * W, hV₀_uni.mul hW_uni, ?_⟩
      rwa [← Matrix.mul_assoc]
  obtain ⟨V, hV_uni, hV_red⟩ := hprefix n le_rfl
  let R : Matrix (Fin n) (Fin n) F := A * V
  let U : Matrix (Fin n) (Fin n) F := V⁻¹
  have hU_uni : U.IsUpperUnitriangular := hV_uni.inv
  have hR_red : R.IsLowReduced := fun j₁ j₂ i h₁ h₂ ↦ hV_red j₁.isLt j₂.isLt h₁ h₂
  have hV_det : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV_uni.isUnit
  have hRU_eq : A = R * U := by
    dsimp [R, U]
    rw [Matrix.mul_assoc, V.mul_nonsing_inv hV_det, Matrix.mul_one]
  exact ⟨R, U, hU_uni, hR_red, hU_uni.isUpperTriangular, hU_uni.isUnit, hRU_eq⟩

/-! ### Lower-left rank invariants and Cohen-Steiner--Edelsbrunner--Morozov Pairing Uniqueness -/

/-- The lower-left rank invariant `r_A(i, c) = rank(A_{≥ i, < c})` of `A` on row cutoff `i` and
column cutoff `c`. -/
noncomputable def lowerLeftRank (A : Matrix (Fin n) (Fin n) F) (i c : ℕ) : ℕ :=
  (A.lowerLeftSubmatrix i c).rank

/-- Definitional unfolding of `Matrix.lowerLeftRank`. -/
theorem lowerLeftRank_def (A : Matrix (Fin n) (Fin n) F) (i c : ℕ) :
    A.lowerLeftRank i c = (A.lowerLeftSubmatrix i c).rank := by
  rfl

/-- With empty column range `c = 0`, `A.lowerLeftRank i 0 = 0`. -/
@[simp]
theorem lowerLeftRank_eq_zero_of_zero_right (A : Matrix (Fin n) (Fin n) F) (i : ℕ) :
    A.lowerLeftRank i 0 = 0 := by
  rw [lowerLeftRank_def]
  have hle := Matrix.rank_le_card_width (A.lowerLeftSubmatrix i 0)
  have hcard : Fintype.card {k : Fin n // k.val < 0} = 0 := by simp
  rw [hcard] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- With empty row range `n ≤ i`, `A.lowerLeftRank i c = 0`. -/
@[simp]
theorem lowerLeftRank_eq_zero_of_le_left (A : Matrix (Fin n) (Fin n) F) {i : ℕ} (hi : n ≤ i)
    (c : ℕ) :
    A.lowerLeftRank i c = 0 := by
  rw [lowerLeftRank_def]
  have hle := Matrix.rank_le_card_height (A.lowerLeftSubmatrix i c)
  have hemp : IsEmpty {r : Fin n // i ≤ r.val} := ⟨fun ⟨r, hr⟩ ↦ by omega⟩
  have hcard : Fintype.card {r : Fin n // i ≤ r.val} = 0 := Fintype.card_eq_zero
  rw [hcard] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- The alternating lower-left rank difference
`Δ_{r_A}(i, j) = r_A(i, j + 1) - r_A(i + 1, j + 1) + r_A(i + 1, j) - r_A(i, j)`. -/
noncomputable def lowerLeftRankDelta (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) : ℤ :=
  (A.lowerLeftRank i.val (j.val + 1) : ℤ) - A.lowerLeftRank (i.val + 1) (j.val + 1) +
    A.lowerLeftRank (i.val + 1) j.val - A.lowerLeftRank i.val j.val

/-- Definitional unfolding of `Matrix.lowerLeftRankDelta`. -/
theorem lowerLeftRankDelta_def (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    A.lowerLeftRankDelta i j =
      (A.lowerLeftRank i.val (j.val + 1) : ℤ) - A.lowerLeftRank (i.val + 1) (j.val + 1) +
        A.lowerLeftRank (i.val + 1) j.val - A.lowerLeftRank i.val j.val := by
  rfl

/-- Right-multiplying `R` by an invertible upper-triangular matrix `U` preserves all lower-left
submatrix ranks. -/
theorem IsRUDecomposition.lowerLeftRank_eq_right {A R U : Matrix (Fin n) (Fin n) F}
    (hRU : A.IsRUDecomposition R U) (i c : ℕ) :
    A.lowerLeftRank i c = R.lowerLeftRank i c := by
  let Uc : Matrix {k : Fin n // k.val < c} {k : Fin n // k.val < c} F :=
    U.submatrix Subtype.val Subtype.val
  have hblock : A.lowerLeftSubmatrix i c = R.lowerLeftSubmatrix i c * Uc := by
    ext r k
    rw [lowerLeftSubmatrix_apply, hRU.eq_mul, Matrix.mul_apply, Matrix.mul_apply]
    let emb : {s : Fin n // s.val < c} ↪ Fin n := Function.Embedding.subtype _
    calc
      ∑ s : Fin n, R r.val s * U s k.val
          = ∑ s ∈ Finset.univ.map emb, R r.val s * U s k.val := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
            have hsc : ¬ s.val < c := fun hlt ↦
              hs (Finset.mem_map.mpr ⟨⟨s, hlt⟩, Finset.mem_univ _, rfl⟩)
            have hks : k.val < s := Nat.lt_of_lt_of_le k.property (not_lt.mp hsc)
            rw [hRU.isUpperTriangular hks, mul_zero]
      _ = ∑ s : {s : Fin n // s.val < c}, R.lowerLeftSubmatrix i c r s * Uc s k := by
            rw [Finset.sum_map]
            rfl
  have hUc_tri : Uc.IsUpperTriangular :=
    hRU.isUpperTriangular.submatrix_of_strictMono fun _ _ h ↦ h
  have hUc_det : IsUnit Uc.det := by
    rw [Matrix.det_of_isUpperTriangular hUc_tri, IsUnit.prod_univ_iff]
    intro s
    exact isUnit_iff_ne_zero.mpr
      ((isUnit_iff_forall_diag_ne_zero hRU.isUpperTriangular).mp hRU.isUnit s.val)
  rw [lowerLeftRank_def, lowerLeftRank_def, hblock]
  exact Matrix.rank_mul_eq_left_of_isUnit_det Uc (R.lowerLeftSubmatrix i c) hUc_det

/-- **Lower-left rank pivot-counting formula.** For any $RU$ decomposition `A = R * U` and any
cutoffs `i, c : ℕ`, `A.lowerLeftRank i c` equals the number of columns `k < c` whose lowest nonzero
row index in `R` is at least `i`. -/
theorem IsRUDecomposition.lowerLeftRank_eq_card {A R U : Matrix (Fin n) (Fin n) F}
    (hRU : A.IsRUDecomposition R U) (i c : ℕ) :
    A.lowerLeftRank i c =
      (Finset.univ.filter fun k : Fin n ↦
        k.val < c ∧ ∃ r : Fin n, i ≤ r.val ∧ R.colLow k = some r).card := by
  classical
  rw [hRU.lowerLeftRank_eq_right i c, lowerLeftRank_def, ← finrank_span_range_col]
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦
    k.val < c ∧ ∃ r : Fin n, i ≤ r.val ∧ R.colLow k = some r
  let b : S → ({r : Fin n // i ≤ r.val} → F) := fun s r ↦ R r.val s.val
  have hspan : Submodule.span F (Set.range (R.lowerLeftSubmatrix i c).col) =
      Submodule.span F (Set.range b) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      by_cases hkS : k.val ∈ S
      · exact Submodule.subset_span ⟨⟨k.val, hkS⟩, rfl⟩
      · have hzero : (R.lowerLeftSubmatrix i c).col k = 0 := by
          ext r
          simp only [Matrix.col_apply, lowerLeftSubmatrix_apply, Pi.zero_apply]
          rw [Finset.mem_filter] at hkS
          cases hlow : R.colLow k.val with
          | none => exact colLow_eq_none_iff.mp hlow r.val
          | some r₀ =>
            have hlt : r₀ < r.val := by
              by_contra hle
              exact hkS ⟨Finset.mem_univ k.val, k.property, r₀,
                le_trans r.property (not_lt.mp hle), hlow⟩
            exact (colLow_eq_some_iff.mp hlow).2 r.val hlt
        rw [hzero]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      have hs_lt : s.val.val < c := (Finset.mem_filter.mp s.property).2.1
      exact Submodule.subset_span ⟨⟨s.val, hs_lt⟩, rfl⟩
  have hlin : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s₀
    by_contra hgs₀
    let w : Fin n → F := fun k ↦ if hk : k ∈ S then g ⟨k, hk⟩ else 0
    let T : Finset (Fin n) := S.filter fun k ↦ w k ≠ 0
    have hs₀T : s₀.val ∈ T := by
      refine Finset.mem_filter.mpr ⟨s₀.property, ?_⟩
      simpa [w, s₀.property] using hgs₀
    have hT_col : ∀ k ∈ T, R.colLow k ≠ none := by
      intro k hk
      obtain ⟨r, -, hr⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.2
      rw [hr]
      exact Option.some_ne_none r
    obtain ⟨cStar, ⟨hcStarT, iStar, hlowStar, -, hvec⟩, -⟩ :=
      vecLow_sum_smul_of_isLowReduced hRU.isLowReduced ⟨s₀.val, hs₀T⟩ hT_col
        (fun k hk ↦ (Finset.mem_filter.mp hk).2)
    obtain ⟨rStar, hrStar_ge, hrStar_low⟩ :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hcStarT).1).2.2
    have hiStar_ge : i ≤ iStar.val := by
      have heq : rStar = iStar := Option.some.inj (hrStar_low.symm.trans hlowStar)
      exact heq ▸ hrStar_ge
    have hval_ne : (∑ k ∈ T, w k • R iStar k) ≠ 0 := ne_zero_of_vecLow_eq_some hvec
    have hval_eq : ∑ k ∈ T, w k • R iStar k = (∑ s : S, g s • b s) ⟨iStar, hiStar_ge⟩ := by
      calc
        ∑ k ∈ T, w k • R iStar k = ∑ k ∈ S, w k • R iStar k := by
          refine Finset.sum_subset (Finset.filter_subset _ S) fun k hkS hkT ↦ ?_
          rw [Finset.mem_filter] at hkT
          have hwk : w k = 0 := by
            by_contra hwk
            exact hkT ⟨hkS, hwk⟩
          simp [hwk]
        _ = ∑ s ∈ S.attach, w s.val • R iStar s.val := (Finset.sum_attach S _).symm
        _ = (∑ s : S, g s • b s) ⟨iStar, hiStar_ge⟩ := by
          simp only [Finset.univ_eq_attach, Finset.sum_apply, Pi.smul_apply, b]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp [w, s.property]
    rw [hg, Pi.zero_apply] at hval_eq
    exact hval_ne hval_eq
  rw [hspan, finrank_span_eq_card hlin, Fintype.card_coe]

/-- **Alternating rank difference indicator formula.** For any $RU$ decomposition `A = R * U` and
indices `i, j : Fin n`, `A.lowerLeftRankDelta i j` equals `1` if `R.colLow j = some i` and `0`
otherwise. -/
theorem IsRUDecomposition.lowerLeftRankDelta_eq {A R U : Matrix (Fin n) (Fin n) F}
    (hRU : A.IsRUDecomposition R U) (i j : Fin n) :
    A.lowerLeftRankDelta i j = if R.colLow j = some i then 1 else 0 := by
  classical
  let S : ℕ → ℕ → Finset (Fin n) := fun a c ↦
    Finset.univ.filter fun k : Fin n ↦ k.val < c ∧ ∃ r : Fin n, a ≤ r.val ∧ R.colLow k = some r
  let P : ℕ → Finset (Fin n) := fun c ↦
    Finset.univ.filter fun k : Fin n ↦ k.val < c ∧ R.colLow k = some i
  have hdiff_row : ∀ c : ℕ, ((S i.val c).card : ℤ) - (S (i.val + 1) c).card = (P c).card := by
    intro c
    have hsub : S (i.val + 1) c ⊆ S i.val c := by
      intro k hk
      obtain ⟨-, hlt, r, hr, hlow⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt, r, Nat.le_of_succ_le hr, hlow⟩
    have hsdiff : S i.val c \ S (i.val + 1) c = P c := by
      ext k
      simp only [S, P, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨hlt, r, hr, hlow⟩, hnot⟩ ↦ ⟨hlt, ?_⟩, fun ⟨hlt, hlow⟩ ↦ ?_⟩
      · have hle : r.val ≤ i.val := by
          by_contra hgt
          exact hnot ⟨hlt, r, Nat.succ_le_of_lt (not_le.mp hgt), hlow⟩
        have hreq : r = i := Fin.ext (le_antisymm hle hr)
        exact hreq ▸ hlow
      · refine ⟨⟨hlt, i, le_rfl, hlow⟩, ?_⟩
        rintro ⟨-, r, hr, hlow'⟩
        have hreq : r = i := Option.some.inj (hlow'.symm.trans hlow)
        subst hreq
        exact Nat.not_succ_le_self r.val hr
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    rw [hsdiff] at hadd
    omega
  have hsub_col : P j.val ⊆ P (j.val + 1) := by
    intro k hk
    obtain ⟨-, hlt, hlow⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, Nat.lt_succ_of_lt hlt, hlow⟩
  have hsdiff_col : P (j.val + 1) \ P j.val =
      if R.colLow j = some i then ({j} : Finset (Fin n)) else ∅ := by
    ext k
    simp only [P, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hj
    · simp only [Finset.mem_singleton]
      refine ⟨fun ⟨⟨hlt, hlow⟩, hnot⟩ ↦ ?_, fun hk ↦ ?_⟩
      · by_contra hkj
        have hlt' : k.val < j.val :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Fin.val_ne_of_ne hkj)
        exact hnot ⟨hlt', hlow⟩
      · subst k
        exact ⟨⟨Nat.lt_succ_self j.val, hj⟩, fun ⟨hlt, _⟩ ↦ Nat.lt_irrefl j.val hlt⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨⟨hlt, hlow⟩, hnot⟩
      by_cases hkj : k = j
      · exact hj (hkj ▸ hlow)
      · have hlt' : k.val < j.val :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Fin.val_ne_of_ne hkj)
        exact hnot ⟨hlt', hlow⟩
  have hadd_col := Finset.card_sdiff_add_card_eq_card hsub_col
  rw [hsdiff_col] at hadd_col
  rw [lowerLeftRankDelta_def, hRU.lowerLeftRank_eq_card i.val (j.val + 1),
    hRU.lowerLeftRank_eq_card (i.val + 1) (j.val + 1),
    hRU.lowerLeftRank_eq_card (i.val + 1) j.val,
    hRU.lowerLeftRank_eq_card i.val j.val]
  have h1 := hdiff_row (j.val + 1)
  have h2 := hdiff_row j.val
  dsimp only [S] at h1 h2
  split_ifs at hadd_col ⊢
  · simp only [Finset.card_singleton] at hadd_col
    omega
  · simp only [Finset.card_empty] at hadd_col
    omega

/-- **Cohen-Steiner--Edelsbrunner--Morozov Pairing Uniqueness Theorem.** Any two $RU$
decompositions `A = R₁ * U₁` and `A = R₂ * U₂` of the same matrix `A` over a field `F` have
identical lowest-nonzero-row pairing maps `R₁.colLow = R₂.colLow`. -/
theorem IsRUDecomposition.colLow_eq {A R₁ U₁ R₂ U₂ : Matrix (Fin n) (Fin n) F}
    (h₁ : A.IsRUDecomposition R₁ U₁) (h₂ : A.IsRUDecomposition R₂ U₂) :
    R₁.colLow = R₂.colLow := by
  funext j
  have hdelta : ∀ i : Fin n,
      (if R₁.colLow j = some i then (1 : ℤ) else 0) =
        if R₂.colLow j = some i then 1 else 0 := by
    intro i
    rw [← h₁.lowerLeftRankDelta_eq i j, ← h₂.lowerLeftRankDelta_eq i j]
  cases hlow₁ : R₁.colLow j with
  | none =>
    cases hlow₂ : R₂.colLow j with
    | none => rfl
    | some i =>
      have hi := hdelta i
      simp [hlow₁, hlow₂] at hi
  | some i =>
    have hi := hdelta i
    simp only [hlow₁, ↓reduceIte] at hi
    split_ifs at hi with hlow₂
    · exact hlow₂.symm
    · norm_num at hi

/-! ### Square-zero and strictly upper-triangular $RU$ pairings -/

/-- If `A` is strictly upper-triangular and `A = R * U` is an $RU$ decomposition, then `R` is
strictly upper-triangular. -/
theorem IsRUDecomposition.isStrictlyUpperTriangular_left {A R U : Matrix (Fin n) (Fin n) F}
    (hRU : A.IsRUDecomposition R U) (hA : A.IsStrictlyUpperTriangular) :
    R.IsStrictlyUpperTriangular := by
  rw [← hRU.mul_inv_eq]
  exact hA.mul_blockTriangular hRU.isUpperTriangular.nonsing_inv

/-- If `A` is strictly upper-triangular and `A = R * U` is an $RU$ decomposition, every pivot pair
`R.colLow j = some i` satisfies `i < j`. -/
theorem IsRUDecomposition.colLow_lt {A R U : Matrix (Fin n) (Fin n) F}
    (hRU : A.IsRUDecomposition R U) (hA : A.IsStrictlyUpperTriangular) {i j : Fin n}
    (hlow : R.colLow j = some i) :
    i < j :=
  (hRU.isStrictlyUpperTriangular_left hA).lt_of_ne_zero (colLow_eq_some_iff.mp hlow).1

/-- If `A * A = 0` and `A = R * U` is an $RU$ decomposition, then `A * R = 0`. -/
theorem IsRUDecomposition.mul_left_eq_zero {A R U : Matrix (Fin n) (Fin n) F}
    (hRU : A.IsRUDecomposition R U) (hAsq : A * A = 0) :
    A * R = 0 := by
  rw [← hRU.mul_inv_eq, ← Matrix.mul_assoc, hAsq, Matrix.zero_mul]

/-- If `A * A = 0` and `A = R * U` is an $RU$ decomposition, then `R * U * R = 0`. -/
theorem IsRUDecomposition.mul_mul_left_eq_zero {A R U : Matrix (Fin n) (Fin n) F}
    (hRU : A.IsRUDecomposition R U) (hAsq : A * A = 0) :
    R * U * R = 0 := by
  rw [← hRU.eq_mul]
  exact hRU.mul_left_eq_zero hAsq

/-- **Positive--negative disjointness (`colLow = none`) for square-zero matrices.** If `A * A = 0`
and `A = R * U` is an $RU$ decomposition, then whenever `R.colLow j = some i`, column `i` of `R`
has `R.colLow i = none`. -/
theorem IsRUDecomposition.colLow_eq_none_of_colLow_eq_some {A R U : Matrix (Fin n) (Fin n) F}
    (hRU : A.IsRUDecomposition R U) (hAsq : A * A = 0) {i j : Fin n}
    (hlow : R.colLow j = some i) :
    R.colLow i = none := by
  by_contra hi_ne
  let w : Fin n → F := fun s ↦ (U * R) s j
  have hw_sum : ∀ r : Fin n, ∑ s : Fin n, R r s * w s = 0 := by
    intro r
    calc
      ∑ s : Fin n, R r s * w s = (R * (U * R)) r j := by rw [Matrix.mul_apply]
      _ = (R * U * R) r j := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hRU.mul_mul_left_eq_zero hAsq, Matrix.zero_apply]
  have hwi_zero : w i = 0 := hRU.isLowReduced.eq_zero_of_sum_mul_eq_zero hw_sum hi_ne
  have hwi_eq : w i = U i i * R i j := by
    dsimp [w]
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro s _ hsi
      rcases lt_or_gt_of_ne hsi with hlt | hgt
      · rw [hRU.isUpperTriangular hlt, zero_mul]
      · rw [(colLow_eq_some_iff.mp hlow).2 s hgt, mul_zero]
    · exact fun hi_mem ↦ absurd (Finset.mem_univ i) hi_mem
  have hUii_ne : U i i ≠ 0 :=
    (isUnit_iff_forall_diag_ne_zero hRU.isUpperTriangular).mp hRU.isUnit i
  have hRij_ne : R i j ≠ 0 := (colLow_eq_some_iff.mp hlow).1
  exact mul_ne_zero hUii_ne hRij_ne (hwi_eq.symm.trans hwi_zero)

/-- If `A * A = 0` and `A = R * U` is an $RU$ decomposition, then whenever `R.colLow j = some i`,
every entry `R r i` of column `i` vanishes. -/
theorem IsRUDecomposition.col_eq_zero_of_colLow_eq_some {A R U : Matrix (Fin n) (Fin n) F}
    (hRU : A.IsRUDecomposition R U) (hAsq : A * A = 0) {i j : Fin n}
    (hlow : R.colLow j = some i) (r : Fin n) :
    R r i = 0 :=
  colLow_eq_none_iff.mp (hRU.colLow_eq_none_of_colLow_eq_some hAsq hlow) r

/-! ### Base cases, non-uniqueness of `R`, and sharpness witnesses -/

/-- `(0, 1)` is the canonical $RU$ decomposition of the zero matrix. -/
theorem isRUDecomposition_zero_zero :
    (0 : Matrix (Fin n) (Fin n) F).IsRUDecomposition 0 1 :=
  ⟨isLowReduced_zero, blockTriangular_one, isUnit_one,
    (Matrix.zero_mul (1 : Matrix (Fin n) (Fin n) F)).symm⟩

/-- Every $RU$ decomposition of the zero matrix has `R = 0`. -/
theorem IsRUDecomposition.eq_zero_of_zero {R U : Matrix (Fin n) (Fin n) F}
    (h : (0 : Matrix (Fin n) (Fin n) F).IsRUDecomposition R U) :
    R = 0 := by
  rw [← h.mul_inv_eq, Matrix.zero_mul]

/-- `(1, 1)` is the canonical $RU$ decomposition of the identity matrix. -/
theorem isRUDecomposition_one_one :
    (1 : Matrix (Fin n) (Fin n) F).IsRUDecomposition 1 1 :=
  ⟨isLowReduced_one, blockTriangular_one, isUnit_one,
    (Matrix.one_mul (1 : Matrix (Fin n) (Fin n) F)).symm⟩

/-- Every $RU$ decomposition of the identity matrix has `R.colLow j = some j`. -/
theorem IsRUDecomposition.colLow_eq_some_of_one {R U : Matrix (Fin n) (Fin n) F}
    (h : (1 : Matrix (Fin n) (Fin n) F).IsRUDecomposition R U) (j : Fin n) :
    R.colLow j = some j := by
  have heq := h.colLow_eq (isRUDecomposition_one_one (n := n) (F := F))
  rw [congrFun heq j, colLow_one]

/-- **Non-uniqueness of the reduced factor `R` on `Fin 2`.** Over any field `F`, the $2 \times 2$
identity matrix admits two $RU$ decompositions with `R₁ ≠ R₂` (even though `R₁.colLow =
R₂.colLow`). -/
theorem exists_ne_left_isRUDecomposition_one_fin_two :
    ∃ R₁ U₁ R₂ U₂ : Matrix (Fin 2) (Fin 2) F,
      (1 : Matrix (Fin 2) (Fin 2) F).IsRUDecomposition R₁ U₁ ∧
      (1 : Matrix (Fin 2) (Fin 2) F).IsRUDecomposition R₂ U₂ ∧
      R₁ ≠ R₂ := by
  let E01 : Matrix (Fin 2) (Fin 2) F := single 0 1 1
  let R₂ : Matrix (Fin 2) (Fin 2) F := 1 + E01
  let U₂ : Matrix (Fin 2) (Fin 2) F := 1 - E01
  have hE_sq : E01 * E01 = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [E01]
  have hprod : (1 : Matrix (Fin 2) (Fin 2) F) = R₂ * U₂ := by
    dsimp [R₂, U₂]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hE_sq]
    abel
  have hU₂_uni : U₂.IsUpperUnitriangular := by
    rw [← isStrictlyUpperTriangular_sub_one_iff_isUpperUnitriangular]
    have hsub : U₂ - 1 = -E01 := by
      dsimp [U₂]
      abel
    rw [hsub]
    exact (strictBlockTriangular_single (b := id) (by decide : (0 : Fin 2) < 1) (1 : F)).neg
  have hR₂_col0 : R₂.colLow 0 = some 0 := by
    rw [colLow_eq_some_iff]
    refine ⟨by simp [R₂, E01], fun r hr ↦ ?_⟩
    fin_cases r
    · exact absurd hr (lt_irrefl 0)
    · simp [R₂, E01]
  have hR₂_col1 : R₂.colLow 1 = some 1 := by
    rw [colLow_eq_some_iff]
    refine ⟨by simp [R₂, E01], fun r hr ↦ ?_⟩
    fin_cases r <;> omega
  have hR₂_red : R₂.IsLowReduced := by
    intro j₁ j₂ i h₁ h₂
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp at h₁ h₂ ⊢
    · rw [hR₂_col0] at h₁
      rw [hR₂_col1] at h₂
      exact absurd (Option.some.inj (h₁.trans h₂.symm)) (by decide)
    · rw [hR₂_col1] at h₁
      rw [hR₂_col0] at h₂
      exact absurd (Option.some.inj (h₁.trans h₂.symm)) (by decide)
  refine ⟨1, 1, R₂, U₂, isRUDecomposition_one_one,
    ⟨hR₂_red, hU₂_uni.isUpperTriangular, hU₂_uni.isUnit, hprod⟩, ?_⟩
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp [R₂, E01] at h01

/-- **Sharpness of upper-triangularity of `U` in Pairing Uniqueness.** On `Fin 2`, factoring `1 =
P * P` with the swap permutation matrix `P` gives `P` column-reduced and `P` invertible (but not
upper-triangular) with `P.colLow ≠ (1 : Matrix (Fin 2) (Fin 2) F).colLow`. -/
theorem exists_not_isUpperTriangular_colLow_ne_fin_two :
    ∃ R U : Matrix (Fin 2) (Fin 2) F,
      R.IsLowReduced ∧ IsUnit U ∧ ¬ U.IsUpperTriangular ∧
      (1 : Matrix (Fin 2) (Fin 2) F) = R * U ∧
      R.colLow ≠ (1 : Matrix (Fin 2) (Fin 2) F).colLow := by
  let P : Matrix (Fin 2) (Fin 2) F :=
    Matrix.of fun i j : Fin 2 ↦ if i = Equiv.swap (0 : Fin 2) 1 j then 1 else 0
  have hP_sq : P * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply]
  have hP_unit : IsUnit P := ⟨⟨P, P, hP_sq, hP_sq⟩, rfl⟩
  have hP_not_tri : ¬ P.IsUpperTriangular := by
    intro htri
    have h10 : P 1 0 = 0 := htri (by decide : (0 : Fin 2) < 1)
    simp [P] at h10
  have hP_col0 : P.colLow 0 = some 1 := by
    rw [colLow_eq_some_iff]
    refine ⟨by simp [P], fun r hr ↦ ?_⟩
    fin_cases r <;> omega
  have hP_col1 : P.colLow 1 = some 0 := by
    rw [colLow_eq_some_iff]
    refine ⟨by simp [P], fun r hr ↦ ?_⟩
    fin_cases r
    · exact absurd hr (lt_irrefl 0)
    · simp [P]
  have hP_red : P.IsLowReduced := by
    intro j₁ j₂ i h₁ h₂
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp at h₁ h₂ ⊢
    · rw [hP_col0] at h₁
      rw [hP_col1] at h₂
      exact absurd (Option.some.inj (h₁.trans h₂.symm)) (by decide)
    · rw [hP_col1] at h₁
      rw [hP_col0] at h₂
      exact absurd (Option.some.inj (h₁.trans h₂.symm)) (by decide)
  refine ⟨P, P, hP_red, hP_unit, hP_not_tri, hP_sq.symm, ?_⟩
  intro heq
  have h0 := congrFun heq 0
  rw [hP_col0, colLow_one] at h0
  cases h0

/-- **Sharpness of invertibility of `U` in Pairing Uniqueness.** On `Fin 2`, factoring `0 = 1 * 0`
has `1` column-reduced and `0` upper-triangular (but not invertible) with `(1 : Matrix (Fin 2)
(Fin 2) F).colLow ≠ (0 : Matrix (Fin 2) (Fin 2) F).colLow`. -/
theorem exists_not_isUnit_colLow_ne_fin_two :
    ∃ R U : Matrix (Fin 2) (Fin 2) F,
      R.IsLowReduced ∧ U.IsUpperTriangular ∧ ¬ IsUnit U ∧
      (0 : Matrix (Fin 2) (Fin 2) F) = R * U ∧
      R.colLow ≠ (0 : Matrix (Fin 2) (Fin 2) F).colLow := by
  refine ⟨1, 0, isLowReduced_one, BlockTriangular.zero, ?_,
    (Matrix.mul_zero (1 : Matrix (Fin 2) (Fin 2) F)).symm, ?_⟩
  · rw [isUnit_iff_forall_diag_ne_zero BlockTriangular.zero]
    intro h
    exact h 0 rfl
  · intro heq
    have h0 := congrFun heq 0
    rw [colLow_one, colLow_zero] at h0
    cases h0

end Field

/-! ### Specializations over `ZMod 2` -/

section ZModTwo

/-- Over `ZMod 2`, an `n × n` matrix is invertible and upper-triangular if and only if it is unit
upper-triangular. -/
theorem isUpperTriangular_and_isUnit_iff_isUpperUnitriangular {n : ℕ}
    {U : Matrix (Fin n) (Fin n) (ZMod 2)} :
    U.IsUpperTriangular ∧ IsUnit U ↔ U.IsUpperUnitriangular := by
  refine ⟨fun ⟨hU, hunit⟩ ↦ (isUpperUnitriangular_def U).mpr ⟨hU, fun i ↦ ?_⟩,
    fun hU ↦ ⟨hU.isUpperTriangular, hU.isUnit⟩⟩
  have hne : U i i ≠ 0 := (isUnit_iff_forall_diag_ne_zero hU).mp hunit i
  generalize hx : U i i = x at hne ⊢
  fin_cases x
  · exact absurd rfl hne
  · rfl

/-- Over `ZMod 2`, `A.IsRUDecomposition R U` holds if and only if `R` is column-reduced, `U` is
unit upper-triangular, and `A = R * U`. -/
theorem isRUDecomposition_zmodTwo_iff {n : ℕ} {A R U : Matrix (Fin n) (Fin n) (ZMod 2)} :
    A.IsRUDecomposition R U ↔ R.IsLowReduced ∧ U.IsUpperUnitriangular ∧ A = R * U := by
  rw [isRUDecomposition_iff]
  exact ⟨fun ⟨hR, hU, hunit, hA⟩ ↦
      ⟨hR, isUpperTriangular_and_isUnit_iff_isUpperUnitriangular.mp ⟨hU, hunit⟩, hA⟩,
    fun ⟨hR, hU, hA⟩ ↦
      ⟨hR, (isUpperTriangular_and_isUnit_iff_isUpperUnitriangular.mpr hU).1,
        (isUpperTriangular_and_isUnit_iff_isUpperUnitriangular.mpr hU).2, hA⟩⟩

end ZModTwo

end Matrix

