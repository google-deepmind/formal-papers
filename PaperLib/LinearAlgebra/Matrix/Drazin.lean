module

public import PaperLib.LinearAlgebra.Matrix.CoreEP.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Matrix Drazin Inverses, Minimal Polynomials, Cline's Formula, and Core–Nilpotent Splitting

Matrix-namespace (`Matrix.*`) API for Drazin inverses, minimal-polynomial formulas, rectangular
Cline theorems, and core–nilpotent block decompositions, consolidating field Drazin theory,
minimal-polynomial characterizations, Cline's formulas, and the `Fin 3` rational benchmark onto
`PaperLib.LinearAlgebra.Matrix.CoreEP.Basic` while adding reindexing/similarity/permutation
invariance and block core–nilpotent decomposition over semirings and fields:

1. **Equivalence, similarity, and permutation invariance**: invariance under `Matrix.submatrix`,
   unit conjugation `U * A * ↑U⁻¹`, and permutation similarity over any semiring `R`.
2. **Universal matrix Drazin invertibility over fields**: delegated to
   `PaperLib.LinearAlgebra.Matrix.CoreEP.Basic`.
3. **Minimal polynomial characterization and closed-form formula**: delegated to
   `PaperLib.LinearAlgebra.Matrix.CoreEP.Basic`.
4. **Rectangular Cline's formula & full-rank Cline**: delegated to
   `PaperLib.LinearAlgebra.Matrix.CoreEP.Basic`.
5. **Core–nilpotent block decomposition**: similarity to `fromBlocks C 0 0 N` with `C` a unit and
   `N ^ drazinIndex A = 0` (`N ^ (drazinIndex A - 1) ≠ 0` when `¬ IsUnit A`), plus semiring
   converse recovery.
6. **Witnesses and sharpness**: delegated to `PaperLib.Matrix.finThreeCoreEPBenchmark` and the
   `Fin 1` unit witness in `PaperLib.LinearAlgebra.Matrix.CoreEP.Basic`.

## Main declarations

- `Matrix.isDrazinInverseOf_submatrix_iff`, `Matrix.IsDrazinInverseOf.submatrix`,
  `Matrix.isDrazinInvertible_submatrix_iff`, `Matrix.isGroupInvertible_submatrix_iff`,
  `Matrix.drazinIndex_submatrix_equiv`, `Matrix.drazinInverse_submatrix_equiv`,
  `Matrix.isDrazinInverseOf_conj_iff`, `Matrix.isDrazinInvertible_conj_iff`,
  `Matrix.isGroupInvertible_conj_iff`, `Matrix.drazinIndex_units_conj`,
  `Matrix.drazinInverse_units_conj`,
  `Matrix.isDrazinInverseOf_permMatrix_mul_permMatrix_iff`,
  `Matrix.isDrazinInvertible_permMatrix_mul_permMatrix_iff`,
  `Matrix.isGroupInvertible_permMatrix_mul_permMatrix_iff`,
  `Matrix.drazinIndex_permMatrix_mul_permMatrix`, `Matrix.drazinInverse_permMatrix_mul_permMatrix`,
  `Matrix.drazinInverse_permMatrix_mul_permMatrix_eq_submatrix`.
- `Matrix.isDrazinInvertible_of_field`,
  `Matrix.drazinIndex_le_fintypeCard`, `Matrix.drazinIndex_eq_zero_iff_isUnit_of_field`,
  `Matrix.one_le_drazinIndex_iff_not_isUnit`,
  `Matrix.isGroupInvertible_iff_drazinIndex_le_one_of_field`,
  `Matrix.drazinInverse_eq_pow_mul_pow_succ_of_le`,
  `Matrix.drazinIndex_eq_iff_isGroupInvertible_pow`,
  `Matrix.isDrazinInverseOf_of_pow_mul_aeval_eq_zero`,
  `Matrix.drazinIndex_le_of_pow_mul_aeval_eq_zero`,
  `Matrix.drazinInverse_eq_of_pow_mul_aeval_eq_zero`,
  `Matrix.drazinIndex_eq_succ_of_pow_mul_aeval_eq_zero`,
  `Matrix.drazinIndex_eq_minpoly_rootMultiplicity_zero`,
  `Matrix.isUnit_iff_not_isRoot_zero_minpoly`,
  `Matrix.isUnit_iff_coeff_zero_minpoly_ne_zero`, `Matrix.minpoly_eq_X_pow_mul_of_drazinIndex`,
  `Matrix.minpoly_eq_of_pow_mul_aeval_eq_zero`, `Matrix.drazinInverse_eq_of_minpoly`.
- `Matrix.IsDrazinInverseOf.mul_swap_rect`, `Matrix.isDrazinInvertible_mul_comm_rect`,
  `Matrix.drazinInverse_mul_rect`, `Matrix.drazinIndex_mul_le_succ_rect`,
  `Matrix.intAbs_drazinIndex_mul_sub_le_one_rect`,
  `Matrix.isGroupInvertible_mul_iff_isUnit_of_left_inv_of_right_inv_rect`,
  `Matrix.aeval_mul_X_mul_eq_mul_aeval_mul`, `Matrix.IsUnit.drazinInverse_mul_eq`,
  `Matrix.minpoly_mul_dvd_X_mul_minpoly`, `Matrix.divByMonic_minpoly_mul_eq`,
  `Matrix.X_pow_drazinIndex_mul_minpoly_eq`, `Matrix.isGroupInvertible_mul_iff_isUnit_of_full_rank`.
- `Matrix.drazinInverse_of_coreNilpotent`, `Matrix.drazinIndex_of_coreNilpotent`,
  `Matrix.exists_coreNilpotent_decomposition`,
  `Matrix.exists_coreNilpotent_decomposition_of_not_isUnit`.
- `Matrix.isGroupInvertible_one_pow_one_and_drazinIndex_fin_one_ne_one`,
  `Matrix.drazinWitnessThree`, `Matrix.drazinWitnessThree_def`,
  `Matrix.not_isUnit_drazinWitnessThree`, `Matrix.not_isNilpotent_drazinWitnessThree`,
  `Matrix.drazinIndex_drazinWitnessThree`, `Matrix.drazinInverse_drazinWitnessThree`.

## References

* Cláudia M. Araújo, Faustino A. Maciala, Pedro Patrício, *On generalized inverses of matrices
  associated with certain graph classes*, arXiv:2510.23529 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Matrix

/-! ### 1. Equivalence, similarity, and permutation invariance -/

private lemma reindexRingEquiv_symm_eq_submatrix {m n R : Type*} [Semiring R] [Fintype m]
    [Fintype n] (e : m ≃ n) (M : Matrix n n R) :
    reindexRingEquiv R e.symm M = M.submatrix e e := by ext i j; simp

section EquivalenceAndSimilarity

variable {m n R : Type*} [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private def conjRingEquiv (U : (Matrix n n R)ˣ) : Matrix n n R ≃+* Matrix n n R where
  toFun M := (U : Matrix n n R) * M * (↑U⁻¹ : Matrix n n R)
  invFun M := (↑U⁻¹ : Matrix n n R) * M * (U : Matrix n n R)
  left_inv M := by
    simp only [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  right_inv M := by
    simp only [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  map_mul' M N := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (↑U⁻¹ : Matrix n n R) (U : Matrix n n R), ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul]
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]

private def permMatrixUnit (σ : Equiv.Perm n) : (Matrix n n R)ˣ where
  val := σ.permMatrix R
  inv := σ⁻¹.permMatrix R
  val_inv := by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  inv_val := by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

private lemma permMatrix_mul_mul_inv_permMatrix (σ : Equiv.Perm n) (A : Matrix n n R) :
    σ.permMatrix R * A * σ⁻¹.permMatrix R = A.submatrix σ σ := by
  rw [Matrix.mul_assoc, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    submatrix_submatrix]
  rfl

/-- Reindexing rows and columns of a square matrix along `e : m ≃ n` preserves and reflects
`IsDrazinInverseOf` over any semiring `R`. -/
theorem isDrazinInverseOf_submatrix_iff (e : m ≃ n) {A : Matrix n n R} {X : Matrix m m R}
    {k : ℕ} :
  IsDrazinInverseOf (A.submatrix e e) X k ↔ IsDrazinInverseOf A (X.submatrix e.symm e.symm) k := by
  have hX : reindexRingEquiv R e.symm (X.submatrix e.symm e.symm) = X := by ext i j; simp
  have h := isDrazinInverseOf_map_iff_of_injective (f := reindexRingEquiv R e.symm)
    (a := A) (x := X.submatrix e.symm e.symm) (k := k) (reindexRingEquiv R e.symm).injective
  rwa [reindexRingEquiv_symm_eq_submatrix, hX] at h

/-- Transporting an index-`k` Drazin inverse along `e : m ≃ n` over any semiring `R`. -/
theorem IsDrazinInverseOf.submatrix {A X : Matrix n n R} {k : ℕ}
    (h : IsDrazinInverseOf A X k) (e : m ≃ n) :
    IsDrazinInverseOf (A.submatrix e e) (X.submatrix e e) k := by
  refine (isDrazinInverseOf_submatrix_iff e).mpr ?_
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h

/-- Existence of a Drazin inverse is invariant under `Matrix.submatrix e e` over `R`. -/
theorem isDrazinInvertible_submatrix_iff (e : m ≃ n) (A : Matrix n n R) :
    IsDrazinInvertible (A.submatrix e e) ↔ IsDrazinInvertible A := by
  rw [← reindexRingEquiv_symm_eq_submatrix]
  exact (reindexRingEquiv R e.symm).isDrazinInvertible_iff

/-- Group invertibility is invariant under `Matrix.submatrix e e` over any semiring `R`. -/
theorem isGroupInvertible_submatrix_iff (e : m ≃ n) (A : Matrix n n R) :
    IsGroupInvertible (A.submatrix e e) ↔ IsGroupInvertible A :=
  ⟨fun ⟨X, hX⟩ ↦ ⟨X.submatrix e.symm e.symm, (isDrazinInverseOf_submatrix_iff e).mp hX⟩,
    fun ⟨X, hX⟩ ↦ ⟨X.submatrix e e, IsDrazinInverseOf.submatrix hX e⟩⟩

/-- The Drazin index is invariant under `Matrix.submatrix e e` over any semiring `R`. -/
theorem drazinIndex_submatrix_equiv (e : m ≃ n) (A : Matrix n n R) :
    drazinIndex (A.submatrix e e) = drazinIndex A := by
  rw [← reindexRingEquiv_symm_eq_submatrix]
  exact (reindexRingEquiv R e.symm).drazinIndex_apply A

/-- Over any semiring `R`, `drazinInverse (A.submatrix e e) = (drazinInverse A).submatrix e e`. -/
theorem drazinInverse_submatrix_equiv (e : m ≃ n) (A : Matrix n n R) :
    drazinInverse (A.submatrix e e) = (drazinInverse A).submatrix e e := by
  rw [← reindexRingEquiv_symm_eq_submatrix e A,
    ← reindexRingEquiv_symm_eq_submatrix e (drazinInverse A)]
  exact ((reindexRingEquiv R e.symm).map_drazinInverse A).symm

/-- Conjugation by `U : (Matrix n n R)ˣ` preserves and reflects `IsDrazinInverseOf`. -/
theorem isDrazinInverseOf_conj_iff (U : (Matrix n n R)ˣ) {A X : Matrix n n R} {k : ℕ} :
    IsDrazinInverseOf ((U : Matrix n n R) * A * (↑U⁻¹ : Matrix n n R))
      ((U : Matrix n n R) * X * (↑U⁻¹ : Matrix n n R)) k ↔ IsDrazinInverseOf A X k :=
  isDrazinInverseOf_map_iff_of_injective (f := conjRingEquiv U) (a := A) (x := X) (k := k)
    (conjRingEquiv U).injective

/-- Drazin invertibility is invariant under similarity by `U : (Matrix n n R)ˣ`. -/
theorem isDrazinInvertible_conj_iff (U : (Matrix n n R)ˣ) (A : Matrix n n R) :
    IsDrazinInvertible ((U : Matrix n n R) * A * (↑U⁻¹ : Matrix n n R)) ↔ IsDrazinInvertible A :=
  (conjRingEquiv U).isDrazinInvertible_iff

/-- Group invertibility is invariant under similarity by `U : (Matrix n n R)ˣ`. -/
theorem isGroupInvertible_conj_iff (U : (Matrix n n R)ˣ) (A : Matrix n n R) :
    IsGroupInvertible ((U : Matrix n n R) * A * (↑U⁻¹ : Matrix n n R)) ↔ IsGroupInvertible A :=
  ⟨fun h ↦ by
    have h' : IsGroupInvertible ((conjRingEquiv U).symm ((conjRingEquiv U) A)) :=
      IsGroupInvertible.map (conjRingEquiv U).symm.toMonoidHom h
    rwa [RingEquiv.symm_apply_apply] at h',
    fun h ↦ IsGroupInvertible.map (conjRingEquiv U).toMonoidHom h⟩

/-- The Drazin index is invariant under similarity by `U : (Matrix n n R)ˣ`. -/
theorem drazinIndex_units_conj (U : (Matrix n n R)ˣ) (A : Matrix n n R) :
    drazinIndex ((U : Matrix n n R) * A * (↑U⁻¹ : Matrix n n R)) = drazinIndex A :=
  (conjRingEquiv U).drazinIndex_apply A

/-- Over any semiring `R` and matrix unit `U : (Matrix n n R)ˣ`,
`drazinInverse (U * A * ↑U⁻¹) = U * drazinInverse A * ↑U⁻¹`. -/
theorem drazinInverse_units_conj (U : (Matrix n n R)ˣ) (A : Matrix n n R) :
    drazinInverse ((U : Matrix n n R) * A * (↑U⁻¹ : Matrix n n R)) =
      (U : Matrix n n R) * drazinInverse A * (↑U⁻¹ : Matrix n n R) :=
  ((conjRingEquiv U).map_drazinInverse A).symm

/-- Permutation similarity preserves and reflects `IsDrazinInverseOf` over any semiring `R`. -/
theorem isDrazinInverseOf_permMatrix_mul_permMatrix_iff (σ : Equiv.Perm n)
    {A X : Matrix n n R} {k : ℕ} :
    IsDrazinInverseOf (σ.permMatrix R * A * σ⁻¹.permMatrix R)
      (σ.permMatrix R * X * σ⁻¹.permMatrix R) k ↔ IsDrazinInverseOf A X k :=
  isDrazinInverseOf_conj_iff (permMatrixUnit σ)

/-- Drazin invertibility is invariant under permutation similarity over any semiring `R`. -/
theorem isDrazinInvertible_permMatrix_mul_permMatrix_iff (σ : Equiv.Perm n) (A : Matrix n n R) :
    IsDrazinInvertible (σ.permMatrix R * A * σ⁻¹.permMatrix R) ↔ IsDrazinInvertible A :=
  isDrazinInvertible_conj_iff (permMatrixUnit σ) A

/-- Group invertibility is invariant under permutation similarity over any semiring `R`. -/
theorem isGroupInvertible_permMatrix_mul_permMatrix_iff (σ : Equiv.Perm n) (A : Matrix n n R) :
    IsGroupInvertible (σ.permMatrix R * A * σ⁻¹.permMatrix R) ↔ IsGroupInvertible A :=
  isGroupInvertible_conj_iff (permMatrixUnit σ) A

/-- The Drazin index is invariant under permutation similarity over any semiring `R`. -/
theorem drazinIndex_permMatrix_mul_permMatrix (σ : Equiv.Perm n) (A : Matrix n n R) :
    drazinIndex (σ.permMatrix R * A * σ⁻¹.permMatrix R) = drazinIndex A :=
  drazinIndex_units_conj (permMatrixUnit σ) A

/-- Over any semiring `R`, `drazinInverse (σ.permMatrix R * A * σ⁻¹.permMatrix R) =
σ.permMatrix R * drazinInverse A * σ⁻¹.permMatrix R`. -/
theorem drazinInverse_permMatrix_mul_permMatrix (σ : Equiv.Perm n) (A : Matrix n n R) :
    drazinInverse (σ.permMatrix R * A * σ⁻¹.permMatrix R) =
      σ.permMatrix R * drazinInverse A * σ⁻¹.permMatrix R :=
  drazinInverse_units_conj (permMatrixUnit σ) A

/-- `submatrix` form of permutation-similarity invariance for `drazinInverse`. -/
theorem drazinInverse_permMatrix_mul_permMatrix_eq_submatrix (σ : Equiv.Perm n)
    (A : Matrix n n R) :
    drazinInverse (σ.permMatrix R * A * σ⁻¹.permMatrix R) = (drazinInverse A).submatrix σ σ := by
  rw [permMatrix_mul_mul_inv_permMatrix, drazinInverse_submatrix_equiv]

end EquivalenceAndSimilarity

/-! ### 2. Universal matrix Drazin invertibility over an arbitrary field -/

section FieldDrazin

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Every square matrix over an arbitrary field `K` is Drazin invertible. -/
theorem isDrazinInvertible_of_field (A : Matrix n n K) : IsDrazinInvertible A :=
  PaperLib.Matrix.isDrazinInvertible A

/-- Over any field `K`, the Drazin index of an `n × n` matrix is at most `Fintype.card n`. -/
theorem drazinIndex_le_fintypeCard (A : Matrix n n K) : drazinIndex A ≤ Fintype.card n :=
  PaperLib.Matrix.drazinIndex_le_card A

/-- Over any field `K`, `drazinIndex A = 0 ↔ IsUnit A`. -/
theorem drazinIndex_eq_zero_iff_isUnit_of_field (A : Matrix n n K) :
    drazinIndex A = 0 ↔ IsUnit A :=
  PaperLib.Matrix.drazinIndex_eq_zero_iff_isUnit

/-- Over any field `K`, `1 ≤ drazinIndex A ↔ ¬ IsUnit A`. -/
theorem one_le_drazinIndex_iff_not_isUnit (A : Matrix n n K) : 1 ≤ drazinIndex A ↔ ¬ IsUnit A :=
  PaperLib.Matrix.one_le_drazinIndex_iff_not_isUnit A

/-- Over any field `K`, `IsGroupInvertible A ↔ drazinIndex A ≤ 1`. -/
theorem isGroupInvertible_iff_drazinIndex_le_one_of_field (A : Matrix n n K) :
    IsGroupInvertible A ↔ drazinIndex A ≤ 1 :=
  PaperLib.Matrix.isGroupInvertible_iff_drazinIndex_le_one

/-- Over any field `K`, `drazinIndex A ≤ k` and `A ^ (k + 1) * X = A ^ k` imply
`drazinInverse A = A ^ k * X ^ (k + 1)` without assuming `A * X = X * A`. -/
theorem drazinInverse_eq_pow_mul_pow_succ_of_le {A X : Matrix n n K} {k : ℕ}
    (hk : drazinIndex A ≤ k) (hx : A ^ (k + 1) * X = A ^ k) :
    drazinInverse A = A ^ k * X ^ (k + 1) :=
  PaperLib.Matrix.drazinInverse_eq_pow_mul_pow_succ_of_le hk hx

/-- Over any field `K`, if `¬ IsUnit A`, then `drazinIndex A = k` iff `0 < k`,
`IsGroupInvertible (A ^ k)`, and `¬ IsGroupInvertible (A ^ i)` for `0 < i < k`. -/
theorem drazinIndex_eq_iff_isGroupInvertible_pow {A : Matrix n n K} (hnu : ¬ IsUnit A) {k : ℕ} :
    drazinIndex A = k ↔
      0 < k ∧ IsGroupInvertible (A ^ k) ∧ ∀ i, 0 < i → i < k → ¬ IsGroupInvertible (A ^ i) :=
  PaperLib.Matrix.drazinIndex_eq_iff_isGroupInvertible_pow hnu

end FieldDrazin

/-! ### 3. Minimal polynomial characterization and closed-form polynomial formula -/

section MinpolyDrazin

open Polynomial

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- If `g : K[X]` has `g.eval 0 ≠ 0` and `A ^ k * aeval A g = 0`, then
`A ^ k * ((-(g.eval 0)⁻¹) • aeval A g.divX) ^ (k + 1)` is an index-`k` Drazin inverse of `A`. -/
theorem isDrazinInverseOf_of_pow_mul_aeval_eq_zero {A : Matrix n n K} {g : K[X]}
    (hg : g.eval 0 ≠ 0) {k : ℕ} (hA : A ^ k * aeval A g = 0) :
    IsDrazinInverseOf A (A ^ k * ((-(g.eval 0)⁻¹) • aeval A g.divX) ^ (k + 1)) k :=
  PaperLib.Matrix.isDrazinInverseOf_of_pow_mul_aeval_eq_zero hg hA

/-- If `g : K[X]` has `g.eval 0 ≠ 0` and `A ^ k * aeval A g = 0`, then `drazinIndex A ≤ k`. -/
theorem drazinIndex_le_of_pow_mul_aeval_eq_zero {A : Matrix n n K} {g : K[X]}
    (hg : g.eval 0 ≠ 0) {k : ℕ} (hA : A ^ k * aeval A g = 0) : drazinIndex A ≤ k :=
  PaperLib.Matrix.drazinIndex_le_of_pow_mul_aeval_eq_zero hg hA

/-- If `g : K[X]` has `g.eval 0 ≠ 0` and `A ^ k * aeval A g = 0`, then
`drazinInverse A = A ^ k * ((-(g.eval 0)⁻¹) • aeval A g.divX) ^ (k + 1)`. -/
theorem drazinInverse_eq_of_pow_mul_aeval_eq_zero {A : Matrix n n K} {g : K[X]}
    (hg : g.eval 0 ≠ 0) {k : ℕ} (hA : A ^ k * aeval A g = 0) :
    drazinInverse A = A ^ k * ((-(g.eval 0)⁻¹) • aeval A g.divX) ^ (k + 1) :=
  PaperLib.Matrix.drazinInverse_eq_of_pow_mul_aeval_eq_zero hg hA

/-- If `g : K[X]` has `g.eval 0 ≠ 0`, `A ^ (k + 1) * aeval A g = 0`, and `A ^ k * aeval A g ≠ 0`,
then `drazinIndex A = k + 1`. -/
theorem drazinIndex_eq_succ_of_pow_mul_aeval_eq_zero {A : Matrix n n K} {g : K[X]}
    (hg : g.eval 0 ≠ 0) {k : ℕ} (hA : A ^ (k + 1) * aeval A g = 0)
    (hA_ne : A ^ k * aeval A g ≠ 0) : drazinIndex A = k + 1 :=
  PaperLib.Matrix.drazinIndex_eq_succ_of_pow_mul_aeval_eq_zero hg hA hA_ne

/-- **Minimal-polynomial index formula**: over any field `K`, `drazinIndex A` equals the
multiplicity of `0` as a root of `minpoly K A`. -/
theorem drazinIndex_eq_minpoly_rootMultiplicity_zero (A : Matrix n n K) :
    drazinIndex A = (minpoly K A).rootMultiplicity 0 :=
  PaperLib.Matrix.drazinIndex_eq_minpoly_rootMultiplicity_zero A

/-- Over any field `K`, `A` is a unit if and only if `0` is not a root of `minpoly K A`. -/
theorem isUnit_iff_not_isRoot_zero_minpoly (A : Matrix n n K) :
    IsUnit A ↔ ¬ (minpoly K A).IsRoot 0 :=
  PaperLib.Matrix.isUnit_iff_not_isRoot_zero_minpoly A

/-- Over any field `K`, `A` is a unit iff `(minpoly K A).coeff 0 ≠ 0`. -/
theorem isUnit_iff_coeff_zero_minpoly_ne_zero (A : Matrix n n K) :
    IsUnit A ↔ (minpoly K A).coeff 0 ≠ 0 :=
  PaperLib.Matrix.isUnit_iff_coeff_zero_minpoly_ne_zero A

/-- Factorization of `minpoly K A` at `drazinIndex A` over any field `K`. -/
theorem minpoly_eq_X_pow_mul_of_drazinIndex (A : Matrix n n K) :
    minpoly K A = X ^ drazinIndex A * (minpoly K A /ₘ X ^ drazinIndex A) :=
  PaperLib.Matrix.minpoly_eq_X_pow_mul_of_drazinIndex A

/-- Reconstructing `minpoly K A` from a minimal annihilator `A ^ k * aeval A g = 0` with
`g.eval 0 ≠ 0` and minimal degree. -/
theorem minpoly_eq_of_pow_mul_aeval_eq_zero {A : Matrix n n K} {g : K[X]}
    (hg_mon : g.Monic) (hg0 : g.eval 0 ≠ 0) {k : ℕ} (hk : A ^ k * aeval A g = 0)
    (hprev : k = 0 ∨ A ^ (k - 1) * aeval A g ≠ 0)
    (hmin : ∀ q : K[X], q ≠ 0 → A ^ k * aeval A q = 0 → g.degree ≤ q.degree) :
    minpoly K A = X ^ k * g :=
  PaperLib.Matrix.minpoly_eq_of_pow_mul_aeval_eq_zero hg_mon hg0 hk hprev hmin

/-- Closed-form minimal-polynomial formula for `drazinInverse A` over any field `K`. -/
theorem drazinInverse_eq_of_minpoly (A : Matrix n n K) :
    let g := minpoly K A /ₘ X ^ drazinIndex A
    drazinInverse A =
      A ^ drazinIndex A * ((-(g.eval 0)⁻¹) • aeval A g.divX) ^ (drazinIndex A + 1) :=
  PaperLib.Matrix.drazinInverse_eq_of_minpoly A

end MinpolyDrazin

/-! ### 4. Rectangular Cline's formula, minimal-polynomial intertwining, and full-rank Cline -/

section RectangularClineSemiring

variable {m r R : Type*} [Semiring R] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

/-- **Rectangular Cline's formula at the index-`k` relation**: over any semiring `R`, if `y` is
an index-`k` Drazin inverse of `G * F`, then `F * y ^ 2 * G` is an index-`(k + 1)` Drazin inverse
of `F * G`. -/
theorem IsDrazinInverseOf.mul_swap_rect {F : Matrix m r R} {G : Matrix r m R} {y : Matrix r r R}
    {k : ℕ} (h : IsDrazinInverseOf (G * F) y k) :
    IsDrazinInverseOf (F * G) (F * y ^ 2 * G) (k + 1) :=
  PaperLib.Matrix.IsDrazinInverseOf.mul_swap_rect h

/-- Over any semiring `R` and rectangular `F : Matrix m r R`, `G : Matrix r m R`,
`IsDrazinInvertible (F * G) ↔ IsDrazinInvertible (G * F)`. -/
theorem isDrazinInvertible_mul_comm_rect (F : Matrix m r R) (G : Matrix r m R) :
    IsDrazinInvertible (F * G) ↔ IsDrazinInvertible (G * F) :=
  PaperLib.Matrix.isDrazinInvertible_mul_comm_rect F G

/-- **Unconditional rectangular Cline formula**: over any semiring `R`,
`drazinInverse (F * G) = F * drazinInverse (G * F) ^ 2 * G`. -/
theorem drazinInverse_mul_rect (F : Matrix m r R) (G : Matrix r m R) :
    drazinInverse (F * G) = F * drazinInverse (G * F) ^ 2 * G :=
  PaperLib.Matrix.drazinInverse_mul_rect F G

/-- Over any semiring `R`, if `IsDrazinInvertible (G * F)`, then
`drazinIndex (F * G) ≤ drazinIndex (G * F) + 1`. -/
theorem drazinIndex_mul_le_succ_rect {F : Matrix m r R} {G : Matrix r m R}
    (h : IsDrazinInvertible (G * F)) : drazinIndex (F * G) ≤ drazinIndex (G * F) + 1 :=
  PaperLib.Matrix.drazinIndex_mul_le_succ_rect h

/-- **Rectangular Cline index-gap inequality**: over any semiring `R`, if
`IsDrazinInvertible (F * G)`, then
`Int.natAbs ((drazinIndex (F * G) : ℤ) - drazinIndex (G * F)) ≤ 1`. -/
theorem intAbs_drazinIndex_mul_sub_le_one_rect {F : Matrix m r R} {G : Matrix r m R}
    (h : IsDrazinInvertible (F * G)) :
    Int.natAbs ((drazinIndex (F * G) : ℤ) - drazinIndex (G * F)) ≤ 1 :=
  PaperLib.Matrix.intAbs_drazinIndex_mul_sub_le_one_rect h

/-- **Split-factor group-invertibility criterion (rectangular Cline's theorem)** over any
semiring `R`: if `L * F = 1` and `G * R₀ = 1`, then `IsGroupInvertible (F * G) ↔ IsUnit (G * F)`. -/
theorem isGroupInvertible_mul_iff_isUnit_of_left_inv_of_right_inv_rect
    {F : Matrix m r R} {G : Matrix r m R} {L : Matrix r m R} {R₀ : Matrix m r R}
    (hL : L * F = 1) (hR : G * R₀ = 1) :
    IsGroupInvertible (F * G) ↔ IsUnit (G * F) :=
  PaperLib.Matrix.isGroupInvertible_mul_iff_isUnit_of_left_inv_of_right_inv_rect hL hR

end RectangularClineSemiring

section RectangularCommSemiring

open Polynomial

variable {m r R : Type*} [CommSemiring R] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

/-- **Rectangular polynomial intertwining**: over any commutative semiring `R`,
`aeval (F * G) (X * p) = F * aeval (G * F) p * G`. -/
theorem aeval_mul_X_mul_eq_mul_aeval_mul (F : Matrix m r R) (G : Matrix r m R) (p : R[X]) :
    aeval (F * G) (X * p) = F * aeval (G * F) p * G :=
  PaperLib.Matrix.aeval_mul_X_mul_eq_mul_aeval_mul F G p

end RectangularCommSemiring

section RectangularCommRing

variable {m r R : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

/-- Over any commutative ring `R`, if `IsUnit (G * F)`, then
`drazinInverse (F * G) = F * (G * F)⁻¹ ^ 2 * G`. -/
theorem IsUnit.drazinInverse_mul_eq {F : Matrix m r R} {G : Matrix r m R} (h : IsUnit (G * F)) :
    drazinInverse (F * G) = F * (G * F)⁻¹ ^ 2 * G :=
  PaperLib.Matrix.IsUnit.drazinInverse_mul_eq h

end RectangularCommRing

section RectangularFieldCline

open Polynomial

variable {m r K : Type*} [Field K] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

/-- Over any field `K`, `minpoly K (F * G) ∣ X * minpoly K (G * F)`. -/
theorem minpoly_mul_dvd_X_mul_minpoly (F : Matrix m r K) (G : Matrix r m K) :
    minpoly K (F * G) ∣ X * minpoly K (G * F) :=
  PaperLib.Matrix.minpoly_mul_dvd_X_mul_minpoly F G

/-- Over any field `K`, the zero-deflated minimal polynomials of `F * G` and `G * F` coincide:
`minpoly K (F * G) /ₘ X ^ drazinIndex (F * G) = minpoly K (G * F) /ₘ X ^ drazinIndex (G * F)`. -/
theorem divByMonic_minpoly_mul_eq (F : Matrix m r K) (G : Matrix r m K) :
    minpoly K (F * G) /ₘ X ^ drazinIndex (F * G) =
      minpoly K (G * F) /ₘ X ^ drazinIndex (G * F) :=
  PaperLib.Matrix.divByMonic_minpoly_mul_eq F G

/-- Over any field `K` and rectangular `F : Matrix m r K`, `G : Matrix r m K`,
`X ^ drazinIndex (G * F) * minpoly K (F * G) = X ^ drazinIndex (F * G) * minpoly K (G * F)`. -/
theorem X_pow_drazinIndex_mul_minpoly_eq (F : Matrix m r K) (G : Matrix r m K) :
    X ^ drazinIndex (G * F) * minpoly K (F * G) =
      X ^ drazinIndex (F * G) * minpoly K (G * F) :=
  PaperLib.Matrix.X_pow_drazinIndex_mul_minpoly_eq F G

/-- **Full-rank Cline's theorem**: over any field `K`, if `F : Matrix m r K` and
`G : Matrix r m K` both have full rank `Fintype.card r`, then
`IsGroupInvertible (F * G) ↔ IsUnit (G * F)`. -/
theorem isGroupInvertible_mul_iff_isUnit_of_full_rank
    {F : Matrix m r K} {G : Matrix r m K}
    (hF : F.rank = Fintype.card r) (hG : G.rank = Fintype.card r) :
    IsGroupInvertible (F * G) ↔ IsUnit (G * F) :=
  PaperLib.Matrix.isGroupInvertible_mul_iff_isUnit_of_full_rank hF hG

end RectangularFieldCline

/-! ### 5. Core–nilpotent decomposition over a field and converse recovery -/

section CoreNilpotent

section SemiringConverse

variable {m₁ m₂ n R : Type*} [Semiring R]
  [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype n] [DecidableEq n]

private lemma isDrazinInverseOf_fromBlocks_unit_nilpotent
    (C : (Matrix m₁ m₁ R)ˣ) {N : Matrix m₂ m₂ R} {k : ℕ} (hN : N ^ k = 0) :
    IsDrazinInverseOf (fromBlocks (C : Matrix m₁ m₁ R) 0 0 N)
      (fromBlocks (↑C⁻¹ : Matrix m₁ m₁ R) 0 0 0) k := by
  have h1 : fromBlocks (C : Matrix m₁ m₁ R) 0 0 N * fromBlocks (↑C⁻¹ : Matrix m₁ m₁ R) 0 0 0 =
      fromBlocks 1 0 0 0 := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, ← Units.val_mul,
      mul_inv_cancel, Units.val_one]
  have h2 : fromBlocks (↑C⁻¹ : Matrix m₁ m₁ R) 0 0 0 * fromBlocks (C : Matrix m₁ m₁ R) 0 0 N =
      fromBlocks 1 0 0 0 := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, ← Units.val_mul,
      inv_mul_cancel, Units.val_one]
  refine isDrazinInverseOf_iff.mpr ⟨h1.trans h2.symm, ?_, ?_⟩
  · rw [h2, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · rw [fromBlocks_diagonal_pow, Matrix.mul_assoc, h2, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, hN]

/-- Converse Drazin-inverse recovery from a core–nilpotent block form over any semiring `R`. -/
theorem drazinInverse_of_coreNilpotent (e : m₁ ⊕ m₂ ≃ n) (U : (Matrix n n R)ˣ)
    (C : (Matrix m₁ m₁ R)ˣ) {N : Matrix m₂ m₂ R} {k : ℕ} (hN : N ^ k = 0) {A : Matrix n n R}
    (hA : A = (U : Matrix n n R) *
      (fromBlocks (C : Matrix m₁ m₁ R) 0 0 N).reindex e e * (↑U⁻¹ : Matrix n n R)) :
    drazinInverse A = (U : Matrix n n R) *
      (fromBlocks (↑C⁻¹ : Matrix m₁ m₁ R) 0 0 0).reindex e e * (↑U⁻¹ : Matrix n n R) := by
  subst hA
  rw [drazinInverse_units_conj, reindex_apply, reindex_apply, drazinInverse_submatrix_equiv,
    (isDrazinInverseOf_fromBlocks_unit_nilpotent C hN).eq_drazinInverse.symm]

/-- Converse Drazin-index recovery from a core–nilpotent block form over any semiring `R`. -/
theorem drazinIndex_of_coreNilpotent (e : m₁ ⊕ m₂ ≃ n) (U : (Matrix n n R)ˣ)
    (C : (Matrix m₁ m₁ R)ˣ) {N : Matrix m₂ m₂ R} {k : ℕ} (hk : 1 ≤ k)
    (hN : N ^ k = 0) (hNpred : N ^ (k - 1) ≠ 0) {A : Matrix n n R}
    (hA : A = (U : Matrix n n R) *
      (fromBlocks (C : Matrix m₁ m₁ R) 0 0 N).reindex e e * (↑U⁻¹ : Matrix n n R)) :
    drazinIndex A = k := by
  subst hA
  rw [drazinIndex_units_conj, reindex_apply, drazinIndex_submatrix_equiv]
  set M : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R := fromBlocks (C : Matrix m₁ m₁ R) 0 0 N
  set Y : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R := fromBlocks (↑C⁻¹ : Matrix m₁ m₁ R) 0 0 0
  have hMY : IsDrazinInverseOf M Y k := isDrazinInverseOf_fromBlocks_unit_nilpotent C hN
  refine le_antisymm hMY.drazinIndex_le ?_
  by_contra! hlt
  have hmono : IsDrazinInverseOf M Y (k - 1) := by
    rw [← hMY.eq_drazinInverse.symm]
    exact IsDrazinInvertible.isDrazinInverseOf_drazinInverse ⟨Y, k, hMY⟩ |>.mono
      ((Nat.lt_iff_le_pred hk).mp hlt)
  have hpow : M ^ (k - 1) * Y * M = M ^ (k - 1) := hmono.pow_mul_self
  have hYM : Y * M = fromBlocks (1 : Matrix m₁ m₁ R) 0 0 0 := by
    simp only [Y, M, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [Matrix.mul_assoc, hYM, fromBlocks_diagonal_pow, fromBlocks_multiply] at hpow
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero] at hpow
  have hblock := congrArg Matrix.toBlocks₂₂ hpow
  simp only [toBlocks_fromBlocks₂₂] at hblock
  exact hNpred hblock.symm

end SemiringConverse

section FieldCoreNilpotent

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- **Core–nilpotent decomposition over an arbitrary field `K`**: every `A : Matrix n n K` is
similar to `fromBlocks C 0 0 N` with `C` a unit and `N ^ drazinIndex A = 0`
(and `N ^ (drazinIndex A - 1) ≠ 0` when `¬ IsUnit A`), yielding an explicit similarity formula
for `drazinInverse A`. -/
theorem exists_coreNilpotent_decomposition (A : Matrix n n K) :
    ∃ (r s : ℕ) (e : Fin r ⊕ Fin s ≃ n) (U : (Matrix n n K)ˣ)
      (C : (Matrix (Fin r) (Fin r) K)ˣ) (N : Matrix (Fin s) (Fin s) K),
      N ^ drazinIndex A = 0 ∧
      (¬ IsUnit A → 1 ≤ drazinIndex A ∧ N ^ (drazinIndex A - 1) ≠ 0) ∧
      A = (U : Matrix n n K) *
        (fromBlocks (C : Matrix (Fin r) (Fin r) K) 0 0 N).reindex e e * (↑U⁻¹ : Matrix n n K) ∧
      drazinInverse A = (U : Matrix n n K) *
        (fromBlocks (↑C⁻¹ : Matrix (Fin r) (Fin r) K) 0 0 0).reindex e e *
        (↑U⁻¹ : Matrix n n K) := by
  set d := drazinIndex A
  set f : Module.End K (n → K) := A.mulVecLin
  set W₁ := LinearMap.range (A ^ d).mulVecLin
  set W₂ := LinearMap.ker (A ^ d).mulVecLin
  have hcompl : IsCompl W₁ W₂ :=
    PaperLib.Matrix.isCompl_range_pow_drazinIndex_ker_pow_drazinIndex A
  have hW₁_inv : ∀ x ∈ W₁, f x ∈ W₁ := by
    rintro _ ⟨w, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← pow_succ']
    have hmem : (A ^ (d + 1)).mulVecLin w ∈ LinearMap.range (A ^ (d + 1)).mulVecLin := ⟨w, rfl⟩
    rwa [PaperLib.Matrix.range_pow_eq_of_drazinIndex_le (Nat.le_succ d)] at hmem
  have hW₂_inv : ∀ x ∈ W₂, f x ∈ W₂ := by
    intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    rw [mulVecLin_apply, mulVec_mulVec, ← pow_succ, pow_succ', ← mulVec_mulVec, hx, mulVec_zero]
  let f₁ : Module.End K W₁ := f.restrict hW₁_inv
  let f₂ : Module.End K W₂ := f.restrict hW₂_inv
  have hf₁_bij : Function.Bijective f₁ := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨y, hy1⟩ hy
      have hy0 : f y = 0 := by simpa [f₁] using congrArg Subtype.val hy
      have hy_ker1 : y ∈ LinearMap.ker (A ^ (d + 1)).mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply, pow_succ, ← mulVec_mulVec]
        change (A ^ d).mulVecLin (f y) = 0
        rw [hy0, map_zero]
      rw [PaperLib.Matrix.ker_pow_eq_of_drazinIndex_le (Nat.le_succ d)] at hy_ker1
      have hybot : y ∈ W₁ ⊓ W₂ := ⟨hy1, hy_ker1⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hybot
      exact Subtype.ext hybot
    · rintro ⟨y, hy1⟩
      change y ∈ LinearMap.range (A ^ d).mulVecLin at hy1
      rw [← PaperLib.Matrix.range_pow_eq_of_drazinIndex_le (Nat.le_succ d)] at hy1
      rcases hy1 with ⟨w, hw⟩
      refine ⟨⟨(A ^ d).mulVecLin w, ⟨w, rfl⟩⟩, Subtype.ext ?_⟩
      simpa [f₁, f, pow_succ', mulVecLin_apply, mulVec_mulVec] using hw
  let α : W₁ ≃ₗ[K] W₁ := LinearEquiv.ofBijective f₁ hf₁_bij
  have hα : α.toLinearMap = f₁ := LinearMap.ext fun _ ↦ Subtype.ext rfl
  let u₁ : (Module.End K W₁)ˣ :=
    ⟨f₁, α.symm.toLinearMap, by rw [← hα]; ext x; simp, by rw [← hα]; ext x; simp⟩
  let r := Module.finrank K W₁; let s := Module.finrank K W₂
  let b₁ := Module.finBasis K W₁; let b₂ := Module.finBasis K W₂
  let eProd := Submodule.prodEquivOfIsCompl W₁ W₂ hcompl
  let bSum : Module.Basis (Fin r ⊕ Fin s) K (n → K) := (b₁.prod b₂).map eProd
  let bStd : Module.Basis n K (n → K) := Pi.basisFun K n
  let e : Fin r ⊕ Fin s ≃ n := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis bSum).symm.trans (Module.finrank_fintype_fun_eq_card K))
  let b : Module.Basis n K (n → K) := bSum.reindex e
  let Cunit : (Matrix (Fin r) (Fin r) K)ˣ :=
    Units.map (LinearMap.toMatrixAlgEquiv b₁).toMonoidHom u₁
  let N : Matrix (Fin s) (Fin s) K := LinearMap.toMatrix b₂ b₂ f₂
  let U : (Matrix n n K)ˣ := ⟨bStd.toMatrix b, b.toMatrix bStd,
    Module.Basis.toMatrix_mul_toMatrix_flip bStd b,
    Module.Basis.toMatrix_mul_toMatrix_flip b bStd⟩
  have hpow_val : ∀ (k : ℕ) (x : W₂), ((f₂ ^ k) x : n → K) = (A ^ k).mulVecLin x.val := fun k x ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change f ((f₂ ^ k) x : n → K) = _
      rw [ih, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← pow_succ', ← mulVecLin_apply]
  have hN_pow : N ^ d = 0 := by
    change (LinearMap.toMatrixAlgEquiv b₂ f₂) ^ d = 0
    rw [← map_pow]
    suffices f₂ ^ d = 0 by rw [this, map_zero]
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    simpa [hpow_val d ⟨x, hx⟩] using LinearMap.mem_ker.mp hx
  have hf_prod : eProd.symm.toLinearMap ∘ₗ f ∘ₗ eProd.toLinearMap = f₁.prodMap f₂ := by
    apply LinearMap.ext; rintro ⟨w₁, w₂⟩; apply eProd.injective
    change eProd (eProd.symm (f (w₁ + w₂))) = eProd (f₁ w₁, f₂ w₂)
    rw [eProd.apply_symm_apply]; exact (map_add f w₁.val w₂.val).trans rfl
  have hMat_b : LinearMap.toMatrix b b f =
      (fromBlocks (Cunit : Matrix (Fin r) (Fin r) K) 0 0 N).reindex e e := by
    have hMat_bSum : LinearMap.toMatrix bSum bSum f =
        fromBlocks (Cunit : Matrix (Fin r) (Fin r) K) 0 0 N := by
      change LinearMap.toMatrix bSum bSum f = fromBlocks (LinearMap.toMatrix b₁ b₁ f₁) 0 0 N
      dsimp only [bSum, N]
      rw [LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right, hf_prod,
        LinearMap.toMatrix_prodMap]
    rw [← hMat_bSum]; ext i j; simp [b, LinearMap.toMatrix_apply, Matrix.reindex_apply]
  have hA : A = (U : Matrix n n K) *
      (fromBlocks (Cunit : Matrix (Fin r) (Fin r) K) 0 0 N).reindex e e *
      (↑U⁻¹ : Matrix n n K) := by
    change A = bStd.toMatrix b * (fromBlocks (Cunit : Matrix (Fin r) (Fin r) K) 0 0 N).reindex e e *
      b.toMatrix bStd
    rw [← show LinearMap.toMatrix bStd bStd f = A by ext i j; simp [bStd, f], ← hMat_b]
    exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix bStd b bStd b f).symm
  have hd_neg : ¬ IsUnit A → 1 ≤ drazinIndex A ∧ N ^ (drazinIndex A - 1) ≠ 0 := by
    intro hnu
    have hd1 : 1 ≤ d := (one_le_drazinIndex_iff_not_isUnit A).mpr hnu
    refine ⟨hd1, ?_⟩
    intro hNpred
    have hf₂_pred : f₂ ^ (d - 1) = 0 := by
      apply (LinearMap.toMatrixAlgEquiv b₂).injective; rw [map_pow, map_zero]; exact hNpred
    have hle_ker : W₂ ≤ LinearMap.ker (A ^ (d - 1)).mulVecLin := by
      intro x hx
      have hval := congrArg Subtype.val (LinearMap.congr_fun hf₂_pred ⟨x, hx⟩)
      rw [hpow_val (d - 1) ⟨x, hx⟩, LinearMap.zero_apply, ZeroMemClass.coe_zero] at hval
      exact LinearMap.mem_ker.mpr hval
    have hker_le :
        Module.finrank K W₂ ≤ Module.finrank K (LinearMap.ker (A ^ (d - 1)).mulVecLin) :=
      Submodule.finrank_mono hle_ker
    have hr1 : Module.finrank K W₁ + Module.finrank K W₂ = Module.finrank K (n → K) :=
      LinearMap.finrank_range_add_finrank_ker (A ^ d).mulVecLin
    have hr2 := LinearMap.finrank_range_add_finrank_ker (A ^ (d - 1)).mulVecLin
    have hrk_le : (A ^ (d - 1)).rank ≤ (A ^ d).rank := by
      rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
      change Module.finrank K (LinearMap.range (A ^ (d - 1)).mulVecLin) ≤
        Module.finrank K W₁
      omega
    have hrk_ge : (A ^ d).rank ≤ (A ^ (d - 1)).rank := by
      rw [show d = (d - 1) + 1 from (Nat.sub_add_cancel hd1).symm, pow_succ]
      exact Matrix.rank_mul_le_left _ _
    have hd_le : d ≤ d - 1 := by
      rw [PaperLib.Matrix.drazinIndex_le_iff_rank_pow_eq, Nat.sub_add_cancel hd1]
      exact le_antisymm hrk_le hrk_ge
    omega
  exact ⟨r, s, e, U, Cunit, N, hN_pow, hd_neg, hA,
    drazinInverse_of_coreNilpotent e U Cunit hN_pow hA⟩

/-- Core–nilpotent decomposition for a non-invertible square matrix `A` over an arbitrary field `K`,
with `1 ≤ drazinIndex A` and `N ^ (drazinIndex A - 1) ≠ 0`. -/
theorem exists_coreNilpotent_decomposition_of_not_isUnit {A : Matrix n n K} (hnu : ¬ IsUnit A) :
    ∃ (r s : ℕ) (e : Fin r ⊕ Fin s ≃ n) (U : (Matrix n n K)ˣ)
      (C : (Matrix (Fin r) (Fin r) K)ˣ) (N : Matrix (Fin s) (Fin s) K),
      1 ≤ drazinIndex A ∧ N ^ drazinIndex A = 0 ∧ N ^ (drazinIndex A - 1) ≠ 0 ∧
      A = (U : Matrix n n K) *
        (fromBlocks (C : Matrix (Fin r) (Fin r) K) 0 0 N).reindex e e * (↑U⁻¹ : Matrix n n K) ∧
      drazinInverse A = (U : Matrix n n K) *
        (fromBlocks (↑C⁻¹ : Matrix (Fin r) (Fin r) K) 0 0 0).reindex e e *
        (↑U⁻¹ : Matrix n n K) := by
  obtain ⟨r, s, e, U, C, N, hNk, hneg, hA, hD⟩ := exists_coreNilpotent_decomposition A
  obtain ⟨hd1, hNpred⟩ := hneg hnu
  exact ⟨r, s, e, U, C, N, hd1, hNk, hNpred, hA, hD⟩

end FieldCoreNilpotent

end CoreNilpotent

/-! ### 6. Witnesses and sharpness -/

section Witnesses

/-- Sharpness witness for `drazinIndex_eq_iff_isGroupInvertible_pow`: over `ℚ`,
`A = Matrix.of ![![1]]` has `IsGroupInvertible (A ^ 1)` yet `drazinIndex A = 0 ≠ 1`. -/
theorem isGroupInvertible_one_pow_one_and_drazinIndex_fin_one_ne_one :
    let A : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of ![![1]]
    IsUnit A ∧ IsGroupInvertible (A ^ 1) ∧ drazinIndex A = 0 ∧ drazinIndex A ≠ 1 :=
  PaperLib.Matrix.isGroupInvertible_one_pow_one_and_drazinIndex_fin_one_ne_one

/-- Concrete `3 × 3` matrix over `ℚ` with core block `(1)` and nilpotent Jordan block
`![![0, 1], ![0, 0]]`, serving as a non-unit, non-nilpotent witness of exact Drazin index `2`. -/
def drazinWitnessThree : Matrix (Fin 3) (Fin 3) ℚ :=
  PaperLib.Matrix.finThreeCoreEPBenchmark

/-- Definitional unfolding of `Matrix.drazinWitnessThree`. -/
theorem drazinWitnessThree_def :
    drazinWitnessThree = Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 0, 0]] :=
  PaperLib.Matrix.finThreeCoreEPBenchmark_def

/-- `Matrix.drazinWitnessThree` has exact Drazin inverse
`Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]`. -/
theorem drazinInverse_drazinWitnessThree :
    drazinInverse drazinWitnessThree = Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]] :=
  PaperLib.Matrix.drazinInverse_finThreeCoreEPBenchmark

/-- `Matrix.drazinWitnessThree` has exact Drazin index `2`. -/
theorem drazinIndex_drazinWitnessThree : drazinIndex drazinWitnessThree = 2 :=
  PaperLib.Matrix.drazinIndex_finThreeCoreEPBenchmark

/-- `Matrix.drazinWitnessThree` is not a unit. -/
theorem not_isUnit_drazinWitnessThree : ¬ IsUnit drazinWitnessThree :=
  PaperLib.Matrix.not_isUnit_finThreeCoreEPBenchmark

/-- `Matrix.drazinWitnessThree` is not nilpotent. -/
theorem not_isNilpotent_drazinWitnessThree : ¬ IsNilpotent drazinWitnessThree :=
  PaperLib.Matrix.not_isNilpotent_finThreeCoreEPBenchmark

end Witnesses

end Matrix
