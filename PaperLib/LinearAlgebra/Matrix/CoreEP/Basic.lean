module

public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import Mathlib.FieldTheory.Minpoly.Basic

import PaperLib.LinearAlgebra.Endomorphism.AscentDescent
import PaperLib.LinearAlgebra.Matrix.MoorePenrose
import PaperLib.RingTheory.GeneralizedInverse.Cline
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Matrix Drazin Splittings, Oblique Projections, Minimal Polynomials, and Cline's Theorems

This module develops the foundational linear-algebraic infrastructure for matrix Drazin inverses and
Core–EP generalized inverses by bridging endomorphism ascent–descent and Drazin theory
(`PaperLib.LinearAlgebra.Endomorphism.AscentDescent`) with matrix rank, minimal polynomials, Cline's
rectangular formulas, and Penrose generalized inverses
(`PaperLib.LinearAlgebra.Matrix.GroupInverse`):

1. **Universal Drazin invertibility, rank index, and Fitting splitting over fields**: via
   `Matrix.toLinAlgEquiv' : Matrix n n K ≃ₐ[K] Module.End K (n → K)` on the Noetherian and
   Artinian space `n → K`, every square matrix `A : Matrix n n K` over a field `K` is Drazin
   invertible (`PaperLib.Matrix.isDrazinInvertible`), `drazinIndex A` is the least `k : ℕ` with
   `(A ^ k).rank = (A ^ (k + 1)).rank` (`PaperLib.Matrix.drazinIndex_le_iff_rank_pow_eq`,
   `PaperLib.Matrix.isLeast_drazinIndex_rank_pow_eq`), `drazinInverse A` is group invertible with
   column space `LinearMap.range (A ^ drazinIndex A).mulVecLin` and null space
   `LinearMap.ker (A ^ drazinIndex A).mulVecLin`, and `n → K` splits as their direct sum
   (`PaperLib.Matrix.isCompl_range_pow_drazinIndex_ker_pow_drazinIndex`).
2. **Oblique subspace projections and prescribed range/kernel outer inverses**: for complementary
   subspaces `U` and `V` of `n → K`, `PaperLib.Matrix.projAlong U V hUV` represents the oblique
   projector onto `U` along `V`, uniquely characterized by `P * P = P`,
   `LinearMap.range P.mulVecLin = U`, and `LinearMap.ker P.mulVecLin = V`
   (`PaperLib.Matrix.eq_projAlong_iff`), identifying `A * drazinInverse A` as the Fitting projector
   (`PaperLib.Matrix.projAlong_range_ker_pow_drazinIndex`). Over commutative semirings and rings,
   `PaperLib.Matrix.IsOuterInverseWith` formalizes outer `{2}`-inverses $A^{(2)}_{T, S}$ with
   prescribed range `T` and kernel `S` and proves their uniqueness
   (`PaperLib.Matrix.IsOuterInverseWith.unique`).
3. **Core–nilpotent decomposition and uniqueness**: `PaperLib.Matrix.corePart` ($C_A = A A^D A$) and
   `PaperLib.Matrix.nilpotentPart` ($N_A = A - C_A$) satisfy involution, transpose, and reindexing
   symmetries, mutual annihilation `C_A * N_A = 0 = N_A * C_A`, group invertibility of `C_A`
   (`drazinIndex (corePart A) ≤ 1`, `drazinInverse (corePart A) = drazinInverse A`), nilpotency of
   `N_A`, power coincidence `corePart A ^ m = A ^ m` (`1 ≤ m`, `drazinIndex A ≤ m`), and the Unique
   Core–Nilpotent Decomposition Theorem (`PaperLib.Matrix.eq_corePart_and_nilpotentPart_of_decomp`,
   `PaperLib.Matrix.existsUnique_core_nilpotent_decomposition`).
4. **Minimal polynomial characterization and closed-form polynomial formula**:
   `drazinIndex A = (minpoly K A).rootMultiplicity 0`, `IsUnit A ↔ (minpoly K A).coeff 0 ≠ 0`,
   polynomial annihilator bounds, and closed-form polynomial inversion
   (`PaperLib.Matrix.drazinInverse_eq_of_minpoly`).
5. **Rectangular Cline's formula & full-rank Cline**: `drazinInverse (F * G) = F *
   drazinInverse (G * F) ^ 2 * G`, `|ind(F * G) - ind(G * F)| ≤ 1`,
   `X ^ drazinIndex (G * F) * minpoly K (F * G) = X ^ drazinIndex (F * G) * minpoly K (G * F)`, and
   full-rank `IsGroupInvertible (F * G) ↔ IsUnit (G * F)` with inverse `F * (G * F)⁻¹ ^ 2 * G`.
6. **Concrete witnesses**: `Fin 1` unit sharpness witness and
   `PaperLib.Matrix.finThreeCoreEPBenchmark` (`diag(1) ⊕ J_2(0)`) over `ℚ`.

## Main declarations

* `PaperLib.Matrix.isDrazinInvertible`, `PaperLib.Matrix.isDrazinInverseOf_drazinInverse`,
  `PaperLib.Matrix.drazinIndex_le_iff_rank_pow_eq`,
  `PaperLib.Matrix.isLeast_drazinIndex_rank_pow_eq`,
  `PaperLib.Matrix.isGroupInvertible_iff_drazinIndex_le_one`,
  `PaperLib.Matrix.drazinIndex_eq_zero_iff_isUnit`,
  `PaperLib.Matrix.one_le_drazinIndex_iff_not_isUnit`,
  `PaperLib.Matrix.drazinInverse_eq_pow_mul_pow_succ_of_le`,
  `PaperLib.Matrix.drazinIndex_eq_iff_isGroupInvertible_pow`,
  `PaperLib.Matrix.range_drazinInverse`, `PaperLib.Matrix.ker_drazinInverse`,
  `PaperLib.Matrix.isCompl_range_pow_drazinIndex_ker_pow_drazinIndex`.
* `PaperLib.Matrix.projAlong`, `PaperLib.Matrix.eq_projAlong_iff`,
  `PaperLib.Matrix.projAlong_range_ker_pow_drazinIndex`, `PaperLib.Matrix.IsOuterInverseWith`,
  `PaperLib.Matrix.IsOuterInverseWith.unique`.
* `PaperLib.Matrix.corePart`, `PaperLib.Matrix.nilpotentPart`,
  `PaperLib.Matrix.isGroupInvertible_corePart`, `PaperLib.Matrix.drazinInverse_corePart`,
  `PaperLib.Matrix.isNilpotent_nilpotentPart`, `PaperLib.Matrix.pow_corePart_eq_pow`,
  `PaperLib.Matrix.range_corePart`, `PaperLib.Matrix.ker_corePart`,
  `PaperLib.Matrix.eq_corePart_and_nilpotentPart_of_decomp`,
  `PaperLib.Matrix.existsUnique_core_nilpotent_decomposition`.
* `PaperLib.Matrix.drazinIndex_eq_minpoly_rootMultiplicity_zero`,
  `PaperLib.Matrix.isUnit_iff_not_isRoot_zero_minpoly`,
  `PaperLib.Matrix.isUnit_iff_coeff_zero_minpoly_ne_zero`,
  `PaperLib.Matrix.minpoly_eq_X_pow_mul_of_drazinIndex`,
  `PaperLib.Matrix.minpoly_eq_of_pow_mul_aeval_eq_zero`,
  `PaperLib.Matrix.drazinInverse_eq_of_minpoly`.
* `PaperLib.Matrix.IsDrazinInverseOf.mul_swap_rect`,
  `PaperLib.Matrix.isDrazinInvertible_mul_comm_rect`, `PaperLib.Matrix.drazinInverse_mul_rect`,
  `PaperLib.Matrix.intAbs_drazinIndex_mul_sub_le_one_rect`,
  `PaperLib.Matrix.aeval_mul_X_mul_eq_mul_aeval_mul`,
  `PaperLib.Matrix.IsUnit.drazinInverse_mul_eq`,
  `PaperLib.Matrix.divByMonic_minpoly_mul_eq`, `PaperLib.Matrix.X_pow_drazinIndex_mul_minpoly_eq`,
  `PaperLib.Matrix.isGroupInvertible_mul_iff_isUnit_of_full_rank`.
* `PaperLib.Matrix.finThreeCoreEPBenchmark`,
  `PaperLib.Matrix.drazinIndex_finThreeCoreEPBenchmark`,
  `PaperLib.Matrix.not_isNilpotent_finThreeCoreEPBenchmark`,
  `PaperLib.Matrix.not_isUnit_finThreeCoreEPBenchmark`.

## References

* M. P. Drazin, *Pseudo-Inverses in Associative Rings and Semigroups*, Amer. Math. Monthly 65
  (1958), 506–514, doi:10.1080/00029890.1958.11991949.
* R. E. Cline, *An application of representation for the generalized inverse of a matrix*,
  MRC Technical Summary Report 592 (1965).
* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, doi:10.1007/b97366.
* S. L. Campbell and C. D. Meyer, *Generalized Inverses of Linear Transformations*, SIAM, 2009,
  doi:10.1137/1.9780898719048.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
* H. Wang and X. Liu, *Partial orders based on core-nilpotent decomposition*, Linear Algebra Appl.
  488 (2015), 235–254, doi:10.1016/j.laa.2015.09.046.
* F. Pablos Romo, *Core-Nilpotent decomposition and new generalized inverses of finite potent
  endomorphisms*, Linear Multilinear Algebra (2019), doi:10.1080/03081087.2019.1578332.
* Ehsan Kheirandish, Abbas Salemi, Néstor Thome, *Properties of core-EP matrices and binary
  relationships*, arXiv:2407.02602 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Universal Drazin invertibility, rank index, and Fitting splitting over fields -/

section FieldDrazin

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

private lemma isDrazinInvertible_toLinAlgEquiv' (A : Matrix n n K) :
    IsDrazinInvertible (Matrix.toLinAlgEquiv' A : Module.End K (n → K)) :=
  Module.End.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
    ⟨Module.End.hasFiniteAscent_of_isNoetherian _, Module.End.hasFiniteDescent_of_isArtinian _⟩

private lemma drazinIndex_toLinAlgEquiv' (A : Matrix n n K) :
    drazinIndex (Matrix.toLinAlgEquiv' A : Module.End K (n → K)) = drazinIndex A :=
  drazinIndex_map_of_bijective
    (Matrix.toLinAlgEquiv' : Matrix n n K ≃ₐ[K] Module.End K (n → K)).bijective A

private lemma mulVecLin_pow_eq_toLinAlgEquiv'_pow (A : Matrix n n K) (k : ℕ) :
    (A ^ k).mulVecLin = (Matrix.toLinAlgEquiv' A : Module.End K (n → K)) ^ k := by
  change (A ^ k).mulVecLin = A.mulVecLin ^ k
  exact Matrix.mulVecLin_pow A k

/-- Every square matrix `A : Matrix n n K` over a field `K` is Drazin invertible. -/
theorem isDrazinInvertible (A : Matrix n n K) : IsDrazinInvertible A := by
  let e : Matrix n n K ≃ₐ[K] Module.End K (n → K) := Matrix.toLinAlgEquiv'
  exact e.toRingEquiv.isDrazinInvertible_iff.mp (isDrazinInvertible_toLinAlgEquiv' A)

/-- For every square matrix `A : Matrix n n K` over a field `K`, `drazinInverse A` is an algebraic
Drazin inverse of `A` of index `drazinIndex A`. -/
theorem isDrazinInverseOf_drazinInverse (A : Matrix n n K) :
    IsDrazinInverseOf A (drazinInverse A) (drazinIndex A) :=
  (isDrazinInvertible A).isDrazinInverseOf_drazinInverse

/-- Every square matrix `A : Matrix n n K` over a field `K` commutes with its Drazin inverse. -/
theorem commute_drazinInverse_self (A : Matrix n n K) : Commute A (drazinInverse A) :=
  commute_drazinInverse A

/-- Over a field `K`, `A * drazinInverse A = drazinInverse A * A` for every `A : Matrix n n K`. -/
theorem mul_drazinInverse_comm (A : Matrix n n K) :
    A * drazinInverse A = drazinInverse A * A :=
  (commute_drazinInverse_self A).eq

/-- Outer-inverse absorption `drazinInverse A * A * drazinInverse A = drazinInverse A` for a square
matrix `A : Matrix n n K` over a field `K`. -/
@[grind =] theorem drazinInverse_mul_self_mul (A : Matrix n n K) :
    drazinInverse A * A * drazinInverse A = drazinInverse A :=
  drazinInverse_mul_self A

/-- Index-power absorption `A ^ drazinIndex A * drazinInverse A * A = A ^ drazinIndex A` for every
square matrix `A : Matrix n n K` over a field `K`. -/
@[simp, grind =] theorem pow_drazinIndex_mul_drazinInverse_mul (A : Matrix n n K) :
    A ^ drazinIndex A * drazinInverse A * A = A ^ drazinIndex A :=
  (isDrazinInverseOf_drazinInverse A).pow_mul_self

/-- Right Drazin power-absorption `A ^ (drazinIndex A + 1) * drazinInverse A = A ^ drazinIndex A`
for every square matrix `A : Matrix n n K` over a field `K`. -/
theorem pow_succ_drazinIndex_mul_drazinInverse (A : Matrix n n K) :
    A ^ (drazinIndex A + 1) * drazinInverse A = A ^ drazinIndex A :=
  (isDrazinInverseOf_drazinInverse A).pow_succ_mul_eq_pow le_rfl

/-- Left Drazin power-absorption `drazinInverse A * A ^ (drazinIndex A + 1) = A ^ drazinIndex A`
for every square matrix `A : Matrix n n K` over a field `K`. -/
theorem drazinInverse_mul_pow_succ_drazinIndex (A : Matrix n n K) :
    drazinInverse A * A ^ (drazinIndex A + 1) = A ^ drazinIndex A :=
  (isDrazinInverseOf_drazinInverse A).mul_pow_succ_eq_pow le_rfl

/-- Left square absorption `drazinInverse A ^ 2 * A = drazinInverse A` over a field `K`. -/
theorem drazinInverse_sq_mul_self (A : Matrix n n K) :
    drazinInverse A ^ 2 * A = drazinInverse A := by
  calc drazinInverse A ^ 2 * A
      = drazinInverse A * (drazinInverse A * A) := by rw [sq, Matrix.mul_assoc]
    _ = drazinInverse A * (A * drazinInverse A) := by rw [← mul_drazinInverse_comm]
    _ = drazinInverse A * A * drazinInverse A := (Matrix.mul_assoc _ _ _).symm
    _ = drazinInverse A := drazinInverse_mul_self A

/-- Right square absorption `A * drazinInverse A ^ 2 = drazinInverse A` over a field `K`. -/
theorem mul_drazinInverse_sq (A : Matrix n n K) :
    A * drazinInverse A ^ 2 = drazinInverse A := by
  calc A * drazinInverse A ^ 2
      = (A * drazinInverse A) * drazinInverse A := by rw [sq, ← Matrix.mul_assoc]
    _ = drazinInverse A * A * drazinInverse A := by rw [mul_drazinInverse_comm]
    _ = drazinInverse A := drazinInverse_mul_self A

/-- **Rank characterization of the matrix Drazin index**: over a field `K`, for `A : Matrix n n K`
and `k : ℕ`, `drazinIndex A ≤ k` holds if and only if `(A ^ k).rank = (A ^ (k + 1)).rank`. -/
theorem drazinIndex_le_iff_rank_pow_eq {A : Matrix n n K} {k : ℕ} :
    drazinIndex A ≤ k ↔ (A ^ k).rank = (A ^ (k + 1)).rank := by
  let f : Module.End K (n → K) := Matrix.toLinAlgEquiv' A
  have hf : IsDrazinInvertible f := isDrazinInvertible_toLinAlgEquiv' A
  have hd : f.HasFiniteDescent := Module.End.hasFiniteDescent_of_isDrazinInvertible hf
  have hidx : drazinIndex A = f.descent.toNat :=
    (drazinIndex_toLinAlgEquiv' A).symm.trans (Module.End.drazinIndex_eq_toNat_descent hf)
  have hrk (m : ℕ) : (A ^ m).rank = Module.finrank K (LinearMap.range (f ^ m)) := by
    rw [← Matrix.finrank_range_mulVecLin, mulVecLin_pow_eq_toLinAlgEquiv'_pow]
  rw [hidx, hd.toNat_descent_le_iff, hrk k, hrk (k + 1)]
  exact ⟨fun heq ↦ by rw [heq],
    fun hfin ↦ Submodule.eq_of_le_of_finrank_eq
      (by rw [pow_succ, Module.End.mul_eq_comp]; exact LinearMap.range_comp_le_range f (f ^ k))
      hfin.symm⟩

/-- At `k = drazinIndex A`, `(A ^ drazinIndex A).rank = (A ^ (drazinIndex A + 1)).rank`. -/
theorem rank_pow_drazinIndex_eq_succ (A : Matrix n n K) :
    (A ^ drazinIndex A).rank = (A ^ (drazinIndex A + 1)).rank :=
  drazinIndex_le_iff_rank_pow_eq.mp le_rfl

/-- Over a field `K`, `drazinIndex A` is the least `k : ℕ` with `(A ^ k).rank = (A ^ (k + 1)).rank`.
-/
theorem isLeast_drazinIndex_rank_pow_eq (A : Matrix n n K) :
    IsLeast {k : ℕ | (A ^ k).rank = (A ^ (k + 1)).rank} (drazinIndex A) :=
  ⟨rank_pow_drazinIndex_eq_succ A, fun _ hk ↦ drazinIndex_le_iff_rank_pow_eq.mpr hk⟩

/-- Over a field `K`, every `A : Matrix n n K` satisfies `drazinIndex A ≤ Fintype.card n`. -/
theorem drazinIndex_le_card (A : Matrix n n K) : drazinIndex A ≤ Fintype.card n := by
  let f : Module.End K (n → K) := Matrix.toLinAlgEquiv' A
  calc drazinIndex A = drazinIndex f := (drazinIndex_toLinAlgEquiv' A).symm
    _ = f.ascent.toNat :=
        Module.End.drazinIndex_eq_toNat_ascent (isDrazinInvertible_toLinAlgEquiv' A)
    _ ≤ Module.finrank K (n → K) := Module.End.toNat_ascent_le_finrank f
    _ = Fintype.card n := Module.finrank_pi K

/-- Over a field `K`, `A : Matrix n n K` is group invertible if and only if `drazinIndex A ≤ 1`. -/
theorem isGroupInvertible_iff_drazinIndex_le_one {A : Matrix n n K} :
    IsGroupInvertible A ↔ drazinIndex A ≤ 1 :=
  ⟨fun h ↦ let ⟨_, hX⟩ := isGroupInvertible_iff.mp h; hX.drazinIndex_le,
    fun hle ↦ isGroupInvertible_iff.mpr
      ⟨drazinInverse A, (isDrazinInverseOf_drazinInverse A).mono hle⟩⟩

/-- Over a field `K`, `drazinIndex A = 0` holds if and only if `A : Matrix n n K` is a unit. -/
theorem drazinIndex_eq_zero_iff_isUnit {A : Matrix n n K} :
    drazinIndex A = 0 ↔ IsUnit A :=
  (isDrazinInvertible A).drazinIndex_eq_zero_iff_isUnit

/-- Over any field `K`, `1 ≤ drazinIndex A ↔ ¬ IsUnit A`. -/
theorem one_le_drazinIndex_iff_not_isUnit (A : Matrix n n K) : 1 ≤ drazinIndex A ↔ ¬ IsUnit A :=
  (isDrazinInvertible A).one_le_drazinIndex_iff_not_isUnit

/-- Over any field `K`, `drazinIndex A ≤ k` and `A ^ (k + 1) * X = A ^ k` imply
`drazinInverse A = A ^ k * X ^ (k + 1)` without assuming `A * X = X * A`. -/
theorem drazinInverse_eq_pow_mul_pow_succ_of_le {A X : Matrix n n K} {k : ℕ}
    (hk : drazinIndex A ≤ k) (hx : A ^ (k + 1) * X = A ^ k) :
    drazinInverse A = A ^ k * X ^ (k + 1) :=
  (isDrazinInvertible A).drazinInverse_eq_pow_mul_pow_succ hk hx

/-- Over any field `K`, if `¬ IsUnit A`, then `drazinIndex A = k` iff `0 < k`,
`IsGroupInvertible (A ^ k)`, and `¬ IsGroupInvertible (A ^ i)` for `0 < i < k`. -/
theorem drazinIndex_eq_iff_isGroupInvertible_pow {A : Matrix n n K} (hnu : ¬ IsUnit A) {k : ℕ} :
    drazinIndex A = k ↔
      0 < k ∧ IsGroupInvertible (A ^ k) ∧ ∀ i, 0 < i → i < k → ¬ IsGroupInvertible (A ^ i) :=
  (isDrazinInvertible A).drazinIndex_eq_iff_isGroupInvertible_pow hnu

/-- For every `A : Matrix n n K` over a field `K`, `drazinInverse A` is group invertible. -/
theorem isGroupInvertible_drazinInverse (A : Matrix n n K) :
    IsGroupInvertible (drazinInverse A) :=
  _root_.isGroupInvertible_drazinInverse A

/-- For every `A : Matrix n n K` over a field `K`, `drazinIndex (drazinInverse A) ≤ 1`. -/
theorem drazinIndex_drazinInverse_le_one (A : Matrix n n K) :
    drazinIndex (drazinInverse A) ≤ 1 :=
  isGroupInvertible_iff_drazinIndex_le_one.mp (isGroupInvertible_drazinInverse A)

/-- Over a field `K`, the column space of `drazinInverse A` equals
`LinearMap.range (A ^ drazinIndex A).mulVecLin`. -/
theorem range_drazinInverse (A : Matrix n n K) :
    LinearMap.range (drazinInverse A).mulVecLin =
      LinearMap.range (A ^ drazinIndex A).mulVecLin := by
  let e : Matrix n n K ≃ₐ[K] Module.End K (n → K) := Matrix.toLinAlgEquiv'
  change LinearMap.range (e (drazinInverse A)) = LinearMap.range (A ^ drazinIndex A).mulVecLin
  rw [e.map_drazinInverse A, Module.End.range_drazinInverse (isDrazinInvertible_toLinAlgEquiv' A),
    drazinIndex_toLinAlgEquiv' A, ← mulVecLin_pow_eq_toLinAlgEquiv'_pow]

/-- Over a field `K`, the null space of `drazinInverse A` equals
`LinearMap.ker (A ^ drazinIndex A).mulVecLin`. -/
theorem ker_drazinInverse (A : Matrix n n K) :
    LinearMap.ker (drazinInverse A).mulVecLin =
      LinearMap.ker (A ^ drazinIndex A).mulVecLin := by
  let e : Matrix n n K ≃ₐ[K] Module.End K (n → K) := Matrix.toLinAlgEquiv'
  change LinearMap.ker (e (drazinInverse A)) = LinearMap.ker (A ^ drazinIndex A).mulVecLin
  rw [e.map_drazinInverse A, Module.End.ker_drazinInverse (isDrazinInvertible_toLinAlgEquiv' A),
    drazinIndex_toLinAlgEquiv' A, ← mulVecLin_pow_eq_toLinAlgEquiv'_pow]

/-- **Fitting direct-sum splitting for square matrices**: over a field `K`,
`LinearMap.range (A ^ drazinIndex A).mulVecLin` and `LinearMap.ker (A ^ drazinIndex A).mulVecLin`
are complementary subspaces of `n → K`. -/
theorem isCompl_range_pow_drazinIndex_ker_pow_drazinIndex (A : Matrix n n K) :
    IsCompl (LinearMap.range (A ^ drazinIndex A).mulVecLin)
      (LinearMap.ker (A ^ drazinIndex A).mulVecLin) := by
  have h := (Module.End.isCompl_ker_pow_drazinIndex_range_pow_drazinIndex
    (isDrazinInvertible_toLinAlgEquiv' A)).symm
  rwa [drazinIndex_toLinAlgEquiv' A, ← mulVecLin_pow_eq_toLinAlgEquiv'_pow] at h

/-- For `drazinIndex A ≤ m`, the column space of `A ^ m` equals
`LinearMap.range (A ^ drazinIndex A).mulVecLin`. -/
theorem range_pow_eq_of_drazinIndex_le {A : Matrix n n K} {m : ℕ} (hm : drazinIndex A ≤ m) :
    LinearMap.range (A ^ m).mulVecLin = LinearMap.range (A ^ drazinIndex A).mulVecLin := by
  let f : Module.End K (n → K) := Matrix.toLinAlgEquiv' A
  have hf : IsDrazinInvertible f := isDrazinInvertible_toLinAlgEquiv' A
  have hd : f.HasFiniteDescent := Module.End.hasFiniteDescent_of_isDrazinInvertible hf
  have hidx : drazinIndex A = f.descent.toNat :=
    (drazinIndex_toLinAlgEquiv' A).symm.trans (Module.End.drazinIndex_eq_toNat_descent hf)
  rw [mulVecLin_pow_eq_toLinAlgEquiv'_pow, mulVecLin_pow_eq_toLinAlgEquiv'_pow, hidx]
  exact hd.range_pow_eq_of_toNat_descent_le (hidx ▸ hm)

/-- For `drazinIndex A ≤ m`, the null space of `A ^ m` equals
`LinearMap.ker (A ^ drazinIndex A).mulVecLin`. -/
theorem ker_pow_eq_of_drazinIndex_le {A : Matrix n n K} {m : ℕ} (hm : drazinIndex A ≤ m) :
    LinearMap.ker (A ^ m).mulVecLin = LinearMap.ker (A ^ drazinIndex A).mulVecLin := by
  let f : Module.End K (n → K) := Matrix.toLinAlgEquiv' A
  have hf : IsDrazinInvertible f := isDrazinInvertible_toLinAlgEquiv' A
  have ha : f.HasFiniteAscent := Module.End.hasFiniteAscent_of_isDrazinInvertible hf
  have hidx : drazinIndex A = f.ascent.toNat :=
    (drazinIndex_toLinAlgEquiv' A).symm.trans (Module.End.drazinIndex_eq_toNat_ascent hf)
  rw [mulVecLin_pow_eq_toLinAlgEquiv'_pow, mulVecLin_pow_eq_toLinAlgEquiv'_pow, hidx]
  exact ha.ker_pow_eq_of_toNat_ascent_le (hidx ▸ hm)

/-- For `drazinIndex A ≤ m`, `(A ^ m).rank = (A ^ drazinIndex A).rank`. -/
theorem rank_pow_eq_of_drazinIndex_le {A : Matrix n n K} {m : ℕ} (hm : drazinIndex A ≤ m) :
    (A ^ m).rank = (A ^ drazinIndex A).rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    range_pow_eq_of_drazinIndex_le hm]

end FieldDrazin

/-! ### 2. Oblique subspace projections and prescribed range/kernel outer inverses -/

section ObliqueProjection

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Given complementary subspaces `U` and `V` of `n → K` over a field `K`,
`PaperLib.Matrix.projAlong U V hUV` is the matrix of the oblique projection onto `U` along `V`. -/
noncomputable def projAlong (U V : Submodule K (n → K)) (hUV : IsCompl U V) : Matrix n n K :=
  LinearMap.toMatrix' (U.subtype.comp (U.projectionOnto V hUV))

/-- Definitional unfolding of `PaperLib.Matrix.projAlong`. -/
theorem projAlong_def (U V : Submodule K (n → K)) (hUV : IsCompl U V) :
    projAlong U V hUV = LinearMap.toMatrix' (U.subtype.comp (U.projectionOnto V hUV)) := by rfl

/-- `(projAlong U V hUV).mulVecLin` equals `Submodule.projection U V hUV`. -/
@[simp, grind =] theorem mulVecLin_projAlong {U V : Submodule K (n → K)} (hUV : IsCompl U V) :
    (projAlong U V hUV).mulVecLin = U.projection V hUV :=
  LinearMap.mulVecLin_toMatrix' (U.projection V hUV)

/-- The oblique projection matrix `projAlong U V hUV` is idempotent. -/
@[simp, grind =] theorem isIdempotentElem_projAlong {U V : Submodule K (n → K)}
    (hUV : IsCompl U V) :
    projAlong U V hUV * projAlong U V hUV = projAlong U V hUV := by
  rw [projAlong_def, ← LinearMap.toMatrix'_comp]
  exact congrArg LinearMap.toMatrix' (U.isIdempotentElem_projection hUV)

/-- The column space of `projAlong U V hUV` is `U`. -/
@[grind =] theorem range_projAlong {U V : Submodule K (n → K)} (hUV : IsCompl U V) :
    LinearMap.range (projAlong U V hUV).mulVecLin = U := by
  rw [mulVecLin_projAlong, Submodule.range_projection]

/-- The null space of `projAlong U V hUV` is `V`. -/
@[grind =] theorem ker_projAlong {U V : Submodule K (n → K)} (hUV : IsCompl U V) :
    LinearMap.ker (projAlong U V hUV).mulVecLin = V := by
  rw [mulVecLin_projAlong, Submodule.ker_projection]

/-- `projAlong U V hUV` fixes every vector `x ∈ U`. -/
theorem projAlong_mulVec_of_mem_left {U V : Submodule K (n → K)} (hUV : IsCompl U V) {x : n → K}
    (hx : x ∈ U) : projAlong U V hUV *ᵥ x = x := by
  rw [← mulVecLin_apply, mulVecLin_projAlong, Submodule.projection_apply_of_mem_left hUV hx]

/-- `projAlong U V hUV` annihilates every vector `x ∈ V`. -/
theorem projAlong_mulVec_of_mem_right {U V : Submodule K (n → K)} (hUV : IsCompl U V) {x : n → K}
    (hx : x ∈ V) : projAlong U V hUV *ᵥ x = 0 := by
  rw [← mulVecLin_apply, mulVecLin_projAlong, Submodule.projection_apply_of_mem_right hUV hx]

/-- Swapping `U` and `V` yields the complementary projector `1 - projAlong U V hUV`. -/
theorem projAlong_compl {U V : Submodule K (n → K)} (hUV : IsCompl U V) :
    projAlong V U hUV.symm = 1 - projAlong U V hUV := by
  apply Matrix.toLin'.injective
  rw [map_sub, Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.toLin'_apply',
    Matrix.mulVecLin_one, mulVecLin_projAlong, mulVecLin_projAlong,
    Submodule.projection_eq_id_sub_projection]

/-- **Uniqueness characterization of oblique projection matrices**: over a field `K`, a matrix
`P : Matrix n n K` satisfies `P * P = P`, `LinearMap.range P.mulVecLin = U`, and
`LinearMap.ker P.mulVecLin = V` if and only if `P = projAlong U V hUV`. -/
theorem eq_projAlong_iff {P : Matrix n n K} {U V : Submodule K (n → K)} (hUV : IsCompl U V) :
    P * P = P ∧ LinearMap.range P.mulVecLin = U ∧ LinearMap.ker P.mulVecLin = V ↔
      P = projAlong U V hUV := by
  refine ⟨fun ⟨hPP, hr, hk⟩ ↦ ?_, ?_⟩
  · have hidem : IsIdempotentElem (P.mulVecLin : Module.End K (n → K)) := by
      rw [IsIdempotentElem, Module.End.mul_eq_comp, ← mulVecLin_mul, hPP]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', mulVecLin_projAlong]
    exact LinearMap.IsIdempotentElem.ext hidem (U.isIdempotentElem_projection hUV)
      ⟨hr.trans (U.range_projection hUV).symm, hk.trans (U.ker_projection hUV).symm⟩
  · rintro rfl
    exact ⟨isIdempotentElem_projAlong hUV, range_projAlong hUV, ker_projAlong hUV⟩

/-- Over a field `K`, the column space of `A * drazinInverse A` equals
`LinearMap.range (A ^ drazinIndex A).mulVecLin`. -/
theorem range_mul_drazinInverse (A : Matrix n n K) :
    LinearMap.range (A * drazinInverse A).mulVecLin =
      LinearMap.range (A ^ drazinIndex A).mulVecLin := by
  refine le_antisymm ?_ ?_
  · rw [mul_drazinInverse_comm, mulVecLin_mul, ← range_drazinInverse]
    exact LinearMap.range_comp_le_range A.mulVecLin (drazinInverse A).mulVecLin
  · have habs : (A * drazinInverse A) * A ^ drazinIndex A = A ^ drazinIndex A := by
      rw [mul_drazinInverse_comm, Matrix.mul_assoc, ← pow_succ',
        drazinInverse_mul_pow_succ_drazinIndex]
    rw [← habs, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ (A * drazinInverse A).mulVecLin

/-- Over a field `K`, the null space of `A * drazinInverse A` equals
`LinearMap.ker (A ^ drazinIndex A).mulVecLin`. -/
theorem ker_mul_drazinInverse (A : Matrix n n K) :
    LinearMap.ker (A * drazinInverse A).mulVecLin =
      LinearMap.ker (A ^ drazinIndex A).mulVecLin := by
  refine le_antisymm ?_ ?_
  · have habs : A ^ drazinIndex A * (A * drazinInverse A) = A ^ drazinIndex A := by
      rw [← Matrix.mul_assoc, ← pow_succ, pow_succ_drazinIndex_mul_drazinInverse]
    intro x hx
    rw [LinearMap.mem_ker, ← habs, mulVecLin_mul, LinearMap.comp_apply, LinearMap.mem_ker.mp hx,
      map_zero]
  · rw [← ker_drazinInverse, mulVecLin_mul]
    exact LinearMap.ker_le_ker_comp (drazinInverse A).mulVecLin A.mulVecLin

/-- Over a field `K`, the oblique projection onto `LinearMap.range (A ^ drazinIndex A).mulVecLin`
along `LinearMap.ker (A ^ drazinIndex A).mulVecLin` equals `A * drazinInverse A`. -/
theorem projAlong_range_ker_pow_drazinIndex (A : Matrix n n K) :
    projAlong (LinearMap.range (A ^ drazinIndex A).mulVecLin)
      (LinearMap.ker (A ^ drazinIndex A).mulVecLin)
      (isCompl_range_pow_drazinIndex_ker_pow_drazinIndex A) = A * drazinInverse A :=
  ((eq_projAlong_iff (isCompl_range_pow_drazinIndex_ker_pow_drazinIndex A)).mp
    ⟨isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self A),
      range_mul_drazinInverse A, ker_mul_drazinInverse A⟩).symm

end ObliqueProjection

section OuterInverseWithCommSemiring

variable {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]

/-- Over a commutative semiring `R`, `X : Matrix n m R` is an outer `{2}`-inverse of
`A : Matrix m n R` with prescribed range `T` and kernel `S` (denoted $A^{(2)}_{T, S}$) if
`A.IsOuterInverse X`, `LinearMap.range X.mulVecLin = T`, and `LinearMap.ker X.mulVecLin = S`. -/
def IsOuterInverseWith (A : Matrix m n R) (T : Submodule R (n → R)) (S : Submodule R (m → R))
    (X : Matrix n m R) : Prop :=
  A.IsOuterInverse X ∧ LinearMap.range X.mulVecLin = T ∧ LinearMap.ker X.mulVecLin = S

/-- Definitional unfolding of `PaperLib.Matrix.IsOuterInverseWith`. -/
theorem isOuterInverseWith_def (A : Matrix m n R) (T : Submodule R (n → R))
    (S : Submodule R (m → R)) (X : Matrix n m R) :
    IsOuterInverseWith A T S X ↔
      A.IsOuterInverse X ∧ LinearMap.range X.mulVecLin = T ∧ LinearMap.ker X.mulVecLin = S :=
  Iff.rfl

/-- Equational characterization of `PaperLib.Matrix.IsOuterInverseWith`. -/
@[grind =] theorem isOuterInverseWith_iff {A : Matrix m n R} {T : Submodule R (n → R)}
    {S : Submodule R (m → R)} {X : Matrix n m R} :
    IsOuterInverseWith A T S X ↔
      X * A * X = X ∧ LinearMap.range X.mulVecLin = T ∧ LinearMap.ker X.mulVecLin = S := by
  rw [isOuterInverseWith_def, isOuterInverse_iff]

/-- Projects `IsOuterInverseWith A T S X` to `A.IsOuterInverse X`. -/
theorem IsOuterInverseWith.isOuterInverse {A : Matrix m n R} {T : Submodule R (n → R)}
    {S : Submodule R (m → R)} {X : Matrix n m R} (h : IsOuterInverseWith A T S X) :
    A.IsOuterInverse X := h.1

/-- Unpacks `X * A * X = X` from `IsOuterInverseWith A T S X`. -/
theorem IsOuterInverseWith.mul_mul_eq_self {A : Matrix m n R} {T : Submodule R (n → R)}
    {S : Submodule R (m → R)} {X : Matrix n m R} (h : IsOuterInverseWith A T S X) :
    X * A * X = X := h.1.mul_mul_eq_right

/-- Unpacks `LinearMap.range X.mulVecLin = T` from `IsOuterInverseWith A T S X`. -/
theorem IsOuterInverseWith.range_eq {A : Matrix m n R} {T : Submodule R (n → R)}
    {S : Submodule R (m → R)} {X : Matrix n m R} (h : IsOuterInverseWith A T S X) :
    LinearMap.range X.mulVecLin = T := h.2.1

/-- Unpacks `LinearMap.ker X.mulVecLin = S` from `IsOuterInverseWith A T S X`. -/
theorem IsOuterInverseWith.ker_eq {A : Matrix m n R} {T : Submodule R (n → R)}
    {S : Submodule R (m → R)} {X : Matrix n m R} (h : IsOuterInverseWith A T S X) :
    LinearMap.ker X.mulVecLin = S := h.2.2

end OuterInverseWithCommSemiring

section OuterInverseWithCommRing

variable {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]

/-- **Uniqueness of prescribed-range-and-kernel outer `{2}`-inverses ($A^{(2)}_{T, S}$)**: over any
commutative ring `R`, at most one matrix `X : Matrix n m R` satisfies
`IsOuterInverseWith A T S X`. -/
theorem IsOuterInverseWith.unique {A : Matrix m n R} {T : Submodule R (n → R)}
    {S : Submodule R (m → R)} {X₁ X₂ : Matrix n m R}
    (h₁ : IsOuterInverseWith A T S X₁) (h₂ : IsOuterInverseWith A T S X₂) :
    X₁ = X₂ := by
  have hm1 : ∀ y : m → R, (X₁ * A * X₂) *ᵥ y = X₂ *ᵥ y := fun y ↦ by
    have hmem : X₂ *ᵥ y ∈ LinearMap.range X₁.mulVecLin := by
      rw [h₁.range_eq, ← h₂.range_eq]; exact ⟨y, rfl⟩
    rcases hmem with ⟨w, hw⟩
    rw [mulVecLin_apply] at hw
    calc (X₁ * A * X₂) *ᵥ y
        = (X₁ * A) *ᵥ (X₂ *ᵥ y) := (mulVec_mulVec y (X₁ * A) X₂).symm
      _ = (X₁ * A * X₁) *ᵥ w := by rw [← hw, mulVec_mulVec]
      _ = X₂ *ᵥ y := by rw [h₁.mul_mul_eq_self, hw]
  have hm2 : ∀ y : m → R, (X₁ * A * X₂) *ᵥ y = X₁ *ᵥ y := fun y ↦ by
    have hker : y - (A * X₂) *ᵥ y ∈ LinearMap.ker X₁.mulVecLin := by
      rw [h₁.ker_eq, ← h₂.ker_eq, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec,
        ← Matrix.mul_assoc, h₂.mul_mul_eq_self, sub_self]
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
      sub_eq_zero] at hker
    exact hker.symm
  classical
  ext i j
  have hj := congrFun ((hm2 (Pi.single j 1)).symm.trans (hm1 (Pi.single j 1))) i
  simpa only [mulVec_single_one, col_apply] using hj

end OuterInverseWithCommRing

section OuterInverseWithDrazin

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Over a field `K`, `drazinInverse A` is the outer `{2}`-inverse of `A` with range
`LinearMap.range (A ^ drazinIndex A).mulVecLin` and kernel
`LinearMap.ker (A ^ drazinIndex A).mulVecLin`. -/
theorem isOuterInverseWith_drazinInverse (A : Matrix n n K) :
    IsOuterInverseWith A (LinearMap.range (A ^ drazinIndex A).mulVecLin)
      (LinearMap.ker (A ^ drazinIndex A).mulVecLin) (drazinInverse A) :=
  isOuterInverseWith_iff.mpr ⟨drazinInverse_mul_self A, range_drazinInverse A, ker_drazinInverse A⟩

/-- Over a field `K`, any outer `{2}`-inverse `X` of `A` with range
`LinearMap.range (A ^ drazinIndex A).mulVecLin` and kernel
`LinearMap.ker (A ^ drazinIndex A).mulVecLin` equals `drazinInverse A`. -/
theorem eq_drazinInverse_of_isOuterInverseWith {A X : Matrix n n K}
    (hX : IsOuterInverseWith A (LinearMap.range (A ^ drazinIndex A).mulVecLin)
      (LinearMap.ker (A ^ drazinIndex A).mulVecLin) X) :
    X = drazinInverse A :=
  hX.unique (isOuterInverseWith_drazinInverse A)

end OuterInverseWithDrazin

/-! ### 3. Core–nilpotent decomposition and uniqueness -/

section CorePartSemiring

variable {R n : Type*} [Semiring R] [Fintype n] [DecidableEq n]

/-- The **core part** $C_A = A A^D A$ of a square matrix `A : Matrix n n R` over a semiring `R`. -/
noncomputable def corePart (A : Matrix n n R) : Matrix n n R := A * drazinInverse A * A

/-- Definitional unfolding of `PaperLib.Matrix.corePart`. -/
theorem corePart_def (A : Matrix n n R) : corePart A = A * drazinInverse A * A := by rfl

/-- Over any semiring `R`, `corePart (0 : Matrix n n R) = 0`. -/
@[simp, grind =] theorem corePart_zero : corePart (0 : Matrix n n R) = 0 := by simp [corePart_def]

/-- Over any semiring `R`, `corePart (1 : Matrix n n R) = 1`. -/
@[simp, grind =] theorem corePart_one : corePart (1 : Matrix n n R) = 1 := by simp [corePart_def]

/-- Over a star-semiring `R`, conjugate transposition commutes with `PaperLib.Matrix.corePart`. -/
@[simp, grind =] theorem corePart_conjTranspose [StarRing R] (A : Matrix n n R) :
    corePart Aᴴ = (corePart A)ᴴ := by
  rw [corePart_def, corePart_def, drazinInverse_conjTranspose, conjTranspose_mul,
    conjTranspose_mul, Matrix.mul_assoc]

/-- Simultaneous row-column reindexing commutes with `PaperLib.Matrix.corePart`. -/
theorem corePart_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : m ≃ n) (A : Matrix m m R) :
    corePart (A.reindex e e) = (corePart A).reindex e e := by
  change (A.reindex e e) * drazinInverse (A.reindex e e) * (A.reindex e e) =
    reindexRingEquiv R e (A * drazinInverse A * A)
  rw [drazinInverse_reindex, map_mul, map_mul]; rfl

end CorePartSemiring

section CorePartCommSemiring

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- Over a commutative semiring `R`, matrix transposition commutes with `PaperLib.Matrix.corePart`.
-/
@[simp, grind =] theorem corePart_transpose (A : Matrix n n R) : corePart Aᵀ = (corePart A)ᵀ := by
  rw [corePart_def, corePart_def, drazinInverse_transpose, transpose_mul, transpose_mul,
    Matrix.mul_assoc]

end CorePartCommSemiring

section NilpotentPartRing

variable {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]

/-- The **nilpotent part** $N_A = A - C_A = A - A A^D A$ of a square matrix `A : Matrix n n R` over
a ring `R`. -/
noncomputable def nilpotentPart (A : Matrix n n R) : Matrix n n R := A - corePart A

/-- Definitional unfolding of `PaperLib.Matrix.nilpotentPart`. -/
theorem nilpotentPart_def (A : Matrix n n R) : nilpotentPart A = A - corePart A := by rfl

/-- Over any ring `R`, `nilpotentPart (0 : Matrix n n R) = 0`. -/
@[simp, grind =] theorem nilpotentPart_zero : nilpotentPart (0 : Matrix n n R) = 0 := by
  simp [nilpotentPart_def]

/-- Over any ring `R`, `nilpotentPart (1 : Matrix n n R) = 0`. -/
@[simp, grind =] theorem nilpotentPart_one : nilpotentPart (1 : Matrix n n R) = 0 := by
  simp [nilpotentPart_def]

/-- Over a star-ring `R`, conjugate transposition commutes with `PaperLib.Matrix.nilpotentPart`. -/
@[simp, grind =] theorem nilpotentPart_conjTranspose [StarRing R] (A : Matrix n n R) :
    nilpotentPart Aᴴ = (nilpotentPart A)ᴴ := by
  rw [nilpotentPart_def, nilpotentPart_def, conjTranspose_sub, corePart_conjTranspose]

/-- Simultaneous row-column reindexing commutes with `PaperLib.Matrix.nilpotentPart`. -/
theorem nilpotentPart_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : m ≃ n)
    (A : Matrix m m R) : nilpotentPart (A.reindex e e) = (nilpotentPart A).reindex e e := by
  change A.reindex e e - corePart (A.reindex e e) = reindexRingEquiv R e (A - corePart A)
  rw [corePart_reindex, map_sub]; rfl

end NilpotentPartRing

section NilpotentPartCommRing

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Over a commutative ring `R`, matrix transposition commutes with `PaperLib.Matrix.nilpotentPart`.
-/
@[simp, grind =] theorem nilpotentPart_transpose (A : Matrix n n R) :
    nilpotentPart Aᵀ = (nilpotentPart A)ᵀ := by
  rw [nilpotentPart_def, nilpotentPart_def, transpose_sub, corePart_transpose]

end NilpotentPartCommRing

section CoreNilpotentField

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

private lemma add_pow_of_mul_eq_zero {S : Type*} [Semiring S] {x y : S} (hxy : x * y = 0)
    (hyx : y * x = 0) {m : ℕ} (hm : 1 ≤ m) : (x + y) ^ m = x ^ m + y ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  induction k with
  | zero => simp
  | succ k ih =>
    have hxky : x ^ (k + 1) * y = 0 := by rw [pow_succ, mul_assoc, hxy, mul_zero]
    have hykx : y ^ (k + 1) * x = 0 := by rw [pow_succ, mul_assoc, hyx, mul_zero]
    calc (x + y) ^ (k + 2)
        = (x ^ (k + 1) + y ^ (k + 1)) * (x + y) := by
            rw [pow_succ (x + y) (k + 1), ih (Nat.succ_pos k)]
      _ = x ^ (k + 1) * x + x ^ (k + 1) * y + (y ^ (k + 1) * x + y ^ (k + 1) * y) := by
            rw [add_mul, mul_add, mul_add]
      _ = x ^ (k + 2) + y ^ (k + 2) := by
            rw [hxky, hykx, add_zero, zero_add, ← pow_succ, ← pow_succ]

/-- Over a field `K`, `corePart A = A ^ 2 * drazinInverse A`. -/
theorem corePart_eq_sq_mul_drazinInverse (A : Matrix n n K) :
    corePart A = A ^ 2 * drazinInverse A := by
  rw [corePart_def, Matrix.mul_assoc, ← mul_drazinInverse_comm, ← Matrix.mul_assoc, ← sq]

/-- Over a field `K`, `corePart A = drazinInverse A * A ^ 2`. -/
theorem corePart_eq_drazinInverse_mul_sq (A : Matrix n n K) :
    corePart A = drazinInverse A * A ^ 2 := by
  rw [corePart_def, mul_drazinInverse_comm, Matrix.mul_assoc, ← sq]

/-- Over a field `K`, `corePart A` commutes with `A`. -/
theorem commute_corePart_self (A : Matrix n n K) : Commute (corePart A) A := by
  rw [Commute, SemiconjBy]
  calc corePart A * A
      = A * (drazinInverse A * A) * A := by rw [corePart_def, Matrix.mul_assoc A]
    _ = A * (A * drazinInverse A) * A := by rw [← mul_drazinInverse_comm]
    _ = A * corePart A := by rw [corePart_def, Matrix.mul_assoc A (A * drazinInverse A) A]

/-- Over a field `K`, `corePart A * drazinInverse A = A * drazinInverse A`. -/
@[simp, grind =] theorem corePart_mul_drazinInverse (A : Matrix n n K) :
    corePart A * drazinInverse A = A * drazinInverse A := by
  calc corePart A * drazinInverse A
      = A * (drazinInverse A * A * drazinInverse A) := by
          rw [corePart_def]; simp only [Matrix.mul_assoc]
    _ = A * drazinInverse A := by rw [drazinInverse_mul_self]

/-- Over a field `K`, `drazinInverse A * corePart A = drazinInverse A * A`. -/
@[simp, grind =] theorem drazinInverse_mul_corePart (A : Matrix n n K) :
    drazinInverse A * corePart A = drazinInverse A * A := by
  rw [corePart_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, drazinInverse_mul_self]

/-- Over a field `K`, `corePart A` commutes with `drazinInverse A`. -/
theorem commute_corePart_drazinInverse (A : Matrix n n K) :
    Commute (corePart A) (drazinInverse A) := by
  rw [Commute, SemiconjBy, corePart_mul_drazinInverse, drazinInverse_mul_corePart,
    mul_drazinInverse_comm]

/-- Over a field `K`, `A * drazinInverse A * corePart A = corePart A`. -/
@[simp, grind =] theorem mul_drazinInverse_mul_corePart (A : Matrix n n K) :
    A * drazinInverse A * corePart A = corePart A := by
  rw [Matrix.mul_assoc, drazinInverse_mul_corePart, ← Matrix.mul_assoc, ← corePart_def]

/-- Over a field `K`, `corePart A * drazinInverse A * corePart A = corePart A`. -/
@[grind =] theorem corePart_mul_drazinInverse_mul_corePart (A : Matrix n n K) :
    corePart A * drazinInverse A * corePart A = corePart A := by
  rw [corePart_mul_drazinInverse, mul_drazinInverse_mul_corePart]

private lemma isDrazinInverseOf_one_corePart (A : Matrix n n K) :
    IsDrazinInverseOf (corePart A) (drazinInverse A) 1 :=
  isDrazinInverseOf_one_iff_mul_and_comm.mpr
    ⟨corePart_mul_drazinInverse_mul_corePart A,
      by rw [drazinInverse_mul_corePart, drazinInverse_mul_self],
      (commute_corePart_drazinInverse A).eq⟩

/-- Over a field `K`, the core part `corePart A` is group invertible. -/
theorem isGroupInvertible_corePart (A : Matrix n n K) : IsGroupInvertible (corePart A) :=
  isGroupInvertible_iff.mpr ⟨drazinInverse A, isDrazinInverseOf_one_corePart A⟩

/-- Over a field `K`, `drazinIndex (corePart A) ≤ 1`. -/
theorem drazinIndex_corePart_le_one (A : Matrix n n K) : drazinIndex (corePart A) ≤ 1 :=
  (isDrazinInverseOf_one_corePart A).drazinIndex_le

/-- Over a field `K`, `drazinInverse (corePart A) = drazinInverse A`. -/
@[simp, grind =] theorem drazinInverse_corePart (A : Matrix n n K) :
    drazinInverse (corePart A) = drazinInverse A :=
  (isDrazinInverseOf_one_corePart A).eq_drazinInverse.symm

/-- Taking `PaperLib.Matrix.corePart` is idempotent over a field `K`:
`corePart (corePart A) = corePart A`. -/
@[simp, grind =] theorem corePart_corePart (A : Matrix n n K) :
    corePart (corePart A) = corePart A := by
  rw [corePart_def, drazinInverse_corePart, corePart_mul_drazinInverse_mul_corePart]

/-- Additive core–nilpotent recovery `corePart A + nilpotentPart A = A`. -/
@[simp, grind =] theorem corePart_add_nilpotentPart (A : Matrix n n K) :
    corePart A + nilpotentPart A = A := add_sub_cancel (corePart A) A

/-- Commuted additive recovery `nilpotentPart A + corePart A = A`. -/
@[simp, grind =] theorem nilpotentPart_add_corePart (A : Matrix n n K) :
    nilpotentPart A + corePart A = A := sub_add_cancel A (corePart A)

/-- Right orthogonality `corePart A * nilpotentPart A = 0` over a field `K`. -/
@[simp, grind =] theorem corePart_mul_nilpotentPart (A : Matrix n n K) :
    corePart A * nilpotentPart A = 0 := by
  rw [nilpotentPart_def, Matrix.mul_sub]
  have hsq : corePart A * corePart A = corePart A * A := by
    calc corePart A * corePart A
        = (corePart A * A) * drazinInverse A * A := by
            nth_rw 2 [corePart_def]; simp only [Matrix.mul_assoc]
      _ = A * (corePart A * drazinInverse A) * A := by
            rw [(commute_corePart_self A).eq]; simp only [Matrix.mul_assoc]
      _ = A * corePart A := by
            rw [corePart_mul_drazinInverse, Matrix.mul_assoc A (A * drazinInverse A) A,
              ← corePart_def]
      _ = corePart A * A := (commute_corePart_self A).symm.eq
  rw [hsq, sub_self]

/-- Left orthogonality `nilpotentPart A * corePart A = 0` over a field `K`. -/
@[simp, grind =] theorem nilpotentPart_mul_corePart (A : Matrix n n K) :
    nilpotentPart A * corePart A = 0 := by
  have hc : Commute (corePart A) (nilpotentPart A) := by
    rw [nilpotentPart_def]
    exact (commute_corePart_self A).sub_right (Commute.refl (corePart A))
  rw [← hc.eq, corePart_mul_nilpotentPart]

/-- For every `m : ℕ` with `1 ≤ m` and `drazinIndex A ≤ m`, `nilpotentPart A ^ m = 0`. -/
theorem nilpotentPart_pow_eq_zero_of_le {A : Matrix n n K} {m : ℕ} (hm1 : 1 ≤ m)
    (hmk : drazinIndex A ≤ m) : nilpotentPart A ^ m = 0 := by
  rw [nilpotentPart_def, corePart_eq_sq_mul_drazinInverse]
  exact ((isDrazinInverseOf_drazinInverse A).mono hmk).pow_sub_sq_mul_eq_zero hm1

/-- Over a field `K`, `nilpotentPart A` is nilpotent for every `A : Matrix n n K`. -/
theorem isNilpotent_nilpotentPart (A : Matrix n n K) : IsNilpotent (nilpotentPart A) :=
  ⟨max (drazinIndex A) 1, nilpotentPart_pow_eq_zero_of_le (le_max_right _ _) (le_max_left _ _)⟩

/-- For every `m : ℕ` with `1 ≤ m` and `drazinIndex A ≤ m`, `corePart A ^ m = A ^ m`. -/
theorem pow_corePart_eq_pow {A : Matrix n n K} {m : ℕ} (hm1 : 1 ≤ m) (hmk : drazinIndex A ≤ m) :
    corePart A ^ m = A ^ m := by
  conv_rhs => rw [← corePart_add_nilpotentPart A]
  rw [add_pow_of_mul_eq_zero (corePart_mul_nilpotentPart A) (nilpotentPart_mul_corePart A) hm1,
    nilpotentPart_pow_eq_zero_of_le hm1 hmk, add_zero]

/-- Over a field `K`, the column space of `corePart A` equals
`LinearMap.range (A ^ drazinIndex A).mulVecLin`. -/
theorem range_corePart (A : Matrix n n K) :
    LinearMap.range (corePart A).mulVecLin = LinearMap.range (A ^ drazinIndex A).mulVecLin := by
  rw [← range_drazinInverse]
  refine le_antisymm ?_ ?_
  · rw [corePart_eq_drazinInverse_mul_sq, mulVecLin_mul]
    exact LinearMap.range_comp_le_range (A ^ 2).mulVecLin (drazinInverse A).mulVecLin
  · have h : corePart A * drazinInverse A ^ 2 = drazinInverse A := by
      rw [sq, ← Matrix.mul_assoc, corePart_mul_drazinInverse, Matrix.mul_assoc, ← sq,
        mul_drazinInverse_sq]
    rw [← h, mulVecLin_mul]
    exact LinearMap.range_comp_le_range (drazinInverse A ^ 2).mulVecLin (corePart A).mulVecLin

/-- Over a field `K`, the null space of `corePart A` equals
`LinearMap.ker (A ^ drazinIndex A).mulVecLin`. -/
theorem ker_corePart (A : Matrix n n K) :
    LinearMap.ker (corePart A).mulVecLin = LinearMap.ker (A ^ drazinIndex A).mulVecLin := by
  rw [← ker_drazinInverse]
  refine le_antisymm ?_ ?_
  · have h : drazinInverse A ^ 2 * corePart A = drazinInverse A := by
      rw [sq, Matrix.mul_assoc, drazinInverse_mul_corePart, ← Matrix.mul_assoc, ← sq,
        drazinInverse_sq_mul_self]
    rw [← h, mulVecLin_mul]
    exact LinearMap.ker_le_ker_comp (corePart A).mulVecLin (drazinInverse A ^ 2).mulVecLin
  · rw [corePart_eq_sq_mul_drazinInverse, mulVecLin_mul]
    exact LinearMap.ker_le_ker_comp (drazinInverse A).mulVecLin (A ^ 2).mulVecLin

/-- Over a field `K`, `corePart A = A` holds if and only if `A` is group invertible. -/
theorem corePart_eq_self_iff_isGroupInvertible {A : Matrix n n K} :
    corePart A = A ↔ IsGroupInvertible A :=
  ⟨fun h ↦ h ▸ isGroupInvertible_corePart A, IsGroupInvertible.mul_drazinInverse_mul⟩

/-- Over a field `K`, `nilpotentPart A = 0` holds if and only if `A` is group invertible. -/
theorem nilpotentPart_eq_zero_iff_isGroupInvertible {A : Matrix n n K} :
    nilpotentPart A = 0 ↔ IsGroupInvertible A := by
  rw [nilpotentPart_def, sub_eq_zero, eq_comm, corePart_eq_self_iff_isGroupInvertible]

/-- Over a field `K`, `corePart A = 0` holds if and only if `A` is nilpotent. -/
theorem corePart_eq_zero_iff_isNilpotent {A : Matrix n n K} :
    corePart A = 0 ↔ IsNilpotent A := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [corePart_def, drazinInverse_of_isNilpotent h, mul_zero,
      zero_mul]⟩
  have hA : A = nilpotentPart A := by
    simpa only [h, zero_add] using (corePart_add_nilpotentPart A).symm
  exact hA ▸ isNilpotent_nilpotentPart A

/-- **Unique Core–Nilpotent Decomposition Theorem**: over a field `K`, if `A = C + N` with
`drazinIndex C ≤ 1`, `IsNilpotent N`, `C * N = 0`, and `N * C = 0`, then `C = corePart A` and
`N = nilpotentPart A`. -/
theorem eq_corePart_and_nilpotentPart_of_decomp {A C N : Matrix n n K} (hC : drazinIndex C ≤ 1)
    (hN : IsNilpotent N) (hsum : A = C + N) (hCN : C * N = 0) (hNC : N * C = 0) :
    C = corePart A ∧ N = nilpotentPart A := by
  set X : Matrix n n K := drazinInverse C
  have hCX1 : IsDrazinInverseOf C X 1 := (isDrazinInverseOf_drazinInverse C).mono hC
  obtain ⟨hCXC, hXCX, hcommC⟩ := isDrazinInverseOf_one_iff_mul_and_comm.mp hCX1
  have hXN : X * N = 0 := by
    calc X * N = (X * C * X) * N := by rw [hXCX]
      _ = X * (C * X) * N := by rw [Matrix.mul_assoc X C X]
      _ = X * X * (C * N) := by rw [hcommC]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hCN, Matrix.mul_zero]
  have hNX : N * X = 0 := by
    calc N * X = N * (X * C * X) := by rw [hXCX]
      _ = (N * C) * (X * X) := by rw [← hcommC]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hNC, Matrix.zero_mul]
  have hAX : A * X = C * X := by rw [hsum, Matrix.add_mul, hNX, add_zero]
  have hXA : X * A = X * C := by rw [hsum, Matrix.mul_add, hXN, add_zero]
  obtain ⟨k, hk⟩ := hN
  have hNm : N ^ (k + 1) = 0 := by rw [pow_succ, hk, Matrix.zero_mul]
  have hAm : A ^ (k + 1) = C ^ (k + 1) := by
    rw [hsum, add_pow_of_mul_eq_zero hCN hNC (Nat.succ_pos k), hNm, add_zero]
  have hAm1 : A ^ (k + 2) = C ^ (k + 2) := by
    rw [hsum, add_pow_of_mul_eq_zero hCN hNC (Nat.succ_pos (k + 1)), pow_succ N (k + 1), hNm,
      Matrix.zero_mul, add_zero]
  have hAX_drazin : IsDrazinInverseOf A X (k + 1) :=
    isDrazinInverseOf_iff_pow_succ_mul.mpr
      ⟨hAX.trans (hcommC.trans hXA.symm), by rw [hXA, hXCX],
        by rw [hAm1, hAm, hCX1.pow_succ_mul_eq_pow (Nat.succ_pos k)]⟩
  have hXeq : drazinInverse A = X := hAX_drazin.eq_drazinInverse.symm
  have hCeq : C = corePart A := by
    rw [corePart_def, hXeq, hAX, hsum, Matrix.mul_add, hCXC, Matrix.mul_assoc C X N, hXN,
      Matrix.mul_zero, add_zero]
  refine ⟨hCeq, ?_⟩
  rw [nilpotentPart_def, ← hCeq, hsum, add_sub_cancel_left]

/-- **Existence and uniqueness of the core–nilpotent decomposition**: over a field `K`, every
square matrix `A : Matrix n n K` admits a unique pair `(C, N)` with `drazinIndex C ≤ 1`,
`IsNilpotent N`, `A = C + N`, `C * N = 0`, and `N * C = 0`. -/
theorem existsUnique_core_nilpotent_decomposition (A : Matrix n n K) :
    ∃! p : Matrix n n K × Matrix n n K,
      drazinIndex p.1 ≤ 1 ∧ IsNilpotent p.2 ∧ A = p.1 + p.2 ∧ p.1 * p.2 = 0 ∧ p.2 * p.1 = 0 := by
  refine ⟨(corePart A, nilpotentPart A),
    ⟨drazinIndex_corePart_le_one A, isNilpotent_nilpotentPart A,
      (corePart_add_nilpotentPart A).symm, corePart_mul_nilpotentPart A,
      nilpotentPart_mul_corePart A⟩, ?_⟩
  rintro ⟨C, N⟩ ⟨hC, hN, hsum, hCN, hNC⟩
  obtain ⟨rfl, rfl⟩ := eq_corePart_and_nilpotentPart_of_decomp hC hN hsum hCN hNC
  rfl

end CoreNilpotentField

/-! ### 4. Concrete `Fin 3` index-`2` non-nilpotent benchmark witness over `ℚ` -/

section FinThreeBenchmark

/-- Concrete `3 × 3` block matrix `diag(1) ⊕ J_2(0)` over `ℚ`, serving as an index-`2`
non-nilpotent benchmark for the core–nilpotent decomposition. -/
def finThreeCoreEPBenchmark : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 0, 0]]

/-- Definitional unfolding of `PaperLib.Matrix.finThreeCoreEPBenchmark`. -/
theorem finThreeCoreEPBenchmark_def :
    finThreeCoreEPBenchmark = Matrix.of ![![(1 : ℚ), 0, 0], ![0, 0, 1], ![0, 0, 0]] := by rfl

private lemma finThreeCoreEPBenchmark_sq :
    finThreeCoreEPBenchmark ^ 2 = Matrix.of ![![(1 : ℚ), 0, 0], ![0, 0, 0], ![0, 0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [finThreeCoreEPBenchmark_def, sq, Matrix.mul_apply, Fin.sum_univ_three]

private lemma finThreeCoreEPBenchmark_pow_zero_zero :
    ∀ k : ℕ, (finThreeCoreEPBenchmark ^ k) 0 0 = 1
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, finThreeCoreEPBenchmark_pow_zero_zero k]
    simp [finThreeCoreEPBenchmark_def]

/-- `PaperLib.Matrix.finThreeCoreEPBenchmark` is not nilpotent. -/
theorem not_isNilpotent_finThreeCoreEPBenchmark : ¬ IsNilpotent finThreeCoreEPBenchmark := by
  rintro ⟨k, hk⟩
  have h := finThreeCoreEPBenchmark_pow_zero_zero k
  rw [hk] at h; exact zero_ne_one h

/-- `PaperLib.Matrix.finThreeCoreEPBenchmark` is not group invertible. -/
theorem not_isGroupInvertible_finThreeCoreEPBenchmark :
    ¬ IsGroupInvertible finThreeCoreEPBenchmark := by
  intro h
  rcases (isGroupInvertible_iff_exists_sq_mul_and_mul_sq.mp h).1 with ⟨U, hU⟩
  have h12 := congrFun (congrFun hU 1) 2
  rw [finThreeCoreEPBenchmark_sq] at h12
  simp [finThreeCoreEPBenchmark_def, Matrix.mul_apply, Fin.sum_univ_three] at h12

private lemma isDrazinInverseOf_finThreeCoreEPBenchmark :
    IsDrazinInverseOf finThreeCoreEPBenchmark
      (Matrix.of ![![(1 : ℚ), 0, 0], ![0, 0, 0], ![0, 0, 0]]) 2 := by
  rw [isDrazinInverseOf_iff, Commute, SemiconjBy, finThreeCoreEPBenchmark_sq]
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [finThreeCoreEPBenchmark_def, Matrix.mul_apply, Fin.sum_univ_three])

/-- The Drazin inverse of `PaperLib.Matrix.finThreeCoreEPBenchmark` is `diag(1, 0, 0)`. -/
theorem drazinInverse_finThreeCoreEPBenchmark :
    drazinInverse finThreeCoreEPBenchmark =
      Matrix.of ![![(1 : ℚ), 0, 0], ![0, 0, 0], ![0, 0, 0]] :=
  isDrazinInverseOf_finThreeCoreEPBenchmark.eq_drazinInverse.symm

/-- `PaperLib.Matrix.finThreeCoreEPBenchmark` has exact Drazin index `2`. -/
theorem drazinIndex_finThreeCoreEPBenchmark : drazinIndex finThreeCoreEPBenchmark = 2 := by
  refine le_antisymm isDrazinInverseOf_finThreeCoreEPBenchmark.drazinIndex_le ?_
  by_contra hlt
  exact not_isGroupInvertible_finThreeCoreEPBenchmark
    (isGroupInvertible_iff_drazinIndex_le_one.mpr (by omega))

/-- The core part of `PaperLib.Matrix.finThreeCoreEPBenchmark` is `diag(1, 0, 0)`. -/
theorem corePart_finThreeCoreEPBenchmark :
    corePart finThreeCoreEPBenchmark =
      Matrix.of ![![(1 : ℚ), 0, 0], ![0, 0, 0], ![0, 0, 0]] := by
  rw [corePart_def, drazinInverse_finThreeCoreEPBenchmark]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [finThreeCoreEPBenchmark_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- The nilpotent part of `PaperLib.Matrix.finThreeCoreEPBenchmark` is `0 ⊕ J_2(0)`. -/
theorem nilpotentPart_finThreeCoreEPBenchmark :
    nilpotentPart finThreeCoreEPBenchmark =
      Matrix.of ![![(0 : ℚ), 0, 0], ![0, 0, 1], ![0, 0, 0]] := by
  rw [nilpotentPart_def, corePart_finThreeCoreEPBenchmark]
  ext i j; fin_cases i <;> fin_cases j <;> simp [finThreeCoreEPBenchmark_def]

/-- `PaperLib.Matrix.finThreeCoreEPBenchmark` is not a unit. -/
theorem not_isUnit_finThreeCoreEPBenchmark : ¬ IsUnit finThreeCoreEPBenchmark := by
  rw [← one_le_drazinIndex_iff_not_isUnit, drazinIndex_finThreeCoreEPBenchmark]; omega

/-- Sharpness witness for `drazinIndex_eq_iff_isGroupInvertible_pow`: over `ℚ`,
`A = Matrix.of ![![1]]` has `IsGroupInvertible (A ^ 1)` yet `drazinIndex A = 0 ≠ 1`. -/
theorem isGroupInvertible_one_pow_one_and_drazinIndex_fin_one_ne_one :
    let A : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of ![![1]]
    IsUnit A ∧ IsGroupInvertible (A ^ 1) ∧ drazinIndex A = 0 ∧ drazinIndex A ≠ 1 := by
  intro A
  have hA1 : A = 1 := by ext i j; fin_cases i; fin_cases j; simp [A]
  rw [hA1, one_pow, drazinIndex_one]
  exact ⟨isUnit_one, isGroupInvertible_one, rfl, zero_ne_one⟩

end FinThreeBenchmark

/-! ### 5. Minimal polynomial characterization and closed-form polynomial formula -/

section MinpolyDrazin

open Polynomial

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

private lemma isDrazinInverseOf_of_commute_pow_succ_mul {M : Type*} [Monoid M] {a x : M}
    {k : ℕ} (hc : Commute a x) (hx : a ^ (k + 1) * x = a ^ k) :
    IsDrazinInverseOf a (a ^ k * x ^ (k + 1)) k := by
  have hpow : ∀ j : ℕ, a ^ (k + j) * x ^ j = a ^ k := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, pow_succ' a (k + j), pow_succ x j]
      calc a * a ^ (k + j) * (x ^ j * x) = a * (a ^ (k + j) * x ^ j) * x := by
            simp only [mul_assoc]
        _ = a * a ^ k * x := by rw [ih]
        _ = a ^ k := by rw [← pow_succ' a k, hx]
  have hy_pow : a ^ (k + 1) * (a ^ k * x ^ (k + 1)) = a ^ k := by
    rw [← mul_assoc, ← pow_add, add_comm (k + 1) k]; exact hpow (k + 1)
  have hcomm : Commute a (a ^ k * x ^ (k + 1)) :=
    ((Commute.refl a).pow_right k).mul_right (hc.pow_right (k + 1))
  refine isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨hcomm, ?_, hy_pow⟩
  have hcx : x ^ (k + 1) * (a ^ k * x ^ (k + 1)) = (a ^ k * x ^ (k + 1)) * x ^ (k + 1) :=
    (((hc.pow_right (k + 1)).pow_left k).mul_left (Commute.refl _)).symm.eq
  calc (a ^ k * x ^ (k + 1)) * a * (a ^ k * x ^ (k + 1))
      = a ^ k * (x ^ (k + 1) * a) * (a ^ k * x ^ (k + 1)) := by simp only [mul_assoc]
    _ = a ^ k * (a * x ^ (k + 1)) * (a ^ k * x ^ (k + 1)) := by rw [(hc.symm.pow_left (k + 1)).eq]
    _ = a ^ (k + 1) * (x ^ (k + 1) * (a ^ k * x ^ (k + 1))) := by
        rw [← mul_assoc (a ^ k) a, ← pow_succ a k, mul_assoc]
    _ = (a ^ (k + 1) * (a ^ k * x ^ (k + 1))) * x ^ (k + 1) := by rw [hcx, ← mul_assoc]
    _ = a ^ k * x ^ (k + 1) := by rw [hy_pow]

/-- If `g : K[X]` has `g.eval 0 ≠ 0` and `A ^ k * aeval A g = 0`, then
`A ^ k * ((-(g.eval 0)⁻¹) • aeval A g.divX) ^ (k + 1)` is an index-`k` Drazin inverse of `A`. -/
theorem isDrazinInverseOf_of_pow_mul_aeval_eq_zero {A : Matrix n n K} {g : K[X]}
    (hg : g.eval 0 ≠ 0) {k : ℕ} (hA : A ^ k * aeval A g = 0) :
    IsDrazinInverseOf A (A ^ k * ((-(g.eval 0)⁻¹) • aeval A g.divX) ^ (k + 1)) k := by
  let c : K := -(g.eval 0)⁻¹
  have hpoly : X ^ (k + 1) * g.divX + C (g.eval 0) * X ^ k = X ^ k * g := by
    rw [pow_succ, mul_assoc, ← coeff_zero_eq_eval_zero, mul_comm (C _) (X ^ k), ← mul_add,
      X_mul_divX_add]
  have haeval := congrArg (aeval A) hpoly
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, hA] at haeval
  rw [← Algebra.smul_def] at haeval
  have hmul : A ^ (k + 1) * aeval A g.divX = -(g.eval 0) • A ^ k := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left haeval
  have hpow : A ^ (k + 1) * (c • aeval A g.divX) = A ^ k := by
    rw [Matrix.mul_smul, hmul, smul_smul]; simp [c, hg]
  have hc : Commute A (aeval A g.divX) := by
    have h := (Commute.all (X : K[X]) g.divX).map (aeval A)
    rwa [aeval_X] at h
  exact isDrazinInverseOf_of_commute_pow_succ_mul (hc.smul_right c) hpow

/-- If `g : K[X]` has `g.eval 0 ≠ 0` and `A ^ k * aeval A g = 0`, then `drazinIndex A ≤ k`. -/
theorem drazinIndex_le_of_pow_mul_aeval_eq_zero {A : Matrix n n K} {g : K[X]}
    (hg : g.eval 0 ≠ 0) {k : ℕ} (hA : A ^ k * aeval A g = 0) : drazinIndex A ≤ k :=
  (isDrazinInverseOf_of_pow_mul_aeval_eq_zero hg hA).drazinIndex_le

/-- If `g : K[X]` has `g.eval 0 ≠ 0` and `A ^ k * aeval A g = 0`, then
`drazinInverse A = A ^ k * ((-(g.eval 0)⁻¹) • aeval A g.divX) ^ (k + 1)`. -/
theorem drazinInverse_eq_of_pow_mul_aeval_eq_zero {A : Matrix n n K} {g : K[X]}
    (hg : g.eval 0 ≠ 0) {k : ℕ} (hA : A ^ k * aeval A g = 0) :
    drazinInverse A = A ^ k * ((-(g.eval 0)⁻¹) • aeval A g.divX) ^ (k + 1) :=
  (isDrazinInverseOf_of_pow_mul_aeval_eq_zero hg hA).eq_drazinInverse.symm

/-- If `g : K[X]` has `g.eval 0 ≠ 0`, `A ^ (k + 1) * aeval A g = 0`, and `A ^ k * aeval A g ≠ 0`,
then `drazinIndex A = k + 1`. -/
theorem drazinIndex_eq_succ_of_pow_mul_aeval_eq_zero {A : Matrix n n K} {g : K[X]}
    (hg : g.eval 0 ≠ 0) {k : ℕ} (hA : A ^ (k + 1) * aeval A g = 0)
    (hA_ne : A ^ k * aeval A g ≠ 0) : drazinIndex A = k + 1 := by
  refine le_antisymm (drazinIndex_le_of_pow_mul_aeval_eq_zero hg hA) ?_
  by_contra! hlt
  have hpow : drazinInverse A * A ^ (k + 1) = A ^ k :=
    (isDrazinInverseOf_drazinInverse A).mul_pow_succ_eq_pow (Nat.lt_succ_iff.mp hlt)
  exact hA_ne (by rw [← hpow, Matrix.mul_assoc, hA, Matrix.mul_zero])

/-- **Minimal-polynomial index formula**: over any field `K`, `drazinIndex A` equals the
multiplicity of `0` as a root of `minpoly K A`. -/
theorem drazinIndex_eq_minpoly_rootMultiplicity_zero (A : Matrix n n K) :
    drazinIndex A = (minpoly K A).rootMultiplicity 0 := by
  set μ := minpoly K A
  set m := μ.rootMultiplicity 0
  set g := μ /ₘ X ^ m
  have hμ_ne : μ ≠ 0 := minpoly.ne_zero (Matrix.isIntegral A)
  have hμ_mon : μ.Monic := minpoly.monic (Matrix.isIntegral A)
  have hfac : X ^ m * g = μ := by
    simpa only [C_0, sub_zero] using pow_mul_divByMonic_rootMultiplicity_eq μ 0
  have hg0 : g.eval 0 ≠ 0 := by
    simpa only [C_0, sub_zero] using eval_divByMonic_pow_rootMultiplicity_ne_zero (p := μ) 0 hμ_ne
  have hg_mon : g.Monic := Monic.of_mul_monic_left (monic_X_pow m) (hfac.symm ▸ hμ_mon)
  have hA_zero : A ^ m * aeval A g = 0 := by
    calc A ^ m * aeval A g = aeval A (X ^ m * g) := by simp
      _ = aeval A μ := by rw [hfac]
      _ = 0 := minpoly.aeval K A
  refine le_antisymm (drazinIndex_le_of_pow_mul_aeval_eq_zero hg0 hA_zero) ?_
  by_contra! hlt
  have hm_pos : 1 ≤ m := by omega
  have hle : drazinIndex A ≤ m - 1 := by omega
  have hpow : drazinInverse A * A ^ m = A ^ (m - 1) := by
    have h1 := (isDrazinInverseOf_drazinInverse A).mul_pow_succ_eq_pow hle
    rwa [Nat.sub_add_cancel hm_pos] at h1
  let q : K[X] := X ^ (m - 1) * g
  have hq_aeval : aeval A q = 0 := by
    simp only [q, map_mul, map_pow, aeval_X]
    rw [← hpow, Matrix.mul_assoc, hA_zero, Matrix.mul_zero]
  have hnat_le : μ.natDegree ≤ q.natDegree :=
    natDegree_le_natDegree (minpoly.min K A ((monic_X_pow (m - 1)).mul hg_mon) hq_aeval)
  have hq_deg : q.natDegree = (m - 1) + g.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hg_mon.ne_zero, natDegree_X_pow]
  have hμ_deg : μ.natDegree = m + g.natDegree := by
    rw [← hfac, natDegree_mul (pow_ne_zero _ X_ne_zero) hg_mon.ne_zero, natDegree_X_pow]
  omega

/-- Over any field `K`, `A` is a unit if and only if `0` is not a root of `minpoly K A`. -/
theorem isUnit_iff_not_isRoot_zero_minpoly (A : Matrix n n K) :
    IsUnit A ↔ ¬ (minpoly K A).IsRoot 0 := by
  rw [← drazinIndex_eq_zero_iff_isUnit, drazinIndex_eq_minpoly_rootMultiplicity_zero,
    rootMultiplicity_eq_zero_iff]
  have hne : minpoly K A ≠ 0 := minpoly.ne_zero (Matrix.isIntegral A)
  exact ⟨fun h hr ↦ hne (h hr), fun h hr ↦ absurd hr h⟩

/-- Over any field `K`, `A` is a unit iff `(minpoly K A).coeff 0 ≠ 0`. -/
theorem isUnit_iff_coeff_zero_minpoly_ne_zero (A : Matrix n n K) :
    IsUnit A ↔ (minpoly K A).coeff 0 ≠ 0 := by
  rw [isUnit_iff_not_isRoot_zero_minpoly, IsRoot.def, coeff_zero_eq_eval_zero]

/-- Factorization of `minpoly K A` at `drazinIndex A` over any field `K`. -/
theorem minpoly_eq_X_pow_mul_of_drazinIndex (A : Matrix n n K) :
    minpoly K A = X ^ drazinIndex A * (minpoly K A /ₘ X ^ drazinIndex A) := by
  rw [drazinIndex_eq_minpoly_rootMultiplicity_zero A]
  simpa only [C_0, sub_zero] using (pow_mul_divByMonic_rootMultiplicity_eq (minpoly K A) 0).symm

/-- Reconstructing `minpoly K A` from a minimal annihilator `A ^ k * aeval A g = 0` with
`g.eval 0 ≠ 0` and minimal degree. -/
theorem minpoly_eq_of_pow_mul_aeval_eq_zero {A : Matrix n n K} {g : K[X]}
    (hg_mon : g.Monic) (hg0 : g.eval 0 ≠ 0) {k : ℕ} (hk : A ^ k * aeval A g = 0)
    (hprev : k = 0 ∨ A ^ (k - 1) * aeval A g ≠ 0)
    (hmin : ∀ q : K[X], q ≠ 0 → A ^ k * aeval A q = 0 → g.degree ≤ q.degree) :
    minpoly K A = X ^ k * g := by
  have hd : drazinIndex A = k := by
    rcases k with _ | k
    · exact Nat.eq_zero_of_le_zero (drazinIndex_le_of_pow_mul_aeval_eq_zero hg0 hk)
    · refine drazinIndex_eq_succ_of_pow_mul_aeval_eq_zero hg0 hk ?_
      rcases hprev with h0 | hne
      · omega
      · simpa only [Nat.add_sub_cancel] using hne
  set h : K[X] := minpoly K A /ₘ X ^ k
  have hfac : minpoly K A = X ^ k * h := by
    simpa only [hd] using minpoly_eq_X_pow_mul_of_drazinIndex A
  have hdvd : X ^ k * h ∣ X ^ k * g := by
    rw [← hfac]; exact minpoly.dvd K A (by simpa only [map_mul, map_pow, aeval_X] using hk)
  have h_dvd_g : h ∣ g := (mul_dvd_mul_iff_left (pow_ne_zero k X_ne_zero)).mp hdvd
  have hh_ne : h ≠ 0 := fun h0 ↦
    minpoly.ne_zero (Matrix.isIntegral A) (by rw [hfac, h0, mul_zero])
  have hh_aeval : A ^ k * aeval A h = 0 := by
    have h0 := minpoly.aeval K A; rwa [hfac, map_mul, map_pow, aeval_X] at h0
  have hh_mon : h.Monic :=
    Monic.of_mul_monic_left (monic_X_pow k) (hfac ▸ minpoly.monic (Matrix.isIntegral A))
  rw [hfac, ← eq_of_monic_of_dvd_of_natDegree_le hh_mon hg_mon h_dvd_g
    (natDegree_le_natDegree (hmin h hh_ne hh_aeval))]

/-- Closed-form minimal-polynomial formula for `drazinInverse A` over any field `K`. -/
theorem drazinInverse_eq_of_minpoly (A : Matrix n n K) :
    let g := minpoly K A /ₘ X ^ drazinIndex A
    drazinInverse A =
      A ^ drazinIndex A * ((-(g.eval 0)⁻¹) • aeval A g.divX) ^ (drazinIndex A + 1) := by
  intro g
  have hg0 : g.eval 0 ≠ 0 := by
    dsimp only [g]; rw [drazinIndex_eq_minpoly_rootMultiplicity_zero A]
    simpa only [C_0, sub_zero] using eval_divByMonic_pow_rootMultiplicity_ne_zero
      (p := minpoly K A) 0 (minpoly.ne_zero (Matrix.isIntegral A))
  have hA : A ^ drazinIndex A * aeval A g = 0 := by
    have h0 := minpoly.aeval K A
    rwa [minpoly_eq_X_pow_mul_of_drazinIndex A, map_mul, map_pow, aeval_X] at h0
  exact drazinInverse_eq_of_pow_mul_aeval_eq_zero hg0 hA

end MinpolyDrazin

/-! ### 6. Rectangular Cline's formula, minimal-polynomial intertwining, and full-rank Cline -/

section RectangularClineSemiring

variable {m r R : Type*} [Semiring R] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

private lemma pow_mul_eq_mul_pow_rect (F : Matrix m r R) (G : Matrix r m R) (k : ℕ) :
    (F * G) ^ k * F = F * (G * F) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (F * G) ^ (k + 1) * F = ((F * G) ^ k * F) * (G * F) := by
          rw [pow_succ]; simp only [Matrix.mul_assoc]
      _ = F * (G * F) ^ (k + 1) := by rw [ih, Matrix.mul_assoc, ← pow_succ]

/-- **Rectangular Cline's formula at the index-`k` relation**: over any semiring `R`, if `y` is
an index-`k` Drazin inverse of `G * F`, then `F * y ^ 2 * G` is an index-`(k + 1)` Drazin inverse
of `F * G`. -/
theorem IsDrazinInverseOf.mul_swap_rect {F : Matrix m r R} {G : Matrix r m R} {y : Matrix r r R}
    {k : ℕ} (h : IsDrazinInverseOf (G * F) y k) :
    IsDrazinInverseOf (F * G) (F * y ^ 2 * G) (k + 1) := by
  have hleft : (F * G) * (F * y ^ 2 * G) = F * y * G := by
    calc (F * G) * (F * y ^ 2 * G) = F * (((G * F) * y) * y) * G := by
          rw [sq]; simp only [Matrix.mul_assoc]
      _ = F * (y * (G * F) * y) * G := by rw [h.1.eq]
      _ = F * y * G := by rw [h.2.1]
  have hright : (F * y ^ 2 * G) * (F * G) = F * y * G := by
    calc (F * y ^ 2 * G) * (F * G) = F * (y * (y * (G * F))) * G := by
          rw [sq]; simp only [Matrix.mul_assoc]
      _ = F * (y * ((G * F) * y)) * G := by rw [h.1.symm.eq]
      _ = F * (y * (G * F) * y) * G := by simp only [Matrix.mul_assoc]
      _ = F * y * G := by rw [h.2.1]
  refine isDrazinInverseOf_iff.mpr ⟨hleft.trans hright.symm, ?_, ?_⟩
  · calc (F * y ^ 2 * G) * (F * G) * (F * y ^ 2 * G)
        = (F * y * G) * (F * y ^ 2 * G) := by rw [hright]
      _ = F * ((y * (G * F) * y) * y) * G := by rw [sq]; simp only [Matrix.mul_assoc]
      _ = F * y ^ 2 * G := by rw [h.2.1, ← sq]
  · calc (F * G) ^ (k + 1) * (F * y ^ 2 * G) * (F * G)
        = ((F * G) ^ k * F * G) * (F * y * G) := by
          rw [Matrix.mul_assoc, hright, pow_succ]; simp only [Matrix.mul_assoc]
      _ = F * ((G * F) ^ (k + 1) * y) * G := by
          rw [pow_mul_eq_mul_pow_rect, pow_succ]; simp only [Matrix.mul_assoc]
      _ = F * (G * F) ^ k * G := by rw [h.pow_succ_mul_eq_pow le_rfl]
      _ = (F * G) ^ (k + 1) := by
          rw [← pow_mul_eq_mul_pow_rect, pow_succ]; simp only [Matrix.mul_assoc]

/-- Over any semiring `R` and rectangular `F : Matrix m r R`, `G : Matrix r m R`,
`IsDrazinInvertible (F * G) ↔ IsDrazinInvertible (G * F)`. -/
theorem isDrazinInvertible_mul_comm_rect (F : Matrix m r R) (G : Matrix r m R) :
    IsDrazinInvertible (F * G) ↔ IsDrazinInvertible (G * F) :=
  ⟨fun ⟨y, k, hy⟩ ↦ ⟨G * y ^ 2 * F, k + 1, IsDrazinInverseOf.mul_swap_rect hy⟩,
    fun ⟨y, k, hy⟩ ↦ ⟨F * y ^ 2 * G, k + 1, IsDrazinInverseOf.mul_swap_rect hy⟩⟩

/-- **Unconditional rectangular Cline formula**: over any semiring `R`,
`drazinInverse (F * G) = F * drazinInverse (G * F) ^ 2 * G`. -/
theorem drazinInverse_mul_rect (F : Matrix m r R) (G : Matrix r m R) :
    drazinInverse (F * G) = F * drazinInverse (G * F) ^ 2 * G := by
  by_cases h : IsDrazinInvertible (G * F)
  · exact (IsDrazinInverseOf.mul_swap_rect h.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · have h' : ¬ IsDrazinInvertible (F * G) := mt (isDrazinInvertible_mul_comm_rect F G).mp h
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible h',
      drazinInverse_eq_zero_of_not_isDrazinInvertible h, sq, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.zero_mul]

/-- Over any semiring `R`, if `IsDrazinInvertible (G * F)`, then
`drazinIndex (F * G) ≤ drazinIndex (G * F) + 1`. -/
theorem drazinIndex_mul_le_succ_rect {F : Matrix m r R} {G : Matrix r m R}
    (h : IsDrazinInvertible (G * F)) : drazinIndex (F * G) ≤ drazinIndex (G * F) + 1 := by
  rcases h.exists_isDrazinInverseOf_drazinIndex with ⟨y, hy⟩
  exact (IsDrazinInverseOf.mul_swap_rect hy).drazinIndex_le

/-- **Rectangular Cline index-gap inequality**: over any semiring `R`, if
`IsDrazinInvertible (F * G)`, then
`Int.natAbs ((drazinIndex (F * G) : ℤ) - drazinIndex (G * F)) ≤ 1`. -/
theorem intAbs_drazinIndex_mul_sub_le_one_rect {F : Matrix m r R} {G : Matrix r m R}
    (h : IsDrazinInvertible (F * G)) :
    Int.natAbs ((drazinIndex (F * G) : ℤ) - drazinIndex (G * F)) ≤ 1 := by
  have h1 := drazinIndex_mul_le_succ_rect ((isDrazinInvertible_mul_comm_rect F G).mp h)
  have h2 := drazinIndex_mul_le_succ_rect h
  omega

/-- **Split-factor group-invertibility criterion (rectangular Cline's theorem)** over any
semiring `R`: if `L * F = 1` and `G * R₀ = 1`, then `IsGroupInvertible (F * G) ↔ IsUnit (G * F)`. -/
theorem isGroupInvertible_mul_iff_isUnit_of_left_inv_of_right_inv_rect
    {F : Matrix m r R} {G : Matrix r m R} {L : Matrix r m R} {R₀ : Matrix m r R}
    (hL : L * F = 1) (hR : G * R₀ = 1) :
    IsGroupInvertible (F * G) ↔ IsUnit (G * F) := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · rcases isGroupInvertible_iff.mp h with ⟨X, hX⟩
    have hX1 : (F * G) ^ 2 * X = F * G := by
      simpa only [pow_one] using hX.pow_succ_mul_eq_pow le_rfl
    have hX2 : X * (F * G) ^ 2 = F * G := by
      simpa only [pow_one] using hX.mul_pow_succ_eq_pow le_rfl
    have hright : (G * F) * (G * X * R₀) = 1 := by
      calc (G * F) * (G * X * R₀) = (L * F) * (G * F) * (G * X * R₀) := by rw [hL, Matrix.one_mul]
        _ = L * ((F * G) ^ 2 * X) * R₀ := by rw [sq]; simp only [Matrix.mul_assoc]
        _ = (L * F) * (G * R₀) := by rw [hX1]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hL, hR, Matrix.one_mul]
    have hleft : (L * X * F) * (G * F) = 1 := by
      calc (L * X * F) * (G * F) = (L * X * F) * (G * F) * (G * R₀) := by rw [hR, Matrix.mul_one]
        _ = L * (X * (F * G) ^ 2) * R₀ := by rw [sq]; simp only [Matrix.mul_assoc]
        _ = (L * F) * (G * R₀) := by rw [hX2]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hL, hR, Matrix.one_mul]
    have hinv : L * X * F = G * X * R₀ := by
      calc L * X * F = (L * X * F) * ((G * F) * (G * X * R₀)) := by rw [hright, Matrix.mul_one]
        _ = G * X * R₀ := by rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]
    exact ⟨⟨G * F, L * X * F, by rw [hinv, hright], hleft⟩, rfl⟩
  · exact ⟨F * (↑u⁻¹ : Matrix r r R) ^ 2 * G,
      IsDrazinInverseOf.mul_swap_rect (hu ▸ u.isDrazinInverseOf_inv)⟩

end RectangularClineSemiring

section RectangularCommSemiring

open Polynomial

variable {m r R : Type*} [CommSemiring R] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

/-- **Rectangular polynomial intertwining**: over any commutative semiring `R`,
`aeval (F * G) (X * p) = F * aeval (G * F) p * G`. -/
theorem aeval_mul_X_mul_eq_mul_aeval_mul (F : Matrix m r R) (G : Matrix r m R) (p : R[X]) :
    aeval (F * G) (X * p) = F * aeval (G * F) p * G := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial k a =>
    calc aeval (F * G) (X * monomial k a)
        = (F * G) * (a • (F * G) ^ k) := by rw [map_mul, aeval_X, aeval_monomial, Algebra.smul_def]
      _ = a • ((F * G) ^ (k + 1)) := by rw [Matrix.mul_smul, ← pow_succ']
      _ = a • ((F * (G * F) ^ k) * G) := by
          rw [pow_succ, ← Matrix.mul_assoc ((F * G) ^ k), pow_mul_eq_mul_pow_rect]
      _ = F * (a • (G * F) ^ k) * G := by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = F * aeval (G * F) (monomial k a) * G := by rw [aeval_monomial, Algebra.smul_def]

end RectangularCommSemiring

section RectangularCommRing

variable {m r R : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

/-- Over any commutative ring `R`, if `IsUnit (G * F)`, then
`drazinInverse (F * G) = F * (G * F)⁻¹ ^ 2 * G`. -/
theorem IsUnit.drazinInverse_mul_eq {F : Matrix m r R} {G : Matrix r m R} (h : IsUnit (G * F)) :
    drazinInverse (F * G) = F * (G * F)⁻¹ ^ 2 * G := by
  have hu : (↑h.unit⁻¹ : Matrix r r R) = (G * F)⁻¹ := by rw [coe_units_inv h.unit, h.unit_spec]
  rw [drazinInverse_mul_rect, drazinInverse_of_isUnit h, hu]

end RectangularCommRing

section RectangularFieldCline

open Polynomial

variable {m r K : Type*} [Field K] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

private lemma dvd_of_dvd_X_pow_mul {g₁ g₂ : K[X]} (hg₁ : g₁.eval 0 ≠ 0) {k : ℕ}
    (hdvd : g₁ ∣ X ^ k * g₂) : g₁ ∣ g₂ := by
  induction k with
  | zero => simpa only [pow_zero, one_mul] using hdvd
  | succ k ih =>
    apply ih
    obtain ⟨q, hq⟩ := hdvd
    have hX : (X : K[X]) ∣ g₁ * q := ⟨X ^ k * g₂, by rw [← hq, pow_succ', mul_assoc]⟩
    rcases Polynomial.prime_X.dvd_or_dvd hX with hg | ⟨q', rfl⟩
    · exact absurd ((coeff_zero_eq_eval_zero g₁).symm.trans (Polynomial.X_dvd_iff.mp hg)) hg₁
    · refine ⟨q', mul_left_cancel₀ Polynomial.X_ne_zero ?_⟩
      calc X * (X ^ k * g₂) = X ^ (k + 1) * g₂ := by rw [← mul_assoc, ← pow_succ']
        _ = g₁ * (X * q') := hq
        _ = X * (g₁ * q') := by rw [mul_left_comm]

/-- Over any field `K`, `minpoly K (F * G) ∣ X * minpoly K (G * F)`. -/
theorem minpoly_mul_dvd_X_mul_minpoly (F : Matrix m r K) (G : Matrix r m K) :
    minpoly K (F * G) ∣ X * minpoly K (G * F) := by
  refine minpoly.dvd K (F * G) ?_
  rw [aeval_mul_X_mul_eq_mul_aeval_mul, minpoly.aeval, Matrix.mul_zero, Matrix.zero_mul]

/-- Over any field `K`, the zero-deflated minimal polynomials of `F * G` and `G * F` coincide:
`minpoly K (F * G) /ₘ X ^ drazinIndex (F * G) = minpoly K (G * F) /ₘ X ^ drazinIndex (G * F)`. -/
theorem divByMonic_minpoly_mul_eq (F : Matrix m r K) (G : Matrix r m K) :
    minpoly K (F * G) /ₘ X ^ drazinIndex (F * G) =
      minpoly K (G * F) /ₘ X ^ drazinIndex (G * F) := by
  set g₁ := minpoly K (F * G) /ₘ X ^ drazinIndex (F * G)
  set g₂ := minpoly K (G * F) /ₘ X ^ drazinIndex (G * F)
  have h1 : minpoly K (F * G) = X ^ drazinIndex (F * G) * g₁ :=
    minpoly_eq_X_pow_mul_of_drazinIndex (F * G)
  have h2 : minpoly K (G * F) = X ^ drazinIndex (G * F) * g₂ :=
    minpoly_eq_X_pow_mul_of_drazinIndex (G * F)
  have hg1_0 : g₁.eval 0 ≠ 0 := by
    dsimp only [g₁]; rw [drazinIndex_eq_minpoly_rootMultiplicity_zero]
    simpa only [C_0, sub_zero] using eval_divByMonic_pow_rootMultiplicity_ne_zero
      (p := minpoly K (F * G)) 0 (minpoly.ne_zero (Matrix.isIntegral (F * G)))
  have hg2_0 : g₂.eval 0 ≠ 0 := by
    dsimp only [g₂]; rw [drazinIndex_eq_minpoly_rootMultiplicity_zero]
    simpa only [C_0, sub_zero] using eval_divByMonic_pow_rootMultiplicity_ne_zero
      (p := minpoly K (G * F)) 0 (minpoly.ne_zero (Matrix.isIntegral (G * F)))
  have hg1_mon : g₁.Monic :=
    Monic.of_mul_monic_left (monic_X_pow _) (h1 ▸ minpoly.monic (Matrix.isIntegral (F * G)))
  have hg2_mon : g₂.Monic :=
    Monic.of_mul_monic_left (monic_X_pow _) (h2 ▸ minpoly.monic (Matrix.isIntegral (G * F)))
  have hdvd12 : g₁ ∣ g₂ := by
    have hdiv := (dvd_mul_left g₁ (X ^ drazinIndex (F * G))).trans
      (h1 ▸ minpoly_mul_dvd_X_mul_minpoly F G)
    exact dvd_of_dvd_X_pow_mul hg1_0 (k := drazinIndex (G * F) + 1)
      (by simpa only [h2, pow_succ', mul_assoc] using hdiv)
  have hdvd21 : g₂ ∣ g₁ := by
    have hdiv := (dvd_mul_left g₂ (X ^ drazinIndex (G * F))).trans
      (h2 ▸ minpoly_mul_dvd_X_mul_minpoly G F)
    exact dvd_of_dvd_X_pow_mul hg2_0 (k := drazinIndex (F * G) + 1)
      (by simpa only [h1, pow_succ', mul_assoc] using hdiv)
  exact eq_of_monic_of_associated hg1_mon hg2_mon (associated_of_dvd_dvd hdvd12 hdvd21)

/-- Over any field `K` and rectangular `F : Matrix m r K`, `G : Matrix r m K`,
`X ^ drazinIndex (G * F) * minpoly K (F * G) = X ^ drazinIndex (F * G) * minpoly K (G * F)`. -/
theorem X_pow_drazinIndex_mul_minpoly_eq (F : Matrix m r K) (G : Matrix r m K) :
    X ^ drazinIndex (G * F) * minpoly K (F * G) =
      X ^ drazinIndex (F * G) * minpoly K (G * F) := by
  conv_lhs => rw [minpoly_eq_X_pow_mul_of_drazinIndex (F * G), divByMonic_minpoly_mul_eq F G]
  conv_rhs => rw [minpoly_eq_X_pow_mul_of_drazinIndex (G * F)]
  ring

/-- **Full-rank Cline's theorem**: over any field `K`, if `F : Matrix m r K` and
`G : Matrix r m K` both have full rank `Fintype.card r`, then
`IsGroupInvertible (F * G) ↔ IsUnit (G * F)`. -/
theorem isGroupInvertible_mul_iff_isUnit_of_full_rank
    {F : Matrix m r K} {G : Matrix r m K}
    (hF : F.rank = Fintype.card r) (hG : G.rank = Fintype.card r) :
    IsGroupInvertible (F * G) ↔ IsUnit (G * F) := by
  obtain ⟨L, hL⟩ := exists_left_inv_of_rank_eq_card F hF
  obtain ⟨R₀, hR₀⟩ := exists_right_inv_of_rank_eq_card G hG
  exact isGroupInvertible_mul_iff_isUnit_of_left_inv_of_right_inv_rect hL hR₀

end RectangularFieldCline

end PaperLib.Matrix
