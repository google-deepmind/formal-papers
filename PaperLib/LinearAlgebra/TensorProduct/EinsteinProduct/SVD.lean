module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.TensorProduct.EinsteinProduct.Basic

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Singular Value Decomposition under the Einstein Tensor Product

This module develops the spectral theory of the Einstein singular value decomposition (Einstein SVD)
inside `namespace PaperLib.Matrix`, complementing
`PaperLib.LinearAlgebra.TensorProduct.EinsteinProduct.Basic`:

1. **Einstein outer products, orthogonal tensors, and Einstein rank**
   (`PaperLib.Matrix.einsteinOuter`, `PaperLib.Matrix.IsEinsteinOrthogonal`,
   `PaperLib.Matrix.einsteinRank`): rank-one tensor outer products, orthogonal Einstein tensors
   characterized via `Matrix.orthogonalGroup`, Frobenius isometry laws, and column-major flattening
   rank.
2. **Einstein SVD structure, existence, and multi-index diagonal cores**
   (`PaperLib.Matrix.EinsteinSVD`, `PaperLib.Matrix.exists_einsteinSVD`,
   `PaperLib.Matrix.canonicalEinsteinSVD`): full orthogonal Einstein SVD
   $\mathcal{A} = \mathcal{U} *_N \mathcal{S} *_M \mathcal{V}^T$, uniqueness of the nonincreasing
   singular values, and exact multi-index diagonal structure when $M = N$ with matching modes or
   $M < N$ with matching leading modes and positive trailing modes.
3. **Dyadic expansion, triplet equations, Parseval, and Eckart–Young–Mirsky**
   (`EinsteinSVD.trunc`, `EinsteinSVD.IsEinsteinSVD.eq_sum_smul_einsteinOuter`,
   `EinsteinSVD.IsEinsteinSVD.einsteinMulVec_rightVec`,
   `EinsteinSVD.IsEinsteinSVD.sq_einsteinFrobNorm_eq_sum_sq`,
   `EinsteinSVD.IsEinsteinSVD.einsteinFrobNorm_sub_trunc_le_of_einsteinRank_le`): dyadic sum
   $\sum_{k=1}^r s_k (\mathcal{U}_k \otimes \mathcal{V}_k)$, coupled singular triplet and normal
   equations, Parseval identity, and Frobenius-norm best rank-$k$ optimality.
4. **Inverse singular triplets** (`PaperLib.Matrix.einsteinRevPerm`, `EinsteinSVD.coreInv`,
   `EinsteinSVD.invSVD`): positive singular values, explicit factorization of $\mathcal{A}^{-1}$,
   and reversal of singular triplets for invertible square Einstein tensors.
5. **Non-vacuity and dimension-mismatch sharpness witnesses**: order-`(2, 2)` rank-2 SVD,
   matched order-`(2, 1)` SVD, and counterexamples separating $\min(\prod I_p, \prod J_q)$ from
   $\prod \min(I_k, J_k)$ under dimension mismatches.

## Main declarations

* `PaperLib.Matrix.einsteinOuter`, `PaperLib.Matrix.IsEinsteinOrthogonal`,
  `PaperLib.Matrix.einsteinRank`.
* `PaperLib.Matrix.EinsteinSVD`, `PaperLib.Matrix.EinsteinSVD.core`,
  `PaperLib.Matrix.EinsteinSVD.eval`, `PaperLib.Matrix.EinsteinSVD.leftVec`,
  `PaperLib.Matrix.EinsteinSVD.rightVec`, `PaperLib.Matrix.EinsteinSVD.trunc`,
  `PaperLib.Matrix.EinsteinSVD.IsEinsteinSVD`, `PaperLib.Matrix.exists_einsteinSVD`,
  `PaperLib.Matrix.canonicalEinsteinSVD`, `PaperLib.Matrix.isEinsteinSVD_canonicalEinsteinSVD`.
* `PaperLib.Matrix.EinsteinSVD.isEinsteinDiag_core_of_eq`,
  `PaperLib.Matrix.EinsteinSVD.isEinsteinDiag_core_of_matched_lt`,
  `PaperLib.Matrix.EinsteinSVD.IsEinsteinSVD.eq_sum_smul_einsteinOuter`,
  `PaperLib.Matrix.EinsteinSVD.IsEinsteinSVD.einsteinMulVec_rightVec`,
  `PaperLib.Matrix.EinsteinSVD.IsEinsteinSVD.einsteinMulVec_transpose_leftVec`,
  `PaperLib.Matrix.EinsteinSVD.IsEinsteinSVD.sq_einsteinFrobNorm_eq_sum_sq`,
  `PaperLib.Matrix.EinsteinSVD.IsEinsteinSVD.einsteinFrobNorm_sub_trunc_le_of_einsteinRank_le`.
* `PaperLib.Matrix.einsteinRevPerm`, `PaperLib.Matrix.EinsteinSVD.coreInv`,
  `PaperLib.Matrix.EinsteinSVD.invSVD`,
  `PaperLib.Matrix.EinsteinSVD.IsEinsteinSVD.invSVD_isEinsteinSVD`.
* `PaperLib.Matrix.exists_einsteinSVD_rank_two_fin_two`,
  `PaperLib.Matrix.exists_einsteinSVD_matched_order_two_one`,
  `PaperLib.Matrix.exists_einsteinRank_gt_prod_min_fin_two_three`.

## References

* Anas El Hachimi, Khalide Jbilou, Mustapha Hached, Ahmed Ratnani, *Tensor Golub Kahan based on
  Einstein product*, arXiv:2311.03109 (2023) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Outer Products, Orthogonal Einstein Tensors, and Einstein Rank -/

section OuterAndOrthogonal

section Outer
variable {R : Type*} [Mul R] {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- Tensor outer product `u ⊗ v` in `EinsteinTensor I J R` with entries `u i * v j`. -/
def einsteinOuter (u : MultiIdx I → R) (v : MultiIdx J → R) : EinsteinTensor I J R :=
  Matrix.vecMulVec u v

/-- Definitional expansion of `PaperLib.Matrix.einsteinOuter`. -/
theorem einsteinOuter_def (u : MultiIdx I → R) (v : MultiIdx J → R) :
    einsteinOuter u v = Matrix.vecMulVec u v := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.einsteinOuter`. -/
@[simp, grind =] theorem einsteinOuter_apply (u : MultiIdx I → R) (v : MultiIdx J → R)
    (i : MultiIdx I) (j : MultiIdx J) : einsteinOuter u v i j = u i * v j := by rfl

/-- Transpose reverses factors of `PaperLib.Matrix.einsteinOuter` over a commutative semiring. -/
@[simp, grind =] theorem einsteinTranspose_einsteinOuter {S : Type*} [CommSemiring S]
    (u : MultiIdx I → S) (v : MultiIdx J → S) :
    einsteinTranspose (einsteinOuter u v) = einsteinOuter v u := by
  ext j i
  simp [einsteinTranspose_apply, mul_comm]

/-- Column-major flattening carries `PaperLib.Matrix.einsteinOuter u v` to
`Matrix.vecMulVec (colMajorVecEquiv R I u) (colMajorVecEquiv R J v)`. -/
theorem einsteinMatrixEquiv_einsteinOuter {S : Type*} [Semiring S]
    (u : MultiIdx I → S) (v : MultiIdx J → S) :
    einsteinMatrixEquiv S I J (einsteinOuter u v) =
      Matrix.vecMulVec (colMajorVecEquiv S I u) (colMajorVecEquiv S J v) := by
  ext p q
  simp [einsteinMatrixEquiv_apply, colMajorVecEquiv_apply, Matrix.vecMulVec_apply]

/-- Action of `PaperLib.Matrix.einsteinOuter u v` on a real coordinate tensor `x`. -/
theorem einsteinMulVec_einsteinOuter (u : MultiIdx I → ℝ) (v : MultiIdx J → ℝ)
    (x : MultiIdx J → ℝ) :
    einsteinMulVec (einsteinOuter u v) x = frobeniusInner v x • u := by
  ext i
  simp only [einsteinMulVec_apply, einsteinOuter_apply, Pi.smul_apply, smul_eq_mul,
    frobeniusInner_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end Outer

section Orthogonal
variable {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- A square real Einstein tensor `U : EinsteinTensor I I ℝ` is *orthogonal* if
`Uᵀ *_N U = I_N` and `U *_N Uᵀ = I_N`. -/
def IsEinsteinOrthogonal (U : EinsteinTensor I I ℝ) : Prop :=
  einsteinMul (einsteinTranspose U) U = einsteinOne I ∧
    einsteinMul U (einsteinTranspose U) = einsteinOne I

/-- Definitional expansion of `PaperLib.Matrix.IsEinsteinOrthogonal`. -/
theorem isEinsteinOrthogonal_def (U : EinsteinTensor I I ℝ) :
    IsEinsteinOrthogonal U ↔
      einsteinMul (einsteinTranspose U) U = einsteinOne I ∧
        einsteinMul U (einsteinTranspose U) = einsteinOne I := Iff.rfl

/-- Characterization of `PaperLib.Matrix.IsEinsteinOrthogonal`. -/
theorem isEinsteinOrthogonal_iff {U : EinsteinTensor I I ℝ} :
    IsEinsteinOrthogonal U ↔
      einsteinMul (einsteinTranspose U) U = einsteinOne I ∧
        einsteinMul U (einsteinTranspose U) = einsteinOne I := Iff.rfl

/-- A square Einstein tensor `U` is orthogonal iff its column-major flattening lies in
`Matrix.orthogonalGroup (Fin (∏ k, I k)) ℝ`. -/
theorem isEinsteinOrthogonal_iff_einsteinMatrixEquiv (U : EinsteinTensor I I ℝ) :
    IsEinsteinOrthogonal U ↔
      einsteinMatrixEquiv ℝ I I U ∈ Matrix.orthogonalGroup (Fin (∏ k, I k)) ℝ := by
  rw [isEinsteinOrthogonal_def]
  have h1 : einsteinMul (einsteinTranspose U) U = einsteinOne I ↔
      (einsteinMatrixEquiv ℝ I I U)ᵀ * einsteinMatrixEquiv ℝ I I U = 1 := by
    rw [← (einsteinMatrixEquiv ℝ I I).injective.eq_iff, einsteinMatrixEquiv_einsteinMul,
      einsteinMatrixEquiv_einsteinTranspose, einsteinMatrixEquiv_einsteinOne]
  have h2 : einsteinMul U (einsteinTranspose U) = einsteinOne I ↔
      einsteinMatrixEquiv ℝ I I U * (einsteinMatrixEquiv ℝ I I U)ᵀ = 1 := by
    rw [← (einsteinMatrixEquiv ℝ I I).injective.eq_iff, einsteinMatrixEquiv_einsteinMul,
      einsteinMatrixEquiv_einsteinTranspose, einsteinMatrixEquiv_einsteinOne]
  rw [h1, h2]
  exact ⟨fun ⟨_, hu⟩ ↦ (Matrix.mem_orthogonalGroup_iff _ _).mpr hu,
    fun h ↦ ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mp h,
      (Matrix.mem_orthogonalGroup_iff _ _).mp h⟩⟩

/-- Left orthogonality `Uᵀ *_N U = I_N` suffices for `PaperLib.Matrix.IsEinsteinOrthogonal U`. -/
theorem isEinsteinOrthogonal_iff_transpose_mul_self (U : EinsteinTensor I I ℝ) :
    IsEinsteinOrthogonal U ↔ einsteinMul (einsteinTranspose U) U = einsteinOne I := by
  rw [isEinsteinOrthogonal_iff_einsteinMatrixEquiv, Matrix.mem_orthogonalGroup_iff']
  rw [← (einsteinMatrixEquiv ℝ I I).injective.eq_iff, einsteinMatrixEquiv_einsteinMul,
    einsteinMatrixEquiv_einsteinTranspose, einsteinMatrixEquiv_einsteinOne]

/-- The identity tensor `einsteinOne I` is orthogonal. -/
theorem isEinsteinOrthogonal_one (I : Fin N → ℕ) :
    IsEinsteinOrthogonal (einsteinOne (R := ℝ) I) := by
  simp [isEinsteinOrthogonal_iff]

/-- Transpose preserves `PaperLib.Matrix.IsEinsteinOrthogonal`. -/
theorem IsEinsteinOrthogonal.transpose {U : EinsteinTensor I I ℝ}
    (hU : IsEinsteinOrthogonal U) : IsEinsteinOrthogonal (einsteinTranspose U) := by
  rw [isEinsteinOrthogonal_iff, einsteinTranspose_einsteinTranspose]
  exact ⟨hU.2, hU.1⟩

/-- The Einstein product of orthogonal tensors is orthogonal. -/
theorem IsEinsteinOrthogonal.mul {U V : EinsteinTensor I I ℝ}
    (hU : IsEinsteinOrthogonal U) (hV : IsEinsteinOrthogonal V) :
    IsEinsteinOrthogonal (einsteinMul U V) := by
  rw [isEinsteinOrthogonal_iff_einsteinMatrixEquiv, einsteinMatrixEquiv_einsteinMul]
  exact Submonoid.mul_mem _ ((isEinsteinOrthogonal_iff_einsteinMatrixEquiv U).mp hU)
    ((isEinsteinOrthogonal_iff_einsteinMatrixEquiv V).mp hV)

/-- Every orthogonal Einstein tensor is invertible with inverse equal to its transpose. -/
theorem IsEinsteinOrthogonal.isEinsteinInvertible {U : EinsteinTensor I I ℝ}
    (hU : IsEinsteinOrthogonal U) : IsEinsteinInvertible U :=
  (isEinsteinInvertible_def U).mpr ⟨einsteinTranspose U, hU.2, hU.1⟩

/-- The inverse of an orthogonal Einstein tensor is its transpose. -/
theorem IsEinsteinOrthogonal.einsteinInv_eq_transpose {U : EinsteinTensor I I ℝ}
    (hU : IsEinsteinOrthogonal U) : einsteinInv U = einsteinTranspose U :=
  IsEinsteinInvertible.unique_inv hU.isEinsteinInvertible.einsteinMul_einsteinInv hU.1

/-- Left multiplication by an orthogonal tensor preserves `PaperLib.Matrix.einsteinFrobNorm`. -/
theorem IsEinsteinOrthogonal.einsteinFrobNorm_einsteinMul_left {U : EinsteinTensor I I ℝ}
    (hU : IsEinsteinOrthogonal U) (A : EinsteinTensor I J ℝ) :
    einsteinFrobNorm (einsteinMul U A) = einsteinFrobNorm A := by
  rw [einsteinFrobNorm_def, einsteinFrobNorm_def, einsteinInner_einsteinMul_left,
    ← einsteinMul_assoc, hU.1, einsteinOne_einsteinMul]

/-- Right multiplication by an orthogonal tensor preserves `PaperLib.Matrix.einsteinFrobNorm`. -/
theorem IsEinsteinOrthogonal.einsteinFrobNorm_einsteinMul_right {V : EinsteinTensor J J ℝ}
    (hV : IsEinsteinOrthogonal V) (A : EinsteinTensor I J ℝ) :
    einsteinFrobNorm (einsteinMul A V) = einsteinFrobNorm A := by
  rw [einsteinFrobNorm_def, einsteinFrobNorm_def, einsteinInner_einsteinMul_right,
    einsteinMul_assoc, hV.2, einsteinMul_einsteinOne]

/-- Tensor–vector action of an orthogonal tensor preserves `PaperLib.Matrix.frobeniusNorm`. -/
theorem IsEinsteinOrthogonal.frobeniusNorm_einsteinMulVec {U : EinsteinTensor I I ℝ}
    (hU : IsEinsteinOrthogonal U) (x : MultiIdx I → ℝ) :
    frobeniusNorm (einsteinMulVec U x) = frobeniusNorm x := by
  rw [frobeniusNorm_def, frobeniusNorm_def, frobeniusInner_einsteinMulVec_left,
    ← einsteinMulVec_einsteinMul, hU.1, einsteinMulVec_einsteinOne]

end Orthogonal

section Rank
variable {R : Type*} [CommSemiring R] [StrongRankCondition R]
  {N M K : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ} {P : Fin K → ℕ}

/-- The *Einstein rank* of `A : EinsteinTensor I J R`, defined as the matrix rank of its
column-major flattening `PaperLib.Matrix.einsteinMatrixEquiv R I J A`. -/
noncomputable def einsteinRank (A : EinsteinTensor I J R) : ℕ :=
  (einsteinMatrixEquiv R I J A).rank

omit [StrongRankCondition R] in
/-- Definitional expansion of `PaperLib.Matrix.einsteinRank`. -/
theorem einsteinRank_def (A : EinsteinTensor I J R) :
    einsteinRank A = (einsteinMatrixEquiv R I J A).rank := by rfl

@[simp, grind =] theorem einsteinRank_zero :
    einsteinRank (0 : EinsteinTensor I J R) = 0 := by
  simp [einsteinRank_def]

/-- The Einstein rank is bounded above by `min (∏ k, I k) (∏ k, J k)`. -/
theorem einsteinRank_le_min (A : EinsteinTensor I J R) :
    einsteinRank A ≤ min (∏ k, I k) (∏ k, J k) :=
  le_min
    ((Matrix.rank_le_card_height (einsteinMatrixEquiv R I J A)).trans (by simp))
    ((Matrix.rank_le_card_width (einsteinMatrixEquiv R I J A)).trans (by simp))

/-- Transpose preserves `PaperLib.Matrix.einsteinRank` over a field. -/
@[simp, grind =] theorem einsteinRank_transpose {F : Type*} [Field F]
    (A : EinsteinTensor I J F) :
    einsteinRank (einsteinTranspose A) = einsteinRank A := by
  rw [einsteinRank_def, einsteinRank_def, einsteinMatrixEquiv_einsteinTranspose,
    Matrix.rank_transpose]

/-- Every rank-one outer product `PaperLib.Matrix.einsteinOuter u v` has Einstein rank
at most `1`. -/
theorem einsteinRank_einsteinOuter_le_one (u : MultiIdx I → R) (v : MultiIdx J → R) :
    einsteinRank (einsteinOuter u v) ≤ 1 := by
  rw [einsteinRank_def, einsteinMatrixEquiv_einsteinOuter]
  exact Matrix.rank_vecMulVec_le _ _

/-- Any sum of `k` scaled outer products `∑ t : Fin k, c t • einsteinOuter (u t) (v t)` has
Einstein rank at most `k`. -/
theorem einsteinRank_sum_smul_einsteinOuter_le {k : ℕ} (c : Fin k → R)
    (u : Fin k → MultiIdx I → R) (v : Fin k → MultiIdx J → R) :
    einsteinRank (∑ t : Fin k, c t • einsteinOuter (u t) (v t)) ≤ k := by
  rw [einsteinRank_def, map_sum]
  simp_rw [map_smul, einsteinMatrixEquiv_einsteinOuter]
  exact rank_sum_smul_vecMulVec_le c _ _

/-- Left submultiplicativity of `PaperLib.Matrix.einsteinRank`. -/
theorem einsteinRank_einsteinMul_le_left (A : EinsteinTensor I P R) (B : EinsteinTensor P J R) :
    einsteinRank (einsteinMul A B) ≤ einsteinRank A := by
  rw [einsteinRank_def, einsteinRank_def, einsteinMatrixEquiv_einsteinMul]
  exact Matrix.rank_mul_le_left _ _

/-- Right submultiplicativity of `PaperLib.Matrix.einsteinRank`. -/
theorem einsteinRank_einsteinMul_le_right (A : EinsteinTensor I P R) (B : EinsteinTensor P J R) :
    einsteinRank (einsteinMul A B) ≤ einsteinRank B := by
  rw [einsteinRank_def, einsteinRank_def, einsteinMatrixEquiv_einsteinMul]
  exact Matrix.rank_mul_le_right _ _

/-- Two-sided invertible Einstein multiplication preserves `PaperLib.Matrix.einsteinRank`. -/
theorem einsteinRank_einsteinMul_of_isEinsteinInvertible_left {U : EinsteinTensor I I R}
    (hU : IsEinsteinInvertible U) (A : EinsteinTensor I J R) :
    einsteinRank (einsteinMul U A) = einsteinRank A := by
  rcases (isEinsteinInvertible_def U).mp hU with ⟨X, -, hXU⟩
  refine le_antisymm (einsteinRank_einsteinMul_le_right U A) ?_
  calc einsteinRank A = einsteinRank (einsteinMul (einsteinMul X U) A) := by
        rw [hXU, einsteinOne_einsteinMul]
    _ = einsteinRank (einsteinMul X (einsteinMul U A)) := by rw [einsteinMul_assoc]
    _ ≤ einsteinRank (einsteinMul U A) := einsteinRank_einsteinMul_le_right X _

/-- Right invertible Einstein multiplication preserves `PaperLib.Matrix.einsteinRank` over a
field. -/
theorem einsteinRank_einsteinMul_of_isEinsteinInvertible_right {F : Type*} [Field F]
    {V : EinsteinTensor J J F} (hV : IsEinsteinInvertible V) (A : EinsteinTensor I J F) :
    einsteinRank (einsteinMul A V) = einsteinRank A := by
  rw [← einsteinRank_transpose, ← einsteinRank_transpose A, einsteinTranspose_einsteinMul]
  rcases (isEinsteinInvertible_def V).mp hV with ⟨Y, hVY, hYV⟩
  have hVt : IsEinsteinInvertible (einsteinTranspose V) :=
    (isEinsteinInvertible_def _).mpr ⟨einsteinTranspose Y,
      by rw [← einsteinTranspose_einsteinMul, hYV, einsteinTranspose_einsteinOne],
      by rw [← einsteinTranspose_einsteinMul, hVY, einsteinTranspose_einsteinOne]⟩
  exact einsteinRank_einsteinMul_of_isEinsteinInvertible_left hVt (einsteinTranspose A)

end Rank

end OuterAndOrthogonal

/-! ### 2. Einstein SVD Structure, Existence, and Multi-Index Diagonal Cores -/

section EinsteinSVDDefs

/-- An Einstein singular value decomposition of a tensor `EinsteinTensor I J ℝ`, storing
left and right square orthogonal tensor candidates `U : EinsteinTensor I I ℝ` and
`V : EinsteinTensor J J ℝ` together with `min (∏ p, I p) (∏ q, J q)` singular values `s`. -/
@[ext]
structure EinsteinSVD {N M : ℕ} (I : Fin N → ℕ) (J : Fin M → ℕ) where
  /-- Left orthogonal tensor candidate of shape `I × I`. -/
  U : EinsteinTensor I I ℝ
  /-- Vector of `min (∏ p, I p) (∏ q, J q)` singular values. -/
  s : Fin (min (∏ p, I p) (∏ q, J q)) → ℝ
  /-- Right orthogonal tensor candidate of shape `J × J`. -/
  V : EinsteinTensor J J ℝ

namespace EinsteinSVD

section CoreAndEval
variable {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- Bridge converting an `EinsteinSVD I J` to a flattened `PaperLib.Matrix.FullSVD`. -/
def toFullSVD (D : EinsteinSVD I J) : FullSVD (∏ p, I p) (∏ q, J q) :=
  ⟨einsteinMatrixEquiv ℝ I I D.U, D.s, einsteinMatrixEquiv ℝ J J D.V⟩

/-- Definitional expansion of `EinsteinSVD.toFullSVD`. -/
theorem toFullSVD_def (D : EinsteinSVD I J) :
    D.toFullSVD = ⟨einsteinMatrixEquiv ℝ I I D.U, D.s, einsteinMatrixEquiv ℝ J J D.V⟩ := by rfl

@[simp, grind =] theorem toFullSVD_U (D : EinsteinSVD I J) :
    D.toFullSVD.U = einsteinMatrixEquiv ℝ I I D.U := by rfl

@[simp, grind =] theorem toFullSVD_s (D : EinsteinSVD I J) : D.toFullSVD.s = D.s := by rfl

@[simp, grind =] theorem toFullSVD_V (D : EinsteinSVD I J) :
    D.toFullSVD.V = einsteinMatrixEquiv ℝ J J D.V := by rfl

/-- Bridge lifting a flattened `PaperLib.Matrix.FullSVD` back to an `EinsteinSVD I J`. -/
def ofFullSVD (F : FullSVD (∏ p, I p) (∏ q, J q)) : EinsteinSVD I J :=
  ⟨(einsteinMatrixEquiv ℝ I I).symm F.U, F.s, (einsteinMatrixEquiv ℝ J J).symm F.V⟩

/-- Definitional expansion of `EinsteinSVD.ofFullSVD`. -/
theorem ofFullSVD_def (F : FullSVD (∏ p, I p) (∏ q, J q)) :
    ofFullSVD F =
      ⟨(einsteinMatrixEquiv ℝ I I).symm F.U, F.s, (einsteinMatrixEquiv ℝ J J).symm F.V⟩ := by rfl

@[simp, grind =] theorem toFullSVD_ofFullSVD (F : FullSVD (∏ p, I p) (∏ q, J q)) :
    (ofFullSVD (I := I) (J := J) F).toFullSVD = F := by
  ext i j <;> simp [toFullSVD_def, ofFullSVD_def]

@[simp, grind =] theorem ofFullSVD_toFullSVD (D : EinsteinSVD I J) :
    ofFullSVD D.toFullSVD = D := by
  ext i j <;> simp [toFullSVD_def, ofFullSVD_def]

/-- The core tensor `S : EinsteinTensor I J ℝ` placing `D.s` along the flattening diagonal
`colMajorEquiv I i = colMajorEquiv J j`. -/
def core (D : EinsteinSVD I J) : EinsteinTensor I J ℝ :=
  Matrix.of fun i j ↦
    if h : (colMajorEquiv I i : ℕ) = (colMajorEquiv J j : ℕ) then
      D.s ⟨(colMajorEquiv I i : ℕ),
        Nat.lt_min.2 ⟨(colMajorEquiv I i).isLt, h ▸ (colMajorEquiv J j).isLt⟩⟩
    else 0

/-- Definitional expansion of `EinsteinSVD.core`. -/
theorem core_def (D : EinsteinSVD I J) :
    D.core = Matrix.of fun i j ↦
      if h : (colMajorEquiv I i : ℕ) = (colMajorEquiv J j : ℕ) then
        D.s ⟨(colMajorEquiv I i : ℕ),
          Nat.lt_min.2 ⟨(colMajorEquiv I i).isLt, h ▸ (colMajorEquiv J j).isLt⟩⟩
      else 0 := by rfl

/-- Entrywise evaluation of `EinsteinSVD.core`. -/
@[simp, grind =] theorem core_apply (D : EinsteinSVD I J) (i : MultiIdx I) (j : MultiIdx J) :
    D.core i j =
      if h : (colMajorEquiv I i : ℕ) = (colMajorEquiv J j : ℕ) then
        D.s ⟨(colMajorEquiv I i : ℕ),
          Nat.lt_min.2 ⟨(colMajorEquiv I i).isLt, h ▸ (colMajorEquiv J j).isLt⟩⟩
      else 0 := by rfl

/-- Column-major flattening of `D.core` equals `D.toFullSVD.sigmaMatrix`. -/
@[simp, grind =] theorem einsteinMatrixEquiv_core (D : EinsteinSVD I J) :
    einsteinMatrixEquiv ℝ I J D.core = D.toFullSVD.sigmaMatrix := by
  ext p q
  simp only [einsteinMatrixEquiv_apply, core_apply, FullSVD.sigmaMatrix_apply, toFullSVD_s]
  simp only [Equiv.apply_symm_apply]

/-- Reconstructed tensor `D.U *_N D.core *_M D.Vᵀ` of an Einstein SVD. -/
def eval (D : EinsteinSVD I J) : EinsteinTensor I J ℝ :=
  einsteinMul (einsteinMul D.U D.core) (einsteinTranspose D.V)

/-- Definitional expansion of `EinsteinSVD.eval`. -/
theorem eval_def (D : EinsteinSVD I J) :
    D.eval = einsteinMul (einsteinMul D.U D.core) (einsteinTranspose D.V) := by rfl

/-- Column-major flattening of `D.eval` equals `D.toFullSVD.eval`. -/
@[simp, grind =] theorem einsteinMatrixEquiv_eval (D : EinsteinSVD I J) :
    einsteinMatrixEquiv ℝ I J D.eval = D.toFullSVD.eval := by
  rw [eval_def, einsteinMatrixEquiv_einsteinMul, einsteinMatrixEquiv_einsteinMul,
    einsteinMatrixEquiv_core, einsteinMatrixEquiv_einsteinTranspose, FullSVD.eval_def,
    toFullSVD_U, toFullSVD_V]

/-- The `k`-th left singular tensor `U_k : MultiIdx I → ℝ` extracted as slice
`(colMajorEquiv I).symm k` of `D.U`. -/
def leftVec (D : EinsteinSVD I J) (k : Fin (min (∏ p, I p) (∏ q, J q))) : MultiIdx I → ℝ :=
  fun i ↦ D.U i ((colMajorEquiv I).symm (Fin.castLE (min_le_left _ _) k))

/-- Definitional expansion of `EinsteinSVD.leftVec`. -/
theorem leftVec_def (D : EinsteinSVD I J) (k : Fin (min (∏ p, I p) (∏ q, J q))) :
    D.leftVec k = fun i ↦ D.U i ((colMajorEquiv I).symm (Fin.castLE (min_le_left _ _) k)) := by rfl

@[simp, grind =] theorem leftVec_apply (D : EinsteinSVD I J)
    (k : Fin (min (∏ p, I p) (∏ q, J q))) (i : MultiIdx I) :
    D.leftVec k i = D.U i ((colMajorEquiv I).symm (Fin.castLE (min_le_left _ _) k)) := by rfl

/-- The `k`-th right singular tensor `V_k : MultiIdx J → ℝ` extracted as slice
`(colMajorEquiv J).symm k` of `D.V`. -/
def rightVec (D : EinsteinSVD I J) (k : Fin (min (∏ p, I p) (∏ q, J q))) : MultiIdx J → ℝ :=
  fun j ↦ D.V j ((colMajorEquiv J).symm (Fin.castLE (min_le_right _ _) k))

/-- Definitional expansion of `EinsteinSVD.rightVec`. -/
theorem rightVec_def (D : EinsteinSVD I J) (k : Fin (min (∏ p, I p) (∏ q, J q))) :
    D.rightVec k = fun j ↦ D.V j ((colMajorEquiv J).symm (Fin.castLE (min_le_right _ _) k)) := by
  rfl

@[simp, grind =] theorem rightVec_apply (D : EinsteinSVD I J)
    (k : Fin (min (∏ p, I p) (∏ q, J q))) (j : MultiIdx J) :
    D.rightVec k j = D.V j ((colMajorEquiv J).symm (Fin.castLE (min_le_right _ _) k)) := by rfl

/-- Column-major vectorization of `D.leftVec k` is the `k`-th column of `D.toFullSVD.toThin.U`. -/
theorem colMajorVecEquiv_leftVec (D : EinsteinSVD I J) (k : Fin (min (∏ p, I p) (∏ q, J q))) :
    colMajorVecEquiv ℝ I (D.leftVec k) = fun p ↦ D.toFullSVD.toThin.U p k := by
  ext p
  simp [colMajorVecEquiv_apply, leftVec_apply, FullSVD.toThin_U, toFullSVD_U,
    einsteinMatrixEquiv_apply]

/-- Column-major vectorization of `D.rightVec k` is the `k`-th column of `D.toFullSVD.toThin.V`. -/
theorem colMajorVecEquiv_rightVec (D : EinsteinSVD I J) (k : Fin (min (∏ p, I p) (∏ q, J q))) :
    colMajorVecEquiv ℝ J (D.rightVec k) = fun q ↦ D.toFullSVD.toThin.V q k := by
  ext q
  simp [colMajorVecEquiv_apply, rightVec_apply, FullSVD.toThin_V, toFullSVD_V,
    einsteinMatrixEquiv_apply]

/-- Rank-`k` dyadic truncation `∑_{j < k} s_j (U_j ⊗ V_j)` of an Einstein SVD. -/
def trunc (D : EinsteinSVD I J) (k : ℕ) : EinsteinTensor I J ℝ :=
  ∑ j : Fin (min (∏ p, I p) (∏ q, J q)),
    if (j : ℕ) < k then D.s j • einsteinOuter (D.leftVec j) (D.rightVec j) else 0

/-- Definitional expansion of `EinsteinSVD.trunc`. -/
theorem trunc_def (D : EinsteinSVD I J) (k : ℕ) :
    D.trunc k = ∑ j : Fin (min (∏ p, I p) (∏ q, J q)),
      if (j : ℕ) < k then D.s j • einsteinOuter (D.leftVec j) (D.rightVec j) else 0 := by rfl

@[simp, grind =] theorem trunc_zero (D : EinsteinSVD I J) : D.trunc 0 = 0 := by
  simp [trunc_def]

/-- Predicate asserting that `D : EinsteinSVD I J` is a valid full ordered Einstein SVD of
`A : EinsteinTensor I J ℝ`. -/
def IsEinsteinSVD (D : EinsteinSVD I J) (A : EinsteinTensor I J ℝ) : Prop :=
  IsEinsteinOrthogonal D.U ∧ IsEinsteinOrthogonal D.V ∧
    (∀ k, 0 ≤ D.s k) ∧ Antitone D.s ∧ A = D.eval

/-- Definitional expansion of `EinsteinSVD.IsEinsteinSVD`. -/
theorem isEinsteinSVD_def (D : EinsteinSVD I J) (A : EinsteinTensor I J ℝ) :
    D.IsEinsteinSVD A ↔
      IsEinsteinOrthogonal D.U ∧ IsEinsteinOrthogonal D.V ∧
        (∀ k, 0 ≤ D.s k) ∧ Antitone D.s ∧ A = D.eval := Iff.rfl

/-- `D.IsEinsteinSVD A` is equivalent to `D.toFullSVD.IsFullSVD (einsteinMatrixEquiv ℝ I J A)`. -/
theorem isEinsteinSVD_iff_isFullSVD (D : EinsteinSVD I J) (A : EinsteinTensor I J ℝ) :
    D.IsEinsteinSVD A ↔ D.toFullSVD.IsFullSVD (einsteinMatrixEquiv ℝ I J A) := by
  rw [isEinsteinSVD_def, FullSVD.isFullSVD_def, toFullSVD_U, toFullSVD_V, toFullSVD_s,
    isEinsteinOrthogonal_iff_einsteinMatrixEquiv, isEinsteinOrthogonal_iff_einsteinMatrixEquiv,
    ← einsteinMatrixEquiv_eval, (einsteinMatrixEquiv ℝ I J).injective.eq_iff]

end CoreAndEval

end EinsteinSVD

end EinsteinSVDDefs

/-! ### 3. Existence, Uniqueness, and Matched-Dimension Diagonal Cores -/

section ExistenceAndDiagonal

section Existence
variable {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- Every real Einstein tensor `A : EinsteinTensor I J ℝ` admits a full ordered Einstein SVD. -/
theorem exists_einsteinSVD (A : EinsteinTensor I J ℝ) :
    ∃ D : EinsteinSVD I J, D.IsEinsteinSVD A := by
  obtain ⟨F, hF⟩ := exists_fullSVD (einsteinMatrixEquiv ℝ I J A)
  refine ⟨EinsteinSVD.ofFullSVD F, ?_⟩
  rwa [EinsteinSVD.isEinsteinSVD_iff_isFullSVD, EinsteinSVD.toFullSVD_ofFullSVD]

/-- Canonical choice of full ordered Einstein SVD for `A : EinsteinTensor I J ℝ`. -/
noncomputable def canonicalEinsteinSVD (A : EinsteinTensor I J ℝ) : EinsteinSVD I J :=
  (exists_einsteinSVD A).choose

/-- `canonicalEinsteinSVD A` is a valid Einstein SVD of `A`. -/
theorem isEinsteinSVD_canonicalEinsteinSVD (A : EinsteinTensor I J ℝ) :
    (canonicalEinsteinSVD A).IsEinsteinSVD A :=
  (exists_einsteinSVD A).choose_spec

namespace EinsteinSVD.IsEinsteinSVD

/-- The singular values of any ordered Einstein SVD of `A` coincide with the singular values of
the Euclidean linear map induced by the column-major flattening `einsteinMatrixEquiv ℝ I J A`. -/
theorem s_eq_singularValues_einsteinMatrixEquiv {D : EinsteinSVD I J}
    {A : EinsteinTensor I J ℝ} (h : D.IsEinsteinSVD A)
    (k : Fin (min (∏ p, I p) (∏ q, J q))) :
    D.s k = (toEuclideanLin (einsteinMatrixEquiv ℝ I J A)).singularValues k :=
  ((EinsteinSVD.isEinsteinSVD_iff_isFullSVD D A).mp h).singularValues_eq k

/-- Uniqueness of the ordered singular-value vector across all Einstein SVDs of `A`. -/
theorem s_unique {D₁ D₂ : EinsteinSVD I J} {A : EinsteinTensor I J ℝ}
    (h₁ : D₁.IsEinsteinSVD A) (h₂ : D₂.IsEinsteinSVD A) : D₁.s = D₂.s := by
  funext k
  rw [h₁.s_eq_singularValues_einsteinMatrixEquiv k, h₂.s_eq_singularValues_einsteinMatrixEquiv k]

/-- The number of strictly positive singular values in an Einstein SVD equals `einsteinRank A`. -/
theorem card_pos_eq_einsteinRank {D : EinsteinSVD I J} {A : EinsteinTensor I J ℝ}
    (h : D.IsEinsteinSVD A) :
    (Finset.univ.filter fun k ↦ 0 < D.s k).card = einsteinRank A := by
  rw [einsteinRank_def]
  exact (((EinsteinSVD.isEinsteinSVD_iff_isFullSVD D A).mp h).toOrderedThinSVD).card_pos_eq_rank

end EinsteinSVD.IsEinsteinSVD

end Existence

section MatchedDiagonal

/-- Exact core-entry formula when `J = I`: `D.core i j = D.s (colMajorEquiv I i)` if `i = j`
and `0` otherwise. -/
theorem EinsteinSVD.core_apply_of_eq {N : ℕ} {I : Fin N → ℕ}
    (D : EinsteinSVD I I) (i j : MultiIdx I) :
    D.core i j =
      if i = j then
        D.s (Fin.cast (min_self (∏ p, I p)).symm (colMajorEquiv I i))
      else 0 := by
  rw [EinsteinSVD.core_apply]
  have hiff : (colMajorEquiv I i : ℕ) = (colMajorEquiv I j : ℕ) ↔ i = j :=
    ⟨fun h ↦ (colMajorEquiv I).injective (Fin.ext h), fun h ↦ h ▸ rfl⟩
  by_cases hij : i = j
  · subst hij
    rw [dite_eq_left rfl, ite_eq_left rfl]
    congr 1
  · have hne : (colMajorEquiv I i : ℕ) ≠ (colMajorEquiv I j : ℕ) := mt hiff.mp hij
    rw [dite_eq_right hne, ite_eq_right hij]

/-- When `J = I`, `D.core` is diagonal in the multi-index sense of
`PaperLib.Matrix.IsEinsteinDiag`. -/
theorem EinsteinSVD.isEinsteinDiag_core_of_eq {N : ℕ} {I : Fin N → ℕ}
    (D : EinsteinSVD I I) : IsEinsteinDiag D.core :=
  isEinsteinDiag_iff_eq_zero_of_ne.mpr fun i j hij ↦ by
    rw [D.core_apply_of_eq]; simp [hij]

/-- Alias for `EinsteinSVD.isEinsteinDiag_core_of_eq`. -/
theorem EinsteinSVD.IsEinsteinSVD.isEinsteinDiag_core_of_eq {N : ℕ} {I : Fin N → ℕ}
    (D : EinsteinSVD I I) : IsEinsteinDiag D.core :=
  D.isEinsteinDiag_core_of_eq

/-- Under matched leading dimensions `I k = J k` (`k < M`) and positive trailing dimensions
`0 < I k` (`M ≤ k`), zero-padding trailing modes (`i k = 0` for `M ≤ k`) preserves the
column-major linear index: `colMajorEquiv I i = colMajorEquiv J j`. -/
theorem val_colMajorEquiv_matched_leading {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (hMN : M < N) (hIJ : ∀ k : Fin M, I (Fin.castLE hMN.le k) = J k)
    (i : MultiIdx I) (j : MultiIdx J)
    (hhead : ∀ k : Fin M, (i (Fin.castLE hMN.le k) : ℕ) = (j k : ℕ))
    (htail : ∀ k : Fin N, M ≤ k.val → (i k : ℕ) = 0) :
    (colMajorEquiv I i : ℕ) = (colMajorEquiv J j : ℕ) := by
  rw [val_colMajorEquiv, val_colMajorEquiv]
  have hsplit :
      (∑ k : Fin N, (i k : ℕ) * ∏ r : Fin k, I (Fin.castLE k.is_lt.le r)) =
        ∑ k : Fin M,
          (i (Fin.castLE hMN.le k) : ℕ) *
            ∏ r : Fin (Fin.castLE hMN.le k),
              I (Fin.castLE (Fin.castLE hMN.le k).is_lt.le r) := by
    let emb : Fin M ↪ Fin N := Fin.castLEEmb hMN.le
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]; rfl
    · intro k _ hk
      have hge : M ≤ k.val := by
        by_contra hlt
        exact hk (Finset.mem_map.mpr ⟨⟨k.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext
            rfl⟩)
      rw [htail k hge, zero_mul]
  rw [hsplit]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hhead k]
  congr 1
  refine Fintype.prod_equiv (finCongr rfl) _ _ fun r ↦ ?_
  have hr : r.val < M := lt_of_lt_of_le r.isLt (le_of_lt k.isLt)
  change I (Fin.castLE (Fin.castLE hMN.le k).is_lt.le (finCongr rfl |>.symm r)) = _
  rw [show (Fin.castLE (Fin.castLE hMN.le k).is_lt.le ((finCongr rfl).symm r) : Fin N) =
      Fin.castLE hMN.le ⟨r.val, hr⟩ from Fin.ext rfl, hIJ ⟨r.val, hr⟩]
  rfl

/-- Product bound `∏ q, J q ≤ ∏ p, I p` under matched leading dimensions `I k = J k` (`k < M`)
and positive trailing dimensions `0 < I k` (`M ≤ k`). -/
theorem prod_le_prod_of_matched {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (hMN : M < N) (hIJ : ∀ k : Fin M, I (Fin.castLE hMN.le k) = J k)
    (hpos : ∀ k : Fin N, M ≤ k.val → 0 < I k) :
    ∏ q, J q ≤ ∏ p, I p := by
  let emb : Fin M ↪ Fin N := Fin.castLEEmb hMN.le
  calc ∏ q : Fin M, J q
      = ∏ q : Fin M, I (emb q) := Finset.prod_congr rfl fun q _ ↦ (hIJ q).symm
    _ = ∏ p ∈ Finset.univ.map emb, I p := (Finset.prod_map Finset.univ emb I).symm
    _ ≤ (∏ p ∈ Finset.univ.map emb, I p) *
          ∏ p ∈ Finset.univ \ Finset.univ.map emb, I p := by
        refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp ↦ ?_)
        have hp' : M ≤ p.val := by
          by_contra hlt
          exact (Finset.mem_sdiff.mp hp).2
            (Finset.mem_map.mpr ⟨⟨p.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        exact hpos p hp'
    _ = ∏ p : Fin N, I p := by
        rw [mul_comm]
        exact Finset.prod_sdiff (Finset.subset_univ (Finset.univ.map emb))

/-- Exact multi-index core formula when `M < N`, leading dimensions match (`I k = J k` for
`k < M`), and trailing dimensions are positive (`0 < I k` for `M ≤ k`). -/
theorem EinsteinSVD.core_apply_of_matched_lt {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (hMN : M < N) (hIJ : ∀ k : Fin M, I (Fin.castLE hMN.le k) = J k)
    (hpos : ∀ k : Fin N, M ≤ k.val → 0 < I k)
    (D : EinsteinSVD I J) (i : MultiIdx I) (j : MultiIdx J) :
    D.core i j =
      if (∀ k : Fin M, (i (Fin.castLE hMN.le k) : ℕ) = (j k : ℕ)) ∧
          (∀ k : Fin N, M ≤ k.val → (i k : ℕ) = 0) then
        D.s (Fin.cast (min_eq_right (prod_le_prod_of_matched hMN hIJ hpos)).symm
          (colMajorEquiv J j))
      else 0 := by
  let i₀ : MultiIdx I := fun k ↦
    if hk : k.val < M then Fin.cast (hIJ ⟨k.val, hk⟩).symm (j ⟨k.val, hk⟩)
    else ⟨0, hpos k (Nat.le_of_not_lt hk)⟩
  have hi₀_head : ∀ k : Fin M, (i₀ (Fin.castLE hMN.le k) : ℕ) = (j k : ℕ) := fun k ↦ by
    simp [i₀, k.isLt]
  have hi₀_tail : ∀ k : Fin N, M ≤ k.val → (i₀ k : ℕ) = 0 := fun k hk ↦ by
    simp [i₀, Nat.not_lt.mpr hk]
  have hcol₀ : (colMajorEquiv I i₀ : ℕ) = (colMajorEquiv J j : ℕ) :=
    val_colMajorEquiv_matched_leading hMN hIJ i₀ j hi₀_head hi₀_tail
  have hiff : (colMajorEquiv I i : ℕ) = (colMajorEquiv J j : ℕ) ↔
      (∀ k : Fin M, (i (Fin.castLE hMN.le k) : ℕ) = (j k : ℕ)) ∧
        (∀ k : Fin N, M ≤ k.val → (i k : ℕ) = 0) := by
    constructor
    · intro h
      have hi : i = i₀ := (colMajorEquiv I).injective (Fin.ext (h.trans hcol₀.symm))
      subst hi; exact ⟨hi₀_head, hi₀_tail⟩
    · rintro ⟨hhead, htail⟩
      exact val_colMajorEquiv_matched_leading hMN hIJ i j hhead htail
  rw [EinsteinSVD.core_apply]
  by_cases hcond : (∀ k : Fin M, (i (Fin.castLE hMN.le k) : ℕ) = (j k : ℕ)) ∧
      (∀ k : Fin N, M ≤ k.val → (i k : ℕ) = 0)
  · have heq := hiff.mpr hcond
    rw [dite_eq_left heq, ite_eq_left hcond]
    congr 1; exact Fin.ext heq
  · have hne : (colMajorEquiv I i : ℕ) ≠ (colMajorEquiv J j : ℕ) := mt hiff.mp hcond
    rw [dite_eq_right hne, ite_eq_right hcond]

/-- Under matched leading dimensions (`I k = J k` for `k < M`) and positive trailing dimensions
(`0 < I k` for `M ≤ k`), `D.core` is diagonal in the sense of `PaperLib.Matrix.IsEinsteinDiag`. -/
theorem EinsteinSVD.isEinsteinDiag_core_of_matched_lt {N M : ℕ} {I : Fin N → ℕ}
    {J : Fin M → ℕ} (hMN : M < N) (hIJ : ∀ k : Fin M, I (Fin.castLE hMN.le k) = J k)
    (hpos : ∀ k : Fin N, M ≤ k.val → 0 < I k) (D : EinsteinSVD I J) :
    IsEinsteinDiag D.core := by
  rw [isEinsteinDiag_iff]
  intro i j ⟨k, hk⟩
  rw [D.core_apply_of_matched_lt hMN hIJ hpos]
  have hkM : k.val < M := lt_of_lt_of_le k.isLt (min_le_right N M)
  have hnot : ¬ ((∀ r : Fin M, (i (Fin.castLE hMN.le r) : ℕ) = (j r : ℕ)) ∧
      (∀ r : Fin N, M ≤ r.val → (i r : ℕ) = 0)) := by
    rintro ⟨hhead, -⟩
    exact hk (by simpa using hhead ⟨k.val, hkM⟩)
  simp [hnot]

/-- Alias for `EinsteinSVD.isEinsteinDiag_core_of_matched_lt`. -/
theorem EinsteinSVD.IsEinsteinSVD.isEinsteinDiag_core_of_matched_lt {N M : ℕ} {I : Fin N → ℕ}
    {J : Fin M → ℕ} (hMN : M < N) (hIJ : ∀ k : Fin M, I (Fin.castLE hMN.le k) = J k)
    (hpos : ∀ k : Fin N, M ≤ k.val → 0 < I k) (D : EinsteinSVD I J) :
    IsEinsteinDiag D.core :=
  D.isEinsteinDiag_core_of_matched_lt hMN hIJ hpos

end MatchedDiagonal

end ExistenceAndDiagonal

/-! ### 4. Dyadic Expansion, Singular Triplet Equations, Parseval, and Eckart–Young -/

section SpectralProperties
variable {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ} {D : EinsteinSVD I J} {A : EinsteinTensor I J ℝ}

namespace EinsteinSVD.IsEinsteinSVD

/-- Orthonormality of the left singular tensors `D.leftVec` under `Matrix.frobeniusInner`. -/
theorem frobeniusInner_leftVec (h : D.IsEinsteinSVD A)
    (a b : Fin (min (∏ p, I p) (∏ q, J q))) :
    frobeniusInner (D.leftVec a) (D.leftVec b) = if a = b then 1 else 0 := by
  rw [← dotProduct_colMajorVecEquiv_eq_frobeniusInner, EinsteinSVD.colMajorVecEquiv_leftVec,
    EinsteinSVD.colMajorVecEquiv_leftVec]
  exact (((EinsteinSVD.isEinsteinSVD_iff_isFullSVD D A).mp h).toOrderedThinSVD).1.dotProduct_col_U
    a b

/-- Orthonormality of the right singular tensors `D.rightVec` under `Matrix.frobeniusInner`. -/
theorem frobeniusInner_rightVec (h : D.IsEinsteinSVD A)
    (a b : Fin (min (∏ p, I p) (∏ q, J q))) :
    frobeniusInner (D.rightVec a) (D.rightVec b) = if a = b then 1 else 0 := by
  rw [← dotProduct_colMajorVecEquiv_eq_frobeniusInner, EinsteinSVD.colMajorVecEquiv_rightVec,
    EinsteinSVD.colMajorVecEquiv_rightVec]
  exact (((EinsteinSVD.isEinsteinSVD_iff_isFullSVD D A).mp h).toOrderedThinSVD).1.dotProduct_col_V
    a b

/-- Dyadic outer-product expansion `A = ∑ k, D.s k • einsteinOuter (D.leftVec k) (D.rightVec k)`. -/
theorem eq_sum_smul_einsteinOuter (h : D.IsEinsteinSVD A) :
    A = ∑ k : Fin (min (∏ p, I p) (∏ q, J q)),
      D.s k • einsteinOuter (D.leftVec k) (D.rightVec k) := by
  apply (einsteinMatrixEquiv ℝ I J).injective
  rw [map_sum]
  simp_rw [map_smul, einsteinMatrixEquiv_einsteinOuter, EinsteinSVD.colMajorVecEquiv_leftVec,
    EinsteinSVD.colMajorVecEquiv_rightVec]
  have hthin := ((EinsteinSVD.isEinsteinSVD_iff_isFullSVD D A).mp h).toOrderedThinSVD
  exact hthin.1.eq_sum_smul_vecMulVec

/-- Coupled right singular triplet equation: `A *_M V_k = s_k U_k`. -/
theorem einsteinMulVec_rightVec (h : D.IsEinsteinSVD A)
    (k : Fin (min (∏ p, I p) (∏ q, J q))) :
    einsteinMulVec A (D.rightVec k) = D.s k • D.leftVec k := by
  apply (colMajorVecEquiv ℝ I).injective
  rw [colMajorVecEquiv_einsteinMulVec, map_smul, EinsteinSVD.colMajorVecEquiv_rightVec,
    EinsteinSVD.colMajorVecEquiv_leftVec]
  exact (((EinsteinSVD.isEinsteinSVD_iff_isFullSVD D A).mp h).toOrderedThinSVD).1.mulVec_col_V k

/-- Coupled left singular triplet equation: `Aᵀ *_N U_k = s_k V_k`. -/
theorem einsteinMulVec_transpose_leftVec (h : D.IsEinsteinSVD A)
    (k : Fin (min (∏ p, I p) (∏ q, J q))) :
    einsteinMulVec (einsteinTranspose A) (D.leftVec k) = D.s k • D.rightVec k := by
  apply (colMajorVecEquiv ℝ J).injective
  rw [colMajorVecEquiv_einsteinMulVec, einsteinMatrixEquiv_einsteinTranspose, map_smul,
    EinsteinSVD.colMajorVecEquiv_leftVec, EinsteinSVD.colMajorVecEquiv_rightVec]
  have hthin := ((EinsteinSVD.isEinsteinSVD_iff_isFullSVD D A).mp h).toOrderedThinSVD
  exact hthin.1.transpose_mulVec_col_U k

/-- Right normal equation: `(Aᵀ *_N A) *_M V_k = s_k^2 V_k`. -/
theorem einsteinMulVec_transpose_mul_self_rightVec (h : D.IsEinsteinSVD A)
    (k : Fin (min (∏ p, I p) (∏ q, J q))) :
    einsteinMulVec (einsteinMul (einsteinTranspose A) A) (D.rightVec k) =
      (D.s k ^ 2) • D.rightVec k := by
  rw [einsteinMulVec_einsteinMul, h.einsteinMulVec_rightVec, einsteinMulVec_smul,
    h.einsteinMulVec_transpose_leftVec, smul_smul, sq]

/-- Left normal equation: `(A *_M Aᵀ) *_N U_k = s_k^2 U_k`. -/
theorem einsteinMulVec_mul_transpose_leftVec (h : D.IsEinsteinSVD A)
    (k : Fin (min (∏ p, I p) (∏ q, J q))) :
    einsteinMulVec (einsteinMul A (einsteinTranspose A)) (D.leftVec k) =
      (D.s k ^ 2) • D.leftVec k := by
  rw [einsteinMulVec_einsteinMul, h.einsteinMulVec_transpose_leftVec, einsteinMulVec_smul,
    h.einsteinMulVec_rightVec, smul_smul, sq]

/-- Parseval identity: `‖A‖_F^2 = ∑ k, (D.s k)^2`. -/
theorem sq_einsteinFrobNorm_eq_sum_sq (h : D.IsEinsteinSVD A) :
    einsteinFrobNorm A ^ 2 = ∑ k : Fin (min (∏ p, I p) (∏ q, J q)), D.s k ^ 2 := by
  rw [einsteinFrobNorm_eq_einsteinMatrixEquiv]
  have hthin := ((EinsteinSVD.isEinsteinSVD_iff_isFullSVD D A).mp h).toOrderedThinSVD
  exact hthin.1.sum_sq_eq_sum_sq_entries.symm

/-- The rank-`k` truncation `D.trunc k` has Einstein rank at most `k`. -/
theorem einsteinRank_trunc_le (D : EinsteinSVD I J) (k : ℕ) :
    einsteinRank (D.trunc k) ≤ k := by
  rw [EinsteinSVD.trunc_def]
  have hsub :
      (∑ j : Fin (min (∏ p, I p) (∏ q, J q)),
          if (j : ℕ) < k then D.s j • einsteinOuter (D.leftVec j) (D.rightVec j) else 0) =
        ∑ t : Fin (min k (min (∏ p, I p) (∏ q, J q))),
          D.s (Fin.castLE (min_le_right _ _) t) •
            einsteinOuter
              (D.leftVec (Fin.castLE (min_le_right _ _) t))
              (D.rightVec (Fin.castLE (min_le_right _ _) t)) := by
    let emb : Fin (min k (min (∏ p, I p) (∏ q, J q))) ↪ Fin (min (∏ p, I p) (∏ q, J q)) :=
      Fin.castLEEmb (min_le_right _ _)
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun t _ ↦ by
        simp [emb, lt_of_lt_of_le t.isLt (min_le_left _ _)]
    · intro j _ hj
      have hnot : ¬ (j : ℕ) < k := fun hjk ↦
        hj (Finset.mem_map.mpr ⟨⟨j.val, lt_min hjk j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]
  rw [hsub]
  exact (einsteinRank_sum_smul_einsteinOuter_le _ _ _).trans (min_le_left _ _)

/-- Exact squared Frobenius error of the rank-`k` Einstein SVD truncation `D.trunc k`:
`‖A - D.trunc k‖_F^2 = ∑_{k ≤ j} (D.s j)^2`. -/
theorem sq_einsteinFrobNorm_sub_trunc_eq (h : D.IsEinsteinSVD A) (k : ℕ) :
    einsteinFrobNorm (A - D.trunc k) ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min (∏ p, I p) (∏ q, J q)) ↦ k ≤ (j : ℕ)),
        D.s j ^ 2 := by
  let sTail : Fin (min (∏ p, I p) (∏ q, J q)) → ℝ :=
    fun j ↦ if k ≤ (j : ℕ) then D.s j else 0
  have hdiff : A - D.trunc k =
      ∑ j : Fin (min (∏ p, I p) (∏ q, J q)),
        sTail j • einsteinOuter (D.leftVec j) (D.rightVec j) := by
    conv_lhs => rw [h.eq_sum_smul_einsteinOuter, EinsteinSVD.trunc_def]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : (j : ℕ) < k
    · have hle : ¬ k ≤ (j : ℕ) := not_le.mpr hjk
      simp [sTail, hjk, hle]
    · have hle : k ≤ (j : ℕ) := not_lt.mp hjk
      simp [sTail, hjk, hle]
  let C : CompactSVD (∏ p, I p) (∏ q, J q) (min (∏ p, I p) (∏ q, J q)) :=
    ⟨D.toFullSVD.toThin.U, sTail, D.toFullSVD.toThin.V⟩
  have hthin := ((EinsteinSVD.isEinsteinSVD_iff_isFullSVD D A).mp h).toOrderedThinSVD
  have hC : C.IsCompactSVD C.eval := ⟨hthin.1.1, hthin.1.2.1, fun j ↦ by
    dsimp [C, sTail]; split_ifs <;> [exact h.2.2.1 j; exact le_rfl], rfl⟩
  have heq : einsteinMatrixEquiv ℝ I J (A - D.trunc k) = C.eval := by
    rw [hdiff, map_sum]
    simp_rw [map_smul, einsteinMatrixEquiv_einsteinOuter, EinsteinSVD.colMajorVecEquiv_leftVec,
      EinsteinSVD.colMajorVecEquiv_rightVec]
    exact C.eval_eq_sum_vecMulVec.symm
  rw [einsteinFrobNorm_eq_einsteinMatrixEquiv, heq, ← hC.sum_sq_eq_sum_sq_entries]
  symm
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hkj : k ≤ (j : ℕ)
  · simp [C, sTail, hkj]
  · simp [C, sTail, hkj]

/-- **Eckart–Young–Mirsky squared Frobenius optimality**: for every tensor `B` with
`einsteinRank B ≤ k`, `‖A - D.trunc k‖_F^2 ≤ ‖A - B‖_F^2`. -/
theorem sq_einsteinFrobNorm_sub_trunc_le_of_einsteinRank_le (h : D.IsEinsteinSVD A)
    {k : ℕ} {B : EinsteinTensor I J ℝ} (hB : einsteinRank B ≤ k) :
    einsteinFrobNorm (A - D.trunc k) ^ 2 ≤ einsteinFrobNorm (A - B) ^ 2 := by
  classical
  let Amat := einsteinMatrixEquiv ℝ I J A
  let Bmat := einsteinMatrixEquiv ℝ I J B
  have hFrob : open scoped Matrix.Norms.Frobenius in
      ‖Amat - Bmat‖ ^ 2 = einsteinFrobNorm (A - B) ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      einsteinFrobNorm_eq_einsteinMatrixEquiv, map_sub]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp [Amat, Bmat, sq]
  have hhw := Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq Amat Bmat
    (k := min (Fintype.card (Fin (∏ q, J q))) (Fintype.card (Fin (∏ p, I p))))
  have hmin : min (Fintype.card (Fin (∏ q, J q))) (Fintype.card (Fin (∏ p, I p))) =
      min (∏ p, I p) (∏ q, J q) := by
    rw [Fintype.card_fin, Fintype.card_fin, min_comm]
  have hB_rank : Bmat.rank ≤ k := by rwa [← einsteinRank_def]
  have hsum :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min (∏ p, I p) (∏ q, J q)) ↦ k ≤ (j : ℕ)),
          D.s j ^ 2 =
        ∑ j ∈ Finset.univ.filter
            (fun j : Fin (min (Fintype.card (Fin (∏ q, J q))) (Fintype.card (Fin (∏ p, I p)))) ↦
              k ≤ (j : ℕ)),
          ((toEuclideanLin Amat).singularValues j -
            (toEuclideanLin Bmat).singularValues j) ^ 2 := by
    refine Finset.sum_bij (fun j _ ↦ ⟨j.val, hmin.symm ▸ j.isLt⟩)
      (fun j hj ↦ by simpa using hj) (fun _ _ _ _ heq ↦ Fin.ext (by
        have hv := congrArg Fin.val heq; exact hv))
      (fun j hj ↦ ⟨⟨j.val, hmin ▸ j.isLt⟩, by simpa using hj, Fin.ext rfl⟩) (fun j hj ↦ ?_)
    have hBj : (toEuclideanLin Bmat).singularValues j = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← Bmat.rank_eq_finrank_range_toEuclideanLin]
      exact hB_rank.trans (Finset.mem_filter.mp hj).2
    rw [hBj, sub_zero, h.s_eq_singularValues_einsteinMatrixEquiv j]
  rw [h.sq_einsteinFrobNorm_sub_trunc_eq, hsum, ← hFrob]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ sq_nonneg _).trans hhw

/-- **Eckart–Young–Mirsky best rank-`k` approximation**: for every tensor `B` with
`einsteinRank B ≤ k`, `‖A - D.trunc k‖_F ≤ ‖A - B‖_F`. -/
theorem einsteinFrobNorm_sub_trunc_le_of_einsteinRank_le (h : D.IsEinsteinSVD A)
    {k : ℕ} {B : EinsteinTensor I J ℝ} (hB : einsteinRank B ≤ k) :
    einsteinFrobNorm (A - D.trunc k) ≤ einsteinFrobNorm (A - B) :=
  (sq_le_sq₀ (einsteinFrobNorm_nonneg _) (einsteinFrobNorm_nonneg _)).mp
    (h.sq_einsteinFrobNorm_sub_trunc_le_of_einsteinRank_le hB)

end EinsteinSVD.IsEinsteinSVD

end SpectralProperties

/-! ### 5. Inverse Singular Triplets for Invertible Square Tensors -/

section InverseSVD

/-- The order-reversing permutation tensor `J_N : EinsteinTensor I I ℝ` satisfying
`(einsteinMatrixEquiv ℝ I I (einsteinRevPerm I)) a b = if a.rev = b then 1 else 0`. -/
def einsteinRevPerm {N : ℕ} (I : Fin N → ℕ) : EinsteinTensor I I ℝ :=
  (einsteinMatrixEquiv ℝ I I).symm
    (Matrix.of fun a b : Fin (∏ k, I k) ↦ if a.rev = b then 1 else 0)

/-- Definitional expansion of `Matrix.einsteinRevPerm`. -/
theorem einsteinRevPerm_def {N : ℕ} (I : Fin N → ℕ) :
    einsteinRevPerm I = (einsteinMatrixEquiv ℝ I I).symm
      (Matrix.of fun a b : Fin (∏ k, I k) ↦ if a.rev = b then 1 else 0) := by rfl

@[simp, grind =] theorem einsteinMatrixEquiv_einsteinRevPerm {N : ℕ} (I : Fin N → ℕ) :
    einsteinMatrixEquiv ℝ I I (einsteinRevPerm I) =
      Matrix.of fun a b : Fin (∏ k, I k) ↦ if a.rev = b then 1 else 0 := by
  rw [einsteinRevPerm_def, LinearEquiv.apply_symm_apply]

@[simp, grind =] theorem einsteinTranspose_einsteinRevPerm {N : ℕ} (I : Fin N → ℕ) :
    einsteinTranspose (einsteinRevPerm I) = einsteinRevPerm I := by
  apply (einsteinMatrixEquiv ℝ I I).injective
  rw [einsteinMatrixEquiv_einsteinTranspose, einsteinMatrixEquiv_einsteinRevPerm]
  ext a b
  simp only [transpose_apply, of_apply]
  have hiff : b.rev = a ↔ a.rev = b :=
    ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [← h, Fin.rev_rev]⟩
  simp [hiff]

/-- `Matrix.einsteinRevPerm I` is orthogonal. -/
theorem isEinsteinOrthogonal_einsteinRevPerm {N : ℕ} (I : Fin N → ℕ) :
    IsEinsteinOrthogonal (einsteinRevPerm I) := by
  rw [isEinsteinOrthogonal_iff_transpose_mul_self, einsteinTranspose_einsteinRevPerm]
  apply (einsteinMatrixEquiv ℝ I I).injective
  rw [einsteinMatrixEquiv_einsteinMul, einsteinMatrixEquiv_einsteinOne,
    einsteinMatrixEquiv_einsteinRevPerm]
  ext a b
  simp only [Matrix.mul_apply, of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a.rev (fun c _ hc ↦ by simp [hc.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

namespace EinsteinSVD

variable {N : ℕ} {I : Fin N → ℕ}

/-- Inverse diagonal core `S⁻¹` placing `(D.s k)⁻¹` along the diagonal of a square
`EinsteinSVD I I`. -/
noncomputable def coreInv (D : EinsteinSVD I I) : EinsteinTensor I I ℝ :=
  Matrix.of fun i j ↦
    if i = j then (D.s (Fin.cast (min_self (∏ p, I p)).symm (colMajorEquiv I i)))⁻¹ else 0

/-- Definitional expansion of `EinsteinSVD.coreInv`. -/
theorem coreInv_def (D : EinsteinSVD I I) :
    D.coreInv = Matrix.of fun i j ↦
      if i = j then (D.s (Fin.cast (min_self (∏ p, I p)).symm (colMajorEquiv I i)))⁻¹ else 0 :=
  by rfl

@[simp, grind =] theorem coreInv_apply (D : EinsteinSVD I I) (i j : MultiIdx I) :
    D.coreInv i j =
      if i = j then (D.s (Fin.cast (min_self (∏ p, I p)).symm (colMajorEquiv I i)))⁻¹ else 0 :=
  by rfl

/-- Reversed Einstein SVD candidate for `einsteinInv A` obtained by exchanging `U` and `V`,
reversing columns via `Matrix.einsteinRevPerm`, and inverting `D.s` in reversed order. -/
noncomputable def invSVD (D : EinsteinSVD I I) : EinsteinSVD I I :=
  ⟨einsteinMul D.V (einsteinRevPerm I),
    fun k ↦ (D.s (Fin.cast (min_self (∏ p, I p)).symm
      (Fin.cast (min_self (∏ p, I p)) k).rev))⁻¹,
    einsteinMul D.U (einsteinRevPerm I)⟩

/-- Definitional expansion of `EinsteinSVD.invSVD`. -/
theorem invSVD_def (D : EinsteinSVD I I) :
    D.invSVD =
      ⟨einsteinMul D.V (einsteinRevPerm I),
        fun k ↦ (D.s (Fin.cast (min_self (∏ p, I p)).symm
          (Fin.cast (min_self (∏ p, I p)) k).rev))⁻¹,
        einsteinMul D.U (einsteinRevPerm I)⟩ := by rfl

namespace IsEinsteinSVD

/-- Every singular value of an invertible square Einstein tensor is strictly positive. -/
theorem s_pos_of_isEinsteinInvertible {D : EinsteinSVD I I} {A : EinsteinTensor I I ℝ}
    (h : D.IsEinsteinSVD A) (hA : IsEinsteinInvertible A)
    (k : Fin (min (∏ p, I p) (∏ q, I q))) : 0 < D.s k := by
  have hunit : IsUnit (einsteinMatrixEquiv ℝ I I A) :=
    (isEinsteinInvertible_iff_einsteinMatrixEquiv A).mp hA
  have hdet_A : (einsteinMatrixEquiv ℝ I I A).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have hA_eval : einsteinMatrixEquiv ℝ I I A =
      einsteinMatrixEquiv ℝ I I D.U * D.toFullSVD.sigmaMatrix *
        (einsteinMatrixEquiv ℝ I I D.V)ᵀ := by
    rw [h.2.2.2.2, EinsteinSVD.einsteinMatrixEquiv_eval, FullSVD.eval_def,
      EinsteinSVD.toFullSVD_U, EinsteinSVD.toFullSVD_V]
  have hdet_S : D.toFullSVD.sigmaMatrix.det ≠ 0 := by
    intro h0
    apply hdet_A
    rw [hA_eval, Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul]
  have hsigma_diag : D.toFullSVD.sigmaMatrix =
      Matrix.diagonal fun a : Fin (∏ p, I p) ↦
        D.s (Fin.cast (min_self (∏ p, I p)).symm a) := by
    ext a b
    simp only [FullSVD.sigmaMatrix_apply, EinsteinSVD.toFullSVD_s, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; rw [dite_eq_left rfl, ite_eq_left rfl]; rfl
    · rw [dite_eq_right (fun heq ↦ hab (Fin.ext heq)), ite_eq_right hab]
  rw [hsigma_diag, Matrix.det_diagonal] at hdet_S
  have hmem := Finset.prod_ne_zero_iff.mp hdet_S
    (Fin.cast (min_self (∏ p, I p)) k) (Finset.mem_univ _)
  have hk : Fin.cast (min_self (∏ p, I p)).symm (Fin.cast (min_self (∏ p, I p)) k) = k := by
    ext; rfl
  rw [hk] at hmem
  exact lt_of_le_of_ne (h.2.2.1 k) hmem.symm

/-- For an invertible square Einstein tensor `A`, `D.core` is invertible with inverse
`D.coreInv`. -/
theorem isEinsteinInvertible_core_of_isEinsteinInvertible {D : EinsteinSVD I I}
    {A : EinsteinTensor I I ℝ} (h : D.IsEinsteinSVD A) (hA : IsEinsteinInvertible A) :
    IsEinsteinInvertible D.core ∧ einsteinInv D.core = D.coreInv := by
  have hmul : einsteinMul D.core D.coreInv = einsteinOne I := by
    ext i j
    rw [einsteinMul_apply, einsteinOne_apply]
    simp only [core_apply_of_eq, coreInv_apply]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    by_cases hij : i = j
    · subst hij
      have hpos := h.s_pos_of_isEinsteinInvertible hA
        (Fin.cast (min_self (∏ p, I p)).symm (colMajorEquiv I i))
      simp [mul_inv_cancel₀ hpos.ne']
    · simp [hij]
  have hmul2 : einsteinMul D.coreInv D.core = einsteinOne I := by
    ext i j
    rw [einsteinMul_apply, einsteinOne_apply]
    simp only [core_apply_of_eq, coreInv_apply]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    by_cases hij : i = j
    · subst hij
      have hpos := h.s_pos_of_isEinsteinInvertible hA
        (Fin.cast (min_self (∏ p, I p)).symm (colMajorEquiv I i))
      simp [inv_mul_cancel₀ hpos.ne']
    · simp [hij]
  have hinv : IsEinsteinInvertible D.core :=
    (isEinsteinInvertible_def _).mpr ⟨D.coreInv, hmul, hmul2⟩
  exact ⟨hinv, IsEinsteinInvertible.unique_inv hinv.einsteinMul_einsteinInv hmul2⟩

/-- Inverse factorization `A⁻¹ = V *_N S⁻¹ *_N Uᵀ` for an invertible square Einstein tensor. -/
theorem einsteinInv_eq_of_isEinsteinInvertible {D : EinsteinSVD I I} {A : EinsteinTensor I I ℝ}
    (h : D.IsEinsteinSVD A) (hA : IsEinsteinInvertible A) :
    einsteinInv A = einsteinMul (einsteinMul D.V D.coreInv) (einsteinTranspose D.U) := by
  have hcore := (h.isEinsteinInvertible_core_of_isEinsteinInvertible hA).1
  have hcore_mul' : einsteinMul D.coreInv D.core = einsteinOne I :=
    (h.isEinsteinInvertible_core_of_isEinsteinInvertible hA).2 ▸ hcore.einsteinInv_einsteinMul
  have hR : einsteinMul (einsteinMul (einsteinMul D.V D.coreInv) (einsteinTranspose D.U)) A =
      einsteinOne I := by
    conv_lhs => rw [h.2.2.2.2, eval_def]
    calc einsteinMul (einsteinMul (einsteinMul D.V D.coreInv) (einsteinTranspose D.U))
          (einsteinMul (einsteinMul D.U D.core) (einsteinTranspose D.V))
        = einsteinMul (einsteinMul D.V D.coreInv)
            (einsteinMul (einsteinMul (einsteinTranspose D.U) (einsteinMul D.U D.core))
              (einsteinTranspose D.V)) := by simp only [einsteinMul_assoc]
      _ = einsteinMul (einsteinMul D.V D.coreInv)
            (einsteinMul D.core (einsteinTranspose D.V)) := by
            rw [← einsteinMul_assoc (einsteinTranspose D.U), h.1.1, einsteinOne_einsteinMul]
      _ = einsteinMul D.V (einsteinMul (einsteinMul D.coreInv D.core) (einsteinTranspose D.V)) := by
            simp only [einsteinMul_assoc]
      _ = einsteinOne I := by rw [hcore_mul', einsteinOne_einsteinMul, h.2.1.2]
  exact IsEinsteinInvertible.unique_inv hA.einsteinMul_einsteinInv hR

/-- `D.invSVD` is an ordered Einstein SVD of `einsteinInv A` whenever `IsEinsteinInvertible A`. -/
theorem invSVD_isEinsteinSVD {D : EinsteinSVD I I} {A : EinsteinTensor I I ℝ}
    (h : D.IsEinsteinSVD A) (hA : IsEinsteinInvertible A) :
    D.invSVD.IsEinsteinSVD (einsteinInv A) := by
  refine ⟨h.2.1.mul (isEinsteinOrthogonal_einsteinRevPerm I),
    h.1.mul (isEinsteinOrthogonal_einsteinRevPerm I), ?_, ?_, ?_⟩
  · intro k
    exact inv_nonneg.mpr
      (h.s_pos_of_isEinsteinInvertible hA _).le
  · intro a b hab
    have hrev : Fin.cast (min_self (∏ p, I p)).symm
        (Fin.cast (min_self (∏ p, I p)) b).rev ≤
        Fin.cast (min_self (∏ p, I p)).symm
          (Fin.cast (min_self (∏ p, I p)) a).rev := by
      change (Fin.cast (min_self _) b).rev ≤ (Fin.cast (min_self _) a).rev
      exact Fin.rev_le_rev.mpr hab
    exact inv_anti₀ (h.s_pos_of_isEinsteinInvertible hA _) (h.2.2.2.1 hrev)
  · rw [h.einsteinInv_eq_of_isEinsteinInvertible hA, eval_def, invSVD_def,
      einsteinTranspose_einsteinMul, einsteinTranspose_einsteinRevPerm]
    have hcore_eq :
        einsteinMul (einsteinRevPerm I)
          (einsteinMul D.invSVD.core (einsteinRevPerm I)) = D.coreInv := by
      apply (einsteinMatrixEquiv ℝ I I).injective
      rw [einsteinMatrixEquiv_einsteinMul, einsteinMatrixEquiv_einsteinMul,
        einsteinMatrixEquiv_einsteinRevPerm, einsteinMatrixEquiv_core]
      ext a b
      simp only [Matrix.mul_apply, of_apply, FullSVD.sigmaMatrix_apply, toFullSVD_s, invSVD_def,
        einsteinMatrixEquiv_apply, coreInv_apply]
      rw [Finset.sum_eq_single a.rev
        (fun k _ hk ↦ by rw [ite_eq_right hk.symm, zero_mul])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      rw [ite_eq_left rfl, one_mul]
      rw [Finset.sum_eq_single b.rev
        (fun x _ hx ↦ by
          have hne : x.rev ≠ b := fun hxb ↦ hx (by rw [← hxb, Fin.rev_rev])
          rw [ite_eq_right hne, mul_zero])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      rw [ite_eq_left (Fin.rev_rev b), mul_one]
      by_cases hab : a = b
      · subst hab
        rw [dite_eq_left rfl, ite_eq_left rfl]
        congr 2; apply Fin.ext
        simp only [Fin.val_cast, Fin.val_rev, Equiv.apply_symm_apply]
        have ha : (a : ℕ) < ∏ p, I p := a.isLt
        omega
      · have hrev : (a.rev : ℕ) ≠ (b.rev : ℕ) := fun heq ↦
          hab (Fin.rev_injective (Fin.ext heq))
        have hcm : (colMajorEquiv I).symm a ≠ (colMajorEquiv I).symm b := fun heq ↦
          hab ((colMajorEquiv I).symm.injective heq)
        rw [dite_eq_right hrev, ite_eq_right hcm]
    calc einsteinMul (einsteinMul D.V D.coreInv) (einsteinTranspose D.U)
        = einsteinMul (einsteinMul D.V
            (einsteinMul (einsteinRevPerm I) (einsteinMul D.invSVD.core (einsteinRevPerm I))))
            (einsteinTranspose D.U) := by rw [hcore_eq]
      _ = einsteinMul (einsteinMul (einsteinMul D.V (einsteinRevPerm I)) D.invSVD.core)
            (einsteinMul (einsteinRevPerm I) (einsteinTranspose D.U)) := by
            simp only [einsteinMul_assoc]

/-- Left singular tensors of `D.invSVD` are the reversed right singular tensors of `D`. -/
theorem invSVD_leftVec (D : EinsteinSVD I I) (k : Fin (min (∏ p, I p) (∏ q, I q))) :
    D.invSVD.leftVec k =
      D.rightVec (Fin.cast (min_self (∏ p, I p)).symm
        (Fin.cast (min_self (∏ p, I p)) k).rev) := by
  ext i
  simp only [leftVec_apply, rightVec_apply, invSVD_def]
  rw [einsteinMul_apply]
  let j₀ : MultiIdx I := (colMajorEquiv I).symm (Fin.cast (min_self (∏ p, I p)) k).rev
  have hcol_eq : (colMajorEquiv I).symm (Fin.castLE (min_le_left _ _) k) =
      (colMajorEquiv I).symm (Fin.cast (min_self (∏ p, I p)) k) := rfl
  rw [Finset.sum_eq_single j₀]
  · have hsym := congrFun (congrFun (einsteinMatrixEquiv_einsteinRevPerm I) (colMajorEquiv I j₀))
      (Fin.cast (min_self (∏ p, I p)) k)
    rw [einsteinMatrixEquiv_apply, Equiv.symm_apply_apply, of_apply] at hsym
    have hj₀ : (colMajorEquiv I j₀).rev = Fin.cast (min_self (∏ p, I p)) k := by
      simp [j₀, Fin.rev_rev]
    rw [hcol_eq, hsym, ite_eq_left hj₀, mul_one]
    rfl
  · intro m _ hm
    have hsym := congrFun (congrFun (einsteinMatrixEquiv_einsteinRevPerm I) (colMajorEquiv I m))
      (Fin.cast (min_self (∏ p, I p)) k)
    rw [einsteinMatrixEquiv_apply, Equiv.symm_apply_apply, of_apply] at hsym
    have hne : (colMajorEquiv I m).rev ≠ Fin.cast (min_self (∏ p, I p)) k := fun hrev ↦
      hm ((colMajorEquiv I).injective (by rw [Equiv.apply_symm_apply, ← hrev, Fin.rev_rev]))
    rw [hcol_eq, hsym, ite_eq_right hne, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Right singular tensors of `D.invSVD` are the reversed left singular tensors of `D`. -/
theorem invSVD_rightVec (D : EinsteinSVD I I) (k : Fin (min (∏ p, I p) (∏ q, I q))) :
    D.invSVD.rightVec k =
      D.leftVec (Fin.cast (min_self (∏ p, I p)).symm
        (Fin.cast (min_self (∏ p, I p)) k).rev) := by
  let D' : EinsteinSVD I I := ⟨D.V, D.s, D.U⟩
  simpa [D', invSVD_def, leftVec_def, rightVec_def] using invSVD_leftVec D' k

/-- Inverse singular action: `A⁻¹ *_N U_k = s_k⁻¹ V_k` for invertible square `A`. -/
theorem einsteinInv_mulVec_leftVec {D : EinsteinSVD I I} {A : EinsteinTensor I I ℝ}
    (h : D.IsEinsteinSVD A) (hA : IsEinsteinInvertible A)
    (k : Fin (min (∏ p, I p) (∏ q, I q))) :
    einsteinMulVec (einsteinInv A) (D.leftVec k) = (D.s k)⁻¹ • D.rightVec k := by
  have hpos := h.s_pos_of_isEinsteinInvertible hA k
  calc einsteinMulVec (einsteinInv A) (D.leftVec k)
      = einsteinMulVec (einsteinInv A) ((D.s k)⁻¹ • (D.s k • D.leftVec k)) := by
          rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    _ = (D.s k)⁻¹ • einsteinMulVec (einsteinInv A) (einsteinMulVec A (D.rightVec k)) := by
          rw [einsteinMulVec_smul, h.einsteinMulVec_rightVec k]
    _ = (D.s k)⁻¹ • D.rightVec k := by
          rw [← einsteinMulVec_einsteinMul, hA.einsteinInv_einsteinMul, einsteinMulVec_einsteinOne]

/-- Transposed inverse singular action: `(A⁻¹)ᵀ *_N V_k = s_k⁻¹ U_k` for invertible square `A`. -/
theorem einsteinInv_transpose_mulVec_rightVec {D : EinsteinSVD I I} {A : EinsteinTensor I I ℝ}
    (h : D.IsEinsteinSVD A) (hA : IsEinsteinInvertible A)
    (k : Fin (min (∏ p, I p) (∏ q, I q))) :
    einsteinMulVec (einsteinTranspose (einsteinInv A)) (D.rightVec k) =
      (D.s k)⁻¹ • D.leftVec k := by
  have hpos := h.s_pos_of_isEinsteinInvertible hA k
  have hAt : einsteinMul (einsteinTranspose (einsteinInv A)) (einsteinTranspose A) =
      einsteinOne I := by
    rw [← einsteinTranspose_einsteinMul, hA.einsteinMul_einsteinInv, einsteinTranspose_einsteinOne]
  calc einsteinMulVec (einsteinTranspose (einsteinInv A)) (D.rightVec k)
      = einsteinMulVec (einsteinTranspose (einsteinInv A))
          ((D.s k)⁻¹ • (D.s k • D.rightVec k)) := by
          rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    _ = (D.s k)⁻¹ • einsteinMulVec (einsteinTranspose (einsteinInv A))
          (einsteinMulVec (einsteinTranspose A) (D.leftVec k)) := by
          rw [einsteinMulVec_smul, h.einsteinMulVec_transpose_leftVec k]
    _ = (D.s k)⁻¹ • D.leftVec k := by
          rw [← einsteinMulVec_einsteinMul, hAt, einsteinMulVec_einsteinOne]

end IsEinsteinSVD

end EinsteinSVD

end InverseSVD

/-! ### 6. Non-Vacuity and Dimension-Mismatch Sharpness Witnesses -/

section Witnesses

private lemma sum_fin_prod22_eq (f : Fin (∏ p, ![2, 2] p) → ℝ) :
    (∑ x, f x) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  have h4 : ∏ p, ![2, 2] p = 4 := by decide
  rw [← Equiv.sum_comp (finCongr h4).symm, Fin.sum_univ_four]
  rfl

private lemma isEinsteinOrthogonal_of_matrix {N : ℕ} {I : Fin N → ℕ}
    (M : Matrix (Fin (∏ k, I k)) (Fin (∏ k, I k)) ℝ) (hM : Mᵀ * M = 1) :
    IsEinsteinOrthogonal ((einsteinMatrixEquiv ℝ I I).symm M) := by
  rw [isEinsteinOrthogonal_iff_transpose_mul_self]
  apply (einsteinMatrixEquiv ℝ I I).injective
  rw [einsteinMatrixEquiv_einsteinMul, einsteinMatrixEquiv_einsteinTranspose,
    einsteinMatrixEquiv_einsteinOne, LinearEquiv.apply_symm_apply]
  exact hM

private noncomputable def witnessU22Mat :
    Matrix (Fin (∏ p, ![2, 2] p)) (Fin (∏ p, ![2, 2] p)) ℝ := Matrix.of fun i j ↦
  if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (3 : ℝ) / 5
  else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then -(4 : ℝ) / 5
  else if (i : ℕ) = 3 ∧ (j : ℕ) = 0 then (4 : ℝ) / 5
  else if (i : ℕ) = 3 ∧ (j : ℕ) = 1 then (3 : ℝ) / 5
  else if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then 1
  else if (i : ℕ) = 2 ∧ (j : ℕ) = 3 then 1
  else 0

private noncomputable def witnessV22Mat :
    Matrix (Fin (∏ p, ![2, 2] p)) (Fin (∏ p, ![2, 2] p)) ℝ := Matrix.of fun i j ↦
  if (i : ℕ) = 0 ∧ (j : ℕ) = 2 then 1
  else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then (4 : ℝ) / 5
  else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then (3 : ℝ) / 5
  else if (i : ℕ) = 2 ∧ (j : ℕ) = 0 then -(3 : ℝ) / 5
  else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then (4 : ℝ) / 5
  else if (i : ℕ) = 3 ∧ (j : ℕ) = 3 then 1
  else 0

/-- Nontrivial order-`(2, 2)` rank-2 Einstein SVD witness with singular values `50, 25, 0, 0`
realizing Parseval's identity `‖A‖_F^2 = 3125` and optimal rank-1 Frobenius residual `25^2 = 625`.
-/
theorem exists_einsteinSVD_rank_two_fin_two :
    ∃ (A : EinsteinTensor ![2, 2] ![2, 2] ℝ) (D : EinsteinSVD ![2, 2] ![2, 2]),
      D.IsEinsteinSVD A ∧ einsteinRank A = 2 ∧
        einsteinFrobNorm A ^ 2 = 3125 ∧ einsteinFrobNorm (A - D.trunc 1) ^ 2 = 625 := by
  let s : Fin (min (∏ p, ![2, 2] p) (∏ q, ![2, 2] q)) → ℝ :=
    fun k ↦ if (k : ℕ) = 0 then 50 else if (k : ℕ) = 1 then 25 else 0
  let D : EinsteinSVD ![2, 2] ![2, 2] :=
    ⟨(einsteinMatrixEquiv ℝ ![2, 2] ![2, 2]).symm witnessU22Mat,
      s,
      (einsteinMatrixEquiv ℝ ![2, 2] ![2, 2]).symm witnessV22Mat⟩
  let A := D.eval
  have hU : IsEinsteinOrthogonal D.U := by
    refine isEinsteinOrthogonal_of_matrix witnessU22Mat ?_
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, witnessU22Mat, Matrix.of_apply]
    rw [sum_fin_prod22_eq]
    fin_cases i <;> fin_cases j <;> simp only [Fin.ext_iff] <;> norm_num
  have hV : IsEinsteinOrthogonal D.V := by
    refine isEinsteinOrthogonal_of_matrix witnessV22Mat ?_
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, witnessV22Mat, Matrix.of_apply]
    rw [sum_fin_prod22_eq]
    fin_cases i <;> fin_cases j <;> simp only [Fin.ext_iff] <;> norm_num
  have hD : D.IsEinsteinSVD A := by
    refine ⟨hU, hV, fun k ↦ ?_, fun a b hab ↦ ?_, rfl⟩
    · fin_cases k <;> norm_num [D, s]
    · fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | norm_num [D, s]
  refine ⟨A, D, hD, ?_, ?_, ?_⟩
  · rw [← hD.card_pos_eq_einsteinRank]
    let i0 : Fin (min (∏ p, ![2, 2] p) (∏ q, ![2, 2] q)) := ⟨0, by decide⟩
    let i1 : Fin (min (∏ p, ![2, 2] p) (∏ q, ![2, 2] q)) := ⟨1, by decide⟩
    have hfilt : (Finset.univ.filter fun k : Fin (min (∏ p, ![2, 2] p) (∏ q, ![2, 2] q)) ↦
        0 < D.s k) = {i0, i1} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases k <;> norm_num [D, s, i0, i1, Fin.ext_iff]
    rw [hfilt, Finset.card_pair (by decide)]
  · rw [hD.sq_einsteinFrobNorm_eq_sum_sq]
    have h4 : min (∏ p, ![2, 2] p) (∏ q, ![2, 2] q) = 4 := by decide
    rw [← Equiv.sum_comp (finCongr h4).symm, Fin.sum_univ_four]
    dsimp only [D, s]
    norm_num
  · rw [hD.sq_einsteinFrobNorm_sub_trunc_eq 1]
    let i1 : Fin (min (∏ p, ![2, 2] p) (∏ q, ![2, 2] q)) := ⟨1, by decide⟩
    let i2 : Fin (min (∏ p, ![2, 2] p) (∏ q, ![2, 2] q)) := ⟨2, by decide⟩
    let i3 : Fin (min (∏ p, ![2, 2] p) (∏ q, ![2, 2] q)) := ⟨3, by decide⟩
    have hfilt : (Finset.univ.filter fun j : Fin (min (∏ p, ![2, 2] p) (∏ q, ![2, 2] q)) ↦
        1 ≤ (j : ℕ)) = {i1, i2, i3} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j <;> norm_num [i1, i2, i3, Fin.ext_iff]
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    norm_num [D, s, i1, i2, i3]

/-- Nontrivial matched-dimension order-`(2, 1)` Einstein SVD witness on
`EinsteinTensor ![2, 2] ![2] ℝ` realizing the exact `IsEinsteinDiag` core structure. -/
theorem exists_einsteinSVD_matched_order_two_one :
    ∃ (B : EinsteinTensor ![2, 2] ![2] ℝ) (D : EinsteinSVD ![2, 2] ![2]),
      D.IsEinsteinSVD B ∧ IsEinsteinDiag D.core ∧
        D.s ⟨0, by decide⟩ = 5 ∧ D.s ⟨1, by decide⟩ = 2 := by
  let Umat : Matrix (Fin (∏ p, ![2, 2] p)) (Fin (∏ p, ![2, 2] p)) ℝ := Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (3 : ℝ) / 5
    else if (i : ℕ) = 0 ∧ (j : ℕ) = 2 then -(4 : ℝ) / 5
    else if (i : ℕ) = 2 ∧ (j : ℕ) = 0 then (4 : ℝ) / 5
    else if (i : ℕ) = 2 ∧ (j : ℕ) = 2 then (3 : ℝ) / 5
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 3 then 1
    else if (i : ℕ) = 3 ∧ (j : ℕ) = 1 then 1
    else 0
  let s : Fin (min (∏ p, ![2, 2] p) (∏ q, ![2] q)) → ℝ :=
    fun k ↦ if (k : ℕ) = 0 then 5 else 2
  let D : EinsteinSVD ![2, 2] ![2] :=
    ⟨(einsteinMatrixEquiv ℝ ![2, 2] ![2, 2]).symm Umat, s, einsteinOne ![2]⟩
  have hU : IsEinsteinOrthogonal D.U := by
    refine isEinsteinOrthogonal_of_matrix Umat ?_
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Umat, Matrix.of_apply]
    rw [sum_fin_prod22_eq]
    fin_cases i <;> fin_cases j <;> simp only [Fin.ext_iff] <;> norm_num
  have hD : D.IsEinsteinSVD D.eval := by
    refine ⟨hU, isEinsteinOrthogonal_one ![2], fun k ↦ ?_, fun a b hab ↦ ?_, rfl⟩
    · fin_cases k <;> norm_num [D, s]
    · fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | norm_num [D, s]
  have hdiag : IsEinsteinDiag D.core :=
    EinsteinSVD.IsEinsteinSVD.isEinsteinDiag_core_of_matched_lt (by decide : 1 < 2)
      (fun k ↦ by fin_cases k; rfl) (fun k hk ↦ by fin_cases k <;> simp_all) D
  refine ⟨D.eval, D, hD, hdiag, ?_, ?_⟩ <;> norm_num [D, s]

private lemma isOrthonormalCols_prefix_eye {m n : ℕ} (hmn : n ≤ m) :
    (Matrix.of fun (p : Fin m) (q : Fin n) ↦
      if (p : ℕ) = (q : ℕ) then (1 : ℝ) else 0).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨a.val, lt_of_lt_of_le a.isLt hmn⟩]
  · by_cases hab : a = b
    · subst hab; simp
    · have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
      simp [hab, hne]
  · intro k _ hk
    have hne : (k : ℕ) ≠ (a : ℕ) := fun h ↦ hk (Fin.ext h)
    rw [ite_eq_right hne, zero_mul]
  · intro hk; exact absurd (Finset.mem_univ _) hk

/-- Sharpness witness showing that without matched leading dimensions, `einsteinRank` can equal
`min (∏ p, I p) (∏ q, J q)` (`6` for `(2, 3) × (3, 2)` and `4` for `(2, 3) × (4)`), strictly
exceeding the upper bound `∏ min (I k) (J k)` (`4` and `2`, respectively) satisfied by every
`IsEinsteinDiag` tensor. -/
theorem exists_einsteinRank_gt_prod_min_fin_two_three :
    (∃ C : EinsteinTensor ![2, 3] ![3, 2] ℝ,
      einsteinRank C = 6 ∧ ∀ S : EinsteinTensor ![2, 3] ![3, 2] ℝ,
        IsEinsteinDiag S → einsteinRank S ≤ 4) ∧
    (∃ C' : EinsteinTensor ![2, 3] ![4] ℝ,
      einsteinRank C' = 4 ∧ ∀ S' : EinsteinTensor ![2, 3] ![4] ℝ,
        IsEinsteinDiag S' → einsteinRank S' ≤ 2) := by
  have hcol_le : ∀ {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
      (S : EinsteinTensor I J ℝ) (s : Finset (MultiIdx J)),
      (∀ i : MultiIdx I, ∀ j : MultiIdx J, S i j ≠ 0 → j ∈ s) →
      einsteinRank S ≤ s.card := by
    intro N M I J S s hs
    rw [einsteinRank_def]
    let Mmat := einsteinMatrixEquiv ℝ I J S
    let B : Matrix (Fin (∏ p, I p)) s ℝ := Matrix.of fun p r ↦ Mmat p (colMajorEquiv J r.val)
    let E : Matrix s (Fin (∏ q, J q)) ℝ :=
      Matrix.of fun r q ↦ if colMajorEquiv J r.val = q then 1 else 0
    have hBE : Mmat = B * E := by
      ext p q
      rw [Matrix.mul_apply]
      by_cases hq : (colMajorEquiv J).symm q ∈ s
      · let r₀ : s := ⟨(colMajorEquiv J).symm q, hq⟩
        rw [Finset.sum_eq_single r₀]
        · simp [B, E, r₀]
        · intro r _ hr
          have hne : colMajorEquiv J r.val ≠ q := fun heq ↦
            hr (Subtype.ext ((colMajorEquiv J).eq_symm_apply.mpr heq))
          simp [E, hne]
        · intro hr0; exact absurd (Finset.mem_univ r₀) hr0
      · have hzero : Mmat p q = 0 := by
          by_contra hne
          dsimp only [Mmat] at hne
          rw [einsteinMatrixEquiv_apply] at hne
          exact hq (hs _ _ hne)
        rw [hzero]
        symm
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : colMajorEquiv J r.val ≠ q := fun heq ↦ by
          have hr : r.val = (colMajorEquiv J).symm q := (colMajorEquiv J).eq_symm_apply.mpr heq
          exact hq (hr ▸ r.property)
        simp [E, hne]
    change Mmat.rank ≤ s.card
    rw [hBE]
    exact (Matrix.rank_mul_le_left B E).trans (by simpa using B.rank_le_card_width)
  constructor
  · let M₁ : Matrix (Fin (∏ p, ![2, 3] p)) (Fin (∏ q, ![3, 2] q)) ℝ :=
      Matrix.of fun p q ↦ if (p : ℕ) = (q : ℕ) then 1 else 0
    let C : EinsteinTensor ![2, 3] ![3, 2] ℝ := (einsteinMatrixEquiv ℝ ![2, 3] ![3, 2]).symm M₁
    refine ⟨C, ?_, fun S hS ↦ ?_⟩
    · dsimp only [C]
      rw [einsteinRank_def, LinearEquiv.apply_symm_apply]
      exact (isOrthonormalCols_prefix_eye
        (by decide : ∏ q, ![3, 2] q ≤ ∏ p, ![2, 3] p)).rank_eq_card
    · let s : Finset (MultiIdx ![3, 2]) :=
        Finset.univ.filter fun j : MultiIdx ![3, 2] ↦ (j 0 : ℕ) < 2
      have hcard : s.card = 4 := by
        let inv : Fin 2 × Fin 2 → MultiIdx ![3, 2] := fun ⟨a, b⟩ k ↦
          if hk : k = 0 then
            Fin.cast (congrArg ![3, 2] hk).symm (Fin.castLE (by decide) a)
          else
            Fin.cast
              (congrArg ![3, 2]
                (show k = 1 from by fin_cases k <;> [exact absurd rfl hk; rfl])).symm
              b
        have hinv0 : ∀ a b : Fin 2, (inv (a, b) 0 : ℕ) = a.val := fun a b ↦ by
          dsimp only [inv]; rw [dite_eq_left rfl]; rfl
        have hinv1 : ∀ a b : Fin 2, (inv (a, b) 1 : ℕ) = b.val := fun a b ↦ by
          dsimp only [inv]; rw [dite_eq_right (by decide)]; rfl
        let e : s ≃ Fin 2 × Fin 2 :=
          { toFun := fun ⟨j, hj⟩ ↦
              (⟨(j 0 : ℕ), (Finset.mem_filter.mp hj).2⟩, Fin.cast (by decide) (j 1))
            invFun := fun ⟨a, b⟩ ↦
              ⟨inv (a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [hinv0]; exact a.isLt⟩⟩
            left_inv := fun ⟨j, hj⟩ ↦ Subtype.ext <| funext fun k ↦ Fin.ext <| by
              by_cases hk : k = 0
              · subst hk; exact hinv0 _ (Fin.cast (by decide) (j 1))
              · have hk1 : k = 1 := by fin_cases k <;> [exact absurd rfl hk; rfl]
                subst hk1
                exact hinv1 ⟨(j 0 : ℕ), (Finset.mem_filter.mp hj).2⟩
                  (Fin.cast (by decide) (j 1))
            right_inv := fun ⟨a, b⟩ ↦ Prod.ext
              (Fin.ext (hinv0 a b)) (Fin.ext (hinv1 a b)) }
        simpa using Fintype.card_congr e
      refine (hcol_le S s fun i j hij ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩).trans
        hcard.le
      by_contra hge
      apply hij
      refine (isEinsteinDiag_def S).mp hS i j ⟨⟨0, by decide⟩, fun heq ↦ hge ?_⟩
      dsimp at heq; rw [← heq]; exact (i 0).isLt
  · let M₀ : Matrix (Fin (∏ p, ![2, 3] p)) (Fin (∏ q, ![4] q)) ℝ :=
      Matrix.of fun p q ↦ if (p : ℕ) = (q : ℕ) then 1 else 0
    let C' : EinsteinTensor ![2, 3] ![4] ℝ := (einsteinMatrixEquiv ℝ ![2, 3] ![4]).symm M₀
    refine ⟨C', ?_, fun S' hS' ↦ ?_⟩
    · dsimp only [C']
      rw [einsteinRank_def, LinearEquiv.apply_symm_apply]
      exact (isOrthonormalCols_prefix_eye
        (by decide : ∏ q, ![4] q ≤ ∏ p, ![2, 3] p)).rank_eq_card
    · let s : Finset (MultiIdx ![4]) :=
        Finset.univ.filter fun j : MultiIdx ![4] ↦ (j 0 : ℕ) < 2
      have hcard : s.card = 2 := by
        let e : s ≃ Fin 2 :=
          { toFun := fun ⟨j, hj⟩ ↦ ⟨(j 0 : ℕ), (Finset.mem_filter.mp hj).2⟩
            invFun := fun a ↦
              ⟨fun k ↦ ⟨a.val, Nat.lt_of_lt_of_le a.isLt (by fin_cases k; decide)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩⟩
            left_inv := fun ⟨j, _⟩ ↦ Subtype.ext <| funext fun k ↦ by
              fin_cases k; rfl
            right_inv := fun a ↦ rfl }
        simpa using Fintype.card_congr e
      refine (hcol_le S' s fun i j hij ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩).trans
        hcard.le
      by_contra hge
      apply hij
      refine (isEinsteinDiag_def S').mp hS' i j ⟨⟨0, by decide⟩, fun heq ↦ hge ?_⟩
      dsimp at heq; rw [← heq]; exact (i 0).isLt

end Witnesses

end PaperLib.Matrix
