module

public import PaperLib.LinearAlgebra.Matrix.FiniteGaussBorel
public import PaperLib.LinearAlgebra.Matrix.GaussBorel

import Mathlib.Algebra.BigOperators.Finprod

/-!
# Semi-Infinite Nonsymmetric Gauss–Borel Factorization and Truncated Inverses

Coherent semi-infinite unitriangular inversion along leading principal truncations
(`Matrix.semiInfUnitLowerInv`, `Matrix.semiInfUnitUpperInv`), projective-limit existence and
uniqueness of nonsymmetric semi-infinite Gauss–Borel factorizations (`Matrix.IsSemiInfGaussBorel`),
bridge theorems connecting to `Matrix.HasGaussBorel`, `Matrix.infLowerInv`, and
`Matrix.infUpperInv` from `PaperLib.LinearAlgebra.Matrix.GaussBorel`, the Aitken–Berg–Collar padded
truncated inverse identity, and explicit tridiagonal and permutation witnesses over `ℚ`.

## Main declarations

* `Matrix.leadingPrincipalSubmatrix_semiInfTrunc`, `Matrix.semiInfUnitLowerInv`,
  `Matrix.semiInfUnitUpperInv`, `Matrix.IsUnitLowerTriangular.semiInfTrunc_semiInfUnitLowerInv`,
  `Matrix.IsUnitLowerTriangular.supportMul_semiInfUnitLowerInv`,
  `Matrix.IsUnitLowerTriangular.semiInfUnitLowerInv_supportMul`,
  `Matrix.IsUpperUnitriangular.supportMul_semiInfUnitUpperInv`,
  `Matrix.IsUpperUnitriangular.semiInfUnitUpperInv_supportMul`.
* `Matrix.IsSemiInfGaussBorel`, `Matrix.isSemiInfGaussBorel_iff_biorthogonal`,
  `Matrix.IsSemiInfGaussBorel.semiInfTrunc`, `Matrix.IsSemiInfGaussBorel.unique`,
  `Matrix.exists_isSemiInfGaussBorel_iff_forall_isUnit_det_semiInfTrunc`,
  `Matrix.existsUnique_isSemiInfGaussBorel_iff_forall_isUnit_det_semiInfTrunc`,
  `Matrix.semiInfUnitLowerInv_eq_infLowerInv`, `Matrix.semiInfUnitUpperInv_eq_infUpperInv`,
  `Matrix.hasGaussBorel_iff_exists_isSemiInfGaussBorel`.
* `Matrix.semiInfCoordProj`, `Matrix.semiInfZeroPad`, `Matrix.semiInfColTrunc`,
  `Matrix.semiInfRowTrunc`, `Matrix.supportMul_semiInfZeroPad_supportMul`,
  `Matrix.IsSemiInfGaussBorel.abc_truncated_inv`,
  `Matrix.exists_nonsymm_tridiagonal_isSemiInfGaussBorel_rat`,
  `Matrix.supportMul_self_and_not_exists_isSemiInfGaussBorel_swap_one_two_rat`.

## References

* Manuel Mañas, Miguel Rojas, JianWen Wu, *Bivariate multiple orthogonal polynomials of mixed
  type on the step-line*, arXiv:2507.17694 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Leading principal truncations and semi-infinite unitriangular inverses -/

section SemiInfTriangular

variable {α γ R : Type*}

/-- Restricting `M.semiInfTrunc n` to its leading `(m + 1) × (m + 1)` principal submatrix for
`m ≤ n` recovers `M.semiInfTrunc m`. -/
@[simp, grind =]
theorem leadingPrincipalSubmatrix_semiInfTrunc (M : Matrix ℕ ℕ R) {m n : ℕ} (hmn : m ≤ n) :
    (M.semiInfTrunc n).leadingPrincipalSubmatrix (Nat.add_le_add_right hmn 1) =
      M.semiInfTrunc m := by ext i j; rfl
/-- Equivalence between `Matrix.IsInfLowerTriangular` and `Matrix.IsLowerTriangular` on `ℕ`. -/
theorem isInfLowerTriangular_iff_isLowerTriangular [Zero R] (L : Matrix ℕ ℕ R) :
    IsInfLowerTriangular L ↔ L.IsLowerTriangular :=
  ⟨fun h _ _ hij ↦ h _ _ (OrderDual.toDual_lt_toDual.mp hij),
    fun h _ _ hij ↦ h (OrderDual.toDual_lt_toDual.mpr hij)⟩
/-- Equivalence between `Matrix.IsInfUpperTriangular` and `Matrix.IsUpperTriangular` on `ℕ`. -/
theorem isInfUpperTriangular_iff_isUpperTriangular [Zero R] (U : Matrix ℕ ℕ R) :
    IsInfUpperTriangular U ↔ U.IsUpperTriangular := Iff.rfl
/-- Equivalence between `IsInfUnitLowerTriangular` and `IsUnitLowerTriangular` on `ℕ`. -/
theorem isInfUnitLowerTriangular_iff_isUnitLowerTriangular [Zero R] [One R] (L : Matrix ℕ ℕ R) :
    IsInfUnitLowerTriangular L ↔ L.IsUnitLowerTriangular := by
  rw [isUnitLowerTriangular_def, ← isInfLowerTriangular_iff_isLowerTriangular]; rfl
/-- Equivalence between `IsInfUnitUpperTriangular` and `IsUpperUnitriangular` on `ℕ`. -/
theorem isInfUnitUpperTriangular_iff_isUpperUnitriangular [Zero R] [One R] (U : Matrix ℕ ℕ R) :
    IsInfUnitUpperTriangular U ↔ U.IsUpperUnitriangular := by
  rw [isUpperUnitriangular_def]; rfl
/-- Every lower-triangular semi-infinite matrix indexed by `ℕ` has finite rows. -/
theorem IsLowerTriangular.hasFiniteRows_nat [Zero R] {L : Matrix ℕ ℕ R}
    (hL : L.IsLowerTriangular) : L.HasFiniteRows :=
  (isInfRowBounded_iff_hasFiniteRows L).mp
    ((isInfLowerTriangular_iff_isLowerTriangular L).mpr hL).isInfRowBounded
/-- Finite-sum formula `(L.supportMul B) i j = ∑ k ∈ Finset.range (i + 1), L i k * B k j` for any
lower-triangular `L : Matrix ℕ ℕ R`. -/
theorem IsLowerTriangular.supportMul_apply_nat [NonUnitalNonAssocSemiring R] {L : Matrix ℕ ℕ R}
    (hL : L.IsLowerTriangular) (B : Matrix ℕ γ R) (i : ℕ) (j : γ) :
    (L.supportMul B) i j = ∑ k ∈ Finset.range (i + 1), L i k * B k j :=
  supportMul_apply_eq_sum_of_rowSupport_subset fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hle; exact hk (hL (by omega : i < k))
/-- Every upper-triangular semi-infinite matrix indexed by `ℕ` has finite columns. -/
theorem IsUpperTriangular.hasFiniteCols_nat [Zero R] {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperTriangular) : U.HasFiniteCols :=
  (isInfColBounded_iff_hasFiniteCols U).mp
    ((isInfUpperTriangular_iff_isUpperTriangular U).mpr hU).isInfColBounded
/-- Finite-sum formula `(A.supportMul U) i j = ∑ k ∈ Finset.range (j + 1), A i k * U k j` for any
upper-triangular `U : Matrix ℕ ℕ R`. -/
theorem IsUpperTriangular.supportMul_apply_nat [NonUnitalNonAssocSemiring R] {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperTriangular) (A : Matrix α ℕ R) (i : α) (j : ℕ) :
    (A.supportMul U) i j = ∑ k ∈ Finset.range (j + 1), A i k * U k j :=
  supportMul_apply_eq_sum_of_colSupport_subset fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hle; exact hk (hU (by omega : j < k))
/-- Lower-triangular matrices over any linear order are closed under `Matrix.supportMul`. -/
theorem IsLowerTriangular.supportMul [LinearOrder α] [NonUnitalNonAssocSemiring R]
    {L₁ L₂ : Matrix α α R} (h₁ : L₁.IsLowerTriangular) (h₂ : L₂.IsLowerTriangular) :
    (L₁.supportMul L₂).IsLowerTriangular := fun i j hij ↦ by
  have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
  rw [supportMul_apply]; refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  rcases lt_or_ge i k with hik | hki
  · rw [h₁ (OrderDual.toDual_lt_toDual.mpr hik), zero_mul]
  · rw [h₂ (OrderDual.toDual_lt_toDual.mpr (lt_of_le_of_lt hki hij')), mul_zero]
/-- Upper-triangular matrices over any linear order are closed under `Matrix.supportMul`. -/
theorem IsUpperTriangular.supportMul [LinearOrder α] [NonUnitalNonAssocSemiring R]
    {U₁ U₂ : Matrix α α R} (h₁ : U₁.IsUpperTriangular) (h₂ : U₂.IsUpperTriangular) :
    (U₁.supportMul U₂).IsUpperTriangular := fun i j hji ↦ by
  rw [supportMul_apply]; refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  rcases lt_or_ge k i with hki | hik
  · rw [h₁ hki, zero_mul]
  · rw [h₂ (lt_of_lt_of_le hji hik), mul_zero]
/-- Unit-lower-triangular matrices over any linear order are closed under `Matrix.supportMul`. -/
theorem IsUnitLowerTriangular.supportMul [LinearOrder α] [NonAssocSemiring R]
    {L₁ L₂ : Matrix α α R} (h₁ : L₁.IsUnitLowerTriangular) (h₂ : L₂.IsUnitLowerTriangular) :
    (L₁.supportMul L₂).IsUnitLowerTriangular := by
  rw [isUnitLowerTriangular_def]
  refine ⟨h₁.isLowerTriangular.supportMul h₂.isLowerTriangular, fun i ↦ ?_⟩
  rw [supportMul_apply, finsum_eq_single _ i fun _ hki ↦ ?_, h₁.apply_diag i, h₂.apply_diag i,
    mul_one]
  rcases lt_or_gt_of_ne hki with hlt | hgt
  · rw [h₂.apply_of_lt hlt, mul_zero]
  · rw [h₁.apply_of_lt hgt, zero_mul]
/-- Upper-unitriangular matrices over any linear order are closed under `Matrix.supportMul`. -/
theorem IsUpperUnitriangular.supportMul [LinearOrder α] [NonAssocSemiring R]
    {U₁ U₂ : Matrix α α R} (h₁ : U₁.IsUpperUnitriangular) (h₂ : U₂.IsUpperUnitriangular) :
    (U₁.supportMul U₂).IsUpperUnitriangular := by
  rw [isUpperUnitriangular_def]
  refine ⟨h₁.isUpperTriangular.supportMul h₂.isUpperTriangular, fun i ↦ ?_⟩
  rw [supportMul_apply, finsum_eq_single _ i fun _ hki ↦ ?_, h₁.apply_diag i, h₂.apply_diag i,
    mul_one]
  rcases lt_or_gt_of_ne hki with hlt | hgt
  · rw [h₁.apply_of_lt hlt, zero_mul]
  · rw [h₂.apply_of_lt hgt, mul_zero]
/-- Leading principal truncation preserves lower triangularity. -/
theorem IsLowerTriangular.semiInfTrunc [Zero R] {L : Matrix ℕ ℕ R}
    (hL : L.IsLowerTriangular) (n : ℕ) : (L.semiInfTrunc n).IsLowerTriangular := fun _ _ hij ↦
  hL (OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hij)))
/-- Leading principal truncation preserves upper triangularity. -/
theorem IsUpperTriangular.semiInfTrunc [Zero R] {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperTriangular) (n : ℕ) : (U.semiInfTrunc n).IsUpperTriangular :=
  fun _ _ hji ↦ hU (Fin.lt_def.mp hji)
/-- Leading principal truncation preserves unit lower triangularity. -/
theorem IsUnitLowerTriangular.semiInfTrunc [Zero R] [One R] {L : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) (n : ℕ) : (L.semiInfTrunc n).IsUnitLowerTriangular :=
  (isUnitLowerTriangular_def _).mpr
    ⟨hL.isLowerTriangular.semiInfTrunc n, fun i ↦ hL.apply_diag i.val⟩
/-- Leading principal truncation preserves upper unitriangularity. -/
theorem IsUpperUnitriangular.semiInfTrunc [Zero R] [One R] {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) (n : ℕ) : (U.semiInfTrunc n).IsUpperUnitriangular :=
  (isUpperUnitriangular_def _).mpr
    ⟨hU.isUpperTriangular.semiInfTrunc n, fun i ↦ hU.apply_diag i.val⟩
/-- Left multiplication by a lower-triangular matrix commutes with `Matrix.semiInfTrunc`. -/
theorem semiInfTrunc_supportMul_of_isLowerTriangular [NonUnitalNonAssocSemiring R]
    {A B : Matrix ℕ ℕ R} (hA : A.IsLowerTriangular) (n : ℕ) :
    (A.supportMul B).semiInfTrunc n = A.semiInfTrunc n * B.semiInfTrunc n := by
  ext i j; rw [semiInfTrunc_apply, hA.supportMul_apply_nat, Matrix.mul_apply]
  simp only [semiInfTrunc_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ A i.val k * B k j.val) (n + 1)]
  refine Finset.sum_subset (Finset.range_mono (by omega : i.val + 1 ≤ n + 1)) fun k _ hnot ↦ ?_
  rw [Finset.mem_range] at hnot; rw [hA (by omega : i.val < k), zero_mul]
/-- Right multiplication by an upper-triangular matrix commutes with `Matrix.semiInfTrunc`. -/
theorem semiInfTrunc_supportMul_of_isUpperTriangular [NonUnitalNonAssocSemiring R]
    {A B : Matrix ℕ ℕ R} (hB : B.IsUpperTriangular) (n : ℕ) :
    (A.supportMul B).semiInfTrunc n = A.semiInfTrunc n * B.semiInfTrunc n := by
  ext i j; rw [semiInfTrunc_apply, hB.supportMul_apply_nat, Matrix.mul_apply]
  simp only [semiInfTrunc_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ A i.val k * B k j.val) (n + 1)]
  refine Finset.sum_subset (Finset.range_mono (by omega : j.val + 1 ≤ n + 1)) fun k _ hnot ↦ ?_
  rw [Finset.mem_range] at hnot; rw [hB (by omega : j.val < k), mul_zero]
/-- The *semi-infinite unit-lower-triangular inverse* candidate of `L : Matrix ℕ ℕ R`. -/
noncomputable def semiInfUnitLowerInv [CommRing R] (L : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ (L.semiInfTrunc (max i j))⁻¹ ⟨i, by omega⟩ ⟨j, by omega⟩
/-- Definitional unfolding of `Matrix.semiInfUnitLowerInv`. -/
theorem semiInfUnitLowerInv_def [CommRing R] (L : Matrix ℕ ℕ R) : L.semiInfUnitLowerInv =
      Matrix.of fun i j ↦ (L.semiInfTrunc (max i j))⁻¹ ⟨i, by omega⟩ ⟨j, by omega⟩ := by rfl
/-- Entrywise formula for `Matrix.semiInfUnitLowerInv`. -/
@[simp, grind =] theorem semiInfUnitLowerInv_apply [CommRing R] (L : Matrix ℕ ℕ R) (i j : ℕ) :
    L.semiInfUnitLowerInv i j =
      (L.semiInfTrunc (max i j))⁻¹ ⟨i, by omega⟩ ⟨j, by omega⟩ := by rfl
/-- The *semi-infinite unit-upper-triangular inverse* candidate `(Uᵀ.semiInfUnitLowerInv)ᵀ`. -/
noncomputable def semiInfUnitUpperInv [CommRing R] (U : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  (Uᵀ.semiInfUnitLowerInv)ᵀ
/-- Definitional unfolding of `Matrix.semiInfUnitUpperInv`. -/
theorem semiInfUnitUpperInv_def [CommRing R] (U : Matrix ℕ ℕ R) :
    U.semiInfUnitUpperInv = (Uᵀ.semiInfUnitLowerInv)ᵀ := by rfl
/-- Entrywise formula for `Matrix.semiInfUnitUpperInv`. -/
@[simp, grind =] theorem semiInfUnitUpperInv_apply [CommRing R] (U : Matrix ℕ ℕ R) (i j : ℕ) :
    U.semiInfUnitUpperInv i j = Uᵀ.semiInfUnitLowerInv j i := by rfl
private lemma semiInfTrunc_of_coherent_family (B : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hcoh : ∀ {m n : ℕ} (hmn : m ≤ n),
      (B n).leadingPrincipalSubmatrix (Nat.add_le_add_right hmn 1) = B m) (n : ℕ) :
    (Matrix.of fun i j ↦ B (max i j) ⟨i, by omega⟩ ⟨j, by omega⟩).semiInfTrunc n = B n := by
  ext i j; have hmn : max i.val j.val ≤ n := by omega
  have hij := congrFun (congrFun (hcoh hmn) ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  rw [leadingPrincipalSubmatrix_apply] at hij
  have hi : Fin.castLE (Nat.add_le_add_right hmn 1) ⟨i.val, by omega⟩ = i := Fin.ext rfl
  have hj : Fin.castLE (Nat.add_le_add_right hmn 1) ⟨j.val, by omega⟩ = j := Fin.ext rfl
  rw [hi, hj] at hij; exact hij.symm
private lemma isUnitLowerTriangular_of_semiInfTrunc [Zero R] [One R] {A : Matrix ℕ ℕ R}
    (hA : ∀ n, (A.semiInfTrunc n).IsUnitLowerTriangular) : A.IsUnitLowerTriangular := by
  rw [isUnitLowerTriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ (hA (max i i)).apply_diag ⟨i, by omega⟩⟩
  have hij' : (⟨i, by omega⟩ : Fin (max i j + 1)) < ⟨j, by omega⟩ :=
    OrderDual.toDual_lt_toDual.mp hij
  exact (hA (max i j)).apply_of_lt hij'

section CommRing

variable [CommRing R]
/-- **Projective coherence of semi-infinite unit-lower-triangular inversion**: for every `n : ℕ`,
`(L.semiInfUnitLowerInv).semiInfTrunc n = (L.semiInfTrunc n)⁻¹`. -/
theorem IsUnitLowerTriangular.semiInfTrunc_semiInfUnitLowerInv {L : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) (n : ℕ) :
    L.semiInfUnitLowerInv.semiInfTrunc n = (L.semiInfTrunc n)⁻¹ :=
  semiInfTrunc_of_coherent_family (fun k ↦ (L.semiInfTrunc k)⁻¹) (fun hmn ↦ by
    rw [(hL.semiInfTrunc _).leadingPrincipalSubmatrix_inv (Nat.add_le_add_right hmn 1),
      leadingPrincipalSubmatrix_semiInfTrunc L hmn]) n
/-- `L.semiInfUnitLowerInv` is unit lower triangular whenever `L` is. -/
theorem IsUnitLowerTriangular.semiInfUnitLowerInv {L : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) : L.semiInfUnitLowerInv.IsUnitLowerTriangular :=
  isUnitLowerTriangular_of_semiInfTrunc fun n ↦ by
    rw [hL.semiInfTrunc_semiInfUnitLowerInv]; exact (hL.semiInfTrunc n).inv
/-- Right-inverse identity `L.supportMul L.semiInfUnitLowerInv = 1` (unit-lower-triangular `L`). -/
theorem IsUnitLowerTriangular.supportMul_semiInfUnitLowerInv {L : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) : L.supportMul L.semiInfUnitLowerInv = 1 := by
  rw [ext_iff_forall_semiInfTrunc_eq]; intro n
  rw [semiInfTrunc_supportMul_of_isLowerTriangular hL.isLowerTriangular,
    hL.semiInfTrunc_semiInfUnitLowerInv, (hL.semiInfTrunc n).mul_inv, semiInfTrunc_one]
/-- Left-inverse identity `L.semiInfUnitLowerInv.supportMul L = 1` for unit-lower-triangular `L`. -/
theorem IsUnitLowerTriangular.semiInfUnitLowerInv_supportMul {L : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) : L.semiInfUnitLowerInv.supportMul L = 1 := by
  rw [ext_iff_forall_semiInfTrunc_eq]; intro n
  rw [semiInfTrunc_supportMul_of_isLowerTriangular hL.semiInfUnitLowerInv.isLowerTriangular,
    hL.semiInfTrunc_semiInfUnitLowerInv, (hL.semiInfTrunc n).inv_mul, semiInfTrunc_one]
/-- Any unrestricted right inverse `X` (`L.supportMul X = 1`) equals `L.semiInfUnitLowerInv`. -/
theorem IsUnitLowerTriangular.eq_semiInfUnitLowerInv_of_supportMul_eq_one {L X : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) (hX : L.supportMul X = 1) : X = L.semiInfUnitLowerInv := by
  rw [← one_supportMul X, ← hL.semiInfUnitLowerInv_supportMul,
    supportMul_assoc_of_hasFiniteRows_left
      hL.semiInfUnitLowerInv.isLowerTriangular.hasFiniteRows_nat
      hL.isLowerTriangular.hasFiniteRows_nat, hX, supportMul_one]
/-- Any row-finite left inverse `Y` (`Y.supportMul L = 1`) equals `L.semiInfUnitLowerInv`. -/
theorem IsUnitLowerTriangular.eq_semiInfUnitLowerInv_of_eq_one_supportMul {L Y : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) (hY : Y.HasFiniteRows) (hYL : Y.supportMul L = 1) :
    Y = L.semiInfUnitLowerInv := by
  rw [← supportMul_one Y, ← hL.supportMul_semiInfUnitLowerInv,
    ← supportMul_assoc_of_hasFiniteRows_left hY hL.isLowerTriangular.hasFiniteRows_nat, hYL,
    one_supportMul]
/-- Semi-infinite unit-lower-triangular inversion is an involution. -/
@[simp] theorem IsUnitLowerTriangular.semiInfUnitLowerInv_semiInfUnitLowerInv {L : Matrix ℕ ℕ R}
    (hL : L.IsUnitLowerTriangular) : L.semiInfUnitLowerInv.semiInfUnitLowerInv = L :=
  (hL.semiInfUnitLowerInv.eq_semiInfUnitLowerInv_of_supportMul_eq_one
    hL.semiInfUnitLowerInv_supportMul).symm
/-- **Projective coherence of semi-infinite upper-unitriangular inversion**: for every `n : ℕ`,
`(U.semiInfUnitUpperInv).semiInfTrunc n = (U.semiInfTrunc n)⁻¹`. -/
theorem IsUpperUnitriangular.semiInfTrunc_semiInfUnitUpperInv {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) (n : ℕ) :
    U.semiInfUnitUpperInv.semiInfTrunc n = (U.semiInfTrunc n)⁻¹ := by
  rw [semiInfUnitUpperInv_def, semiInfTrunc_transpose,
    hU.transpose.semiInfTrunc_semiInfUnitLowerInv n, semiInfTrunc_transpose,
    transpose_nonsing_inv, transpose_transpose]
/-- The semi-infinite inverse `U.semiInfUnitUpperInv` of an upper-unitriangular matrix `U` is
upper unitriangular. -/
theorem IsUpperUnitriangular.semiInfUnitUpperInv {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) : U.semiInfUnitUpperInv.IsUpperUnitriangular :=
  hU.transpose.semiInfUnitLowerInv.transpose
/-- Right-inverse identity `U.supportMul U.semiInfUnitUpperInv = 1` for upper-unitriangular `U`. -/
theorem IsUpperUnitriangular.supportMul_semiInfUnitUpperInv {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) : U.supportMul U.semiInfUnitUpperInv = 1 := by
  rw [← transpose_inj, supportMul_transpose, semiInfUnitUpperInv_def, transpose_transpose,
    hU.transpose.semiInfUnitLowerInv_supportMul, transpose_one]
/-- Left-inverse identity `U.semiInfUnitUpperInv.supportMul U = 1` for upper-unitriangular `U`. -/
theorem IsUpperUnitriangular.semiInfUnitUpperInv_supportMul {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) : U.semiInfUnitUpperInv.supportMul U = 1 := by
  rw [← transpose_inj, supportMul_transpose, semiInfUnitUpperInv_def, transpose_transpose,
    hU.transpose.supportMul_semiInfUnitLowerInv, transpose_one]
/-- Any unrestricted left inverse `X` satisfying `X.supportMul U = 1` for upper-unitriangular `U`
must equal `U.semiInfUnitUpperInv`. -/
theorem IsUpperUnitriangular.eq_semiInfUnitUpperInv_of_eq_one_supportMul {U X : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) (hXU : X.supportMul U = 1) : X = U.semiInfUnitUpperInv := by
  rw [← transpose_inj, semiInfUnitUpperInv_def, transpose_transpose]
  refine hU.transpose.eq_semiInfUnitLowerInv_of_supportMul_eq_one ?_
  rw [← supportMul_transpose, hXU, transpose_one]
/-- Any column-finite right inverse `Y` satisfying `U.supportMul Y = 1` for upper-unitriangular `U`
must equal `U.semiInfUnitUpperInv`. -/
theorem IsUpperUnitriangular.eq_semiInfUnitUpperInv_of_supportMul_eq_one {U Y : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) (hY : Y.HasFiniteCols) (hUY : U.supportMul Y = 1) :
    Y = U.semiInfUnitUpperInv := by
  rw [← transpose_inj, semiInfUnitUpperInv_def, transpose_transpose]
  refine hU.transpose.eq_semiInfUnitLowerInv_of_eq_one_supportMul hY.transpose ?_
  rw [← supportMul_transpose, hUY, transpose_one]
/-- Semi-infinite upper-unitriangular inversion is an involution. -/
@[simp] theorem IsUpperUnitriangular.semiInfUnitUpperInv_semiInfUnitUpperInv {U : Matrix ℕ ℕ R}
    (hU : U.IsUpperUnitriangular) : U.semiInfUnitUpperInv.semiInfUnitUpperInv = U :=
  (hU.semiInfUnitUpperInv.eq_semiInfUnitUpperInv_of_eq_one_supportMul
    hU.supportMul_semiInfUnitUpperInv).symm

end CommRing

end SemiInfTriangular

/-! ### 2. Semi-infinite Gauss–Borel factorization, coordinate projection, and ABC inverse -/

section SemiInfGaussBorel

/-- A semi-infinite matrix `M : Matrix ℕ ℕ R` admits a *semi-infinite nonsymmetric Gauss–Borel
factorization* `(S, h, Sbar)` if `S` and `Sbar` are unit lower triangular, every pivot `h n` is a
unit in `R`, and
`M = S.semiInfUnitLowerInv.supportMul ((diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ)`. -/
def IsSemiInfGaussBorel {R : Type*} [CommRing R] (M S : Matrix ℕ ℕ R) (h : ℕ → R)
    (Sbar : Matrix ℕ ℕ R) : Prop :=
  S.IsUnitLowerTriangular ∧ Sbar.IsUnitLowerTriangular ∧ (∀ n, IsUnit (h n)) ∧
    M = S.semiInfUnitLowerInv.supportMul ((diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ)
/-- Definitional unfolding of `Matrix.IsSemiInfGaussBorel`. -/
theorem isSemiInfGaussBorel_def {R : Type*} [CommRing R] (M S : Matrix ℕ ℕ R) (h : ℕ → R)
    (Sbar : Matrix ℕ ℕ R) :
    M.IsSemiInfGaussBorel S h Sbar =
      (S.IsUnitLowerTriangular ∧ Sbar.IsUnitLowerTriangular ∧ (∀ n, IsUnit (h n)) ∧
        M = S.semiInfUnitLowerInv.supportMul
          ((diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ)) := by
  rfl
/-- Logical equivalence unfolding `Matrix.IsSemiInfGaussBorel`. -/
@[simp, grind =]
theorem isSemiInfGaussBorel_iff {R : Type*} [CommRing R] (M S : Matrix ℕ ℕ R) (h : ℕ → R)
    (Sbar : Matrix ℕ ℕ R) :
    M.IsSemiInfGaussBorel S h Sbar ↔
      S.IsUnitLowerTriangular ∧ Sbar.IsUnitLowerTriangular ∧ (∀ n, IsUnit (h n)) ∧
        M = S.semiInfUnitLowerInv.supportMul
          ((diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ) :=
  Iff.rfl

section CommRing

variable {R : Type*} [CommRing R] {M S Sbar : Matrix ℕ ℕ R} {h : ℕ → R}
/-- Left wave factor `S` is unit lower triangular. -/
theorem IsSemiInfGaussBorel.isUnitLowerTriangular_left
    (hGB : M.IsSemiInfGaussBorel S h Sbar) : S.IsUnitLowerTriangular := hGB.1
/-- Right wave factor `Sbar` is unit lower triangular. -/
theorem IsSemiInfGaussBorel.isUnitLowerTriangular_right
    (hGB : M.IsSemiInfGaussBorel S h Sbar) : Sbar.IsUnitLowerTriangular := hGB.2.1
/-- Every pivot `h n` is a unit in `R`. -/
theorem IsSemiInfGaussBorel.isUnit_diag
    (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) : IsUnit (h n) := hGB.2.2.1 n
/-- Product decomposition of `M` in `Matrix.IsSemiInfGaussBorel`. -/
theorem IsSemiInfGaussBorel.eq_supportMul (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    M = S.semiInfUnitLowerInv.supportMul ((diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ) :=
  hGB.2.2.2
/-- Over any nontrivial commutative ring, every pivot `h n` is nonzero. -/
theorem IsSemiInfGaussBorel.diag_ne_zero [Nontrivial R]
    (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) : h n ≠ 0 := (hGB.isUnit_diag n).ne_zero
/-- Left identity `S.supportMul M = (diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ`. -/
theorem IsSemiInfGaussBorel.left_supportMul_eq (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    S.supportMul M = (diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ := by
  have hS := hGB.isUnitLowerTriangular_left
  rw [hGB.eq_supportMul,
    ← supportMul_assoc_of_hasFiniteRows_left hS.isLowerTriangular.hasFiniteRows_nat
    hS.semiInfUnitLowerInv.isLowerTriangular.hasFiniteRows_nat,
    hS.supportMul_semiInfUnitLowerInv, one_supportMul]
/-- Right identity `M.supportMul Sbarᵀ = S.semiInfUnitLowerInv.supportMul (diagonal h)`. -/
theorem IsSemiInfGaussBorel.supportMul_right_transpose_eq (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    M.supportMul Sbarᵀ = S.semiInfUnitLowerInv.supportMul (diagonal h) := by
  have hS := hGB.isUnitLowerTriangular_left; have hSb := hGB.isUnitLowerTriangular_right
  have hCanc : (Sbar.semiInfUnitLowerInv)ᵀ.supportMul Sbarᵀ = 1 := by
    rw [← supportMul_transpose, hSb.supportMul_semiInfUnitLowerInv, transpose_one]
  rw [hGB.eq_supportMul, supportMul_assoc_of_hasFiniteRows_hasFiniteCols
      hS.semiInfUnitLowerInv.isLowerTriangular.hasFiniteRows_nat
      hSb.transpose.isUpperTriangular.hasFiniteCols_nat,
    supportMul_assoc_of_hasFiniteCols_right
      hSb.semiInfUnitLowerInv.transpose.isUpperTriangular.hasFiniteCols_nat
      hSb.transpose.isUpperTriangular.hasFiniteCols_nat, hCanc, supportMul_one]
/-- Left-associated biorthogonality identity `(S.supportMul M).supportMul Sbarᵀ = diagonal h`. -/
theorem IsSemiInfGaussBorel.biorthogonal_left_assoc (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    (S.supportMul M).supportMul Sbarᵀ = diagonal h := by
  have hSb := hGB.isUnitLowerTriangular_right
  have hCanc : (Sbar.semiInfUnitLowerInv)ᵀ.supportMul Sbarᵀ = 1 := by
    rw [← supportMul_transpose, hSb.supportMul_semiInfUnitLowerInv, transpose_one]
  rw [hGB.left_supportMul_eq, supportMul_assoc_of_hasFiniteCols_right
    hSb.semiInfUnitLowerInv.transpose.isUpperTriangular.hasFiniteCols_nat
    hSb.transpose.isUpperTriangular.hasFiniteCols_nat, hCanc, supportMul_one]
/-- Right-associated biorthogonality identity `S.supportMul (M.supportMul Sbarᵀ) = diagonal h`. -/
theorem IsSemiInfGaussBorel.biorthogonal_right_assoc (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    S.supportMul (M.supportMul Sbarᵀ) = diagonal h := by
  rw [← supportMul_assoc_of_hasFiniteRows_hasFiniteCols
    hGB.isUnitLowerTriangular_left.isLowerTriangular.hasFiniteRows_nat
    hGB.isUnitLowerTriangular_right.transpose.isUpperTriangular.hasFiniteCols_nat,
    hGB.biorthogonal_left_assoc]
/-- **Biorthogonal characterization**: for unit-lower-triangular `S, Sbar` and unit pivots `h`,
`M.IsSemiInfGaussBorel S h Sbar` holds iff `(S.supportMul M).supportMul Sbarᵀ = diagonal h`. -/
theorem isSemiInfGaussBorel_iff_biorthogonal (M : Matrix ℕ ℕ R)
    (hS : S.IsUnitLowerTriangular) (hSbar : Sbar.IsUnitLowerTriangular) (hh : ∀ n, IsUnit (h n)) :
    M.IsSemiInfGaussBorel S h Sbar ↔ (S.supportMul M).supportMul Sbarᵀ = diagonal h := by
  refine ⟨IsSemiInfGaussBorel.biorthogonal_left_assoc, fun hBio ↦ ⟨hS, hSbar, hh, ?_⟩⟩
  have hCanc : Sbarᵀ.supportMul (Sbar.semiInfUnitLowerInv)ᵀ = 1 := by
    rw [← supportMul_transpose, hSbar.semiInfUnitLowerInv_supportMul, transpose_one]
  have hSM : S.supportMul M = (diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ := by
    rw [← supportMul_one (S.supportMul M), ← hCanc,
      ← supportMul_assoc_of_hasFiniteCols_right hSbar.transpose.isUpperTriangular.hasFiniteCols_nat
        hSbar.semiInfUnitLowerInv.transpose.isUpperTriangular.hasFiniteCols_nat, hBio]
  rw [← one_supportMul M, ← hS.semiInfUnitLowerInv_supportMul,
    supportMul_assoc_of_hasFiniteRows_left
      hS.semiInfUnitLowerInv.isLowerTriangular.hasFiniteRows_nat
      hS.isLowerTriangular.hasFiniteRows_nat, hSM]
/-- **Truncation inheritance**: if `M.IsSemiInfGaussBorel S h Sbar`, then for every `n : ℕ`,
`M.semiInfTrunc n` has finite Gauss–Borel factorization
`((S.semiInfTrunc n)⁻¹, fun i ↦ h i.1, ((Sbar.semiInfTrunc n)⁻¹)ᵀ)`. -/
theorem IsSemiInfGaussBorel.semiInfTrunc (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (M.semiInfTrunc n).IsGaussBorel (S.semiInfTrunc n)⁻¹ (fun i ↦ h i.val)
      ((Sbar.semiInfTrunc n)⁻¹)ᵀ := by
  have hS := hGB.isUnitLowerTriangular_left; have hSb := hGB.isUnitLowerTriangular_right
  rw [isGaussBorel_iff]
  refine ⟨(hS.semiInfTrunc n).inv, (hSb.semiInfTrunc n).inv.transpose,
    fun i ↦ hGB.isUnit_diag i.val, ?_⟩
  rw [hGB.eq_supportMul,
    semiInfTrunc_supportMul_of_isLowerTriangular hS.semiInfUnitLowerInv.isLowerTriangular,
    hS.semiInfTrunc_semiInfUnitLowerInv,
    semiInfTrunc_supportMul_of_isUpperTriangular
      hSb.semiInfUnitLowerInv.transpose.isUpperTriangular,
    semiInfTrunc_diagonal, semiInfTrunc_transpose, hSb.semiInfTrunc_semiInfUnitLowerInv,
    Matrix.mul_assoc]
/-- Determinant product formula `(M.semiInfTrunc n).det = ∏ k ∈ Finset.range (n + 1), h k`. -/
theorem IsSemiInfGaussBorel.det_semiInfTrunc_eq_prod
    (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (M.semiInfTrunc n).det = ∏ k ∈ Finset.range (n + 1), h k := by
  rw [(hGB.semiInfTrunc n).det_eq_prod, Fin.prod_univ_eq_prod_range]
/-- Every finite truncation `M.semiInfTrunc n` has unit determinant. -/
theorem IsSemiInfGaussBorel.isUnit_det_semiInfTrunc
    (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    IsUnit (M.semiInfTrunc n).det := (hGB.semiInfTrunc n).isUnit_det
/-- Initial pivot identity `h 0 = (M.semiInfTrunc 0).det`. -/
theorem IsSemiInfGaussBorel.diag_zero_eq_det (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    h 0 = (M.semiInfTrunc 0).det := by rw [hGB.det_semiInfTrunc_eq_prod 0, Finset.prod_range_one]
/-- Determinant recurrence `(M.semiInfTrunc (n + 1)).det = (M.semiInfTrunc n).det * h (n + 1)`. -/
theorem IsSemiInfGaussBorel.det_semiInfTrunc_succ (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (M.semiInfTrunc (n + 1)).det = (M.semiInfTrunc n).det * h (n + 1) := by
  rw [hGB.det_semiInfTrunc_eq_prod (n + 1), hGB.det_semiInfTrunc_eq_prod n,
    Finset.prod_range_succ]
/-- **Uniqueness of semi-infinite Gauss–Borel factorization** over any commutative ring. -/
theorem IsSemiInfGaussBorel.unique {S₁ S₂ Sbar₁ Sbar₂ : Matrix ℕ ℕ R} {h₁ h₂ : ℕ → R}
    (H₁ : M.IsSemiInfGaussBorel S₁ h₁ Sbar₁) (H₂ : M.IsSemiInfGaussBorel S₂ h₂ Sbar₂) :
    S₁ = S₂ ∧ h₁ = h₂ ∧ Sbar₁ = Sbar₂ := by
  have htrunc (n : ℕ) := (H₁.semiInfTrunc n).unique (H₂.semiInfTrunc n)
  have hinv_eq {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
      (hA : A.IsUnitLowerTriangular) (hB : B.IsUnitLowerTriangular) (h : A⁻¹ = B⁻¹) : A = B := by
    rw [← inv_eq_right_inv hA.inv_mul, h, inv_eq_right_inv hB.inv_mul]
  refine ⟨ext_iff_forall_semiInfTrunc_eq.mpr fun n ↦
      hinv_eq (H₁.isUnitLowerTriangular_left.semiInfTrunc n)
        (H₂.isUnitLowerTriangular_left.semiInfTrunc n) (htrunc n).1,
    funext fun n ↦ congrFun (htrunc n).2.1 ⟨n, by omega⟩,
    ext_iff_forall_semiInfTrunc_eq.mpr fun n ↦
      hinv_eq (H₁.isUnitLowerTriangular_right.semiInfTrunc n)
        (H₂.isUnitLowerTriangular_right.semiInfTrunc n) ?_⟩
  simpa only [transpose_transpose] using congrArg transpose (htrunc n).2.2
/-- Transposing `M.IsSemiInfGaussBorel S h Sbar` swaps `S` and `Sbar`. -/
theorem IsSemiInfGaussBorel.transpose (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    Mᵀ.IsSemiInfGaussBorel Sbar h S := by
  rw [isSemiInfGaussBorel_iff_biorthogonal Mᵀ hGB.isUnitLowerTriangular_right
    hGB.isUnitLowerTriangular_left hGB.isUnit_diag]
  have hT := congrArg Matrix.transpose hGB.biorthogonal_right_assoc
  rw [supportMul_transpose, supportMul_transpose, transpose_transpose, diagonal_transpose] at hT
  exact hT
/-- Symmetric reduction: `M` is symmetric iff `S = Sbar`. -/
theorem IsSemiInfGaussBorel.isSymm_iff_eq (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    M.IsSymm ↔ S = Sbar := by
  refine ⟨fun hSymm ↦ (hGB.unique (hSymm.eq ▸ hGB.transpose)).2.2.symm, fun hEq ↦ ?_⟩
  subst hEq; rw [IsSymm, hGB.transpose.eq_supportMul, ← hGB.eq_supportMul]
/-- **Projective-limit Gauss–Borel existence criterion over a commutative ring**: `M` admits a
semi-infinite Gauss–Borel factorization iff `(M.semiInfTrunc n).det` is a unit for all `n : ℕ`. -/
theorem exists_isSemiInfGaussBorel_iff_forall_isUnit_det_semiInfTrunc (M : Matrix ℕ ℕ R) :
    (∃ S h Sbar, M.IsSemiInfGaussBorel S h Sbar) ↔ ∀ n, IsUnit (M.semiInfTrunc n).det := by
  refine ⟨fun ⟨S, h, Sbar, hGB⟩ n ↦ hGB.isUnit_det_semiInfTrunc n, fun hdet ↦ ?_⟩
  have hex (n : ℕ) : ∃ p : Matrix (Fin (n + 1)) (Fin (n + 1)) R ×
      (Fin (n + 1) → R) × Matrix (Fin (n + 1)) (Fin (n + 1)) R,
      (M.semiInfTrunc n).IsGaussBorel p.1 p.2.1 p.2.2 := by
    obtain ⟨L, d, U, hGB⟩ :=
      (exists_isGaussBorel_iff_forall_fin_isUnit_leadingPrincipalMinor (M.semiInfTrunc n)).mpr
        fun k ↦ by
          have hk : k.val ≤ n := by omega
          rw [leadingPrincipalMinor_def,
            show Nat.succ_le_of_lt k.isLt = Nat.add_le_add_right hk 1 from rfl,
            leadingPrincipalSubmatrix_semiInfTrunc M hk]
          exact hdet k.val
    exact ⟨⟨L, d, U⟩, hGB⟩
  choose p hp using hex
  have hcoh {m n : ℕ} (hmn : m ≤ n) :
      ((p n).1⁻¹).leadingPrincipalSubmatrix (Nat.add_le_add_right hmn 1) = (p m).1⁻¹ ∧
      (fun i : Fin (m + 1) ↦ (p n).2.1 (Fin.castLE (Nat.add_le_add_right hmn 1) i)) = (p m).2.1 ∧
      (((p n).2.2⁻¹)ᵀ).leadingPrincipalSubmatrix (Nat.add_le_add_right hmn 1) =
        ((p m).2.2⁻¹)ᵀ := by
    have hm := (hp n).leadingPrincipalSubmatrix (Nat.add_le_add_right hmn 1)
    rw [leadingPrincipalSubmatrix_semiInfTrunc M hmn] at hm
    obtain ⟨hL, hd, hU⟩ := hm.unique (hp m)
    exact ⟨by rw [(hp n).isUnitLowerTriangular.leadingPrincipalSubmatrix_inv, hL], hd,
      by rw [leadingPrincipalSubmatrix_transpose,
        (hp n).isUpperUnitriangular.leadingPrincipalSubmatrix_inv, hU]⟩
  let S : Matrix ℕ ℕ R := Matrix.of fun i j ↦ ((p (max i j)).1)⁻¹ ⟨i, by omega⟩ ⟨j, by omega⟩
  let h : ℕ → R := fun n ↦ (p n).2.1 ⟨n, by omega⟩
  let Sbar : Matrix ℕ ℕ R :=
    Matrix.of fun i j ↦ (((p (max i j)).2.2)⁻¹)ᵀ ⟨i, by omega⟩ ⟨j, by omega⟩
  have hStrunc (n : ℕ) : S.semiInfTrunc n = (p n).1⁻¹ :=
    semiInfTrunc_of_coherent_family (fun k ↦ (p k).1⁻¹) (fun hmn ↦ (hcoh hmn).1) n
  have hSbtrunc (n : ℕ) : Sbar.semiInfTrunc n = ((p n).2.2⁻¹)ᵀ :=
    semiInfTrunc_of_coherent_family (fun k ↦ ((p k).2.2⁻¹)ᵀ) (fun hmn ↦ (hcoh hmn).2.2) n
  have hhtrunc (n : ℕ) (i : Fin (n + 1)) : h i.val = (p n).2.1 i := by
    have hi : i.val ≤ n := by omega
    have hd := congrFun (hcoh hi).2.1 ⟨i.val, by omega⟩
    have hcast : Fin.castLE (Nat.add_le_add_right hi 1) ⟨i.val, by omega⟩ = i := Fin.ext rfl
    simpa only [h, hcast] using hd.symm
  have hS : S.IsUnitLowerTriangular := isUnitLowerTriangular_of_semiInfTrunc fun n ↦ by
    rw [hStrunc]; exact (hp n).isUnitLowerTriangular.inv
  have hSbar : Sbar.IsUnitLowerTriangular := isUnitLowerTriangular_of_semiInfTrunc fun n ↦ by
    rw [hSbtrunc]; exact (hp n).isUpperUnitriangular.inv.transpose
  refine ⟨S, h, Sbar, hS, hSbar, fun n ↦ (hp n).isUnit_diag ⟨n, by omega⟩, ?_⟩
  rw [ext_iff_forall_semiInfTrunc_eq]; intro n
  have hLinv : ((p n).1⁻¹)⁻¹ = (p n).1 := inv_eq_right_inv (hp n).isUnitLowerTriangular.inv_mul
  have hUinv : ((((p n).2.2⁻¹)ᵀ)⁻¹)ᵀ = (p n).2.2 := by
    rw [← transpose_nonsing_inv, transpose_transpose]
    exact inv_eq_right_inv (hp n).isUpperUnitriangular.inv_mul
  have hdiag : (diagonal fun i : Fin (n + 1) ↦ h i.val) = diagonal (p n).2.1 := by
    ext i j; by_cases hij : i = j <;> simp [hij, hhtrunc n]
  have hSbU := hSbar.semiInfUnitLowerInv.transpose.isUpperTriangular
  rw [semiInfTrunc_supportMul_of_isLowerTriangular hS.semiInfUnitLowerInv.isLowerTriangular,
    hS.semiInfTrunc_semiInfUnitLowerInv, hStrunc, hLinv,
    semiInfTrunc_supportMul_of_isUpperTriangular hSbU, semiInfTrunc_diagonal, hdiag,
    semiInfTrunc_transpose, hSbar.semiInfTrunc_semiInfUnitLowerInv, hSbtrunc, hUinv,
    ← Matrix.mul_assoc, ← (hp n).eq_mul]
/-- **Unique-existence criterion for semi-infinite Gauss–Borel factorization**. -/
theorem existsUnique_isSemiInfGaussBorel_iff_forall_isUnit_det_semiInfTrunc (M : Matrix ℕ ℕ R) :
    (∃! p : Matrix ℕ ℕ R × (ℕ → R) × Matrix ℕ ℕ R,
      M.IsSemiInfGaussBorel p.1 p.2.1 p.2.2) ↔ ∀ n, IsUnit (M.semiInfTrunc n).det := by
  refine ⟨fun ⟨⟨_, _, _⟩, hGB, _⟩ n ↦ hGB.isUnit_det_semiInfTrunc n, fun hdet ↦ ?_⟩
  obtain ⟨S, h, Sbar, hGB⟩ :=
    (exists_isSemiInfGaussBorel_iff_forall_isUnit_det_semiInfTrunc M).mpr hdet
  refine ⟨⟨S, h, Sbar⟩, hGB, ?_⟩
  rintro ⟨S', h', Sbar'⟩ hGB'; obtain ⟨rfl, rfl, rfl⟩ := hGB'.unique hGB; rfl

end CommRing

section Field

variable {K : Type*} [Field K] {M S Sbar : Matrix ℕ ℕ K} {h : ℕ → K}
/-- Over a field, `h (n + 1) = (M.semiInfTrunc (n + 1)).det / (M.semiInfTrunc n).det`. -/
theorem IsSemiInfGaussBorel.diag_succ_eq_div (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    h (n + 1) = (M.semiInfTrunc (n + 1)).det / (M.semiInfTrunc n).det := by
  rw [hGB.det_semiInfTrunc_succ n, mul_div_cancel_left₀ _ (hGB.isUnit_det_semiInfTrunc n).ne_zero]
/-- **Projective-limit Gauss–Borel existence criterion over a field**: `M` admits a semi-infinite
Gauss–Borel factorization iff `(M.semiInfTrunc n).det ≠ 0` for all `n : ℕ`. -/
theorem exists_isSemiInfGaussBorel_iff_forall_det_semiInfTrunc_ne_zero (M : Matrix ℕ ℕ K) :
    (∃ S h Sbar, M.IsSemiInfGaussBorel S h Sbar) ↔ ∀ n, (M.semiInfTrunc n).det ≠ 0 := by
  simp only [exists_isSemiInfGaussBorel_iff_forall_isUnit_det_semiInfTrunc, isUnit_iff_ne_zero]
/-- **Unique-existence criterion for semi-infinite Gauss–Borel factorization over a field**. -/
theorem existsUnique_isSemiInfGaussBorel_iff_forall_det_semiInfTrunc_ne_zero (M : Matrix ℕ ℕ K) :
    (∃! p : Matrix ℕ ℕ K × (ℕ → K) × Matrix ℕ ℕ K,
      M.IsSemiInfGaussBorel p.1 p.2.1 p.2.2) ↔ ∀ n, (M.semiInfTrunc n).det ≠ 0 := by
  simp only [existsUnique_isSemiInfGaussBorel_iff_forall_isUnit_det_semiInfTrunc,
    isUnit_iff_ne_zero]
/-- Over a field, `Matrix.semiInfUnitLowerInv` coincides with `Matrix.infLowerInv`. -/
theorem semiInfUnitLowerInv_eq_infLowerInv {L : Matrix ℕ ℕ K} (hL : L.IsUnitLowerTriangular) :
    L.semiInfUnitLowerInv = infLowerInv L := by
  have hL' := (isInfUnitLowerTriangular_iff_isUnitLowerTriangular L).mpr hL
  refine (hL.eq_semiInfUnitLowerInv_of_supportMul_eq_one ?_).symm
  exact infMul_infLowerInv hL'.1 fun i ↦ by rw [hL'.2]; exact one_ne_zero
/-- Over a field, `Matrix.semiInfUnitUpperInv` coincides with `Matrix.infUpperInv`. -/
theorem semiInfUnitUpperInv_eq_infUpperInv {U : Matrix ℕ ℕ K} (hU : U.IsUpperUnitriangular) :
    U.semiInfUnitUpperInv = infUpperInv U := by
  have hU' := (isInfUnitUpperTriangular_iff_isUpperUnitriangular U).mpr hU
  refine (hU.eq_semiInfUnitUpperInv_of_eq_one_supportMul ?_).symm
  exact infUpperInv_infMul hU'.1 fun i ↦ by rw [hU'.2]; exact one_ne_zero
/-- Over a field, `Matrix.IsSemiInfGaussBorel` implies `Matrix.HasGaussBorel`. -/
theorem IsSemiInfGaussBorel.hasGaussBorel (hGB : M.IsSemiInfGaussBorel S h Sbar) :
    HasGaussBorel M
  | 0 => by simp
  | n + 1 => (hGB.isUnit_det_semiInfTrunc n).ne_zero
/-- Over a field, `Matrix.HasGaussBorel M` is equivalent to the existence of a factorization
`M.IsSemiInfGaussBorel S h Sbar`. -/
theorem hasGaussBorel_iff_exists_isSemiInfGaussBorel (M : Matrix ℕ ℕ K) :
    HasGaussBorel M ↔ ∃ S h Sbar, M.IsSemiInfGaussBorel S h Sbar := by
  rw [exists_isSemiInfGaussBorel_iff_forall_det_semiInfTrunc_ne_zero]
  refine ⟨fun h n ↦ h (n + 1), fun h N ↦ ?_⟩
  rcases N with _ | n
  · simp
  · exact h n
/-- Over a field, `M.IsSemiInfGaussBorel S h Sbar` is equivalent to the `infMul` factorization
`M = infMul (infMul (infLowerInv S) (infDiag h)) (infUpperInv Sbarᵀ)`. -/
theorem isSemiInfGaussBorel_iff_gaussBorel_eq
    (hS : S.IsUnitLowerTriangular) (hSbar : Sbar.IsUnitLowerTriangular) (hh : ∀ n, h n ≠ 0) :
    M.IsSemiInfGaussBorel S h Sbar ↔
      M = infMul (infMul (infLowerInv S) (infDiag h)) (infUpperInv Sbarᵀ) := by
  rw [isSemiInfGaussBorel_iff]
  have hLinv : S.semiInfUnitLowerInv = infLowerInv S := semiInfUnitLowerInv_eq_infLowerInv hS
  have hUinv : (Sbar.semiInfUnitLowerInv)ᵀ = infUpperInv Sbarᵀ := by
    rw [← semiInfUnitUpperInv_eq_infUpperInv hSbar.transpose, semiInfUnitUpperInv_def,
      transpose_transpose]
  have hassoc :
      S.semiInfUnitLowerInv.supportMul ((diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ) =
        infMul (infMul (infLowerInv S) (infDiag h)) (infUpperInv Sbarᵀ) := by
    rw [← hLinv, ← hUinv]
    exact (supportMul_assoc_of_hasFiniteRows_hasFiniteCols
      hS.semiInfUnitLowerInv.isLowerTriangular.hasFiniteRows_nat
      hSbar.semiInfUnitLowerInv.transpose.isUpperTriangular.hasFiniteCols_nat).symm
  refine ⟨fun hGB ↦ hGB.2.2.2.trans hassoc, fun hEq ↦
    ⟨hS, hSbar, fun n ↦ isUnit_iff_ne_zero.mpr (hh n), hEq.trans hassoc.symm⟩⟩

end Field

/-! #### Coordinate projection, zero-padding, rectangular sandwich, and ABC truncated inverse -/

section CoordinateProjectionAndABC

/-- Order-`(n + 1)` coordinate projection `Π_n = diagonal (fun k ↦ if k ≤ n then 1 else 0)`. -/
def semiInfCoordProj (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix ℕ ℕ R :=
  diagonal fun k ↦ if k ≤ n then 1 else 0
/-- Definitional unfolding of `Matrix.semiInfCoordProj`. -/
theorem semiInfCoordProj_def (R : Type*) [Zero R] [One R] (n : ℕ) :
    semiInfCoordProj R n = diagonal fun k ↦ if k ≤ n then 1 else 0 := by rfl
/-- Diagonal entry formula for `Matrix.semiInfCoordProj`. -/
@[simp, grind =] theorem semiInfCoordProj_apply_diag (R : Type*) [Zero R] [One R] (n k : ℕ) :
    semiInfCoordProj R n k k = if k ≤ n then 1 else 0 := by
  rw [semiInfCoordProj_def, diagonal_apply_eq]
/-- Off-diagonal entries of `Matrix.semiInfCoordProj` vanish. -/
theorem semiInfCoordProj_apply_ne (R : Type*) [Zero R] [One R] (n : ℕ) {i j : ℕ} (hij : i ≠ j) :
    semiInfCoordProj R n i j = 0 := by
  rw [semiInfCoordProj_def, diagonal_apply_ne _ hij]
/-- `semiInfCoordProj R n` has finite rows. -/
@[simp] theorem hasFiniteRows_semiInfCoordProj (R : Type*) [Zero R] [One R] (n : ℕ) :
    (semiInfCoordProj R n).HasFiniteRows := by
  rw [semiInfCoordProj_def]; exact hasFiniteRows_diagonal _
/-- `semiInfCoordProj R n` has finite columns. -/
@[simp] theorem hasFiniteCols_semiInfCoordProj (R : Type*) [Zero R] [One R] (n : ℕ) :
    (semiInfCoordProj R n).HasFiniteCols := by
  rw [semiInfCoordProj_def]; exact hasFiniteCols_diagonal _
/-- Coordinate projection is idempotent under `Matrix.supportMul`. -/
@[simp] theorem semiInfCoordProj_supportMul_self (R : Type*) [NonAssocSemiring R] (n : ℕ) :
    (semiInfCoordProj R n).supportMul (semiInfCoordProj R n) = semiInfCoordProj R n := by
  rw [semiInfCoordProj_def, diagonal_supportMul_diagonal]; congr 1; ext k
  by_cases hk : k ≤ n <;> simp [hk]
/-- Zero-padded semi-infinite extension `ι_n(B) : Matrix ℕ ℕ R` of `B`. -/
def semiInfZeroPad {R : Type*} [Zero R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦
    if hi : i < n + 1 then if hj : j < n + 1 then B ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
/-- Definitional unfolding of `Matrix.semiInfZeroPad`. -/
theorem semiInfZeroPad_def {R : Type*} [Zero R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    semiInfZeroPad B = Matrix.of fun i j ↦
      if hi : i < n + 1 then if hj : j < n + 1 then B ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by rfl
/-- Entrywise formula for `Matrix.semiInfZeroPad`. -/
@[simp, grind =] theorem semiInfZeroPad_apply {R : Type*} [Zero R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : ℕ) :
    semiInfZeroPad B i j =
      if hi : i < n + 1 then if hj : j < n + 1 then B ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by rfl
/-- Restricting `semiInfZeroPad B` to its order-`(n + 1)` truncation recovers `B`. -/
@[simp] theorem semiInfTrunc_semiInfZeroPad {R : Type*} [Zero R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : (semiInfZeroPad B).semiInfTrunc n = B := by
  ext i j; simp [semiInfZeroPad_apply, i.isLt, j.isLt]
/-- `semiInfZeroPad B` has finite rows. -/
@[simp] theorem hasFiniteRows_semiInfZeroPad {R : Type*} [Zero R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : (semiInfZeroPad B).HasFiniteRows := fun _ ↦
  (Finset.range (n + 1)).finite_toSet.subset fun _ hj ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hj (by simp [hge])
/-- `semiInfZeroPad B` has finite columns. -/
@[simp] theorem hasFiniteCols_semiInfZeroPad {R : Type*} [Zero R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : (semiInfZeroPad B).HasFiniteCols := fun _ ↦
  (Finset.range (n + 1)).finite_toSet.subset fun _ hi ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hi (by simp [hge])
/-- Zero-padding the `(n + 1) × (n + 1)` identity matrix yields `semiInfCoordProj R n`. -/
@[simp] theorem semiInfZeroPad_one_eq_semiInfCoordProj (R : Type*) [Zero R] [One R] (n : ℕ) :
    semiInfZeroPad (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = semiInfCoordProj R n := by
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hi : i ≤ n <;> simp [hi]
  · simp [semiInfCoordProj_def, hij]
private lemma supportMul_semiInfZeroPad_apply {α R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (X : Matrix α ℕ R) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : α) (q : ℕ) :
    (X.supportMul (semiInfZeroPad B)) i q =
      if hq : q < n + 1 then ∑ p : Fin (n + 1), X i p.val * B p ⟨q, hq⟩ else 0 := by
  have hsub : {p : ℕ | semiInfZeroPad B p q ≠ 0} ⊆ (Finset.range (n + 1) : Set ℕ) := fun _ hp ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hp (by simp [hge])
  rw [supportMul_apply_eq_sum_of_colSupport_subset hsub]
  split_ifs with hq
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [p.isLt, hq]
  · exact Finset.sum_eq_zero fun _ _ ↦ by simp [hq]
private lemma semiInfZeroPad_supportMul_apply {γ R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Y : Matrix ℕ γ R) (p : ℕ) (l : γ) :
    ((semiInfZeroPad B).supportMul Y) p l =
      if hp : p < n + 1 then ∑ q : Fin (n + 1), B ⟨p, hp⟩ q * Y q.val l else 0 := by
  have hsub : {q : ℕ | semiInfZeroPad B p q ≠ 0} ⊆ (Finset.range (n + 1) : Set ℕ) := fun _ hq ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hq (by simp [hge])
  rw [supportMul_apply_eq_sum_of_rowSupport_subset hsub]
  split_ifs with hp
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [hp, q.isLt]
  · exact Finset.sum_eq_zero fun _ _ ↦ by simp [hp]
/-- Zero-padding is multiplicative under `Matrix.supportMul`. -/
@[simp] theorem semiInfZeroPad_supportMul_semiInfZeroPad {R : Type*} [NonUnitalNonAssocSemiring R]
    {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (semiInfZeroPad X).supportMul (semiInfZeroPad Y) = semiInfZeroPad (X * Y) := by
  ext i j; rw [supportMul_semiInfZeroPad_apply, semiInfZeroPad_apply]
  split_ifs with hj hi hi
  · rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun p _ ↦ by simp [hi, p.isLt]
  · exact Finset.sum_eq_zero fun _ _ ↦ by simp [hi]
  all_goals rfl
/-- First `n + 1` columns of a rectangular matrix `X : Matrix α ℕ R`. -/
@[expose] def semiInfColTrunc {α R : Type*} (X : Matrix α ℕ R) (n : ℕ) :
    Matrix α (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ X i j.val
/-- Definitional unfolding of `Matrix.semiInfColTrunc`. -/
theorem semiInfColTrunc_def {α R : Type*} (X : Matrix α ℕ R) (n : ℕ) :
    X.semiInfColTrunc n = Matrix.of fun i j ↦ X i j.val := by rfl
/-- Entrywise formula for `Matrix.semiInfColTrunc`. -/
@[simp, grind =] theorem semiInfColTrunc_apply {α R : Type*} (X : Matrix α ℕ R) (n : ℕ) (i : α)
    (j : Fin (n + 1)) : X.semiInfColTrunc n i j = X i j.val := by rfl
/-- First `n + 1` rows of a rectangular matrix `Y : Matrix ℕ γ R`. -/
@[expose] def semiInfRowTrunc {γ R : Type*} (Y : Matrix ℕ γ R) (n : ℕ) :
    Matrix (Fin (n + 1)) γ R :=
  Matrix.of fun i j ↦ Y i.val j
/-- Definitional unfolding of `Matrix.semiInfRowTrunc`. -/
theorem semiInfRowTrunc_def {γ R : Type*} (Y : Matrix ℕ γ R) (n : ℕ) :
    Y.semiInfRowTrunc n = Matrix.of fun i j ↦ Y i.val j := by rfl
/-- Entrywise formula for `Matrix.semiInfRowTrunc`. -/
@[simp, grind =] theorem semiInfRowTrunc_apply {γ R : Type*} (Y : Matrix ℕ γ R) (n : ℕ)
    (i : Fin (n + 1)) (j : γ) : Y.semiInfRowTrunc n i j = Y i.val j := by rfl
/-- **Rectangular zero-padded sandwich identity (left association)**:
`(X.supportMul (semiInfZeroPad B)).supportMul Y = X.semiInfColTrunc n * B * Y.semiInfRowTrunc n`. -/
theorem supportMul_semiInfZeroPad_supportMul {α γ R : Type*} [NonUnitalSemiring R] {n : ℕ}
    (X : Matrix α ℕ R) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Y : Matrix ℕ γ R) :
    (X.supportMul (semiInfZeroPad B)).supportMul Y =
      X.semiInfColTrunc n * B * Y.semiInfRowTrunc n := by
  ext i l
  have hsubQ : {q : ℕ | (X.supportMul (semiInfZeroPad B)) i q ≠ 0} ⊆
      (Finset.range (n + 1) : Set ℕ) := fun _ hq ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
    exact hq (by rw [supportMul_semiInfZeroPad_apply, dite_eq_right hge])
  rw [supportMul_apply_eq_sum_of_rowSupport_subset hsubQ, ← Fin.sum_univ_eq_sum_range,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [supportMul_semiInfZeroPad_apply, dite_eq_left q.isLt]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
/-- **Rectangular zero-padded sandwich identity (right association)**:
`X.supportMul ((semiInfZeroPad B).supportMul Y) = X.semiInfColTrunc n * B * Y.semiInfRowTrunc n`. -/
theorem supportMul_semiInfZeroPad_supportMul_right {α γ R : Type*} [NonUnitalSemiring R] {n : ℕ}
    (X : Matrix α ℕ R) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Y : Matrix ℕ γ R) :
    X.supportMul ((semiInfZeroPad B).supportMul Y) =
      X.semiInfColTrunc n * B * Y.semiInfRowTrunc n := by
  ext i l
  have hsubP : {p : ℕ | ((semiInfZeroPad B).supportMul Y) p l ≠ 0} ⊆
      (Finset.range (n + 1) : Set ℕ) := fun _ hp ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
    exact hp (by rw [semiInfZeroPad_supportMul_apply, dite_eq_right hge])
  rw [supportMul_apply_eq_sum_of_colSupport_subset hsubP, ← Fin.sum_univ_eq_sum_range,
    Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [semiInfZeroPad_supportMul_apply, dite_eq_left p.isLt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
/-- **Coordinate projection sandwich identity**:
`(X.supportMul (semiInfCoordProj R n)).supportMul Y = X.semiInfColTrunc n * Y.semiInfRowTrunc n`. -/
theorem supportMul_semiInfCoordProj_supportMul {α γ R : Type*} [Semiring R] (n : ℕ)
    (X : Matrix α ℕ R) (Y : Matrix ℕ γ R) :
    (X.supportMul (semiInfCoordProj R n)).supportMul Y =
      X.semiInfColTrunc n * Y.semiInfRowTrunc n := by
  rw [← semiInfZeroPad_one_eq_semiInfCoordProj R n, supportMul_semiInfZeroPad_supportMul,
    Matrix.mul_one]

section CommRing

variable {R : Type*} [CommRing R] {M S Sbar : Matrix ℕ ℕ R} {h : ℕ → R}
/-- Right-projecting `Sbarᵀ` onto the first `n + 1` coordinates gives
`semiInfZeroPad ((Sbar.semiInfTrunc n)ᵀ)`. -/
theorem IsSemiInfGaussBorel.transpose_supportMul_semiInfCoordProj
    (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    Sbarᵀ.supportMul (semiInfCoordProj R n) = semiInfZeroPad (Sbar.semiInfTrunc n)ᵀ := by
  ext i j
  rw [semiInfCoordProj_def, supportMul_diagonal_apply, transpose_apply, semiInfZeroPad_apply]
  split_ifs with hj hi hj' <;> try omega
  · simp
  · rw [mul_one, hGB.isUnitLowerTriangular_right.apply_of_lt (by omega : j < i)]
  all_goals rw [mul_zero]
/-- Left-projecting `(diagonal (Ring.inverse ∘ h)).supportMul S` onto the first `n + 1` coordinates
gives `semiInfZeroPad (diagonal (fun i ↦ Ring.inverse (h i.1)) * S.semiInfTrunc n)`. -/
theorem IsSemiInfGaussBorel.semiInfCoordProj_supportMul_diag_inv_supportMul
    (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (semiInfCoordProj R n).supportMul ((diagonal fun k ↦ Ring.inverse (h k)).supportMul S) =
      semiInfZeroPad
        (diagonal (fun i : Fin (n + 1) ↦ Ring.inverse (h i.val)) * S.semiInfTrunc n) := by
  ext i j
  rw [semiInfCoordProj_def, diagonal_supportMul_apply, diagonal_supportMul_apply,
    semiInfZeroPad_apply]
  split_ifs with hi hi' hj <;> try omega
  · rw [one_mul, Matrix.diagonal_mul]; rfl
  · rw [one_mul, hGB.isUnitLowerTriangular_left.apply_of_lt (by omega : i < j), mul_zero]
  · rw [zero_mul]
/-- **Aitken–Berg–Collar truncated inverse identity over a commutative ring**:
`(Sbarᵀ.supportMul (semiInfCoordProj R n)).supportMul`
`((diagonal (fun k ↦ Ring.inverse (h k))).supportMul S) = semiInfZeroPad (M.semiInfTrunc n)⁻¹`. -/
theorem IsSemiInfGaussBorel.abc_truncated_inv (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (Sbarᵀ.supportMul (semiInfCoordProj R n)).supportMul
      ((diagonal fun k ↦ Ring.inverse (h k)).supportMul S) =
      semiInfZeroPad (M.semiInfTrunc n)⁻¹ := by
  have hproj :
      (semiInfZeroPad (Sbar.semiInfTrunc n)ᵀ).supportMul
        ((semiInfCoordProj R n).supportMul ((diagonal fun k ↦ Ring.inverse (h k)).supportMul S)) =
        (semiInfZeroPad (Sbar.semiInfTrunc n)ᵀ).supportMul
          ((diagonal fun k ↦ Ring.inverse (h k)).supportMul S) := by
    ext i l; rw [semiInfZeroPad_supportMul_apply, semiInfZeroPad_supportMul_apply]
    split_ifs with hi
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hq : q.val ≤ n := Nat.lt_succ_iff.mp q.isLt
      rw [semiInfCoordProj_def, diagonal_supportMul_apply,
        ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hq), one_mul]
    · rfl
  rw [hGB.transpose_supportMul_semiInfCoordProj n, ← hproj,
    hGB.semiInfCoordProj_supportMul_diag_inv_supportMul n, semiInfZeroPad_supportMul_semiInfZeroPad,
    (hGB.semiInfTrunc n).inv_eq, transpose_nonsing_inv,
    inv_eq_right_inv ((hGB.isUnitLowerTriangular_right.semiInfTrunc n).transpose.inv_mul),
    inv_eq_right_inv ((hGB.isUnitLowerTriangular_left.semiInfTrunc n).inv_mul), Matrix.mul_assoc]

end CommRing

section Field

variable {K : Type*} [Field K] {M S Sbar : Matrix ℕ ℕ K} {h : ℕ → K}
/-- **Aitken–Berg–Collar truncated inverse identity over a field**:
`(Sbarᵀ.supportMul (semiInfCoordProj K n)).supportMul ((diagonal (fun k ↦ (h k)⁻¹)).supportMul S) =`
`semiInfZeroPad (M.semiInfTrunc n)⁻¹`. -/
theorem IsSemiInfGaussBorel.abc_truncated_inv_field
    (hGB : M.IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (Sbarᵀ.supportMul (semiInfCoordProj K n)).supportMul
      ((diagonal fun k ↦ (h k)⁻¹).supportMul S) =
      semiInfZeroPad (M.semiInfTrunc n)⁻¹ := by
  have hinv : (fun k ↦ (h k)⁻¹) = fun k ↦ Ring.inverse (h k) := by
    ext k; rw [Ring.inverse_eq_inv']
  rw [hinv]; exact hGB.abc_truncated_inv n

end Field

end CoordinateProjectionAndABC

end SemiInfGaussBorel

/-! ### 3. Concrete benchmark witnesses over `ℚ` -/

section Witnesses

private def ratGeomLower (c : ℚ) : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i j ↦ if j ≤ i then (-c) ^ (i - j) else 0

private def ratBidiagLower (c : ℚ) : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = j + 1 then c else 0

private lemma isUnitLowerTriangular_ratGeomLower (c : ℚ) :
    (ratGeomLower c).IsUnitLowerTriangular :=
  (isUnitLowerTriangular_def _).mpr ⟨fun i j hij ↦ by
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    simp [ratGeomLower, show ¬ j ≤ i by omega], fun _ ↦ by simp [ratGeomLower]⟩

private lemma ratGeomLower_supportMul_ratBidiagLower (c : ℚ) :
    (ratGeomLower c).supportMul (ratBidiagLower c) = 1 := by
  ext i j
  have hsub : {k : ℕ | ratBidiagLower c k j ≠ 0} ⊆ ({j, j + 1} : Finset ℕ) := fun k hk ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_cases hk1 : k = j
    · exact Or.inl hk1
    · by_cases hk2 : k = j + 1
      · exact Or.inr hk2
      · exfalso; apply hk; simp [ratBidiagLower, hk1, hk2]
  rw [supportMul_apply_eq_sum_of_colSupport_subset hsub, Finset.sum_pair (by omega : j ≠ j + 1)]
  simp only [ratGeomLower, ratBidiagLower, of_apply, Matrix.one_apply, ite_true, mul_one,
    show j + 1 ≠ j by omega, ite_false]
  split_ifs with h1 h2 h3 <;> try omega
  · have hpow : (-c) ^ (i - j) = (-c) ^ (i - (j + 1)) * (-c) := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow]; ring
  · simp_all
  · simp

/-- **Explicit nonsymmetric tridiagonal semi-infinite Gauss–Borel benchmark over `ℚ`**:
for `M_{i, i} = 7 i + 1`, `M_{i, i+1} = 3(i + 1)`, `M_{j+1, j} = 2(j + 1)` (zero elsewhere),
`S_{i, j} = (-2)^{i - j}`, `Sbar_{i, j} = (-3)^{i - j}` (`j ≤ i`), and `h k = k + 1`, we have
`M ≠ Mᵀ`, `S ≠ Sbar`, and `M.IsSemiInfGaussBorel S h Sbar`. -/
theorem exists_nonsymm_tridiagonal_isSemiInfGaussBorel_rat :
    ∃ M S Sbar : Matrix ℕ ℕ ℚ, ∃ h : ℕ → ℚ,
      M ≠ Mᵀ ∧ S ≠ Sbar ∧ M.IsSemiInfGaussBorel S h Sbar := by
  let M : Matrix ℕ ℕ ℚ := Matrix.of fun i j ↦
    if i = j then (7 : ℚ) * (i : ℚ) + 1
    else if j = i + 1 then 3 * ((i : ℚ) + 1)
    else if i = j + 1 then 2 * ((j : ℚ) + 1)
    else 0
  let S : Matrix ℕ ℕ ℚ := ratGeomLower 2
  let Sbar : Matrix ℕ ℕ ℚ := ratGeomLower 3
  let h : ℕ → ℚ := fun k ↦ (k : ℚ) + 1
  have hS : S.IsUnitLowerTriangular := isUnitLowerTriangular_ratGeomLower 2
  have hSbar : Sbar.IsUnitLowerTriangular := isUnitLowerTriangular_ratGeomLower 3
  have hSinv : S.semiInfUnitLowerInv = ratBidiagLower 2 :=
    (hS.eq_semiInfUnitLowerInv_of_supportMul_eq_one (ratGeomLower_supportMul_ratBidiagLower 2)).symm
  have hSbarinv : Sbar.semiInfUnitLowerInv = ratBidiagLower 3 :=
    (hSbar.eq_semiInfUnitLowerInv_of_supportMul_eq_one
      (ratGeomLower_supportMul_ratBidiagLower 3)).symm
  have hM : M =
      S.semiInfUnitLowerInv.supportMul ((diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ) := by
    rw [hSinv, hSbarinv]; ext i j
    have hsub : {k : ℕ | ratBidiagLower 2 i k ≠ 0} ⊆ ({i - 1, i} : Finset ℕ) := fun k hk ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      by_cases hk2 : k = i
      · exact Or.inr hk2
      · by_cases hk1 : k = i - 1
        · exact Or.inl hk1
        · exfalso; apply hk; have hi : i ≠ k + 1 := by omega
          simp [ratBidiagLower, Ne.symm hk2, hi]
    rw [supportMul_apply_eq_sum_of_rowSupport_subset hsub]
    rcases i with _ | m
    · simp only [Nat.zero_sub, Finset.insert_eq_of_mem (Finset.mem_singleton.mpr rfl),
        Finset.sum_singleton, diagonal_supportMul_apply, transpose_apply]
      rcases j with _ | _ | j' <;> simp [M, h, ratBidiagLower]
    · rw [Finset.sum_pair (by omega : m + 1 - 1 ≠ m + 1)]
      simp only [Nat.add_sub_cancel, diagonal_supportMul_apply, transpose_apply, M, h,
        ratBidiagLower,
        of_apply]
      split_ifs <;> try omega
      all_goals subst_vars; push_cast; ring
  refine ⟨M, S, Sbar, h, fun hEq ↦ ?_, fun hEq ↦ ?_, hS, hSbar,
    fun _ ↦ Ne.isUnit (by positivity), hM⟩
  · have h01 := congrFun (congrFun hEq 0) 1; norm_num [M, transpose_apply] at h01
  · have h10 := congrFun (congrFun hEq 1) 0; norm_num [S, Sbar, ratGeomLower] at h10

/-- **Semi-infinite permutation failure witness over `ℚ`**: swapping indices `1` and `2` gives
an involutive permutation matrix `P` (`P.supportMul P = 1`) with `(P.semiInfTrunc 0).det = 1` and
`(P.semiInfTrunc 1).det = 0`, so `P` admits no semi-infinite Gauss–Borel factorization. -/
theorem supportMul_self_and_not_exists_isSemiInfGaussBorel_swap_one_two_rat :
    let P : Matrix ℕ ℕ ℚ := Matrix.of fun i j ↦
      if (if i = 1 then 2 else if i = 2 then 1 else i) = j then 1 else 0
    P.supportMul P = 1 ∧ (P.semiInfTrunc 0).det = 1 ∧ (P.semiInfTrunc 1).det = 0 ∧
      ¬ ∃ S h Sbar, P.IsSemiInfGaussBorel S h Sbar := by
  dsimp only
  let P : Matrix ℕ ℕ ℚ := Matrix.of fun i j ↦
    if (if i = 1 then 2 else if i = 2 then 1 else i) = j then 1 else 0
  have hPP : P.supportMul P = 1 := by
    ext i j
    rw [supportMul_apply,
      finsum_eq_single _ (if i = 1 then 2 else if i = 2 then 1 else i) fun k hk ↦ ?_]
    · simp only [P, of_apply, ite_true, one_mul, Matrix.one_apply]
      by_cases hi1 : i = 1 <;> by_cases hi2 : i = 2 <;>
        by_cases hj1 : j = 1 <;> by_cases hj2 : j = 2 <;> simp [hi1, hi2, hj1, hj2]
    · have hPik : P i k = 0 := by
        simp only [P, of_apply, ite_eq_right_iff]; intro hik; exact False.elim (hk hik.symm)
      rw [hPik, zero_mul]
  have hdet0 : (P.semiInfTrunc 0).det = 1 := by rw [det_fin_one]; simp [P]
  have hdet1 : (P.semiInfTrunc 1).det = 0 := by rw [det_fin_two]; simp [P]
  refine ⟨hPP, hdet0, hdet1, ?_⟩
  rw [exists_isSemiInfGaussBorel_iff_forall_det_semiInfTrunc_ne_zero]; push Not; exact ⟨1, hdet1⟩

end Witnesses

end Matrix
