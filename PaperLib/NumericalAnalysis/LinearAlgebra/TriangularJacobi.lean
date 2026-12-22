module

public import PaperLib.RingTheory.Nilpotent.UpperTriangular
public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.NeumannDropping
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

/-!
# Jacobi Iteration and Sparse Approximate Inverses for Triangular Matrices

Paper-independent algebraic and iterative theory for triangular linear systems `T *ᵥ x = b`,
Jacobi iteration `T₀ = 1 - D⁻¹ T`, finite-series triangular inversion `T⁻¹ = ∑_{i<n} T₀^i D⁻¹`,
Horner / Qin Jiushao nested evaluation, and general dropping-based sparse approximate inverses
for triangular matrices:

1. **Triangular and strictly triangular matrices**: unified upper/lower predicates
   `Matrix.IsTriangular` and `Matrix.IsStrictlyTriangular`, transpose closure, nilpotency
   `T ^ Fintype.card ι = 0`, forward and backward substitution characterizations
   `Matrix.mulVec_eq_iff_forwardSubst` and `Matrix.mulVec_eq_iff_backwardSubst`, and
   invertibility of unit lower-triangular matrices `Matrix.isUnit_of_isUnitLowerTriangular`.
2. **Jacobi splitting and finite-series exact inverse**: `Matrix.jacobiIterMatrix`
   (`1 - T.diagPart⁻¹ * T`), `Matrix.jacobiStep`, `Matrix.jacobiApproxInv`, strict
   triangularity and nilpotency of `jacobiIterMatrix T`, Horner recurrence
   `Matrix.jacobiApproxInv_succ_horner`, exact truncation remainder identities, and finite-step
   exact inversion `Matrix.inv_eq_jacobiApproxInv` at `k = Fintype.card ι`.
3. **Horner / Qin Jiushao SAIT recurrence and dropping preservation**: `Matrix.saitStep`,
   `Matrix.saitBasicCore`, `Matrix.saitBasic`, equivalence `saitBasic T id m = jacobiApproxInv T
   (m + 1)` without dropping, and preservation of upper/lower triangularity, diagonal
   reciprocals `(T i i)⁻¹`, and invertibility (`IsUnit`) under any unit-triangularity-preserving
   dropping operator.

## Main declarations

* `Matrix.IsTriangular`, `Matrix.IsStrictlyTriangular`, `Matrix.mulVec_eq_iff_forwardSubst`,
  `Matrix.mulVec_eq_iff_backwardSubst`, `Matrix.isUnit_of_isUnitLowerTriangular`.
* `Matrix.jacobiIterMatrix`, `Matrix.jacobiStep`, `Matrix.jacobiApproxInv`,
  `Matrix.isStrictlyTriangular_jacobiIterMatrix`, `Matrix.jacobiIterMatrix_pow_card_eq_zero`,
  `Matrix.inv_eq_jacobiApproxInv`, `Matrix.jacobiStep_iterate_eq_inv_mulVec`.
* `Matrix.saitStep`, `Matrix.saitBasicCore`, `Matrix.saitBasic`,
  `Matrix.saitBasic_id_eq_jacobiApproxInv`, `Matrix.saitBasic_id_eq_inv`,
  `Matrix.saitBasic_isTriangular`, `Matrix.isUnit_saitBasic_of_isTriangular`.

## References

* Zhongjie Lu, *A sparse approximate inverse for triangular matrices based on Jacobi iteration*,
  arXiv:2106.12836 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Matrix

open Finset Function OrderDual
open scoped Matrix

/-! ### 1. Triangular and strictly triangular matrices -/

section TriangularUnification

section LT

variable {ι R : Type*} [LT ι] [Zero R] {T : Matrix ι ι R}

/-- A square matrix `T` is triangular if it is either upper triangular or lower triangular. -/
def IsTriangular (T : Matrix ι ι R) : Prop :=
  T.IsUpperTriangular ∨ T.IsLowerTriangular

/-- Definitional expansion of `Matrix.IsTriangular`. -/
theorem isTriangular_def (T : Matrix ι ι R) :
    IsTriangular T = (T.IsUpperTriangular ∨ T.IsLowerTriangular) :=
  rfl

/-- Characterization of `Matrix.IsTriangular`: either upper triangular or lower triangular. -/
theorem isTriangular_iff :
    IsTriangular T ↔ T.IsUpperTriangular ∨ T.IsLowerTriangular :=
  Iff.rfl

/-- Every upper-triangular matrix is triangular. -/
theorem IsUpperTriangular.isTriangular (hT : T.IsUpperTriangular) : IsTriangular T :=
  Or.inl hT

/-- Every lower-triangular matrix is triangular. -/
theorem IsLowerTriangular.isTriangular (hT : T.IsLowerTriangular) : IsTriangular T :=
  Or.inr hT

/-- Transposing a triangular matrix yields a triangular matrix. -/
theorem IsTriangular.transpose (hT : IsTriangular T) : IsTriangular Tᵀ :=
  hT.elim (fun h ↦ Or.inr (BlockTriangular.transpose h))
    fun h ↦ Or.inl fun _ _ hij ↦ h (OrderDual.toDual_lt_toDual.mpr hij)

/-- A transposed matrix is triangular if and only if the original matrix is triangular. -/
@[simp]
theorem isTriangular_transpose_iff : IsTriangular Tᵀ ↔ IsTriangular T :=
  ⟨fun h ↦ by simpa using h.transpose, IsTriangular.transpose⟩

end LT

section Preorder

variable {ι R : Type*} [Preorder ι] [Zero R] {T : Matrix ι ι R}

/-- The identity matrix is triangular. -/
@[simp]
theorem isTriangular_one [DecidableEq ι] [One R] :
    IsTriangular (1 : Matrix ι ι R) :=
  Or.inl blockTriangular_one

/-- A square matrix `T` is strictly triangular if it is either strictly upper triangular or
strictly lower triangular. -/
def IsStrictlyTriangular (T : Matrix ι ι R) : Prop :=
  T.IsStrictlyUpperTriangular ∨ T.IsStrictlyLowerTriangular

/-- Definitional expansion of `Matrix.IsStrictlyTriangular`. -/
theorem isStrictlyTriangular_def (T : Matrix ι ι R) :
    IsStrictlyTriangular T = (T.IsStrictlyUpperTriangular ∨ T.IsStrictlyLowerTriangular) :=
  rfl

/-- Characterization of `Matrix.IsStrictlyTriangular`. -/
theorem isStrictlyTriangular_iff :
    IsStrictlyTriangular T ↔ T.IsStrictlyUpperTriangular ∨ T.IsStrictlyLowerTriangular :=
  Iff.rfl

/-- Every strictly upper-triangular matrix is strictly triangular. -/
theorem IsStrictlyUpperTriangular.isStrictlyTriangular
    (hT : T.IsStrictlyUpperTriangular) : IsStrictlyTriangular T :=
  Or.inl hT

/-- Every strictly lower-triangular matrix is strictly triangular. -/
theorem IsStrictlyLowerTriangular.isStrictlyTriangular
    (hT : T.IsStrictlyLowerTriangular) : IsStrictlyTriangular T :=
  Or.inr hT

/-- Every diagonal entry of a strictly triangular matrix vanishes. -/
theorem IsStrictlyTriangular.diag_eq_zero (hT : IsStrictlyTriangular T) (i : ι) :
    T i i = 0 :=
  hT.elim (fun h ↦ h le_rfl) (fun h ↦ h le_rfl)

/-- Every strictly triangular matrix is triangular. -/
theorem IsStrictlyTriangular.isTriangular (hT : IsStrictlyTriangular T) :
    IsTriangular T :=
  hT.elim (fun h ↦ Or.inl h.blockTriangular) (fun h ↦ Or.inr h.blockTriangular)

/-- Transposing a strictly triangular matrix yields a strictly triangular matrix. -/
theorem IsStrictlyTriangular.transpose (hT : IsStrictlyTriangular T) :
    IsStrictlyTriangular Tᵀ := by
  rcases hT with h | h
  · exact Or.inr h.transpose
  · exact Or.inl fun _ _ hij ↦ h (OrderDual.toDual_le_toDual.mpr hij)

/-- A transposed matrix is strictly triangular if and only if the original matrix is strictly
triangular. -/
@[simp]
theorem isStrictlyTriangular_transpose_iff :
    IsStrictlyTriangular Tᵀ ↔ IsStrictlyTriangular T :=
  ⟨fun h ↦ by simpa using h.transpose, IsStrictlyTriangular.transpose⟩

end Preorder

section MulSelf

variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [NonUnitalNonAssocSemiring R] {T : Matrix ι ι R}

/-- Multiplying a strictly triangular matrix by itself preserves strict triangularity. -/
theorem IsStrictlyTriangular.mul_self (hT : IsStrictlyTriangular T) :
    IsStrictlyTriangular (T * T) :=
  hT.elim (fun h ↦ Or.inl (h.mul h)) (fun h ↦ Or.inr (h.mul h))

end MulSelf

section PartialOrder

variable {ι R : Type*} [PartialOrder ι] [Zero R] {T : Matrix ι ι R}

/-- Over a partial order, `T` is strictly lower triangular iff it is lower triangular with zero
diagonal. -/
theorem isStrictlyLowerTriangular_iff_isLowerTriangular_and_diag :
    T.IsStrictlyLowerTriangular ↔ T.IsLowerTriangular ∧ ∀ i : ι, T i i = 0 := by
  rw [IsStrictlyLowerTriangular, strictBlockTriangular_iff_blockTriangular_and_eq_zero]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ h rfl, fun h i j hij ↦ ?_⟩
  cases OrderDual.toDual.injective hij
  exact h i

/-- Over a partial order, a square matrix is strictly triangular if and only if it is triangular
and every diagonal entry vanishes. -/
theorem isStrictlyTriangular_iff_isTriangular_and_diag :
    IsStrictlyTriangular T ↔ IsTriangular T ∧ ∀ i : ι, T i i = 0 := by
  rw [isStrictlyTriangular_iff, isTriangular_iff,
    isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag,
    isStrictlyLowerTriangular_iff_isLowerTriangular_and_diag]
  tauto

end PartialOrder

section Nilpotent

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Semiring R] {T : Matrix ι ι R}

/-- Every positive power `1 ≤ k` of a strictly triangular matrix is strictly triangular. -/
theorem IsStrictlyTriangular.pow (hT : IsStrictlyTriangular T) {k : ℕ} (hk : 1 ≤ k) :
    IsStrictlyTriangular (T ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  rcases hT with hT | hT
  · refine Or.inl ?_
    induction m with
    | zero => simpa using hT
    | succ m ih => rw [pow_succ]; exact ih.mul hT
  · refine Or.inr ?_
    induction m with
    | zero => simpa using hT
    | succ m ih => rw [pow_succ]; exact ih.mul hT

/-- Any strictly triangular matrix on `ι` vanishes at power `Fintype.card ι`. -/
theorem IsStrictlyTriangular.pow_card_eq_zero (hT : IsStrictlyTriangular T) :
    T ^ Fintype.card ι = 0 :=
  hT.elim (fun h ↦ pow_card_eq_zero_of_apply_eq_zero_of_le (b := id) fun _ _ hij ↦ h hij)
    (fun h ↦ pow_card_eq_zero_of_apply_eq_zero_of_le (b := OrderDual.toDual) fun _ _ hij ↦ h hij)

/-- Any strictly triangular matrix on `ι` vanishes at every power `k ≥ Fintype.card ι`. -/
theorem IsStrictlyTriangular.pow_eq_zero_of_card_le (hT : IsStrictlyTriangular T)
    {k : ℕ} (hk : Fintype.card ι ≤ k) : T ^ k = 0 :=
  pow_eq_zero_of_le hk hT.pow_card_eq_zero

/-- Every strictly triangular matrix on a finite linearly ordered index set is nilpotent. -/
theorem IsStrictlyTriangular.isNilpotent (hT : IsStrictlyTriangular T) :
    IsNilpotent T :=
  ⟨Fintype.card ι, hT.pow_card_eq_zero⟩

/-- The nilpotency class of a strictly triangular matrix on `ι` is at most `Fintype.card ι`. -/
theorem IsStrictlyTriangular.nilpotencyClass_le_card (hT : IsStrictlyTriangular T) :
    nilpotencyClass T ≤ Fintype.card ι :=
  Nat.sInf_le hT.pow_card_eq_zero

end Nilpotent

section TriangularSubstitution

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]

/-- Forward substitution characterization: for a lower-triangular matrix `A` with nonzero diagonal,
`A *ᵥ x = b` holds if and only if every coordinate satisfies
`x i = (A i i)⁻¹ * (b i - ∑ k ∈ Finset.univ.filter (· < i), A i k * x k)`. -/
theorem mulVec_eq_iff_forwardSubst {A : Matrix ι ι K} (hA : A.IsLowerTriangular)
    (hdiag : ∀ i : ι, A i i ≠ 0) (b x : ι → K) :
    A *ᵥ x = b ↔
      ∀ i : ι, x i = (A i i)⁻¹ * (b i - ∑ k ∈ Finset.univ.filter (· < i), A i k * x k) := by
  have hrow (i : ι) :
      (A *ᵥ x) i = A i i * x i + ∑ k ∈ Finset.univ.filter (· < i), A i k * x k := by
    rw [mulVec, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
    have hge : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ k < i), A i k * x k = A i i * x i := by
      refine Finset.sum_eq_single i (fun k hk hki ↦ ?_) (fun hi ↦ (hi (by simp)).elim)
      have hik : i < k := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hk).2) (Ne.symm hki)
      rw [hA (OrderDual.toDual_lt_toDual.mpr hik), zero_mul]
    rw [hge, add_comm]
  constructor
  · intro h i
    have hi : A i i * x i + ∑ k ∈ Finset.univ.filter (· < i), A i k * x k = b i := by
      rw [← hrow i, h]
    rw [← eq_sub_of_add_eq hi, inv_mul_cancel_left₀ (hdiag i)]
  · intro h
    ext i
    rw [hrow i, h i, mul_inv_cancel_left₀ (hdiag i), sub_add_cancel]

/-- Backward substitution characterization: for an upper-triangular matrix `A` with nonzero
diagonal, `A *ᵥ x = b` holds if and only if every coordinate satisfies
`x i = (A i i)⁻¹ * (b i - ∑ k ∈ Finset.univ.filter (i < ·), A i k * x k)`. -/
theorem mulVec_eq_iff_backwardSubst {A : Matrix ι ι K} (hA : A.IsUpperTriangular)
    (hdiag : ∀ i : ι, A i i ≠ 0) (b x : ι → K) :
    A *ᵥ x = b ↔
      ∀ i : ι, x i = (A i i)⁻¹ * (b i - ∑ k ∈ Finset.univ.filter (i < ·), A i k * x k) := by
  have hrow (i : ι) :
      (A *ᵥ x) i = A i i * x i + ∑ k ∈ Finset.univ.filter (i < ·), A i k * x k := by
    rw [mulVec, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·)]
    have hle : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ i < k), A i k * x k = A i i * x i := by
      refine Finset.sum_eq_single i (fun k hk hki ↦ ?_) (fun hi ↦ (hi (by simp)).elim)
      have hki' : k < i := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hk).2) hki
      rw [hA hki', zero_mul]
    rw [hle, add_comm]
  constructor
  · intro h i
    have hi : A i i * x i + ∑ k ∈ Finset.univ.filter (i < ·), A i k * x k = b i := by
      rw [← hrow i, h]
    rw [← eq_sub_of_add_eq hi, inv_mul_cancel_left₀ (hdiag i)]
  · intro h
    ext i
    rw [hrow i, h i, mul_inv_cancel_left₀ (hdiag i), sub_add_cancel]

end TriangularSubstitution

end TriangularUnification

/-! ### 2. Jacobi splitting, iteration matrix `T₀ = I - D⁻¹ T`, and finite-series inverse -/

section JacobiSplitting

private lemma diagPart_inv_eq_zero_of_not_forall_diag_ne_zero
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Matrix ι ι K} (h : ¬ ∀ i : ι, T i i ≠ 0) :
    T.diagPart⁻¹ = 0 := by
  have hnot : ¬ IsUnit T.diagPart.det := by
    rw [← T.diagPart.isUnit_iff_isUnit_det, isUnit_diagPart_iff]
    exact h
  exact nonsing_inv_apply_not_isUnit T.diagPart hnot

/-- When every diagonal entry of `T` is nonzero over a field, `T.diagPart⁻¹` is the diagonal
matrix of entrywise reciprocals `(T i i)⁻¹`. -/
theorem diagPart_inv_eq_diagonal {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    T.diagPart⁻¹ = diagonal fun i ↦ (T i i)⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [diagPart_def, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hdiag i)]
  · simp [hij]

/-- Product `T.diagPart * T.diagPart⁻¹ = 1` when every diagonal entry of `T` is nonzero. -/
theorem diagPart_mul_diagPart_inv {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    T.diagPart * T.diagPart⁻¹ = 1 :=
  mul_nonsing_inv T.diagPart
    (T.diagPart.isUnit_iff_isUnit_det.mp (isUnit_diagPart_iff.mpr hdiag))

/-- Product `T.diagPart⁻¹ * T.diagPart = 1` when every diagonal entry of `T` is nonzero. -/
theorem diagPart_inv_mul_diagPart {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    T.diagPart⁻¹ * T.diagPart = 1 :=
  nonsing_inv_mul T.diagPart
    (T.diagPart.isUnit_iff_isUnit_det.mp (isUnit_diagPart_iff.mpr hdiag))

section CommRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The Jacobi iteration matrix `T₀ = 1 - T.diagPart⁻¹ * T` of a square matrix `T`. -/
noncomputable def jacobiIterMatrix (T : Matrix ι ι R) : Matrix ι ι R :=
  1 - T.diagPart⁻¹ * T

/-- Definitional expansion of `Matrix.jacobiIterMatrix`. -/
theorem jacobiIterMatrix_def (T : Matrix ι ι R) :
    jacobiIterMatrix T = 1 - T.diagPart⁻¹ * T :=
  rfl

/-- `1 - jacobiIterMatrix T = T.diagPart⁻¹ * T`. -/
theorem one_sub_jacobiIterMatrix (T : Matrix ι ι R) :
    1 - jacobiIterMatrix T = T.diagPart⁻¹ * T := by
  rw [jacobiIterMatrix_def, sub_sub_cancel]

/-- The Jacobi iteration matrix of the zero matrix is `1`. -/
@[simp, grind =]
theorem jacobiIterMatrix_zero : jacobiIterMatrix (0 : Matrix ι ι R) = 1 := by
  simp [jacobiIterMatrix_def]

/-- The Jacobi iteration matrix of the identity matrix is `0`. -/
@[simp, grind =]
theorem jacobiIterMatrix_one : jacobiIterMatrix (1 : Matrix ι ι R) = 0 := by
  simp [jacobiIterMatrix_def]

/-- One step `x ↦ T.diagPart⁻¹ *ᵥ ((T.diagPart - T) *ᵥ x + b)` of the Jacobi iteration for
`T *ᵥ x = b`. -/
noncomputable def jacobiStep (T : Matrix ι ι R) (b x : ι → R) : ι → R :=
  T.diagPart⁻¹ *ᵥ ((T.diagPart - T) *ᵥ x + b)

/-- Definitional expansion of `Matrix.jacobiStep`. -/
theorem jacobiStep_def (T : Matrix ι ι R) (b x : ι → R) :
    jacobiStep T b x = T.diagPart⁻¹ *ᵥ ((T.diagPart - T) *ᵥ x + b) :=
  rfl

/-- `jacobiStep T` agrees with `Matrix.splittingStep` for the Jacobi splitting
`(T.diagPart, T.diagPart - T)`. -/
theorem jacobiStep_eq_splittingStep (T : Matrix ι ι R) (b x : ι → R) :
    jacobiStep T b x = splittingStep T.diagPart (T.diagPart - T) b x := by
  rw [jacobiStep_def, splittingStep_def]

end CommRing

section Field

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Entrywise formula for `jacobiIterMatrix T` when every diagonal entry of `T` is nonzero:
`0` on the diagonal and `-(T i i)⁻¹ * T i j` off the diagonal. -/
theorem jacobiIterMatrix_apply {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (i j : ι) :
    jacobiIterMatrix T i j = if i = j then 0 else -(T i i)⁻¹ * T i j := by
  rw [jacobiIterMatrix_def, diagPart_inv_eq_diagonal hdiag]
  by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (hdiag i)]
  · simp [hij]

/-- When every diagonal entry of `T` is nonzero, `jacobiIterMatrix T` equals `T.jacobiMatrix`. -/
theorem jacobiIterMatrix_eq_jacobiMatrix {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    jacobiIterMatrix T = T.jacobiMatrix := by
  rw [jacobiIterMatrix_def, jacobiMatrix_def, mul_sub, diagPart_inv_mul_diagPart hdiag]

/-- Affine form `jacobiStep T b x = jacobiIterMatrix T *ᵥ x + T.diagPart⁻¹ *ᵥ b` when every
diagonal entry of `T` is nonzero. -/
theorem jacobiStep_eq_jacobiIterMatrix_mulVec_add {T : Matrix ι ι K}
    (hdiag : ∀ i : ι, T i i ≠ 0) (b x : ι → K) :
    jacobiStep T b x = jacobiIterMatrix T *ᵥ x + T.diagPart⁻¹ *ᵥ b := by
  rw [jacobiStep_eq_splittingStep, splittingStep_eq_splittingIterMatrix_mulVec_add,
    splittingIterMatrix_def, ← jacobiMatrix_def, jacobiIterMatrix_eq_jacobiMatrix hdiag]

/-- If `T` is upper triangular with nonzero diagonal, then `jacobiIterMatrix T` is strictly upper
triangular. -/
theorem isStrictlyUpperTriangular_jacobiIterMatrix [LinearOrder ι] {T : Matrix ι ι K}
    (hT : T.IsUpperTriangular) (hdiag : ∀ i : ι, T i i ≠ 0) :
    (jacobiIterMatrix T).IsStrictlyUpperTriangular := by
  intro i j hji
  rw [jacobiIterMatrix_apply hdiag]
  rcases lt_or_eq_of_le hji with hlt | rfl
  · simp [hT hlt]
  · simp

/-- If `T` is lower triangular with nonzero diagonal, then `jacobiIterMatrix T` is strictly lower
triangular. -/
theorem isStrictlyLowerTriangular_jacobiIterMatrix [LinearOrder ι] {T : Matrix ι ι K}
    (hT : T.IsLowerTriangular) (hdiag : ∀ i : ι, T i i ≠ 0) :
    (jacobiIterMatrix T).IsStrictlyLowerTriangular := by
  rw [isStrictlyLowerTriangular_iff_isLowerTriangular_and_diag]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    simp [jacobiIterMatrix_apply hdiag, hij'.ne, hT hij]
  · simp [jacobiIterMatrix_apply hdiag]

/-- If `T` is triangular with nonzero diagonal, then `jacobiIterMatrix T` is strictly
triangular. -/
theorem isStrictlyTriangular_jacobiIterMatrix [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) :
    IsStrictlyTriangular (jacobiIterMatrix T) :=
  hT.elim (fun h ↦ Or.inl (isStrictlyUpperTriangular_jacobiIterMatrix h hdiag))
    (fun h ↦ Or.inr (isStrictlyLowerTriangular_jacobiIterMatrix h hdiag))

/-- If `T` is triangular with nonzero diagonal on `ι`, then
`(jacobiIterMatrix T) ^ Fintype.card ι = 0`. -/
theorem jacobiIterMatrix_pow_card_eq_zero [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) :
    (jacobiIterMatrix T) ^ Fintype.card ι = 0 :=
  (isStrictlyTriangular_jacobiIterMatrix hT hdiag).pow_card_eq_zero

/-- If `T` is triangular with nonzero diagonal on `ι` and `Fintype.card ι ≤ k`, then
`(jacobiIterMatrix T) ^ k = 0`. -/
theorem jacobiIterMatrix_pow_eq_zero_of_card_le [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {k : ℕ}
    (hk : Fintype.card ι ≤ k) :
    (jacobiIterMatrix T) ^ k = 0 :=
  (isStrictlyTriangular_jacobiIterMatrix hT hdiag).pow_eq_zero_of_card_le hk

end Field

section FiniteSeriesInverse

section CommRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The `k`-term finite polynomial series `(∑ i ∈ Finset.range k, (jacobiIterMatrix T) ^ i) *
T.diagPart⁻¹` approximating `T⁻¹`. -/
noncomputable def jacobiApproxInv (T : Matrix ι ι R) (k : ℕ) : Matrix ι ι R :=
  (∑ i ∈ Finset.range k, (jacobiIterMatrix T) ^ i) * T.diagPart⁻¹

/-- Definitional expansion of `Matrix.jacobiApproxInv`. -/
theorem jacobiApproxInv_def (T : Matrix ι ι R) (k : ℕ) :
    jacobiApproxInv T k = (∑ i ∈ Finset.range k, (jacobiIterMatrix T) ^ i) * T.diagPart⁻¹ :=
  rfl

/-- With zero terms, `jacobiApproxInv T 0 = 0`. -/
@[simp, grind =]
theorem jacobiApproxInv_zero (T : Matrix ι ι R) : jacobiApproxInv T 0 = 0 := by
  simp [jacobiApproxInv_def]

/-- Additive step formula for `jacobiApproxInv`: appending the `k`-th power term. -/
theorem jacobiApproxInv_succ (T : Matrix ι ι R) (k : ℕ) :
    jacobiApproxInv T (k + 1) =
      jacobiApproxInv T k + (jacobiIterMatrix T) ^ k * T.diagPart⁻¹ := by
  rw [jacobiApproxInv_def, jacobiApproxInv_def, Finset.sum_range_succ, add_mul]

/-- Explicit one-term Jacobi inverse series: `jacobiApproxInv T 1 = T.diagPart⁻¹`. -/
@[simp]
theorem jacobiApproxInv_one (T : Matrix ι ι R) :
    jacobiApproxInv T 1 = T.diagPart⁻¹ := by
  rw [jacobiApproxInv_succ, jacobiApproxInv_zero, zero_add, pow_zero, one_mul]

/-- Explicit two-term Jacobi inverse series:
`jacobiApproxInv T 2 = (jacobiIterMatrix T + 1) * T.diagPart⁻¹`. -/
theorem jacobiApproxInv_two (T : Matrix ι ι R) :
    jacobiApproxInv T 2 = (jacobiIterMatrix T + 1) * T.diagPart⁻¹ := by
  rw [jacobiApproxInv_succ, jacobiApproxInv_one, pow_one, add_mul, one_mul, add_comm]

/-- Explicit three-term Jacobi inverse series:
`jacobiApproxInv T 3 = (jacobiIterMatrix T ^ 2 + jacobiIterMatrix T + 1) * T.diagPart⁻¹`. -/
theorem jacobiApproxInv_three (T : Matrix ι ι R) :
    jacobiApproxInv T 3 =
      (jacobiIterMatrix T ^ 2 + jacobiIterMatrix T + 1) * T.diagPart⁻¹ := by
  rw [jacobiApproxInv_succ, jacobiApproxInv_two, ← add_mul, add_comm, ← add_assoc]

/-- Horner-style recurrence step for `jacobiApproxInv`:
`jacobiApproxInv T (k + 1) = jacobiIterMatrix T * jacobiApproxInv T k + T.diagPart⁻¹`. -/
theorem jacobiApproxInv_succ_horner (T : Matrix ι ι R) (k : ℕ) :
    jacobiApproxInv T (k + 1) = jacobiIterMatrix T * jacobiApproxInv T k + T.diagPart⁻¹ := by
  rw [jacobiApproxInv_def, jacobiApproxInv_def, Finset.sum_range_succ', pow_zero]
  simp_rw [pow_succ']
  rw [← Finset.mul_sum, add_mul, one_mul, mul_assoc, add_comm]

/-- Connection to `Matrix.neumannTruncated`:
`jacobiApproxInv T (k + 1) = (jacobiIterMatrix T).neumannTruncated k * T.diagPart⁻¹`. -/
theorem jacobiApproxInv_succ_eq_neumannTruncated (T : Matrix ι ι R) (k : ℕ) :
    jacobiApproxInv T (k + 1) = (jacobiIterMatrix T).neumannTruncated k * T.diagPart⁻¹ :=
  rfl

end CommRing

section FieldInverse

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Left-preconditioned truncation remainder identity:
`1 - jacobiApproxInv T k * T = (jacobiIterMatrix T) ^ k`. -/
theorem one_sub_jacobiApproxInv_mul (T : Matrix ι ι K) (k : ℕ) :
    1 - jacobiApproxInv T k * T = (jacobiIterMatrix T) ^ k := by
  rw [jacobiApproxInv_def, mul_assoc, ← one_sub_jacobiIterMatrix, geom_sum_mul_neg, sub_sub_cancel]

/-- Right-preconditioned truncation remainder identity when every diagonal entry of `T` is nonzero:
`1 - T * jacobiApproxInv T k = T.diagPart * (jacobiIterMatrix T) ^ k * T.diagPart⁻¹`. -/
theorem one_sub_mul_jacobiApproxInv {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (k : ℕ) :
    1 - T * jacobiApproxInv T k = T.diagPart * (jacobiIterMatrix T) ^ k * T.diagPart⁻¹ := by
  have hTD : T = T.diagPart * (1 - jacobiIterMatrix T) := by
    rw [one_sub_jacobiIterMatrix, ← mul_assoc, diagPart_mul_diagPart_inv hdiag, one_mul]
  have hgeom :
      (1 - jacobiIterMatrix T) * ∑ i ∈ Finset.range k, (jacobiIterMatrix T) ^ i =
        1 - (jacobiIterMatrix T) ^ k :=
    mul_neg_geom_sum (jacobiIterMatrix T) k
  have hprod :
      T * jacobiApproxInv T k =
        T.diagPart * (1 - (jacobiIterMatrix T) ^ k) * T.diagPart⁻¹ := by
    rw [jacobiApproxInv_def]
    conv_lhs => arg 1; rw [hTD]
    simp only [mul_assoc]
    rw [← mul_assoc (1 - jacobiIterMatrix T), hgeom, ← mul_assoc]
  rw [hprod, mul_sub, sub_mul, mul_one, diagPart_mul_diagPart_inv hdiag, sub_sub_cancel]

/-- Exact inverse remainder identity `T⁻¹ - jacobiApproxInv T k = (jacobiIterMatrix T) ^ k * T⁻¹`
when `T` is triangular with nonzero diagonal. -/
theorem inv_sub_jacobiApproxInv [LinearOrder ι] {T : Matrix ι ι K}
    (hT : T.IsUpperTriangular ∨ T.IsLowerTriangular) (hdiag : ∀ i : ι, T i i ≠ 0) (k : ℕ) :
    T⁻¹ - jacobiApproxInv T k = (jacobiIterMatrix T) ^ k * T⁻¹ := by
  have hdet : IsUnit T.det := by
    rw [hT.elim det_of_isUpperTriangular (det_of_isLowerTriangular T), isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i
  calc
    T⁻¹ - jacobiApproxInv T k
      = (1 - jacobiApproxInv T k * T) * T⁻¹ := by
        rw [sub_mul, one_mul, mul_assoc, mul_nonsing_inv T hdet, mul_one]
    _ = (jacobiIterMatrix T) ^ k * T⁻¹ := by
        rw [one_sub_jacobiApproxInv_mul]

/-- Starting from `0`, `k` steps of `jacobiStep T b` equal `jacobiApproxInv T k *ᵥ b`. -/
theorem jacobiStep_iterate_zero (T : Matrix ι ι K) (b : ι → K) (k : ℕ) :
    (jacobiStep T b)^[k] 0 = jacobiApproxInv T k *ᵥ b := by
  by_cases hdiag : ∀ i : ι, T i i ≠ 0
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, jacobiStep_eq_jacobiIterMatrix_mulVec_add hdiag,
        jacobiApproxInv_succ_horner, add_mulVec, mulVec_mulVec]
  · have hinv0 : T.diagPart⁻¹ = 0 := diagPart_inv_eq_zero_of_not_forall_diag_ne_zero hdiag
    have hstep0 : ∀ x : ι → K, jacobiStep T b x = 0 := fun x ↦ by
      rw [jacobiStep_def, hinv0, zero_mulVec]
    have happrox0 : ∀ m : ℕ, jacobiApproxInv T m = 0 := fun m ↦ by
      rw [jacobiApproxInv_def, hinv0, mul_zero]
    rw [happrox0 k, zero_mulVec]
    cases k with
    | zero => rfl
    | succ m => rw [Function.iterate_succ_apply', hstep0]

/-- Starting from any initial vector `x₀`, `k` steps of `jacobiStep T b` equal
`(jacobiIterMatrix T) ^ k *ᵥ x₀ + jacobiApproxInv T k *ᵥ b` when `∀ i, T i i ≠ 0`. -/
theorem jacobiStep_iterate {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0)
    (b x₀ : ι → K) (k : ℕ) :
    (jacobiStep T b)^[k] x₀ = (jacobiIterMatrix T) ^ k *ᵥ x₀ + jacobiApproxInv T k *ᵥ b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, jacobiStep_eq_jacobiIterMatrix_mulVec_add hdiag,
      mulVec_add, mulVec_mulVec, mulVec_mulVec, ← pow_succ',
      jacobiApproxInv_succ_horner, add_mulVec, add_assoc]

/-- Determinant formula for a triangular matrix: `T.det = ∏ i, T i i`. -/
theorem det_of_isTriangular [LinearOrder ι] {T : Matrix ι ι K} (hT : IsTriangular T) :
    T.det = ∏ i : ι, T i i :=
  hT.elim det_of_isUpperTriangular (det_of_isLowerTriangular T)

/-- Every triangular matrix with nonzero diagonal entries is invertible (`IsUnit T`). -/
theorem isUnit_of_isTriangular [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) :
    IsUnit T := by
  rw [isUnit_iff_isUnit_det, det_of_isTriangular hT, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i

/-- A triangular matrix over a field is invertible if and only if every diagonal entry is
nonzero. -/
theorem isUnit_iff_forall_diag_ne_zero_of_isTriangular [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) :
    IsUnit T ↔ ∀ i : ι, T i i ≠ 0 := by
  rw [isUnit_iff_isUnit_det, det_of_isTriangular hT, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp

/-- Unique solution characterization for triangular linear systems: for a triangular matrix `T`
with nonzero diagonal, `T *ᵥ x = b ↔ x = T⁻¹ *ᵥ b`. -/
theorem mulVec_eq_iff_inv_mulVec_of_isTriangular [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) (b x : ι → K) :
    T *ᵥ x = b ↔ x = T⁻¹ *ᵥ b := by
  have hdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp (isUnit_of_isTriangular hT hdiag)
  constructor
  · rintro rfl
    rw [mulVec_mulVec, nonsing_inv_mul T hdet, one_mulVec]
  · rintro rfl
    rw [mulVec_mulVec, mul_nonsing_inv T hdet, one_mulVec]

/-- Right-inverse identity: if `T` is triangular with nonzero diagonal and `Fintype.card ι ≤ k`,
then `T * jacobiApproxInv T k = 1`. -/
theorem mul_jacobiApproxInv_of_card_le [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {k : ℕ}
    (hk : Fintype.card ι ≤ k) :
    T * jacobiApproxInv T k = 1 := by
  have hpow : (jacobiIterMatrix T) ^ k = 0 :=
    jacobiIterMatrix_pow_eq_zero_of_card_le hT hdiag hk
  have hrem := one_sub_mul_jacobiApproxInv hdiag k
  rw [hpow, mul_zero, zero_mul, sub_eq_zero] at hrem
  exact hrem.symm

/-- Left-inverse identity: if `T` is triangular with nonzero diagonal and `Fintype.card ι ≤ k`,
then `jacobiApproxInv T k * T = 1`. -/
theorem jacobiApproxInv_mul_of_card_le [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {k : ℕ}
    (hk : Fintype.card ι ≤ k) :
    jacobiApproxInv T k * T = 1 := by
  have hpow : (jacobiIterMatrix T) ^ k = 0 :=
    jacobiIterMatrix_pow_eq_zero_of_card_le hT hdiag hk
  have hrem := one_sub_jacobiApproxInv_mul T k
  rw [hpow, sub_eq_zero] at hrem
  exact hrem.symm

/-- Finite-series exact inverse formula: if `T` is triangular with nonzero diagonal and
`Fintype.card ι ≤ k`, then `T⁻¹ = jacobiApproxInv T k`. -/
theorem inv_eq_jacobiApproxInv_of_card_le [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {k : ℕ}
    (hk : Fintype.card ι ≤ k) :
    T⁻¹ = jacobiApproxInv T k :=
  inv_eq_right_inv (mul_jacobiApproxInv_of_card_le hT hdiag hk)

/-- Exact inverse formula at `k = Fintype.card ι`: if `T` is triangular with nonzero diagonal,
then `T⁻¹ = jacobiApproxInv T (Fintype.card ι)`. -/
theorem inv_eq_jacobiApproxInv [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) :
    T⁻¹ = jacobiApproxInv T (Fintype.card ι) :=
  inv_eq_jacobiApproxInv_of_card_le hT hdiag le_rfl

/-- Connection via `Matrix.inv_one_sub_eq_neumannTruncated_of_pow_eq_zero`: on a nonempty index
type, `(1 - jacobiIterMatrix T)⁻¹ = (jacobiIterMatrix T).neumannTruncated (Fintype.card ι - 1)`
whenever `T` is triangular with nonzero diagonal. -/
theorem inv_one_sub_jacobiIterMatrix_eq_neumannTruncated [LinearOrder ι] [Nonempty ι]
    {T : Matrix ι ι K} (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) :
    (1 - jacobiIterMatrix T)⁻¹ =
      (jacobiIterMatrix T).neumannTruncated (Fintype.card ι - 1) := by
  refine inv_one_sub_eq_neumannTruncated_of_pow_eq_zero ?_
  rw [Nat.sub_add_cancel Fintype.card_pos]
  exact jacobiIterMatrix_pow_card_eq_zero hT hdiag

/-- Finite-step exactness of Jacobi iteration: for any triangular matrix `T` with nonzero diagonal
and any initial vector `x₀`, `(jacobiStep T b)^[k] x₀ = T⁻¹ *ᵥ b` for all `Fintype.card ι ≤ k`. -/
theorem jacobiStep_iterate_eq_inv_mulVec [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) (b x₀ : ι → K) {k : ℕ}
    (hk : Fintype.card ι ≤ k) :
    (jacobiStep T b)^[k] x₀ = T⁻¹ *ᵥ b := by
  rw [jacobiStep_iterate hdiag, jacobiIterMatrix_pow_eq_zero_of_card_le hT hdiag hk,
    zero_mulVec, zero_add, inv_eq_jacobiApproxInv_of_card_le hT hdiag hk]

end FieldInverse

end FiniteSeriesInverse

end JacobiSplitting

/-! ### 3. Horner / Qin Jiushao recurrence and dropping-based SAIT loop -/

section SAITBasic

section NonAssocSemiring

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [NonAssocSemiring R]

/-- Single iteration step `M ↦ drop (T₀ * M + 1)` of the basic SAIT loop. -/
def saitStep (T₀ : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) (M : Matrix ι ι R) :
    Matrix ι ι R :=
  drop (T₀ * M + 1)

/-- Definitional expansion of `Matrix.saitStep`. -/
theorem saitStep_def (T₀ : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R)
    (M : Matrix ι ι R) :
    saitStep T₀ drop M = drop (T₀ * M + 1) :=
  rfl

/-- Core `m`-step Horner/SAIT loop `(saitStep T₀ drop)^[m] 1` before multiplying by `D⁻¹`. -/
def saitBasicCore (T₀ : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) (m : ℕ) :
    Matrix ι ι R :=
  (saitStep T₀ drop)^[m] 1

/-- Definitional expansion of `Matrix.saitBasicCore`. -/
theorem saitBasicCore_def (T₀ : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) (m : ℕ) :
    saitBasicCore T₀ drop m = (saitStep T₀ drop)^[m] 1 :=
  rfl

/-- Zero iterations of `saitBasicCore` return the identity matrix `1`. -/
@[simp, grind =]
theorem saitBasicCore_zero (T₀ : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) :
    saitBasicCore T₀ drop 0 = 1 :=
  rfl

/-- Recurrence relation for `saitBasicCore`:
`saitBasicCore T₀ drop (m + 1) = drop (T₀ * saitBasicCore T₀ drop m + 1)`. -/
theorem saitBasicCore_succ (T₀ : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) (m : ℕ) :
    saitBasicCore T₀ drop (m + 1) = drop (T₀ * saitBasicCore T₀ drop m + 1) :=
  Function.iterate_succ_apply' (saitStep T₀ drop) m 1

/-- Recursive formula without dropping:
`saitBasicCore T₀ id (m + 1) = T₀ * saitBasicCore T₀ id m + 1`. -/
theorem saitBasicCore_id_succ (T₀ : Matrix ι ι R) (m : ℕ) :
    saitBasicCore T₀ id (m + 1) = T₀ * saitBasicCore T₀ id m + 1 :=
  saitBasicCore_succ T₀ id m

/-- Explicit Horner expansion at `m = 0`: `saitBasicCore T₀ id 0 = 1`. -/
theorem saitBasicCore_id_zero (T₀ : Matrix ι ι R) :
    saitBasicCore T₀ id 0 = 1 :=
  rfl

/-- Explicit Horner expansion at `m = 1`: `saitBasicCore T₀ id 1 = T₀ + 1`. -/
theorem saitBasicCore_id_one (T₀ : Matrix ι ι R) :
    saitBasicCore T₀ id 1 = T₀ + 1 := by
  rw [saitBasicCore_id_succ, saitBasicCore_id_zero, mul_one]

/-- Explicit Horner expansion at `m = 2`: `saitBasicCore T₀ id 2 = T₀ * (T₀ + 1) + 1`. -/
theorem saitBasicCore_id_two (T₀ : Matrix ι ι R) :
    saitBasicCore T₀ id 2 = T₀ * (T₀ + 1) + 1 := by
  rw [saitBasicCore_id_succ, saitBasicCore_id_one]

/-- Explicit Horner expansion at `m = 3`:
`saitBasicCore T₀ id 3 = T₀ * (T₀ * (T₀ + 1) + 1) + 1`. -/
theorem saitBasicCore_id_three (T₀ : Matrix ι ι R) :
    saitBasicCore T₀ id 3 = T₀ * (T₀ * (T₀ + 1) + 1) + 1 := by
  rw [saitBasicCore_id_succ, saitBasicCore_id_two]

end NonAssocSemiring

section Semiring

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

/-- Without dropping (`drop = id`), `saitBasicCore T₀ id m` equals the degree-`m` truncated
Neumann series `T₀.neumannTruncated m`. -/
theorem saitBasicCore_id_eq_neumannTruncated (T₀ : Matrix ι ι R) (m : ℕ) :
    saitBasicCore T₀ id m = T₀.neumannTruncated m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [saitBasicCore_id_succ, ih, neumannTruncated_def, neumannTruncated_def,
      Finset.mul_sum, ← pow_zero T₀]
    simp_rw [← pow_succ']
    rw [← Finset.sum_range_succ']

end Semiring

section CommRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Output `saitBasicCore (jacobiIterMatrix T) drop m * T.diagPart⁻¹` of the basic SAIT
algorithm after `m` iterations with dropping operator `drop`. -/
noncomputable def saitBasic (T : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) (m : ℕ) :
    Matrix ι ι R :=
  saitBasicCore (jacobiIterMatrix T) drop m * T.diagPart⁻¹

/-- Definitional expansion of `Matrix.saitBasic`. -/
theorem saitBasic_def (T : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) (m : ℕ) :
    saitBasic T drop m = saitBasicCore (jacobiIterMatrix T) drop m * T.diagPart⁻¹ :=
  rfl

/-- With zero loop iterations, `saitBasic T drop 0 = T.diagPart⁻¹`. -/
@[simp, grind =]
theorem saitBasic_zero (T : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) :
    saitBasic T drop 0 = T.diagPart⁻¹ := by
  simp [saitBasic_def]

/-- Recurrence formula for `saitBasic`:
`saitBasic T drop (m + 1) =
  drop (jacobiIterMatrix T * saitBasicCore (jacobiIterMatrix T) drop m + 1) * T.diagPart⁻¹`. -/
theorem saitBasic_succ (T : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) (m : ℕ) :
    saitBasic T drop (m + 1) =
      drop (jacobiIterMatrix T * saitBasicCore (jacobiIterMatrix T) drop m + 1) * T.diagPart⁻¹ := by
  rw [saitBasic_def, saitBasicCore_succ]

/-- Without dropping (`drop = id`), `saitBasic T id m` equals the `(m + 1)`-term Jacobi
polynomial inverse `jacobiApproxInv T (m + 1)`. -/
theorem saitBasic_id_eq_jacobiApproxInv (T : Matrix ι ι R) (m : ℕ) :
    saitBasic T id m = jacobiApproxInv T (m + 1) := by
  rw [saitBasic_def, saitBasicCore_id_eq_neumannTruncated,
    jacobiApproxInv_succ_eq_neumannTruncated]

/-- Recursive step for `saitBasic` without dropping:
`saitBasic T id (m + 1) = jacobiIterMatrix T * saitBasic T id m + T.diagPart⁻¹`. -/
theorem saitBasic_id_succ (T : Matrix ι ι R) (m : ℕ) :
    saitBasic T id (m + 1) = jacobiIterMatrix T * saitBasic T id m + T.diagPart⁻¹ := by
  rw [saitBasic_id_eq_jacobiApproxInv, saitBasic_id_eq_jacobiApproxInv,
    jacobiApproxInv_succ_horner]

end CommRing

section Field

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Multiplying `saitBasic T drop m` on the right by `T.diagPart` recovers `saitBasicCore` when
all diagonal entries of `T` are nonzero. -/
theorem saitBasic_mul_diagPart {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0)
    (drop : Matrix ι ι K → Matrix ι ι K) (m : ℕ) :
    saitBasic T drop m * T.diagPart = saitBasicCore (jacobiIterMatrix T) drop m := by
  rw [saitBasic_def, mul_assoc, diagPart_inv_mul_diagPart hdiag, mul_one]

/-- Recursive formula for `saitBasic T id m * T.diagPart`:
`saitBasic T id (m + 1) * T.diagPart = jacobiIterMatrix T * (saitBasic T id m * T.diagPart) + 1`. -/
theorem saitBasic_id_mul_diagPart_succ {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (m : ℕ) :
    saitBasic T id (m + 1) * T.diagPart =
      jacobiIterMatrix T * (saitBasic T id m * T.diagPart) + 1 := by
  rw [saitBasic_mul_diagPart hdiag, saitBasic_mul_diagPart hdiag, saitBasicCore_id_succ]

/-- Explicit Horner relation at `m = 0`: `saitBasic T id 0 * T.diagPart = 1`. -/
theorem saitBasic_id_mul_diagPart_zero {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    saitBasic T id 0 * T.diagPart = 1 := by
  rw [saitBasic_mul_diagPart hdiag, saitBasicCore_id_zero]

/-- Explicit Horner relation at `m = 1`:
`saitBasic T id 1 * T.diagPart = jacobiIterMatrix T + 1`. -/
theorem saitBasic_id_mul_diagPart_one {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    saitBasic T id 1 * T.diagPart = jacobiIterMatrix T + 1 := by
  rw [saitBasic_mul_diagPart hdiag, saitBasicCore_id_one]

/-- Explicit Horner relation at `m = 2`:
`saitBasic T id 2 * T.diagPart = jacobiIterMatrix T * (jacobiIterMatrix T + 1) + 1`. -/
theorem saitBasic_id_mul_diagPart_two {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    saitBasic T id 2 * T.diagPart =
      jacobiIterMatrix T * (jacobiIterMatrix T + 1) + 1 := by
  rw [saitBasic_mul_diagPart hdiag, saitBasicCore_id_two]

/-- Explicit Horner relation at `m = 3`:
`saitBasic T id 3 * T.diagPart =
  jacobiIterMatrix T * (jacobiIterMatrix T * (jacobiIterMatrix T + 1) + 1) + 1`. -/
theorem saitBasic_id_mul_diagPart_three {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    saitBasic T id 3 * T.diagPart =
      jacobiIterMatrix T * (jacobiIterMatrix T * (jacobiIterMatrix T + 1) + 1) + 1 := by
  rw [saitBasic_mul_diagPart hdiag, saitBasicCore_id_three]

/-- Exact inversion by `saitBasic` without dropping: if `T` is triangular with nonzero diagonal
and `Fintype.card ι ≤ m + 1`, then `saitBasic T id m = T⁻¹`. -/
theorem saitBasic_id_eq_inv [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {m : ℕ}
    (hm : Fintype.card ι ≤ m + 1) :
    saitBasic T id m = T⁻¹ := by
  rw [saitBasic_id_eq_jacobiApproxInv, inv_eq_jacobiApproxInv_of_card_le hT hdiag hm]

/-- Right-inverse property for `saitBasic` without dropping when `Fintype.card ι ≤ m + 1`. -/
theorem mul_saitBasic_id_of_card_le [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {m : ℕ}
    (hm : Fintype.card ι ≤ m + 1) :
    T * saitBasic T id m = 1 := by
  rw [saitBasic_id_eq_jacobiApproxInv]
  exact mul_jacobiApproxInv_of_card_le hT hdiag hm

/-- Left-inverse property for `saitBasic` without dropping when `Fintype.card ι ≤ m + 1`. -/
theorem saitBasic_id_mul_of_card_le [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {m : ℕ}
    (hm : Fintype.card ι ≤ m + 1) :
    saitBasic T id m * T = 1 := by
  rw [saitBasic_id_eq_jacobiApproxInv]
  exact jacobiApproxInv_mul_of_card_le hT hdiag hm

end Field

section DroppingPreservation

/-- Any unit lower-triangular matrix over a commutative ring is a unit in `Matrix ι ι R`. -/
theorem isUnit_of_isUnitLowerTriangular {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [CommRing R] {L : Matrix ι ι R} (hL : L.IsUnitLowerTriangular) :
    IsUnit L := by
  rw [isUnit_iff_isUnit_det]
  have hdet : L.det = 1 := by convert det_of_isUnitLowerTriangular hL
  rw [hdet]
  exact isUnit_one

/-- If `T₀` is strictly upper triangular and `drop` preserves `IsUpperUnitriangular`, then every
iterate `saitBasicCore T₀ drop m` is upper unitriangular. -/
theorem saitBasicCore_isUpperUnitriangular {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [Semiring R] {T₀ : Matrix ι ι R} {drop : Matrix ι ι R → Matrix ι ι R}
    (hT₀ : T₀.IsStrictlyUpperTriangular)
    (hdrop : ∀ M : Matrix ι ι R, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (m : ℕ) :
    (saitBasicCore T₀ drop m).IsUpperUnitriangular := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [saitBasicCore_succ]
    have hmul : (T₀ * saitBasicCore T₀ drop m).IsStrictlyUpperTriangular :=
      hT₀.mul_blockTriangular ih.isUpperTriangular
    refine hdrop _ ((isUpperUnitriangular_def _).mpr
      ⟨hmul.blockTriangular.add blockTriangular_one, fun i ↦ ?_⟩)
    rw [Matrix.add_apply, hmul le_rfl, one_apply_eq, zero_add]

/-- If `T₀` is strictly lower triangular and `drop` preserves `IsUnitLowerTriangular`, then every
iterate `saitBasicCore T₀ drop m` is unit lower triangular. -/
theorem saitBasicCore_isUnitLowerTriangular {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [Semiring R] {T₀ : Matrix ι ι R} {drop : Matrix ι ι R → Matrix ι ι R}
    (hT₀ : T₀.IsStrictlyLowerTriangular)
    (hdrop : ∀ M : Matrix ι ι R, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) :
    (saitBasicCore T₀ drop m).IsUnitLowerTriangular := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [saitBasicCore_succ]
    have hmul : (T₀ * saitBasicCore T₀ drop m).IsStrictlyLowerTriangular :=
      hT₀.mul_blockTriangular ih.isLowerTriangular
    refine hdrop _ ⟨hmul.blockTriangular.add blockTriangular_one, fun i ↦ ?_⟩
    rw [Matrix.add_apply, hmul le_rfl, one_apply_eq, zero_add]

section FieldPreservation

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Field K]

/-- For upper-triangular `T` with nonzero diagonal and `drop` preserving `IsUpperUnitriangular`,
`saitBasicCore (jacobiIterMatrix T) drop m` is upper unitriangular and hence a unit. -/
theorem saitBasicCore_jacobiIterMatrix_isUpperUnitriangular {T : Matrix ι ι K}
    (hT : T.IsUpperTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (m : ℕ) :
    (saitBasicCore (jacobiIterMatrix T) drop m).IsUpperUnitriangular :=
  saitBasicCore_isUpperUnitriangular (isStrictlyUpperTriangular_jacobiIterMatrix hT hdiag) hdrop m

/-- For lower-triangular `T` with nonzero diagonal and `drop` preserving `IsUnitLowerTriangular`,
`saitBasicCore (jacobiIterMatrix T) drop m` is unit lower triangular and hence a unit. -/
theorem saitBasicCore_jacobiIterMatrix_isUnitLowerTriangular {T : Matrix ι ι K}
    (hT : T.IsLowerTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) :
    (saitBasicCore (jacobiIterMatrix T) drop m).IsUnitLowerTriangular :=
  saitBasicCore_isUnitLowerTriangular
    (isStrictlyLowerTriangular_jacobiIterMatrix hT hdiag) hdrop m

/-- For upper-triangular `T` with nonzero diagonal and `drop` preserving `IsUpperUnitriangular`,
`saitBasic T drop m` is upper triangular. -/
theorem saitBasic_isUpperTriangular {T : Matrix ι ι K}
    (hT : T.IsUpperTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (m : ℕ) :
    (saitBasic T drop m).IsUpperTriangular := by
  rw [saitBasic_def, diagPart_inv_eq_diagonal hdiag]
  exact (saitBasicCore_jacobiIterMatrix_isUpperUnitriangular hT hdiag hdrop m).isUpperTriangular.mul
    (blockTriangular_diagonal _)

/-- For upper-triangular `T` with nonzero diagonal and `drop` preserving `IsUpperUnitriangular`,
every diagonal entry of `saitBasic T drop m` equals `(T i i)⁻¹`. -/
theorem saitBasic_diag_of_isUpperTriangular {T : Matrix ι ι K}
    (hT : T.IsUpperTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (m : ℕ) (i : ι) :
    saitBasic T drop m i i = (T i i)⁻¹ := by
  rw [saitBasic_def, diagPart_inv_eq_diagonal hdiag, mul_diagonal,
    (saitBasicCore_jacobiIterMatrix_isUpperUnitriangular hT hdiag hdrop m).apply_diag i, one_mul]

/-- For upper-triangular `T` with nonzero diagonal and `drop` preserving `IsUpperUnitriangular`,
`saitBasic T drop m` is invertible (`IsUnit`). -/
theorem isUnit_saitBasic_of_isUpperTriangular {T : Matrix ι ι K}
    (hT : T.IsUpperTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (m : ℕ) :
    IsUnit (saitBasic T drop m) :=
  isUnit_of_isTriangular
    (IsUpperTriangular.isTriangular (saitBasic_isUpperTriangular hT hdiag hdrop m))
    fun i ↦ by
      rw [saitBasic_diag_of_isUpperTriangular hT hdiag hdrop m i]
      exact inv_ne_zero (hdiag i)

/-- For lower-triangular `T` with nonzero diagonal and `drop` preserving `IsUnitLowerTriangular`,
`saitBasic T drop m` is lower triangular. -/
theorem saitBasic_isLowerTriangular {T : Matrix ι ι K}
    (hT : T.IsLowerTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) :
    (saitBasic T drop m).IsLowerTriangular := by
  rw [saitBasic_def, diagPart_inv_eq_diagonal hdiag]
  have hcore :=
    (saitBasicCore_jacobiIterMatrix_isUnitLowerTriangular hT hdiag hdrop m).isLowerTriangular
  exact hcore.mul (blockTriangular_diagonal _)

/-- For lower-triangular `T` with nonzero diagonal and `drop` preserving `IsUnitLowerTriangular`,
every diagonal entry of `saitBasic T drop m` equals `(T i i)⁻¹`. -/
theorem saitBasic_diag_of_isLowerTriangular {T : Matrix ι ι K}
    (hT : T.IsLowerTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) (i : ι) :
    saitBasic T drop m i i = (T i i)⁻¹ := by
  rw [saitBasic_def, diagPart_inv_eq_diagonal hdiag, mul_diagonal,
    (saitBasicCore_jacobiIterMatrix_isUnitLowerTriangular hT hdiag hdrop m).apply_diag i, one_mul]

/-- For lower-triangular `T` with nonzero diagonal and `drop` preserving `IsUnitLowerTriangular`,
`saitBasic T drop m` is invertible (`IsUnit`). -/
theorem isUnit_saitBasic_of_isLowerTriangular {T : Matrix ι ι K}
    (hT : T.IsLowerTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) :
    IsUnit (saitBasic T drop m) :=
  isUnit_of_isTriangular
    (IsLowerTriangular.isTriangular (saitBasic_isLowerTriangular hT hdiag hdrop m))
    fun i ↦ by
      rw [saitBasic_diag_of_isLowerTriangular hT hdiag hdrop m i]
      exact inv_ne_zero (hdiag i)

/-- Unified triangularity preservation: if `T` is triangular with nonzero diagonal and `drop`
preserves both `IsUpperUnitriangular` and `IsUnitLowerTriangular`, then `saitBasic T drop m` is
triangular. -/
theorem saitBasic_isTriangular {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdropU : ∀ M : Matrix ι ι K, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (hdropL : ∀ M : Matrix ι ι K, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) :
    IsTriangular (saitBasic T drop m) := by
  rcases hT with h | h
  · exact Or.inl (saitBasic_isUpperTriangular h hdiag hdropU m)
  · exact Or.inr (saitBasic_isLowerTriangular h hdiag hdropL m)

/-- Unified diagonal preservation: if `T` is triangular with nonzero diagonal and `drop`
preserves both `IsUpperUnitriangular` and `IsUnitLowerTriangular`, then every diagonal entry of
`saitBasic T drop m` equals `(T i i)⁻¹`. -/
theorem saitBasic_diag_of_isTriangular {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdropU : ∀ M : Matrix ι ι K, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (hdropL : ∀ M : Matrix ι ι K, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) (i : ι) :
    saitBasic T drop m i i = (T i i)⁻¹ := by
  rcases hT with h | h
  · exact saitBasic_diag_of_isUpperTriangular h hdiag hdropU m i
  · exact saitBasic_diag_of_isLowerTriangular h hdiag hdropL m i

/-- Unified invertibility preservation: if `T` is triangular with nonzero diagonal and `drop`
preserves both `IsUpperUnitriangular` and `IsUnitLowerTriangular`, then `saitBasic T drop m` is
a unit, as is every intermediate iterate `saitBasicCore (jacobiIterMatrix T) drop m`. -/
theorem isUnit_saitBasic_of_isTriangular {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdropU : ∀ M : Matrix ι ι K, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (hdropL : ∀ M : Matrix ι ι K, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) :
    IsUnit (saitBasicCore (jacobiIterMatrix T) drop m) ∧ IsUnit (saitBasic T drop m) := by
  rcases hT with h | h
  · exact ⟨(saitBasicCore_jacobiIterMatrix_isUpperUnitriangular h hdiag hdropU m).isUnit,
      isUnit_saitBasic_of_isUpperTriangular h hdiag hdropU m⟩
  · exact ⟨isUnit_of_isUnitLowerTriangular
        (saitBasicCore_jacobiIterMatrix_isUnitLowerTriangular h hdiag hdropL m),
      isUnit_saitBasic_of_isLowerTriangular h hdiag hdropL m⟩

end FieldPreservation

end DroppingPreservation

end SAITBasic

end Matrix
