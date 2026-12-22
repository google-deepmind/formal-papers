module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LocalMultigrid
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

/-!
# Symmetric Gauss–Seidel Splittings, Component Sweeps, and Algebraic Bridges

This module develops backward and symmetric Gauss–Seidel (BGS and SGS) splittings and
component-wise updates on top of `Matrix.backwardGaussSeidelMatrix`
(`PaperLib.NumericalAnalysis.LinearAlgebra.LocalMultigrid`) and `Matrix.gaussSeidelMatrix`
(`PaperLib.NumericalAnalysis.LinearAlgebra.Splitting`):

1. **Matrix splittings and composite preconditioner identities**:
   `Matrix.backwardGaussSeidelMatrix_eq_splittingIterMatrix`,
   `Matrix.symmetricGaussSeidelMatrix`, `Matrix.sgsM`, `Matrix.sgsN`, determinant and inverse
   identities `Matrix.sgsM_inv_eq` and `Matrix.sgsM_inv_mulVec`, bridges to
   `Matrix.symmGaussSeidelPrecond` and `Matrix.symmGaussSeidelErrorMatrix`, and step composition
   `Matrix.splittingStep_symmetricGaussSeidel_eq_comp`.
2. **Component-wise sweeps and equivalence with matrix splittings**:
   `Matrix.forwardGaussSeidelStep`, `Matrix.backwardGaussSeidelStep`, and
   `Matrix.symmetricGaussSeidelStep` via well-founded recursion on `[LinearOrder I]`, together with
   exact equivalence to stationary splitting steps when all diagonal entries are nonzero.

## Main declarations

- `Matrix.backwardGaussSeidelMatrix_eq_splittingIterMatrix`,
  `Matrix.backwardGaussSeidelMatrix_zero`, `Matrix.isMatrixSplitting_backwardGaussSeidel`,
  `Matrix.symmetricGaussSeidelMatrix`, `Matrix.symmetricGaussSeidelMatrix_def`,
  `Matrix.symmetricGaussSeidelMatrix_eq_mul_inv`, `Matrix.symmetricGaussSeidelMatrix_zero`,
  `Matrix.sgsM`, `Matrix.sgsM_def`, `Matrix.sgsM_zero`,
  `Matrix.sgsN`, `Matrix.sgsN_def`, `Matrix.sgsN_zero`,
  `Matrix.det_diagPart_sub_strictLowerNegPart`, `Matrix.det_diagPart_sub_strictUpperNegPart`,
  `Matrix.sgsM_inv_eq`, `Matrix.sgsM_inv_eq_symmGaussSeidelPrecond`, `Matrix.sgsM_inv_mul_sgsN`,
  `Matrix.sgsM_inv_mulVec`, `Matrix.splittingStep_symmetricGaussSeidel_eq_comp`,
  `Matrix.isMatrixSplitting_symmetricGaussSeidel`,
  `Matrix.splittingIterMatrix_symmetricGaussSeidel`,
  `Matrix.symmetricGaussSeidelMatrix_eq_symmGaussSeidelErrorMatrix_of_isUnit`,
  `Matrix.symmetricGaussSeidelMatrix_eq_symmGaussSeidelErrorMatrix`.
- `Matrix.forwardGaussSeidelStep`, `Matrix.forwardGaussSeidelStep_apply`,
  `Matrix.forwardGaussSeidelStep_zero_zero`,
  `Matrix.backwardGaussSeidelStep`, `Matrix.backwardGaussSeidelStep_apply`,
  `Matrix.backwardGaussSeidelStep_zero_zero`,
  `Matrix.symmetricGaussSeidelStep`, `Matrix.symmetricGaussSeidelStep_def`,
  `Matrix.symmetricGaussSeidelStep_apply`, `Matrix.symmetricGaussSeidelStep_zero_zero`,
  `Matrix.forwardGaussSeidelStep_eq_splittingStep`,
  `Matrix.backwardGaussSeidelStep_eq_splittingStep`,
  `Matrix.symmetricGaussSeidelStep_eq_splittingStep`.

## References

* Yingxi Miao, Changjian Xie, *Improved Energy Stable Symmetric Gauss-Seidel Projection Method
  for Micromagnetics Simulations*, arXiv:2606.28113 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Backward and symmetric Gauss–Seidel matrices, splittings, and identities -/

section AlgebraicDefinitions

variable {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R]

/-- `Matrix.backwardGaussSeidelMatrix` is the iteration matrix of `(D - U, L)`. -/
theorem backwardGaussSeidelMatrix_eq_splittingIterMatrix (A : Matrix I I R) :
    A.backwardGaussSeidelMatrix =
      splittingIterMatrix (A.diagPart - A.strictUpperNegPart) A.strictLowerNegPart := by
  rw [backwardGaussSeidelMatrix_def, splittingIterMatrix_def]

/-- The backward Gauss–Seidel iteration matrix of `0` is `0`. -/
@[simp, grind =] theorem backwardGaussSeidelMatrix_zero :
    (0 : Matrix I I R).backwardGaussSeidelMatrix = 0 := by
  simp [backwardGaussSeidelMatrix_def]

/-- The symmetric Gauss–Seidel iteration matrix `G_BGS * G_GS` of `A`. -/
noncomputable def symmetricGaussSeidelMatrix (A : Matrix I I R) : Matrix I I R :=
  A.backwardGaussSeidelMatrix * A.gaussSeidelMatrix

/-- Definitional formula for `Matrix.symmetricGaussSeidelMatrix`. -/
theorem symmetricGaussSeidelMatrix_def (A : Matrix I I R) :
    A.symmetricGaussSeidelMatrix = A.backwardGaussSeidelMatrix * A.gaussSeidelMatrix := by rfl

/-- Expanded product formula `(D - U)⁻¹ * L * (D - L)⁻¹ * U` for `symmetricGaussSeidelMatrix`. -/
theorem symmetricGaussSeidelMatrix_eq_mul_inv (A : Matrix I I R) :
    A.symmetricGaussSeidelMatrix = (A.diagPart - A.strictUpperNegPart)⁻¹ * A.strictLowerNegPart *
      (A.diagPart - A.strictLowerNegPart)⁻¹ * A.strictUpperNegPart := by
  simp only [symmetricGaussSeidelMatrix_def, backwardGaussSeidelMatrix_def, gaussSeidelMatrix_def,
    Matrix.mul_assoc]

/-- The symmetric Gauss–Seidel iteration matrix of `0` is `0`. -/
@[simp, grind =] theorem symmetricGaussSeidelMatrix_zero :
    (0 : Matrix I I R).symmetricGaussSeidelMatrix = 0 := by
  simp [symmetricGaussSeidelMatrix_def]

/-- The composite symmetric Gauss–Seidel preconditioner `(D - L) * D⁻¹ * (D - U)`. -/
noncomputable def sgsM (A : Matrix I I R) : Matrix I I R :=
  (A.diagPart - A.strictLowerNegPart) * A.diagPart⁻¹ * (A.diagPart - A.strictUpperNegPart)

/-- Definitional formula for `Matrix.sgsM`. -/
theorem sgsM_def (A : Matrix I I R) :
    A.sgsM = (A.diagPart - A.strictLowerNegPart) * A.diagPart⁻¹ *
      (A.diagPart - A.strictUpperNegPart) := by rfl

/-- The symmetric Gauss–Seidel preconditioner of `0` is `0`. -/
@[simp, grind =] theorem sgsM_zero : (0 : Matrix I I R).sgsM = 0 := by simp [sgsM_def]

/-- The composite symmetric Gauss–Seidel remainder `L * D⁻¹ * U`. -/
noncomputable def sgsN (A : Matrix I I R) : Matrix I I R :=
  A.strictLowerNegPart * A.diagPart⁻¹ * A.strictUpperNegPart

/-- Definitional formula for `Matrix.sgsN`. -/
theorem sgsN_def (A : Matrix I I R) :
    A.sgsN = A.strictLowerNegPart * A.diagPart⁻¹ * A.strictUpperNegPart := by rfl

/-- The symmetric Gauss–Seidel remainder of `0` is `0`. -/
@[simp, grind =] theorem sgsN_zero : (0 : Matrix I I R).sgsN = 0 := by simp [sgsN_def]

/-- Determinant of the lower-triangular Gauss–Seidel factor `D - L`: `(D - L).det = ∏ i, A i i`. -/
theorem det_diagPart_sub_strictLowerNegPart (A : Matrix I I R) :
    (A.diagPart - A.strictLowerNegPart).det = ∏ i : I, A i i := by
  rw [det_of_isLowerTriangular _ fun i j hij ↦ by
    change i < j at hij; simp [hij.ne, not_lt_of_gt hij]]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- Determinant of the upper-triangular BGS factor `D - U`: `(D - U).det = ∏ i, A i i`. -/
theorem det_diagPart_sub_strictUpperNegPart (A : Matrix I I R) :
    (A.diagPart - A.strictUpperNegPart).det = ∏ i : I, A i i := by
  rw [det_of_isUpperTriangular fun i j hji ↦ by
    change j < i at hji; simp [hji.ne', not_lt_of_gt hji]]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

private lemma not_isUnit_det_sgsM_of_not_prod {A : Matrix I I R}
    (h : ¬ IsUnit (∏ i : I, A i i)) : ¬ IsUnit A.sgsM.det := by
  intro hM; rw [sgsM_def, det_mul, det_mul, det_diagPart_sub_strictLowerNegPart] at hM
  exact h (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hM))

private lemma sgs_middle_commute {A : Matrix I I R} (h : IsUnit (∏ i : I, A i i)) :
    A.diagPart * (A.diagPart - A.strictLowerNegPart)⁻¹ * A.strictLowerNegPart * A.diagPart⁻¹ =
      A.strictLowerNegPart * (A.diagPart - A.strictLowerNegPart)⁻¹ := by
  set D := A.diagPart; set L := A.strictLowerNegPart
  have hD : IsUnit D.det := by rwa [det_diagPart]
  have hDL : IsUnit (D - L).det := by rwa [det_diagPart_sub_strictLowerNegPart]
  have hcomm : D * (D - L)⁻¹ * L = L * (D - L)⁻¹ * D := by
    have hD_split : D = (D - L) + L := (sub_add_cancel D L).symm
    have h1 : D * (D - L)⁻¹ * L = L + L * (D - L)⁻¹ * L := by
      nth_rw 1 [hD_split]
      rw [Matrix.add_mul, Matrix.add_mul, mul_nonsing_inv _ hDL, Matrix.one_mul]
    have h2 : L * (D - L)⁻¹ * D = L + L * (D - L)⁻¹ * L := by
      nth_rw 2 [hD_split]
      rw [Matrix.mul_add, Matrix.mul_assoc L (D - L)⁻¹ (D - L), nonsing_inv_mul _ hDL,
        Matrix.mul_one]
    exact h1.trans h2.symm
  rw [hcomm, Matrix.mul_assoc (L * (D - L)⁻¹) D D⁻¹, mul_nonsing_inv D hD, Matrix.mul_one]

/-- Inverse formula `(A.sgsM)⁻¹ = (D - U)⁻¹ * D * (D - L)⁻¹`. -/
theorem sgsM_inv_eq (A : Matrix I I R) :
    (A.sgsM)⁻¹ = (A.diagPart - A.strictUpperNegPart)⁻¹ * A.diagPart *
      (A.diagPart - A.strictLowerNegPart)⁻¹ := by
  by_cases h : IsUnit (∏ i : I, A i i)
  · have hD : IsUnit A.diagPart.det := by rwa [det_diagPart]
    have hDL : IsUnit (A.diagPart - A.strictLowerNegPart).det := by
      rwa [det_diagPart_sub_strictLowerNegPart]
    have hDU : IsUnit (A.diagPart - A.strictUpperNegPart).det := by
      rwa [det_diagPart_sub_strictUpperNegPart]
    refine Matrix.inv_eq_right_inv ?_; rw [sgsM_def]
    calc (A.diagPart - A.strictLowerNegPart) * A.diagPart⁻¹ * (A.diagPart - A.strictUpperNegPart) *
          ((A.diagPart - A.strictUpperNegPart)⁻¹ * A.diagPart *
            (A.diagPart - A.strictLowerNegPart)⁻¹)
        = (A.diagPart - A.strictLowerNegPart) * A.diagPart⁻¹ *
            ((A.diagPart - A.strictUpperNegPart) * (A.diagPart - A.strictUpperNegPart)⁻¹) *
            A.diagPart * (A.diagPart - A.strictLowerNegPart)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (A.diagPart - A.strictLowerNegPart) * (A.diagPart⁻¹ * A.diagPart) *
            (A.diagPart - A.strictLowerNegPart)⁻¹ := by
          rw [mul_nonsing_inv _ hDU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hD, Matrix.mul_one, mul_nonsing_inv _ hDL]
  · have hnotDU : ¬ IsUnit (A.diagPart - A.strictUpperNegPart).det := by
      rwa [det_diagPart_sub_strictUpperNegPart]
    rw [nonsing_inv_apply_not_isUnit _ (not_isUnit_det_sgsM_of_not_prod h),
      nonsing_inv_apply_not_isUnit _ hnotDU, Matrix.zero_mul, Matrix.zero_mul]

/-- The inverse of `Matrix.sgsM` coincides with `Matrix.symmGaussSeidelPrecond` from
`LocalMultigrid`. -/
theorem sgsM_inv_eq_symmGaussSeidelPrecond (A : Matrix I I R) :
    (A.sgsM)⁻¹ = A.symmGaussSeidelPrecond := by
  rw [sgsM_inv_eq, symmGaussSeidelPrecond_def]

/-- When `∏ i, A i i` is a unit, `(A.sgsM)⁻¹ * A.sgsN = A.symmetricGaussSeidelMatrix`. -/
theorem sgsM_inv_mul_sgsN {A : Matrix I I R} (h : IsUnit (∏ i : I, A i i)) :
    (A.sgsM)⁻¹ * A.sgsN = A.symmetricGaussSeidelMatrix := by
  rw [sgsM_inv_eq, sgsN_def, symmetricGaussSeidelMatrix_eq_mul_inv]
  calc (A.diagPart - A.strictUpperNegPart)⁻¹ * A.diagPart * (A.diagPart - A.strictLowerNegPart)⁻¹ *
        (A.strictLowerNegPart * A.diagPart⁻¹ * A.strictUpperNegPart)
      = (A.diagPart - A.strictUpperNegPart)⁻¹ * (A.diagPart *
          (A.diagPart - A.strictLowerNegPart)⁻¹ * A.strictLowerNegPart * A.diagPart⁻¹) *
          A.strictUpperNegPart := by simp only [Matrix.mul_assoc]
    _ = (A.diagPart - A.strictUpperNegPart)⁻¹ * A.strictLowerNegPart *
          (A.diagPart - A.strictLowerNegPart)⁻¹ * A.strictUpperNegPart := by
        rw [sgs_middle_commute h]; simp only [Matrix.mul_assoc]

/-- Action formula `(A.sgsM)⁻¹ *ᵥ b = ((D - U)⁻¹ * L * (D - L)⁻¹ + (D - U)⁻¹) *ᵥ b`. -/
theorem sgsM_inv_mulVec (A : Matrix I I R) (b : I → R) :
    (A.sgsM)⁻¹ *ᵥ b = ((A.diagPart - A.strictUpperNegPart)⁻¹ * A.strictLowerNegPart *
      (A.diagPart - A.strictLowerNegPart)⁻¹ + (A.diagPart - A.strictUpperNegPart)⁻¹) *ᵥ b := by
  rw [sgsM_inv_eq]
  by_cases h : IsUnit (∏ i : I, A i i)
  · have hDL : IsUnit (A.diagPart - A.strictLowerNegPart).det := by
      rwa [det_diagPart_sub_strictLowerNegPart]
    have hD_split : A.diagPart = A.strictLowerNegPart + (A.diagPart - A.strictLowerNegPart) := by
      abel
    have heq : (A.diagPart - A.strictUpperNegPart)⁻¹ * A.diagPart *
        (A.diagPart - A.strictLowerNegPart)⁻¹ = (A.diagPart - A.strictUpperNegPart)⁻¹ *
          A.strictLowerNegPart * (A.diagPart - A.strictLowerNegPart)⁻¹ +
          (A.diagPart - A.strictUpperNegPart)⁻¹ := by
      nth_rw 2 [hD_split]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc _ (A.diagPart - A.strictLowerNegPart),
        mul_nonsing_inv _ hDL, Matrix.mul_one]
    rw [heq]
  · have hnotDU : ¬ IsUnit (A.diagPart - A.strictUpperNegPart).det := by
      rwa [det_diagPart_sub_strictUpperNegPart]
    rw [nonsing_inv_apply_not_isUnit _ hnotDU]; simp

/-- One step of the composite SGS splitting equals a forward GS step followed by a backward GS
step. -/
theorem splittingStep_symmetricGaussSeidel_eq_comp (A : Matrix I I R) (b x : I → R) :
    splittingStep A.sgsM A.sgsN b x =
      splittingStep (A.diagPart - A.strictUpperNegPart) A.strictLowerNegPart b
        (splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b x) := by
  rw [splittingStep_eq_splittingIterMatrix_mulVec_add,
    splittingStep_eq_splittingIterMatrix_mulVec_add,
    splittingStep_eq_splittingIterMatrix_mulVec_add, splittingIterMatrix_def,
    splittingIterMatrix_def, splittingIterMatrix_def, mulVec_add, mulVec_mulVec, mulVec_mulVec,
    add_assoc]
  by_cases h : IsUnit (∏ i : I, A i i)
  · rw [sgsM_inv_mul_sgsN h, symmetricGaussSeidelMatrix_eq_mul_inv, sgsM_inv_mulVec, add_mulVec]
    simp only [Matrix.mul_assoc]
  · have hnotDU : ¬ IsUnit (A.diagPart - A.strictUpperNegPart).det := by
      rwa [det_diagPart_sub_strictUpperNegPart]
    rw [nonsing_inv_apply_not_isUnit _ (not_isUnit_det_sgsM_of_not_prod h),
      nonsing_inv_apply_not_isUnit _ hnotDU]; simp

/-- Over a commutative ring, when `D - L` and `D - U` are units,
`A.symmetricGaussSeidelMatrix` agrees with `Matrix.symmGaussSeidelErrorMatrix`. -/
theorem symmetricGaussSeidelMatrix_eq_symmGaussSeidelErrorMatrix_of_isUnit {A : Matrix I I R}
    (hL : IsUnit (A.diagPart - A.strictLowerNegPart))
    (hU : IsUnit (A.diagPart - A.strictUpperNegPart)) :
    A.symmetricGaussSeidelMatrix = A.symmGaussSeidelErrorMatrix :=
  symmetricGaussSeidelMatrix_def A |>.trans (symmGaussSeidelErrorMatrix_eq_mul_of_isUnit hL hU).symm

end AlgebraicDefinitions

section AlgebraicField

variable {I K : Type*} [Fintype I] [LinearOrder I] [Field K]

/-- Backward Gauss–Seidel splitting: when `∀ i, A i i ≠ 0`, `(D - U, L)` splits `A`. -/
theorem isMatrixSplitting_backwardGaussSeidel {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0) :
    A.IsMatrixSplitting (A.diagPart - A.strictUpperNegPart) A.strictLowerNegPart := by
  refine isMatrixSplitting_iff.mpr
    ⟨(A.diagPart - A.strictUpperNegPart).isUnit_iff_isUnit_det.mpr ?_, ?_⟩
  · rw [det_diagPart_sub_strictUpperNegPart]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i)
  · conv_lhs => rw [eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A]
    abel

/-- Composite symmetric Gauss–Seidel splitting: when `∀ i, A i i ≠ 0`, `(A.sgsM, A.sgsN)` splits
`A`. -/
theorem isMatrixSplitting_symmetricGaussSeidel {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0) :
    A.IsMatrixSplitting A.sgsM A.sgsN := by
  have hprod : IsUnit (∏ i : I, A i i) :=
    isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i)
  have hD : IsUnit A.diagPart.det := by rwa [det_diagPart]
  have hDL_u := (A.diagPart - A.strictLowerNegPart).isUnit_iff_isUnit_det.mpr
    (by rwa [det_diagPart_sub_strictLowerNegPart])
  have hDU_u := (A.diagPart - A.strictUpperNegPart).isUnit_iff_isUnit_det.mpr
    (by rwa [det_diagPart_sub_strictUpperNegPart])
  have hD_inv : IsUnit A.diagPart⁻¹ :=
    isUnit_iff_exists_inv.mpr ⟨A.diagPart, nonsing_inv_mul A.diagPart hD⟩
  refine isMatrixSplitting_iff.mpr ⟨(hDL_u.mul hD_inv).mul hDU_u, ?_⟩
  rw [sgsM_def, sgsN_def]
  calc A = A.diagPart - A.strictLowerNegPart - A.strictUpperNegPart :=
        eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A
    _ = (A.diagPart * A.diagPart⁻¹) * (A.diagPart - A.strictUpperNegPart) -
          A.strictLowerNegPart * (A.diagPart⁻¹ * A.diagPart) := by
        rw [mul_nonsing_inv _ hD, nonsing_inv_mul _ hD, Matrix.one_mul, Matrix.mul_one]; abel
    _ = (A.diagPart - A.strictLowerNegPart) * A.diagPart⁻¹ *
          (A.diagPart - A.strictUpperNegPart) -
          A.strictLowerNegPart * A.diagPart⁻¹ * A.strictUpperNegPart := by noncomm_ring

/-- When `∀ i, A i i ≠ 0`, `splittingIterMatrix A.sgsM A.sgsN` equals
`A.symmetricGaussSeidelMatrix`. -/
theorem splittingIterMatrix_symmetricGaussSeidel {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0) :
    splittingIterMatrix A.sgsM A.sgsN = A.symmetricGaussSeidelMatrix := by
  have hprod : IsUnit (∏ i : I, A i i) :=
    isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i)
  rw [splittingIterMatrix_def, sgsM_inv_mul_sgsN hprod]

/-- Over a field, when `∀ i, A i i ≠ 0`, `A.symmetricGaussSeidelMatrix` agrees with
`Matrix.symmGaussSeidelErrorMatrix`. -/
theorem symmetricGaussSeidelMatrix_eq_symmGaussSeidelErrorMatrix {A : Matrix I I K}
    (hdiag : ∀ i : I, A i i ≠ 0) :
    A.symmetricGaussSeidelMatrix = A.symmGaussSeidelErrorMatrix :=
  symmetricGaussSeidelMatrix_def A |>.trans (symmGaussSeidelErrorMatrix_eq_mul hdiag).symm

end AlgebraicField

/-! ### 2. Component-wise forward, backward, and symmetric Gauss–Seidel updates -/

section ComponentSteps

variable {I K : Type*} [Fintype I] [LinearOrder I] [Field K]

/-- Component-wise forward Gauss–Seidel sweep `y i = (A i i)⁻¹ * (b i - ∑_{j < i} A i j * y j -
∑_{i < j} A i j * x j)`. -/
def forwardGaussSeidelStep (A : Matrix I I K) (b x : I → K) : I → K :=
  WellFounded.fix (Finite.wellFounded_of_trans_of_irrefl (· < ·)) fun i y ↦
    (A i i)⁻¹ * (b i - (∑ j : I, if h : j < i then A i j * y j h else 0) -
      ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j)

/-- Unfolding formula for `Matrix.forwardGaussSeidelStep` at coordinate `i`. -/
theorem forwardGaussSeidelStep_apply (A : Matrix I I K) (b x : I → K) (i : I) :
    A.forwardGaussSeidelStep b x i = (A i i)⁻¹ *
      (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * A.forwardGaussSeidelStep b x j -
        ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j) := by
  have hfix := WellFounded.fix_eq (Finite.wellFounded_of_trans_of_irrefl (· < ·))
    (fun (i : I) y ↦ (A i i)⁻¹ * (b i - (∑ j : I, if h : j < i then A i j * y j h else 0) -
      ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j)) i
  change A.forwardGaussSeidelStep b x i = (A i i)⁻¹ *
    ((b i - ∑ j : I, if j < i then A i j * A.forwardGaussSeidelStep b x j else 0) -
      ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j) at hfix
  rw [hfix, ← Finset.sum_filter]

/-- At `b = 0` and `x = 0`, `Matrix.forwardGaussSeidelStep` returns `0`. -/
@[simp, grind =] theorem forwardGaussSeidelStep_zero_zero (A : Matrix I I K) :
    A.forwardGaussSeidelStep 0 0 = 0 := by
  ext i
  refine @WellFounded.induction I (· < ·) (Finite.wellFounded_of_trans_of_irrefl (· < ·))
    (fun k ↦ A.forwardGaussSeidelStep 0 0 k = 0) i fun k ih ↦ ?_
  rw [forwardGaussSeidelStep_apply]
  have hsum : ∑ j ∈ Finset.univ.filter (· < k), A k j * A.forwardGaussSeidelStep 0 0 j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [ih j (Finset.mem_filter.mp hj).2, mul_zero]
  simp [hsum]

/-- Component-wise backward Gauss–Seidel sweep `z i = (A i i)⁻¹ * (b i - ∑_{j < i} A i j * x j -
∑_{i < j} A i j * z j)`. -/
def backwardGaussSeidelStep (A : Matrix I I K) (b x : I → K) : I → K :=
  WellFounded.fix (Finite.wellFounded_of_trans_of_irrefl (α := Iᵒᵈ) (· < ·)) fun i z ↦
    (A i i)⁻¹ * (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * x j -
      ∑ j : I, if h : i < j then A i j * z j h else 0)

/-- Unfolding formula for `Matrix.backwardGaussSeidelStep` at coordinate `i`. -/
theorem backwardGaussSeidelStep_apply (A : Matrix I I K) (b x : I → K) (i : I) :
    A.backwardGaussSeidelStep b x i = (A i i)⁻¹ *
      (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * x j -
        ∑ j ∈ Finset.univ.filter (i < ·), A i j * A.backwardGaussSeidelStep b x j) := by
  have hfix := WellFounded.fix_eq (Finite.wellFounded_of_trans_of_irrefl (α := Iᵒᵈ) (· < ·))
    (fun (i : I) z ↦ (A i i)⁻¹ * (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * x j -
      ∑ j : I, if h : i < j then A i j * z j h else 0)) i
  change A.backwardGaussSeidelStep b x i = (A i i)⁻¹ *
    (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * x j -
      ∑ j : I, if i < j then A i j * A.backwardGaussSeidelStep b x j else 0) at hfix
  rw [hfix, ← Finset.sum_filter]

/-- At `b = 0` and `x = 0`, `Matrix.backwardGaussSeidelStep` returns `0`. -/
@[simp, grind =] theorem backwardGaussSeidelStep_zero_zero (A : Matrix I I K) :
    A.backwardGaussSeidelStep 0 0 = 0 := by
  ext i
  refine @WellFounded.induction I (fun a b : I ↦ b < a)
    (Finite.wellFounded_of_trans_of_irrefl (α := Iᵒᵈ) (· < ·))
    (fun k ↦ A.backwardGaussSeidelStep 0 0 k = 0) i fun k ih ↦ ?_
  rw [backwardGaussSeidelStep_apply]
  have hsum : ∑ j ∈ Finset.univ.filter (k < ·), A k j * A.backwardGaussSeidelStep 0 0 j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [ih j (Finset.mem_filter.mp hj).2, mul_zero]
  simp [hsum]

/-- Component-wise symmetric Gauss–Seidel step: a forward GS sweep followed by a backward GS
sweep. -/
def symmetricGaussSeidelStep (A : Matrix I I K) (b x : I → K) : I → K :=
  A.backwardGaussSeidelStep b (A.forwardGaussSeidelStep b x)

/-- Definitional formula for `Matrix.symmetricGaussSeidelStep`. -/
theorem symmetricGaussSeidelStep_def (A : Matrix I I K) (b x : I → K) :
    A.symmetricGaussSeidelStep b x =
      A.backwardGaussSeidelStep b (A.forwardGaussSeidelStep b x) := by rfl

/-- Evaluation formula for `Matrix.symmetricGaussSeidelStep` at coordinate `i`. -/
theorem symmetricGaussSeidelStep_apply (A : Matrix I I K) (b x : I → K) (i : I) :
    A.symmetricGaussSeidelStep b x i =
      A.backwardGaussSeidelStep b (A.forwardGaussSeidelStep b x) i := by rfl

/-- At `b = 0` and `x = 0`, `Matrix.symmetricGaussSeidelStep` returns `0`. -/
@[simp, grind =] theorem symmetricGaussSeidelStep_zero_zero (A : Matrix I I K) :
    A.symmetricGaussSeidelStep 0 0 = 0 := by
  simp [symmetricGaussSeidelStep_def]

/-- When `∀ i, A i i ≠ 0`, `A.forwardGaussSeidelStep` equals `splittingStep (D - L) U`. -/
theorem forwardGaussSeidelStep_eq_splittingStep {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0)
    (b x : I → K) :
    A.forwardGaussSeidelStep b x =
      splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b x := by
  set M := A.diagPart - A.strictLowerNegPart; set N := A.strictUpperNegPart
  set y := A.forwardGaussSeidelStep b x
  have hM : IsUnit M.det := M.isUnit_iff_isUnit_det.mp (isMatrixSplitting_gaussSeidel hdiag).isUnit
  have hMy : M *ᵥ y = N *ᵥ x + b := by
    ext i
    have hM_row : (M *ᵥ y) i = A i i * y i + ∑ j ∈ Finset.univ.filter (· < i), A i j * y j := by
      rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        show M i i * y i = A i i * y i by simp [M], Finset.sum_filter,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [lt_irrefl, ↓reduceIte, zero_add]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      by_cases hji : j < i <;> simp [M, (Finset.ne_of_mem_erase hj).symm, hji]
    have hN_row : (N *ᵥ x + b) i = b i - ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j := by
      rw [Pi.add_apply, mulVec, dotProduct, Finset.sum_filter, add_comm, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j <;> simp [N, hij]
    have hyi := congr_arg (A i i * ·) (forwardGaussSeidelStep_apply A b x i)
    change A i i * y i = _ at hyi
    rw [← mul_assoc, mul_inv_cancel₀ (hdiag i), one_mul] at hyi
    rw [hM_row, hN_row, hyi]; ring
  rw [splittingStep_def, ← hMy, mulVec_mulVec, nonsing_inv_mul M hM, one_mulVec]

/-- When `∀ i, A i i ≠ 0`, `A.backwardGaussSeidelStep` equals `splittingStep (D - U) L`. -/
theorem backwardGaussSeidelStep_eq_splittingStep {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0)
    (b x : I → K) :
    A.backwardGaussSeidelStep b x =
      splittingStep (A.diagPart - A.strictUpperNegPart) A.strictLowerNegPart b x := by
  set M := A.diagPart - A.strictUpperNegPart; set N := A.strictLowerNegPart
  set z := A.backwardGaussSeidelStep b x
  have hM : IsUnit M.det :=
    M.isUnit_iff_isUnit_det.mp (isMatrixSplitting_backwardGaussSeidel hdiag).isUnit
  have hMz : M *ᵥ z = N *ᵥ x + b := by
    ext i
    have hM_row : (M *ᵥ z) i = A i i * z i + ∑ j ∈ Finset.univ.filter (i < ·), A i j * z j := by
      rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        show M i i * z i = A i i * z i by simp [M], Finset.sum_filter,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [lt_irrefl, ↓reduceIte, zero_add]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      by_cases hlt : i < j <;> simp [M, (Finset.ne_of_mem_erase hj).symm, hlt]
    have hN_row : (N *ᵥ x + b) i = b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * x j := by
      rw [Pi.add_apply, mulVec, dotProduct, Finset.sum_filter, add_comm, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : j < i <;> simp [N, hij]
    have hzi := congr_arg (A i i * ·) (backwardGaussSeidelStep_apply A b x i)
    change A i i * z i = _ at hzi
    rw [← mul_assoc, mul_inv_cancel₀ (hdiag i), one_mul] at hzi
    rw [hM_row, hN_row, hzi]; ring
  rw [splittingStep_def, ← hMz, mulVec_mulVec, nonsing_inv_mul M hM, one_mulVec]

/-- When `∀ i, A i i ≠ 0`, `A.symmetricGaussSeidelStep` equals `splittingStep A.sgsM A.sgsN`. -/
theorem symmetricGaussSeidelStep_eq_splittingStep {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0)
    (b x : I → K) :
    A.symmetricGaussSeidelStep b x = splittingStep A.sgsM A.sgsN b x := by
  rw [symmetricGaussSeidelStep_def, forwardGaussSeidelStep_eq_splittingStep hdiag,
    backwardGaussSeidelStep_eq_splittingStep hdiag,
    ← splittingStep_symmetricGaussSeidel_eq_comp A b x]

end ComponentSteps

end Matrix
