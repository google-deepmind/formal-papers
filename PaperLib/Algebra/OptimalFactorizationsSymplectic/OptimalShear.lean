module

public import PaperLib.Algebra.OptimalFactorizationsSymplectic.SymplecticShear
public import PaperLib.Algebra.OptimalFactorizationsSymplectic.TransvectionLength

import PaperLib.Algebra.OptimalFactorizationsSymplectic.ShearObstruction
import PaperLib.Algebra.OptimalFactorizationsSymplectic.SymmetricProduct
import TauCeti.LinearAlgebra.Matrix.Pivot
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Optimal Universal Symplectic Shear Factorizations over Fields

Over an arbitrary field `K` and a finite index type `l`, the short-word symplectic shear
obstructions from `PaperLib.Algebra.OptimalFactorizationsSymplectic.ShearObstruction` are
globally sharp:

- **Levi block-diagonal four-shear factorization**: every block-diagonal symplectic matrix
  `fromBlocks P 0 0 D ∈ symplecticGroup l K` admits both `lulu` and `ulul` four-shear
  decompositions obtained from a two-factor symmetric decomposition `D - 1 = S₁ * T₂`, and has
  exact shear word length `4` whenever `P ≠ 1`.
- **Upper-shear pivoting and the universal five-shear theorem**: left multiplication by a suitable
  upper symplectic shear `upperSymplecticShear X` renders the upper-left block invertible, yielding
  symplectic block Gaussian elimination and universal five-shear `ululu` and `lulul` factorizations
  for every `M ∈ symplecticGroup l K` (hence `symplecticShearLength M ≤ 5`).
- **Sharp optimal shear diameter across all dimensions and fields**: when `Unique l`, every
  `M ∈ symplecticGroup l K` has both `ulul` and `lulu` four-shear factorizations
  (`symplecticShearLength M ≤ 4`), and three shears suffice universally if and only if every unit
  `u : Kˣ` equals `1`; when `2 ≤ Fintype.card l`, there exists `M ∈ symplecticGroup l K` with
  `symplecticShearLength M = 5`; consequently, four shears suffice universally across
  `symplecticGroup l K` if and only if `Fintype.card l ≤ 1`.
- **Coordinate rank-one shear-to-transvection bridges**: symplectic transvections supported on one
  summand of `l ⊕ l` coincide with rank-one upper and lower symplectic shears.

## Main declarations

- `Matrix.symplecticTransvection_inl_eq_upperSymplecticShear`,
  `Matrix.symplecticTransvection_inr_eq_lowerSymplecticShear`: coordinate rank-one symplectic
  transvections rewritten as `Matrix.upperSymplecticShear` and `Matrix.lowerSymplecticShear`.
- `SymplecticGroup.lulu_fromBlocks_diagonal`,
  `SymplecticGroup.exists_lulu_fromBlocks_diagonal`,
  `SymplecticGroup.exists_ulul_fromBlocks_diagonal`,
  `SymplecticGroup.hasSymplecticShearFactorization_four_fromBlocks_diagonal`,
  `SymplecticGroup.symplecticShearLength_fromBlocks_diagonal_eq_four`: constructive and existential
  four-shear decompositions and exact word length `4` of nontrivial Levi block-diagonal elements.
- `SymplecticGroup.exists_isSymm_isUnit_toBlocks₁₁_add_mul`,
  `SymplecticGroup.exists_five_shear_ululu`, `SymplecticGroup.exists_five_shear_lulul`,
  `SymplecticGroup.hasSymplecticShearFactorization_five`,
  `SymplecticGroup.symplecticShearLength_le_five`: upper-shear pivoting to an invertible leading
  block and universal five-shear factorizations in both alternating parities.
- `SymplecticGroup.fromBlocks_scalar_mem_symplecticGroup`,
  `SymplecticGroup.exists_four_shear_ulul_of_unique`,
  `SymplecticGroup.exists_four_shear_lulu_of_unique`,
  `SymplecticGroup.hasSymplecticShearFactorization_four_of_unique`,
  `SymplecticGroup.symplecticShearLength_le_four_of_unique`,
  `SymplecticGroup.symplecticShearLength_fromBlocks_scalar_eq_four_of_unique`,
  `SymplecticGroup.forall_hasSymplecticShearFactorization_three_iff_of_unique`,
  `SymplecticGroup.exists_mem_symplecticShearLength_eq_five`,
  `SymplecticGroup.forall_hasSymplecticShearFactorization_four_iff`: sharp uniform shear diameter
  across `Unique l`, `2 ≤ Fintype.card l`, and arbitrary finite index types `l`.

## References

* Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong, *Reduced-order modeling of Hamiltonian
  dynamics based on symplectic neural networks*, arXiv:2508.11911 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace Matrix

section CommRing

variable {l R : Type*} [DecidableEq l] [Fintype l] [CommRing R]

/-- A symplectic transvection supported on the first summand `(u, 0)` with parameter `-c` equals
the rank-one upper symplectic shear `upperSymplecticShear (c • vecMulVec u u)`. -/
theorem symplecticTransvection_inl_eq_upperSymplecticShear (u : l → R) (c : R) :
    symplecticTransvection (Sum.elim u 0) (-c) = upperSymplecticShear (c • vecMulVec u u) := by
  rw [symplecticTransvection_inl, upperSymplecticShear_def]

/-- A symplectic transvection supported on the second summand `(0, w)` with parameter `c` equals
the rank-one lower symplectic shear `lowerSymplecticShear (c • vecMulVec w w)`. -/
theorem symplecticTransvection_inr_eq_lowerSymplecticShear (w : l → R) (c : R) :
    symplecticTransvection (Sum.elim 0 w) c = lowerSymplecticShear (c • vecMulVec w w) := by
  rw [symplecticTransvection_inr, lowerSymplecticShear_def]

end CommRing

end Matrix

namespace SymplecticGroup

open Matrix

section CommRing

variable {l R : Type*} [DecidableEq l] [Fintype l] [CommRing R]

private lemma J_mul_mul_mul_neg_J (A B : Matrix (l ⊕ l) (l ⊕ l) R) :
    J l R * (A * B) * (-J l R) = (J l R * A * (-J l R)) * (J l R * B * (-J l R)) := by
  calc
    J l R * (A * B) * (-J l R) = J l R * A * ((-J l R) * J l R) * B * (-J l R) := by
      rw [neg_J_mul_J, mul_one]
      noncomm_ring
    _ = (J l R * A * (-J l R)) * (J l R * B * (-J l R)) := by noncomm_ring

private lemma neg_J_mem : -J l R ∈ symplecticGroup l R :=
  mem_iff.mpr (by rw [neg_J_mul_J, one_mul, transpose_neg, J_transpose, neg_neg])

/-- **Constructive Levi four-shear factorization**: for any block-diagonal symplectic matrix
`fromBlocks P 0 0 D ∈ symplecticGroup l R` and any two-factor symmetric decomposition
`D - 1 = S₁ * T₂`, the blocks `Y := -S₁ * P⁻¹` and `T₁ := -P * T₂` are symmetric and satisfy
`fromBlocks P 0 0 D = lowerSymplecticShear Y * upperSymplecticShear T₁ * lowerSymplecticShear S₁ *
upperSymplecticShear T₂`. -/
theorem lulu_fromBlocks_diagonal {P D S₁ T₂ : Matrix l l R}
    (hM : fromBlocks P 0 0 D ∈ symplecticGroup l R)
    (hS₁ : S₁.IsSymm) (hT₂ : T₂.IsSymm) (hD : D - 1 = S₁ * T₂) :
    (-S₁ * P⁻¹).IsSymm ∧ (-P * T₂).IsSymm ∧
      fromBlocks P 0 0 D =
        lowerSymplecticShear (-S₁ * P⁻¹) * upperSymplecticShear (-P * T₂) *
          lowerSymplecticShear S₁ * upperSymplecticShear T₂ := by
  have hPtD : Pᵀ * D = 1 := by simpa using (fromBlocks_mem_iff.mp hM).2.2
  have hDtP : Dᵀ * P = 1 := by simpa [transpose_mul] using congrArg transpose hPtD
  have hPDt : P * Dᵀ = 1 := mul_eq_one_comm.mp hDtP
  have hDPt : D * Pᵀ = 1 := mul_eq_one_comm.mp hPtD
  have hPinv_Dt : P⁻¹ = Dᵀ := inv_eq_right_inv hPDt
  have hPPinv : P * P⁻¹ = 1 := hPinv_Dt ▸ hPDt
  have hPinvP : P⁻¹ * P = 1 := hPinv_Dt ▸ hDtP
  have hDeq : D = 1 + S₁ * T₂ := by rw [← hD, add_sub_cancel]
  have hPinv_eq : P⁻¹ = 1 + T₂ * S₁ := by
    rw [hPinv_Dt, hDeq, transpose_add, transpose_one, transpose_mul, hT₂.eq, hS₁.eq]
  have hPinvT₂ : P⁻¹ * T₂ = T₂ * D := by
    rw [hPinv_eq, hDeq]
    noncomm_ring
  have hPT₂_comm : P * T₂ = T₂ * Pᵀ := by
    calc
      P * T₂ = P * (T₂ * D) * Pᵀ := by
        rw [mul_assoc P (T₂ * D) Pᵀ, mul_assoc T₂ D Pᵀ, hDPt, mul_one]
      _ = (P * P⁻¹) * T₂ * Pᵀ := by rw [← hPinvT₂, mul_assoc P P⁻¹ T₂]
      _ = T₂ * Pᵀ := by rw [hPPinv, one_mul]
  have hY : (-S₁ * P⁻¹).IsSymm := by
    rw [IsSymm, hPinv_eq]
    have hexp : -S₁ * (1 + T₂ * S₁) = -S₁ - S₁ * T₂ * S₁ := by noncomm_ring
    rw [hexp, transpose_sub, transpose_neg, transpose_mul, transpose_mul, hS₁.eq, hT₂.eq, mul_assoc]
  have hT₁ : (-P * T₂).IsSymm := by
    rw [IsSymm, neg_mul, transpose_neg, transpose_mul, hT₂.eq, ← hPT₂_comm]
  refine ⟨hY, hT₁, ?_⟩
  set Y := -S₁ * P⁻¹
  set T₁ := -P * T₂
  have hLU₁ :
      lowerSymplecticShear Y * upperSymplecticShear T₁ = fromBlocks 1 T₁ Y (Y * T₁ + 1) := by
    rw [lowerSymplecticShear_mul_eq_fromBlocks]
    simp
  have hLU₂ : lowerSymplecticShear S₁ * upperSymplecticShear T₂ = fromBlocks 1 T₂ S₁ D := by
    rw [lowerSymplecticShear_mul_eq_fromBlocks]
    simp [hDeq, add_comm]
  have h11 : 1 + T₁ * S₁ = P := by
    have hTS : T₂ * S₁ = P⁻¹ - 1 := by rw [hPinv_eq, add_sub_cancel_left]
    calc
      1 + T₁ * S₁ = 1 - P * (T₂ * S₁) := by simp [T₁, mul_assoc, sub_eq_add_neg]
      _ = 1 - P * (P⁻¹ - 1) := by rw [hTS]
      _ = 1 - (P * P⁻¹ - P) := by noncomm_ring
      _ = P := by rw [hPPinv]; noncomm_ring
  have h12 : T₂ + T₁ * D = 0 := by
    calc
      T₂ + T₁ * D = T₂ - P * (T₂ * D) := by simp [T₁, mul_assoc, sub_eq_add_neg]
      _ = T₂ - (P * P⁻¹) * T₂ := by rw [← hPinvT₂, mul_assoc P P⁻¹ T₂]
      _ = 0 := by rw [hPPinv, one_mul, sub_self]
  have h21 : Y + (Y * T₁ + 1) * S₁ = 0 := by
    calc
      Y + (Y * T₁ + 1) * S₁ = Y * (1 + T₁ * S₁) + S₁ := by noncomm_ring
      _ = -S₁ * (P⁻¹ * P) + S₁ := by simp [Y, h11, mul_assoc]
      _ = 0 := by rw [hPinvP, mul_one, neg_add_cancel]
  have h22 : Y * T₂ + (Y * T₁ + 1) * D = D := by
    calc
      Y * T₂ + (Y * T₁ + 1) * D = Y * (T₂ + T₁ * D) + D := by noncomm_ring
      _ = D := by rw [h12, mul_zero, zero_add]
  rw [mul_assoc (lowerSymplecticShear Y * upperSymplecticShear T₁), hLU₁, hLU₂, fromBlocks_multiply]
  simp [h11, h12, h21, h22]

/-- For every unit `u : Rˣ`, the scalar Levi block-diagonal matrix
`fromBlocks (Matrix.scalar l u) 0 0 (Matrix.scalar l u⁻¹)` belongs to `symplecticGroup l R`. -/
theorem fromBlocks_scalar_mem_symplecticGroup (u : Rˣ) :
    fromBlocks (Matrix.scalar l (u : R)) 0 0 (Matrix.scalar l ((u⁻¹ : Rˣ) : R)) ∈
      symplecticGroup l R := by
  refine SymplecticGroup.fromBlocks_diagonal_mem_iff.mpr ?_
  have htr : (Matrix.scalar l (u : R))ᵀ = Matrix.scalar l (u : R) := by simp [scalar_apply]
  rw [htr, ← map_mul, Units.mul_inv, map_one]

end CommRing

section Field

variable {l K : Type*} [DecidableEq l] [Fintype l] [Field K]

/-- Every block-diagonal symplectic matrix `fromBlocks P 0 0 D ∈ symplecticGroup l K` over a field
`K` factors as a four-shear `lulu` product with symmetric off-diagonal blocks. -/
theorem exists_lulu_fromBlocks_diagonal {P D : Matrix l l K}
    (hM : fromBlocks P 0 0 D ∈ symplecticGroup l K) :
    ∃ Y T₁ S₁ T₂ : Matrix l l K,
      Y.IsSymm ∧ T₁.IsSymm ∧ S₁.IsSymm ∧ T₂.IsSymm ∧
      fromBlocks P 0 0 D =
        lowerSymplecticShear Y * upperSymplecticShear T₁ *
          lowerSymplecticShear S₁ * upperSymplecticShear T₂ := by
  obtain ⟨S₁, T₂, hS₁, hT₂, hD⟩ := exists_isSymm_mul_isSymm (D - 1)
  obtain ⟨hY, hT₁, hfac⟩ := lulu_fromBlocks_diagonal hM hS₁ hT₂ hD
  exact ⟨-S₁ * P⁻¹, -P * T₂, S₁, T₂, hY, hT₁, hS₁, hT₂, hfac⟩

/-- Every block-diagonal symplectic matrix `fromBlocks P 0 0 D ∈ symplecticGroup l K` over a field
`K` factors as a four-shear `ulul` product with symmetric off-diagonal blocks. -/
theorem exists_ulul_fromBlocks_diagonal {P D : Matrix l l K}
    (hM : fromBlocks P 0 0 D ∈ symplecticGroup l K) :
    ∃ X₁ Y₁ X₂ Y₂ : Matrix l l K,
      X₁.IsSymm ∧ Y₁.IsSymm ∧ X₂.IsSymm ∧ Y₂.IsSymm ∧
      fromBlocks P 0 0 D =
        upperSymplecticShear X₁ * lowerSymplecticShear Y₁ *
          upperSymplecticShear X₂ * lowerSymplecticShear Y₂ := by
  have hPtD : Pᵀ * D = 1 := by simpa using (fromBlocks_mem_iff.mp hM).2.2
  have hDP : fromBlocks D 0 0 P ∈ symplecticGroup l K :=
    SymplecticGroup.fromBlocks_diagonal_mem_iff.mpr
      (by simpa [transpose_mul] using congrArg transpose hPtD)
  obtain ⟨Y, T₁, S₁, T₂, hY, hT₁, hS₁, hT₂, hfac⟩ := exists_lulu_fromBlocks_diagonal hDP
  refine ⟨-Y, -T₁, -S₁, -T₂, hY.neg, hT₁.neg, hS₁.neg, hT₂.neg, ?_⟩
  have hconj := congrArg (fun M ↦ J l K * M * (-J l K)) hfac
  have hlhs : J l K * fromBlocks D 0 0 P * (-J l K) = fromBlocks P 0 0 D := by
    simp [J, fromBlocks_multiply, fromBlocks_neg]
  rw [hlhs, J_mul_mul_mul_neg_J, J_mul_mul_mul_neg_J, J_mul_mul_mul_neg_J,
    J_mul_lowerSymplecticShear_mul_neg_J, J_mul_upperSymplecticShear_mul_neg_J,
    J_mul_lowerSymplecticShear_mul_neg_J, J_mul_upperSymplecticShear_mul_neg_J] at hconj
  exact hconj

/-- Every block-diagonal symplectic matrix `fromBlocks P 0 0 D ∈ symplecticGroup l K` over a field
`K` admits a symplectic shear factorization of length at most `4`. -/
theorem hasSymplecticShearFactorization_four_fromBlocks_diagonal {P D : Matrix l l K}
    (hM : fromBlocks P 0 0 D ∈ symplecticGroup l K) :
    HasSymplecticShearFactorization 4 (fromBlocks P 0 0 D) :=
  hasSymplecticShearFactorization_four_iff_exists.mpr (Or.inr (exists_lulu_fromBlocks_diagonal hM))

/-- Every nontrivial block-diagonal symplectic matrix `fromBlocks P 0 0 D ∈ symplecticGroup l K`
with `P ≠ 1` over a field `K` has exact symplectic shear length `4`. -/
theorem symplecticShearLength_fromBlocks_diagonal_eq_four {P D : Matrix l l K}
    (hM : fromBlocks P 0 0 D ∈ symplecticGroup l K) (hP : P ≠ 1) :
    symplecticShearLength (fromBlocks P 0 0 D) = 4 := by
  have h4 := hasSymplecticShearFactorization_four_fromBlocks_diagonal hM
  rw [symplecticShearLength_eq_iff ⟨4, h4⟩]
  exact ⟨h4, fun m hm hfm ↦
    not_hasSymplecticShearFactorization_three_fromBlocks_diagonal hP (hfm.mono (by omega))⟩

/-- **Symplectic upper-shear pivoting**: for every symplectic matrix `M ∈ symplecticGroup l K` over
a field `K`, there exists a symmetric matrix `X : Matrix l l K` such that the leading block
`M.toBlocks₁₁ + X * M.toBlocks₂₁` of `upperSymplecticShear X * M` is a unit. -/
theorem exists_isSymm_isUnit_toBlocks₁₁_add_mul {M : Matrix (l ⊕ l) (l ⊕ l) K}
    (hM : M ∈ symplecticGroup l K) :
    ∃ X : Matrix l l K, X.IsSymm ∧ IsUnit (M.toBlocks₁₁ + X * M.toBlocks₂₁) := by
  have hblocks := fromBlocks_mem_iff.mp (M.fromBlocks_toBlocks.symm ▸ hM)
  have hunit : IsUnit M := (isUnit_iff_isUnit_det M).mpr (symplectic_det hM)
  have hinj : Function.Injective M.mulVec := mulVec_injective_iff_isUnit.mpr hunit
  refine TauCeti.exists_isSymm_isUnit_add_mul_of_ker_inter_eq_bot_of_transpose_mul_comm
    (fun x hAx hCx ↦ ?_) hblocks.1
  have hMx : M *ᵥ Sum.elim x 0 = 0 := by
    conv_lhs => rw [← M.fromBlocks_toBlocks]
    simp [fromBlocks_mulVec, hAx, hCx]
  have h0 : Sum.elim x (0 : l → K) = 0 := hinj (hMx.trans (mulVec_zero M).symm)
  ext i
  simpa using congrFun h0 (Sum.inl i)

/-- **Universal five-shear `ululu` factorization**: every symplectic matrix
`M ∈ symplecticGroup l K` over a field `K` factors as a five-shear product
`upperSymplecticShear B₁ * lowerSymplecticShear C₁ * upperSymplecticShear B₂ *
lowerSymplecticShear C₂ * upperSymplecticShear B₃` with `B₁, C₁, B₂, C₂, B₃` symmetric. -/
theorem exists_five_shear_ululu {M : Matrix (l ⊕ l) (l ⊕ l) K}
    (hM : M ∈ symplecticGroup l K) :
    ∃ B₁ C₁ B₂ C₂ B₃ : Matrix l l K,
      B₁.IsSymm ∧ C₁.IsSymm ∧ B₂.IsSymm ∧ C₂.IsSymm ∧ B₃.IsSymm ∧
      M = upperSymplecticShear B₁ * lowerSymplecticShear C₁ *
        upperSymplecticShear B₂ * lowerSymplecticShear C₂ * upperSymplecticShear B₃ := by
  obtain ⟨X, hX, hPunit⟩ := exists_isSymm_isUnit_toBlocks₁₁_add_mul hM
  set M₁ := upperSymplecticShear X * M
  have hM₁ : M₁ ∈ symplecticGroup l K :=
    (symplecticGroup l K).mul_mem (upperSymplecticShear_mem_symplecticGroup_iff.mpr hX) hM
  have hM₁_11 : M₁.toBlocks₁₁ = M.toBlocks₁₁ + X * M.toBlocks₂₁ := by
    simp [M₁, upperSymplecticShear_mul_eq_fromBlocks]
  obtain ⟨u, hu⟩ := hM₁_11 ▸ hPunit
  set P := M₁.toBlocks₁₁
  set Pinv : Matrix l l K := ↑u⁻¹
  have hright : P * Pinv = 1 := by simp [P, Pinv, ← hu]
  have hleft : Pinv * P = 1 := by simp [P, Pinv, ← hu]
  set S := M₁.toBlocks₂₁ * Pinv
  set T := Pinv * M₁.toBlocks₁₂
  have hS : S.IsSymm := SymplecticGroup.isSymm_toBlocks₂₁_mul hM₁ hright
  have hT : T.IsSymm := SymplecticGroup.isSymm_mul_toBlocks₁₂ hM₁ hright
  have hD₂₂ : M₁.toBlocks₂₂ = M₁.toBlocks₂₁ * T + Pinvᵀ := by
    simpa [T, mul_assoc] using SymplecticGroup.toBlocks₂₂_eq_add_transpose hM₁ hright
  have hgauss : M₁ = lowerSymplecticShear S * fromBlocks P 0 0 Pinvᵀ * upperSymplecticShear T := by
    rw [lowerSymplecticShear_mul_eq_fromBlocks, mul_upperSymplecticShear_eq_fromBlocks]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, mul_zero, add_zero, zero_add]
    have hPT : P * T = M₁.toBlocks₁₂ := by
      rw [← mul_assoc P Pinv, hright, one_mul]
    have hSP : S * P = M₁.toBlocks₂₁ := by
      rw [mul_assoc M₁.toBlocks₂₁ Pinv P, hleft, mul_one]
    rw [hPT, hSP, ← hD₂₂]
    exact M₁.fromBlocks_toBlocks.symm
  have hLevi : fromBlocks P 0 0 Pinvᵀ ∈ symplecticGroup l K :=
    SymplecticGroup.fromBlocks_diagonal_mem_iff.mpr (by rw [← transpose_mul, hleft, transpose_one])
  obtain ⟨Y₁, X₁, Y₂, X₂, hY₁, hX₁, hY₂, hX₂, hLfac⟩ := exists_lulu_fromBlocks_diagonal hLevi
  refine ⟨-X, S + Y₁, X₁, Y₂, X₂ + T, hX.neg, hS.add hY₁, hX₁, hY₂, hX₂.add hT, ?_⟩
  have hM_eq : M = upperSymplecticShear (-X) * M₁ := by
    simp [M₁, ← mul_assoc]
  rw [hM_eq, hgauss, hLfac]
  calc
    upperSymplecticShear (-X) *
        (lowerSymplecticShear S *
          (lowerSymplecticShear Y₁ * upperSymplecticShear X₁ *
            lowerSymplecticShear Y₂ * upperSymplecticShear X₂) *
          upperSymplecticShear T) =
        upperSymplecticShear (-X) *
          (lowerSymplecticShear S * lowerSymplecticShear Y₁) *
          upperSymplecticShear X₁ * lowerSymplecticShear Y₂ *
          (upperSymplecticShear X₂ * upperSymplecticShear T) := by
      simp only [mul_assoc]
    _ = upperSymplecticShear (-X) * lowerSymplecticShear (S + Y₁) *
          upperSymplecticShear X₁ * lowerSymplecticShear Y₂ *
          upperSymplecticShear (X₂ + T) := by
      rw [lowerSymplecticShear_mul, upperSymplecticShear_mul]

/-- **Universal five-shear `lulul` factorization**: every symplectic matrix
`M ∈ symplecticGroup l K` over a field `K` factors as a five-shear product
`lowerSymplecticShear C₁ * upperSymplecticShear B₁ * lowerSymplecticShear C₂ *
upperSymplecticShear B₂ * lowerSymplecticShear C₃` with `C₁, B₁, C₂, B₂, C₃` symmetric. -/
theorem exists_five_shear_lulul {M : Matrix (l ⊕ l) (l ⊕ l) K}
    (hM : M ∈ symplecticGroup l K) :
    ∃ C₁ B₁ C₂ B₂ C₃ : Matrix l l K,
      C₁.IsSymm ∧ B₁.IsSymm ∧ C₂.IsSymm ∧ B₂.IsSymm ∧ C₃.IsSymm ∧
      M = lowerSymplecticShear C₁ * upperSymplecticShear B₁ *
        lowerSymplecticShear C₂ * upperSymplecticShear B₂ * lowerSymplecticShear C₃ := by
  have hM' : (-J l K) * M * J l K ∈ symplecticGroup l K :=
    (symplecticGroup l K).mul_mem ((symplecticGroup l K).mul_mem neg_J_mem hM) (J_mem l K)
  obtain ⟨B₁, C₁, B₂, C₂, B₃, hB₁, hC₁, hB₂, hC₂, hB₃, hfac⟩ := exists_five_shear_ululu hM'
  refine ⟨-B₁, -C₁, -B₂, -C₂, -B₃, hB₁.neg, hC₁.neg, hB₂.neg, hC₂.neg, hB₃.neg, ?_⟩
  have hconj := congrArg (fun N ↦ J l K * N * (-J l K)) hfac
  have hlhs : J l K * ((-J l K) * M * J l K) * (-J l K) = M := by
    calc
      J l K * ((-J l K) * M * J l K) * (-J l K) =
          (J l K * (-J l K)) * M * (J l K * (-J l K)) := by noncomm_ring
      _ = M := by rw [J_mul_neg_J, one_mul, mul_one]
  rw [hlhs, J_mul_mul_mul_neg_J, J_mul_mul_mul_neg_J, J_mul_mul_mul_neg_J, J_mul_mul_mul_neg_J,
    J_mul_upperSymplecticShear_mul_neg_J, J_mul_lowerSymplecticShear_mul_neg_J,
    J_mul_upperSymplecticShear_mul_neg_J, J_mul_lowerSymplecticShear_mul_neg_J,
    J_mul_upperSymplecticShear_mul_neg_J] at hconj
  exact hconj

/-- Every symplectic matrix `M ∈ symplecticGroup l K` over a field `K` admits a symplectic shear
factorization of length at most `5`. -/
theorem hasSymplecticShearFactorization_five {M : Matrix (l ⊕ l) (l ⊕ l) K}
    (hM : M ∈ symplecticGroup l K) :
    HasSymplecticShearFactorization 5 M :=
  hasSymplecticShearFactorization_five_iff_exists.mpr (Or.inl (exists_five_shear_ululu hM))

/-- Every symplectic matrix `M ∈ symplecticGroup l K` over a field `K` has minimal symplectic shear
word length at most `5`. -/
theorem symplecticShearLength_le_five {M : Matrix (l ⊕ l) (l ⊕ l) K}
    (hM : M ∈ symplecticGroup l K) :
    symplecticShearLength M ≤ 5 :=
  symplecticShearLength_le (hasSymplecticShearFactorization_five hM)

private lemma isUnit_of_ne_zero_of_unique [Unique l] {A : Matrix l l K} (hA : A ≠ 0) :
    IsUnit A := by
  have hentry : A default default ≠ 0 := by
    intro h0
    apply hA
    ext i j
    rw [Subsingleton.elim i default, Subsingleton.elim j default]
    exact h0
  rw [isUnit_iff_isUnit_det, det_unique]
  exact hentry.isUnit

/-- When `l` is a singleton index type (`Unique l`), every symplectic matrix
`M ∈ symplecticGroup l K` over a field `K` admits a four-shear `ulul` factorization. -/
theorem exists_four_shear_ulul_of_unique [Unique l] {M : Matrix (l ⊕ l) (l ⊕ l) K}
    (hM : M ∈ symplecticGroup l K) :
    ∃ B₁ C₁ B₂ C₂ : Matrix l l K,
      B₁.IsSymm ∧ C₁.IsSymm ∧ B₂.IsSymm ∧ C₂.IsSymm ∧
      M = upperSymplecticShear B₁ * lowerSymplecticShear C₁ *
        upperSymplecticShear B₂ * lowerSymplecticShear C₂ := by
  by_cases hC : M.toBlocks₂₁ = 0
  · set A := M.toBlocks₁₁
    set B := M.toBlocks₁₂
    set D := M.toBlocks₂₂
    have hMblocks : fromBlocks A B 0 D = M := by
      simpa [A, B, D, hC] using M.fromBlocks_toBlocks
    have hAtD : Aᵀ * D = 1 := by
      have h3 := (fromBlocks_mem_iff.mp (M.fromBlocks_toBlocks.symm ▸ hM)).2.2
      rwa [hC, transpose_zero, zero_mul, sub_zero] at h3
    have hAD : A * D = 1 := (isSymm_of_subsingleton A).eq ▸ hAtD
    have hM₀ : fromBlocks A 0 0 D ∈ symplecticGroup l K :=
      SymplecticGroup.fromBlocks_diagonal_mem_iff.mpr hAtD
    obtain ⟨X₁, Y₁, X₂, Y₂, hX₁, hY₁, hX₂, hY₂, hfac₀⟩ := exists_ulul_fromBlocks_diagonal hM₀
    refine ⟨B * A + X₁, Y₁, X₂, Y₂, isSymm_of_subsingleton _, hY₁, hX₂, hY₂, ?_⟩
    have hdecomp : M = upperSymplecticShear (B * A) * fromBlocks A 0 0 D := by
      rw [← hMblocks, upperSymplecticShear_mul_eq_fromBlocks]
      simp [mul_assoc, hAD]
    rw [hdecomp, hfac₀, ← upperSymplecticShear_mul]
    simp only [mul_assoc]
  · obtain ⟨B₁, C, B₂, hB₁, hCs, hB₂, hfac⟩ :=
      exists_ulu_of_isSymm_of_isUnit_toBlocks₂₁ hM (isSymm_of_subsingleton _)
        (isUnit_of_ne_zero_of_unique hC)
    exact ⟨B₁, C, B₂, 0, hB₁, hCs, hB₂, isSymm_zero,
      by rw [lowerSymplecticShear_zero, mul_one, hfac]⟩

/-- When `l` is a singleton index type (`Unique l`), every symplectic matrix
`M ∈ symplecticGroup l K` over a field `K` admits a four-shear `lulu` factorization. -/
theorem exists_four_shear_lulu_of_unique [Unique l] {M : Matrix (l ⊕ l) (l ⊕ l) K}
    (hM : M ∈ symplecticGroup l K) :
    ∃ C₁ B₁ C₂ B₂ : Matrix l l K,
      C₁.IsSymm ∧ B₁.IsSymm ∧ C₂.IsSymm ∧ B₂.IsSymm ∧
      M = lowerSymplecticShear C₁ * upperSymplecticShear B₁ *
        lowerSymplecticShear C₂ * upperSymplecticShear B₂ := by
  have hM' : (-J l K) * M * J l K ∈ symplecticGroup l K :=
    (symplecticGroup l K).mul_mem ((symplecticGroup l K).mul_mem neg_J_mem hM) (J_mem l K)
  obtain ⟨B₁, C₁, B₂, C₂, hB₁, hC₁, hB₂, hC₂, hfac⟩ := exists_four_shear_ulul_of_unique hM'
  refine ⟨-B₁, -C₁, -B₂, -C₂, hB₁.neg, hC₁.neg, hB₂.neg, hC₂.neg, ?_⟩
  have hconj := congrArg (fun N ↦ J l K * N * (-J l K)) hfac
  have hlhs : J l K * ((-J l K) * M * J l K) * (-J l K) = M := by
    calc
      J l K * ((-J l K) * M * J l K) * (-J l K) =
          (J l K * (-J l K)) * M * (J l K * (-J l K)) := by noncomm_ring
      _ = M := by rw [J_mul_neg_J, one_mul, mul_one]
  rw [hlhs, J_mul_mul_mul_neg_J, J_mul_mul_mul_neg_J, J_mul_mul_mul_neg_J,
    J_mul_upperSymplecticShear_mul_neg_J, J_mul_lowerSymplecticShear_mul_neg_J,
    J_mul_upperSymplecticShear_mul_neg_J, J_mul_lowerSymplecticShear_mul_neg_J] at hconj
  exact hconj

/-- When `l` is a singleton index type (`Unique l`), every symplectic matrix
`M ∈ symplecticGroup l K` over a field `K` admits a symplectic shear factorization of length at
most `4`. -/
theorem hasSymplecticShearFactorization_four_of_unique [Unique l] {M : Matrix (l ⊕ l) (l ⊕ l) K}
    (hM : M ∈ symplecticGroup l K) :
    HasSymplecticShearFactorization 4 M :=
  hasSymplecticShearFactorization_four_iff_exists.mpr
    (Or.inl (exists_four_shear_ulul_of_unique hM))

/-- When `l` is a singleton index type (`Unique l`), every symplectic matrix
`M ∈ symplecticGroup l K` over a field `K` has minimal symplectic shear word length at most `4`. -/
theorem symplecticShearLength_le_four_of_unique [Unique l] {M : Matrix (l ⊕ l) (l ⊕ l) K}
    (hM : M ∈ symplecticGroup l K) :
    symplecticShearLength M ≤ 4 :=
  symplecticShearLength_le (hasSymplecticShearFactorization_four_of_unique hM)

/-- When `l` is a singleton index type (`Unique l`) and `u : Kˣ` satisfies `u ≠ 1`, the scalar Levi
symplectic matrix `fromBlocks (Matrix.scalar l u) 0 0 (Matrix.scalar l u⁻¹)` has exact symplectic
shear word length `4`. -/
theorem symplecticShearLength_fromBlocks_scalar_eq_four_of_unique [Unique l] {u : Kˣ}
    (hu : u ≠ 1) :
    symplecticShearLength
      (fromBlocks (Matrix.scalar l (u : K)) 0 0 (Matrix.scalar l ((u⁻¹ : Kˣ) : K))) = 4 := by
  refine symplecticShearLength_fromBlocks_diagonal_eq_four
    (fromBlocks_scalar_mem_symplecticGroup u) fun h1 ↦ hu ?_
  ext
  simpa [scalar_apply] using congrFun (congrFun h1 default) default

/-- When `l` is a singleton index type (`Unique l`), every symplectic matrix
`M ∈ symplecticGroup l K` admits a three-shear factorization if and only if every unit `u : Kˣ`
equals `1`. -/
theorem forall_hasSymplecticShearFactorization_three_iff_of_unique [Unique l] :
    (∀ M ∈ symplecticGroup l K, HasSymplecticShearFactorization 3 M) ↔ ∀ u : Kˣ, u = 1 := by
  constructor
  · intro hall u
    by_contra hu
    have hlen := symplecticShearLength_le (hall _ (fromBlocks_scalar_mem_symplecticGroup u))
    rw [symplecticShearLength_fromBlocks_scalar_eq_four_of_unique hu] at hlen
    omega
  · intro hunits M hM
    by_cases hC : M.toBlocks₂₁ = 0
    · set A := M.toBlocks₁₁
      set B := M.toBlocks₁₂
      set D := M.toBlocks₂₂
      have hMblocks : fromBlocks A B 0 D = M := by
        simpa [A, B, D, hC] using M.fromBlocks_toBlocks
      have hAtD : Aᵀ * D = 1 := by
        have h3 := (fromBlocks_mem_iff.mp (M.fromBlocks_toBlocks.symm ▸ hM)).2.2
        rwa [hC, transpose_zero, zero_mul, sub_zero] at h3
      have hval : A default default * D default default = 1 := by
        simpa [Matrix.mul_apply, Fintype.sum_unique] using congrFun (congrFun hAtD default) default
      let u : Kˣ :=
        ⟨A default default, D default default, hval,
          mul_comm (A default default) (D default default) ▸ hval⟩
      have hu1 : A default default = 1 := congrArg Units.val (hunits u)
      have hD1 : D default default = 1 := by simpa [hu1] using hval
      have hA_eq : A = 1 := by
        ext i j
        rw [Subsingleton.elim i default, Subsingleton.elim j default]
        simpa using hu1
      have hD_eq : D = 1 := by
        ext i j
        rw [Subsingleton.elim i default, Subsingleton.elim j default]
        simpa using hD1
      have hM_eq : M = upperSymplecticShear B := by
        rw [← hMblocks, hA_eq, hD_eq, upperSymplecticShear_def]
      rw [hM_eq]
      exact (HasSymplecticShearFactorization.of_isSymplecticShear
        (IsSymplecticShear.upper (isSymm_of_subsingleton B))).mono (by decide)
    · exact hasSymplecticShearFactorization_three_iff_exists.mpr
        (Or.inl (exists_ulu_of_isSymm_of_isUnit_toBlocks₂₁ hM (isSymm_of_subsingleton _)
          (isUnit_of_ne_zero_of_unique hC)))

/-- Whenever `2 ≤ Fintype.card l` over a field `K`, there exists a symplectic matrix
`M ∈ symplecticGroup l K` whose minimal symplectic shear word length is `5`. -/
theorem exists_mem_symplecticShearLength_eq_five (hl : 2 ≤ Fintype.card l) :
    ∃ M ∈ symplecticGroup l K, symplecticShearLength M = 5 := by
  obtain ⟨M, hM, hnot4⟩ :=
    exists_mem_not_hasSymplecticShearFactorization_four_of_two_le_card (R := K) hl
  have h5 := hasSymplecticShearFactorization_five hM
  refine ⟨M, hM, (symplecticShearLength_eq_iff ⟨5, h5⟩).mpr ⟨h5, fun m hm hfm ↦ ?_⟩⟩
  exact hnot4 (hfm.mono (by omega))

/-- Across all finite index types `l` and fields `K`, every symplectic matrix
`M ∈ symplecticGroup l K` admits a four-shear factorization if and only if
`Fintype.card l ≤ 1`. -/
theorem forall_hasSymplecticShearFactorization_four_iff :
    (∀ M ∈ symplecticGroup l K, HasSymplecticShearFactorization 4 M) ↔ Fintype.card l ≤ 1 := by
  constructor
  · intro hall
    by_contra! hlt
    obtain ⟨M, hM, hnot4⟩ :=
      exists_mem_not_hasSymplecticShearFactorization_four_of_two_le_card (R := K) hlt
    exact hnot4 (hall M hM)
  · intro hle M hM
    have _ : Subsingleton l := Fintype.card_le_one_iff_subsingleton.mp hle
    by_cases hne : Nonempty l
    · obtain ⟨i⟩ := hne
      let _ : Unique l := { default := i, uniq := fun x ↦ Subsingleton.elim x i }
      exact hasSymplecticShearFactorization_four_of_unique hM
    · have _ : IsEmpty l := not_nonempty_iff.mp hne
      have hM1 : M = 1 := Subsingleton.elim M 1
      exact hM1 ▸ HasSymplecticShearFactorization.one 4

end Field

end SymplecticGroup

end
