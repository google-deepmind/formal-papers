module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
public import PaperLib.Statistics.HighDimensional.MatrixRIP
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Balanced Procrustes Alignment and Rank-Constrained PGD Contraction

Symmetric and asymmetric balanced Procrustes factor alignment bounds (Tu et al., 2016),
rank-`r` balanced thin-SVD factor extraction, and rank-constrained projected gradient descent
(PGD) Frobenius contraction under the Restricted Isometry Property (RIP) inside
`namespace Matrix`.

## Main declarations

* `Matrix.balancedFactors`, `Matrix.balancedFactors_def`,
  `Matrix.balancedFactors_mul_transpose_eq_of_rank_le`,
  `Matrix.frobenius_norm_sub_balancedFactors_le_of_rank_le`: rank-`r` balanced thin-SVD
  factor extraction `(U_r Σ_r^{1/2}, V_r Σ_r^{1/2})`, exact reconstruction when `M.rank ≤ r`,
  and Eckart–Young–Mirsky Frobenius optimality among matrices of rank at most `r`.
* `Matrix.symmetric_procrustes_factor_sq_le`: Tu et al. symmetric Procrustes alignment bound
  `‖X * Q - Xstar‖ ^ 2 ≤ (2 / σ_{r-1}(Xstar) ^ 2) * ‖X * Xᵀ - Xstar * Xstarᵀ‖ ^ 2`.
* `Matrix.balanced_procrustes_factor_sq_le`, `Matrix.balanced_procrustes_factor_le`:
  asymmetric balanced Procrustes alignment bounds
  `‖X * R - Xstar‖ ^ 2 + ‖Y * R - Ystar‖ ^ 2 ≤ (8 / σmin) * ‖M - Mstar‖ ^ 2` and its
  square-root form via symmetric Jordan–Wielandt block dilation.
* `Matrix.pgd_rip_frobenius_contraction`, `Matrix.pgd_rip_truncatedSVD_contraction`,
  `Matrix.pgd_rip_balancedFactors_contraction`: rank-`r` PGD Frobenius contraction under `4r`-RIP.
* `Matrix.exists_balanced_procrustes_fin_two_witness`,
  `Matrix.not_balanced_procrustes_without_rank_bound_fin_two`: non-vacuity and sharpness
  witnesses on `Fin 2`.

## References

* Cong Ma, Yuanxin Li, Yuejie Chi, *Beyond Procrustes: Balancing-Free Gradient Descent for
  Asymmetric Low-Rank Matrix Sensing*, arXiv:2101.05113 (2021) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Matrix

/-! ### 1. Balanced Thin-SVD Rank-`r` Factor Extraction -/

section BalancedFactors

/-- Rank-`r` balanced thin-SVD factor extraction `(U_r * diag(√s_r), V_r * diag(√s_r))` of
`M : Matrix (Fin n₁) (Fin n₂) ℝ` from `Matrix.canonicalThinSVD M`, given `r ≤ n₁` and `r ≤ n₂`. -/
noncomputable def balancedFactors {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ :=
  let D := canonicalThinSVD M
  let ι : Fin r → Fin (min n₁ n₂) := Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩)
  (D.U.submatrix id ι * diagonal (Real.sqrt ∘ D.s ∘ ι),
   D.V.submatrix id ι * diagonal (Real.sqrt ∘ D.s ∘ ι))

/-- Definitional expansion of `Matrix.balancedFactors`. -/
theorem balancedFactors_def {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
    balancedFactors h₁ h₂ M =
      ((canonicalThinSVD M).U.submatrix id (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩)) *
        diagonal (Real.sqrt ∘ (canonicalThinSVD M).s ∘
          Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩)),
       (canonicalThinSVD M).V.submatrix id (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩)) *
        diagonal (Real.sqrt ∘ (canonicalThinSVD M).s ∘
          Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩))) := by rfl

@[simp, grind =]
theorem balancedFactors_fst_apply {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) (i : Fin n₁) (k : Fin r) :
    (balancedFactors h₁ h₂ M).1 i k =
      (canonicalThinSVD M).U i (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k) *
        Real.sqrt ((canonicalThinSVD M).s (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k)) := by
  simp [balancedFactors_def, Matrix.mul_diagonal]

@[simp, grind =]
theorem balancedFactors_snd_apply {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) (j : Fin n₂) (k : Fin r) :
    (balancedFactors h₁ h₂ M).2 j k =
      (canonicalThinSVD M).V j (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k) *
        Real.sqrt ((canonicalThinSVD M).s (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k)) := by
  simp [balancedFactors_def, Matrix.mul_diagonal]

/-- Rank-one outer-product sum representation of the product `(X * Yᵀ)` for
`(X, Y) = balancedFactors h₁ h₂ M`. -/
theorem balancedFactors_mul_transpose_eq_sum {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
    (balancedFactors h₁ h₂ M).1 * (balancedFactors h₁ h₂ M).2ᵀ =
      ∑ k : Fin r,
        (canonicalThinSVD M).s (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k) •
          vecMulVec
            (fun i ↦ (canonicalThinSVD M).U i (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k))
            (fun j ↦ (canonicalThinSVD M).V j (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k)) := by
  have hD := isOrderedThinSVD_canonicalThinSVD M
  ext i j
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply, balancedFactors_fst_apply, balancedFactors_snd_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have hs : 0 ≤ (canonicalThinSVD M).s (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k) :=
    hD.1.2.2.1 _
  calc
    ((canonicalThinSVD M).U i (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k) *
        Real.sqrt ((canonicalThinSVD M).s (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k))) *
      ((canonicalThinSVD M).V j (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k) *
        Real.sqrt ((canonicalThinSVD M).s (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k)))
      = (Real.sqrt ((canonicalThinSVD M).s (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k)) *
          Real.sqrt ((canonicalThinSVD M).s (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k))) *
          ((canonicalThinSVD M).U i (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k) *
            (canonicalThinSVD M).V j (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k)) := by ring
    _ = (canonicalThinSVD M).s (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k) *
          ((canonicalThinSVD M).U i (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k) *
            (canonicalThinSVD M).V j (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k)) := by
        rw [Real.mul_self_sqrt hs]

/-- The product `(balancedFactors h₁ h₂ M).1 * (balancedFactors h₁ h₂ M).2ᵀ` has rank at most
`r`. -/
theorem balancedFactors_rank_le {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
    ((balancedFactors h₁ h₂ M).1 * (balancedFactors h₁ h₂ M).2ᵀ).rank ≤ r :=
  (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans (by simp))

/-- Exact reconstruction: when `M.rank ≤ r`, `(balancedFactors h₁ h₂ M).1 *
(balancedFactors h₁ h₂ M).2ᵀ = M`. -/
theorem balancedFactors_mul_transpose_eq_of_rank_le {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    {M : Matrix (Fin n₁) (Fin n₂) ℝ} (hM : M.rank ≤ r) :
    (balancedFactors h₁ h₂ M).1 * (balancedFactors h₁ h₂ M).2ᵀ = M := by
  have hD := isOrderedThinSVD_canonicalThinSVD M
  let ι : Fin r → Fin (min n₁ n₂) := Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩)
  rw [balancedFactors_mul_transpose_eq_sum]
  conv_rhs => rw [hD.1.eq_sum_smul_vecMulVec]
  let S : Finset (Fin (min n₁ n₂)) := Finset.univ.filter fun m : Fin (min n₁ n₂) ↦ (m : ℕ) < r
  have hzero : ∀ m : Fin (min n₁ n₂), m ∉ S →
      (canonicalThinSVD M).s m •
        vecMulVec (fun i ↦ (canonicalThinSVD M).U i m)
          (fun j ↦ (canonicalThinSVD M).V j m) = 0 := by
    intro m hm
    have hm_ge : r ≤ (m : ℕ) := by simpa [S] using hm
    have hs_zero : (canonicalThinSVD M).s m = 0 := by
      have hnot : ¬ (0 < (canonicalThinSVD M).s m) := by
        rw [hD.singularValues_pos_iff_lt_rank]
        omega
      exact le_antisymm (not_lt.mp hnot) (hD.1.2.2.1 m)
    simp [hs_zero]
  conv_rhs =>
    rw [← Finset.sum_subset (Finset.subset_univ S) fun m _ hm ↦ hzero m hm]
  refine Finset.sum_bij (fun k _ ↦ ι k)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
    (fun m hm ↦ ⟨⟨m.val, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma inner_vecMulVec_compactSVD {n₁ n₂ r : ℕ} {D : CompactSVD n₁ n₂ r}
    {M : Matrix (Fin n₁) (Fin n₂) ℝ} (hD : D.IsCompactSVD M) (k₁ k₂ : Fin r) :
    ⟪vecMulVec (fun i ↦ D.U i k₁) (fun j ↦ D.V j k₁),
      vecMulVec (fun i ↦ D.U i k₂) (fun j ↦ D.V j k₂)⟫_ℝ =
      if k₁ = k₂ then 1 else 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  have hsum :
      (∑ i : Fin n₁, ∑ j : Fin n₂,
        vecMulVec (fun i ↦ D.U i k₁) (fun j ↦ D.V j k₁) i j *
          vecMulVec (fun i ↦ D.U i k₂) (fun j ↦ D.V j k₂) i j) =
      (dotProduct (fun i ↦ D.U i k₁) (fun i ↦ D.U i k₂)) *
        (dotProduct (fun j ↦ D.V j k₁) (fun j ↦ D.V j k₂)) := by
    simp only [Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, hD.dotProduct_col_U k₁ k₂, hD.dotProduct_col_V k₁ k₂]
  split_ifs <;> norm_num

/-- The Frobenius approximation error of `balancedFactors h₁ h₂ M` equals that of
`M.truncatedSVD r`. -/
theorem frobenius_norm_sub_balancedFactors_eq_truncatedSVD {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁)
    (h₂ : r ≤ n₂) (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
    ‖M - (balancedFactors h₁ h₂ M).1 * (balancedFactors h₁ h₂ M).2ᵀ‖ =
      ‖M - M.truncatedSVD r‖ := by
  have hD := isOrderedThinSVD_canonicalThinSVD M
  let ι : Fin r → Fin (min n₁ n₂) := Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩)
  let E : Fin (min n₁ n₂) → Matrix (Fin n₁) (Fin n₂) ℝ := fun m ↦
    vecMulVec (fun i ↦ (canonicalThinSVD M).U i m) (fun j ↦ (canonicalThinSVD M).V j m)
  let S : Finset (Fin (min n₁ n₂)) := Finset.univ.filter fun m : Fin (min n₁ n₂) ↦ (m : ℕ) < r
  let T : Finset (Fin (min n₁ n₂)) := Finset.univ.filter fun m : Fin (min n₁ n₂) ↦ r ≤ (m : ℕ)
  have hsplit : M - (balancedFactors h₁ h₂ M).1 * (balancedFactors h₁ h₂ M).2ᵀ =
      ∑ m ∈ T, (canonicalThinSVD M).s m • E m := by
    rw [balancedFactors_mul_transpose_eq_sum]
    conv_lhs => arg 1; rw [hD.1.eq_sum_smul_vecMulVec]
    have hhead : ∑ k : Fin r, (canonicalThinSVD M).s (ι k) • E (ι k) =
        ∑ m ∈ S, (canonicalThinSVD M).s m • E m := by
      refine Finset.sum_bij (fun k _ ↦ ι k)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
        (fun m hm ↦ ⟨⟨m.val, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    change (∑ m : Fin (min n₁ n₂), (canonicalThinSVD M).s m • E m) -
        ∑ k : Fin r, (canonicalThinSVD M).s (ι k) • E (ι k) = _
    rw [hhead]
    have hpart : (∑ m : Fin (min n₁ n₂), (canonicalThinSVD M).s m • E m) =
        (∑ m ∈ S, (canonicalThinSVD M).s m • E m) +
          ∑ m ∈ T, (canonicalThinSVD M).s m • E m := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun m : Fin (min n₁ n₂) ↦ (m : ℕ) < r)]
      congr 1
      refine Finset.sum_congr (by ext m; simp [T]) fun _ _ ↦ rfl
    rw [hpart, add_sub_cancel_left]
  have hsq1 : ‖M - (balancedFactors h₁ h₂ M).1 * (balancedFactors h₁ h₂ M).2ᵀ‖ ^ 2 =
      ∑ m ∈ T, (canonicalThinSVD M).s m ^ 2 := by
    rw [hsplit, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem m₁ hm₁]
    · rw [Matrix.frobenius_inner_smul_left, real_inner_comm, Matrix.frobenius_inner_smul_left,
        starRingEnd_apply, star_trivial, inner_vecMulVec_compactSVD hD.1 m₁ m₁,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, ← sq]
    · intro m₂ _ hm₂
      rw [Matrix.frobenius_inner_smul_left, real_inner_comm, Matrix.frobenius_inner_smul_left,
        inner_vecMulVec_compactSVD hD.1 m₂ m₁,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm₂), mul_zero, mul_zero]
  have hsq2 : ‖M - M.truncatedSVD r‖ ^ 2 = ∑ m ∈ T, (canonicalThinSVD M).s m ^ 2 := by
    rw [PaperLib.Matrix.frobenius_norm_sub_truncatedSVD,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    symm
    refine Finset.sum_bij (fun m _ ↦ Fin.cast (by simp [min_comm]) m)
      (fun m hm ↦ by simpa [T] using hm)
      (fun m₁ _ m₂ _ h ↦ by simpa [Fin.ext_iff] using h)
      (fun j hj ↦ ⟨Fin.cast (by simp [min_comm]) j, by simpa [T] using hj, Fin.ext rfl⟩)
      (fun m _ ↦ by
        rw [hD.singularValues_eq m]
        rfl)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq1.trans hsq2.symm)

/-- **Eckart–Young–Mirsky Frobenius optimality of `balancedFactors`**: for every `B` with
`B.rank ≤ r`, `‖M - (balancedFactors h₁ h₂ M).1 * (balancedFactors h₁ h₂ M).2ᵀ‖ ≤ ‖M - B‖`. -/
theorem frobenius_norm_sub_balancedFactors_le_of_rank_le {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁)
    (h₂ : r ≤ n₂) (M : Matrix (Fin n₁) (Fin n₂) ℝ) {B : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hB : B.rank ≤ r) :
    ‖M - (balancedFactors h₁ h₂ M).1 * (balancedFactors h₁ h₂ M).2ᵀ‖ ≤ ‖M - B‖ := by
  rw [frobenius_norm_sub_balancedFactors_eq_truncatedSVD]
  exact PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le M hB

end BalancedFactors

/-! ### 2. Symmetric Procrustes Factor Alignment Bound -/

section SymmetricProcrustes

private lemma frobenius_norm_sq_eq_sum_sq {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) : ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

private lemma frobenius_norm_sq_split_left {n p r s : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} {Uperp : Matrix (Fin n) (Fin s) ℝ}
    (hsum : U * Uᵀ + Uperp * Uperpᵀ = 1) (M : Matrix (Fin n) (Fin p) ℝ) :
    ‖M‖ ^ 2 = ‖Uᵀ * M‖ ^ 2 + ‖Uperpᵀ * M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self]
  calc
    (Mᵀ * M).trace = (Mᵀ * (U * Uᵀ + Uperp * Uperpᵀ) * M).trace := by
      rw [hsum, Matrix.mul_one]
    _ = ((Uᵀ * M)ᵀ * (Uᵀ * M) + (Uperpᵀ * M)ᵀ * (Uperpᵀ * M)).trace := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = ((Uᵀ * M)ᵀ * (Uᵀ * M)).trace + ((Uperpᵀ * M)ᵀ * (Uperpᵀ * M)).trace :=
      Matrix.trace_add _ _

private lemma frobenius_norm_sq_split_right {q n r s : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} {Uperp : Matrix (Fin n) (Fin s) ℝ}
    (hsum : U * Uᵀ + Uperp * Uperpᵀ = 1) (N : Matrix (Fin q) (Fin n) ℝ) :
    ‖N‖ ^ 2 = ‖N * U‖ ^ 2 + ‖N * Uperp‖ ^ 2 := by
  simpa only [← Matrix.transpose_mul, Matrix.frobenius_norm_transpose] using
    frobenius_norm_sq_split_left hsum Nᵀ

private lemma symmetric_procrustes_factor_sq_le_of_isOrthonormalCols {n r : ℕ}
    (X : Matrix (Fin n) (Fin r) ℝ) {Ustar : Matrix (Fin n) (Fin r) ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (d : Fin r → ℝ) {σmin : ℝ} (hσ_pos : 0 < σmin)
    (hd : ∀ j : Fin r, σmin ≤ d j) :
    ∃ Q : Matrix.orthogonalGroup (Fin r) ℝ,
      ‖X * (Q : Matrix (Fin r) (Fin r) ℝ) - Ustar * diagonal d‖ ^ 2 ≤
        (2 : ℝ) / σmin ^ 2 *
          ‖X * Xᵀ - (Ustar * diagonal d) * (Ustar * diagonal d)ᵀ‖ ^ 2 := by
  obtain ⟨Uperp, hUperp, hUorth, hsum⟩ := exists_isOrthonormalCols_compl hUstar
  have hUorthT : Uperpᵀ * Ustar = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hUorth
  have hUstar_gram : Ustarᵀ * Ustar = 1 := isOrthonormalCols_iff.mp hUstar
  have hUperp_gram : Uperpᵀ * Uperp = 1 := isOrthonormalCols_iff.mp hUperp
  let Dstar : Matrix (Fin r) (Fin r) ℝ := diagonal d
  let Xstar : Matrix (Fin n) (Fin r) ℝ := Ustar * Dstar
  let A : Matrix (Fin r) (Fin r) ℝ := Ustarᵀ * X
  let B : Matrix (Fin (n - r)) (Fin r) ℝ := Uperpᵀ * X
  obtain ⟨UA, VA, σA, hUA, hVA, hσA, hA_eq⟩ := exists_real_svd A
  have hUAt : UA * UAᵀ = 1 := mul_eq_one_comm.mp hUA
  have hVAt : VA * VAᵀ = 1 := mul_eq_one_comm.mp hVA
  have hUAt_orth : UAᵀ.IsOrthonormalCols := isOrthonormalCols_iff.mpr (by simpa using hUAt)
  have hVAt_orth : VAᵀ.IsOrthonormalCols := isOrthonormalCols_iff.mpr (by simpa using hVAt)
  let Qmat : Matrix (Fin r) (Fin r) ℝ := VA * UAᵀ
  have hQ_mem : Qmat ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    calc
      Qmatᵀ * Qmat = UA * (VAᵀ * VA) * UAᵀ := by
        simp only [Qmat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = UA * UAᵀ := by rw [hVA, Matrix.mul_one]
      _ = 1 := hUAt
  have hQ_right : Qmatᵀ.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff, Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp ((Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ_mem)
  have hU_Xstar : Ustarᵀ * Xstar = Dstar := by
    rw [show Xstar = Ustar * Dstar from rfl, ← Matrix.mul_assoc, hUstar_gram, Matrix.one_mul]
  have hUp_Xstar : Uperpᵀ * Xstar = 0 := by
    rw [show Xstar = Ustar * Dstar from rfl, ← Matrix.mul_assoc, hUorthT, Matrix.zero_mul]
  have hXQ_split : ‖X * Qmat - Xstar‖ ^ 2 = ‖A * Qmat - Dstar‖ ^ 2 + ‖B‖ ^ 2 := by
    rw [frobenius_norm_sq_split_left hsum (X * Qmat - Xstar)]
    have h1 : Ustarᵀ * (X * Qmat - Xstar) = A * Qmat - Dstar := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hU_Xstar]
    have h2 : Uperpᵀ * (X * Qmat - Xstar) = B * Qmat := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hUp_Xstar, sub_zero]
    have hBQ : ‖B * Qmat‖ = ‖B‖ := by
      simpa only [Matrix.transpose_transpose] using hQ_right.frobenius_norm_mul_transpose_right B
    rw [h1, h2, hBQ]
  let E : Matrix (Fin n) (Fin n) ℝ := X * Xᵀ - Xstar * Xstarᵀ
  have hE_split :
      ‖E‖ ^ 2 = ‖A * Aᵀ - Dstar * Dstarᵀ‖ ^ 2 + 2 * ‖A * Bᵀ‖ ^ 2 + ‖B * Bᵀ‖ ^ 2 := by
    rw [frobenius_norm_sq_split_left hsum E,
      frobenius_norm_sq_split_right hsum (Ustarᵀ * E),
      frobenius_norm_sq_split_right hsum (Uperpᵀ * E)]
    have h11 : Ustarᵀ * E * Ustar = A * Aᵀ - Dstar * Dstarᵀ := by
      calc
        Ustarᵀ * E * Ustar = (Ustarᵀ * X) * (Xᵀ * Ustar) -
            (Ustarᵀ * Xstar) * (Xstarᵀ * Ustar) := by
          simp only [E, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = A * Aᵀ - Dstar * Dstarᵀ := by
          have hXt : Xᵀ * Ustar = Aᵀ := by simp [A, Matrix.transpose_mul]
          have hXst : Xstarᵀ * Ustar = Dstarᵀ := by
            simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
              congrArg Matrix.transpose hU_Xstar
          rw [hXt, hU_Xstar, hXst]
    have hXst : Xstarᵀ * Uperp = 0 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
        congrArg Matrix.transpose hUp_Xstar
    have h12 : Ustarᵀ * E * Uperp = A * Bᵀ := by
      simp only [E, A, B, Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc, hXst, Matrix.mul_zero, sub_zero]
    have h21 : Uperpᵀ * E * Ustar = (A * Bᵀ)ᵀ := by
      have hEt : Eᵀ = E := by simp [E, Matrix.transpose_mul]
      calc
        Uperpᵀ * E * Ustar = (Ustarᵀ * Eᵀ * Uperp)ᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (Ustarᵀ * E * Uperp)ᵀ := by rw [hEt]
        _ = (A * Bᵀ)ᵀ := by rw [h12]
    have h22 : Uperpᵀ * E * Uperp = B * Bᵀ := by
      simp only [E, B, Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc, hXst, Matrix.mul_zero, sub_zero]
    rw [h11, h12, h21, h22, Matrix.frobenius_norm_transpose]
    ring
  have hAQ : A * Qmat = UA * diagonal σA * UAᵀ := by
    calc
      A * Qmat = (UA * diagonal σA * VAᵀ) * (VA * UAᵀ) := by rw [hA_eq]
      _ = UA * diagonal σA * (VAᵀ * VA) * UAᵀ := by simp only [Matrix.mul_assoc]
      _ = UA * diagonal σA * UAᵀ := by rw [hVA, Matrix.mul_one]
  have hAAt : A * Aᵀ = UA * diagonal (fun i ↦ σA i ^ 2) * UAᵀ := by
    calc
      A * Aᵀ = (UA * diagonal σA * VAᵀ) * (VA * diagonal σA * UAᵀ) := by
        rw [hA_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose]
        simp only [Matrix.mul_assoc]
      _ = UA * diagonal σA * (VAᵀ * VA) * diagonal σA * UAᵀ := by simp only [Matrix.mul_assoc]
      _ = UA * (diagonal σA * diagonal σA) * UAᵀ := by
        rw [hVA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = UA * diagonal (fun i ↦ σA i ^ 2) * UAᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 3
        funext i
        exact (sq (σA i)).symm
  have hDDt : Dstar * Dstarᵀ = diagonal (fun j ↦ d j ^ 2) := by
    rw [show Dstar = diagonal d from rfl, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    exact (sq (d j)).symm
  have hH_norm : ‖A * Qmat - Dstar‖ ^ 2 =
      ∑ i : Fin r, ∑ j : Fin r, (σA i - d j) ^ 2 * UA j i ^ 2 := by
    rw [← hUAt_orth.frobenius_norm_mul_left_eq (A * Qmat - Dstar), frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hent : (UAᵀ * (A * Qmat - Dstar)) i j = (σA i - d j) * UA j i := by
      rw [Matrix.mul_sub, Matrix.sub_apply, hAQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUA,
        Matrix.one_mul, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
      ring
    rw [hent, mul_pow]
  have hAA_norm : ‖A * Aᵀ - Dstar * Dstarᵀ‖ ^ 2 =
      ∑ i : Fin r, ∑ j : Fin r, (σA i ^ 2 - d j ^ 2) ^ 2 * UA j i ^ 2 := by
    rw [← hUAt_orth.frobenius_norm_mul_left_eq (A * Aᵀ - Dstar * Dstarᵀ),
      frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hent : (UAᵀ * (A * Aᵀ - Dstar * Dstarᵀ)) i j = (σA i ^ 2 - d j ^ 2) * UA j i := by
      rw [Matrix.mul_sub, Matrix.sub_apply, hAAt, hDDt, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hUA, Matrix.one_mul, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
      ring
    rw [hent, mul_pow]
  have hH_le : σmin ^ 2 * ‖A * Qmat - Dstar‖ ^ 2 ≤ ‖A * Aᵀ - Dstar * Dstarᵀ‖ ^ 2 := by
    rw [hH_norm, hAA_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsum_ge : σmin ≤ σA i + d j := by linarith [hσA i, hd j]
    have hsq_sum : σmin ^ 2 ≤ (σA i + d j) ^ 2 :=
      pow_le_pow_left₀ hσ_pos.le hsum_ge 2
    have hdiff : σmin ^ 2 * (σA i - d j) ^ 2 ≤ (σA i ^ 2 - d j ^ 2) ^ 2 := by
      calc
        σmin ^ 2 * (σA i - d j) ^ 2 ≤ (σA i + d j) ^ 2 * (σA i - d j) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_sum (sq_nonneg _)
        _ = (σA i ^ 2 - d j ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (UA j i)]
  let R : Matrix (Fin r) (Fin (n - r)) ℝ := VAᵀ * Bᵀ
  let s : Fin r → ℝ := fun i ↦ ∑ l : Fin (n - r), R i l ^ 2
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB_sum : ‖B‖ ^ 2 = ∑ i : Fin r, s i := by
    rw [← Matrix.frobenius_norm_transpose B, ← hVAt_orth.frobenius_norm_mul_left_eq Bᵀ,
      frobenius_norm_sq_eq_sum_sq]
  have hABt_sum : ‖A * Bᵀ‖ ^ 2 = ∑ i : Fin r, σA i ^ 2 * s i := by
    rw [← hUAt_orth.frobenius_norm_mul_left_eq (A * Bᵀ), frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hent : (UAᵀ * (A * Bᵀ)) i l = σA i * R i l := by
      rw [hA_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUA, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.diagonal_mul]
    rw [hent, mul_pow]
  have hBBt_bound : ∑ i : Fin r, s i ^ 2 ≤ ‖B * Bᵀ‖ ^ 2 := by
    have hRRt : Rᵀ * R = B * Bᵀ := by
      calc
        Rᵀ * R = (B * VA) * (VAᵀ * Bᵀ) := by
          simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = B * (VA * VAᵀ) * Bᵀ := by simp only [Matrix.mul_assoc]
        _ = B * Bᵀ := by rw [hVAt, Matrix.mul_one]
    have hnorm_RRt : ‖R * Rᵀ‖ ^ 2 = ‖B * Bᵀ‖ ^ 2 := by
      rw [← hRRt, frobenius_norm_sq_eq_trace_transpose_mul_self,
        frobenius_norm_sq_eq_trace_transpose_mul_self]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc
        (R * Rᵀ * (R * Rᵀ)).trace = (R * (Rᵀ * R * Rᵀ)).trace := by simp only [Matrix.mul_assoc]
        _ = (Rᵀ * R * (Rᵀ * R)).trace := by
          rw [Matrix.trace_mul_comm R (Rᵀ * R * Rᵀ)]; simp only [Matrix.mul_assoc]
        _ = (Rᵀ * R * (Rᵀ * R)).trace := rfl
    rw [← hnorm_RRt, frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiag : (R * Rᵀ) i i = s i := by
      simp only [s, Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [← hdiag]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  let Ilow : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ σA i ^ 2 < σmin ^ 2 / 4
  let Ihigh : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ ¬ σA i ^ 2 < σmin ^ 2 / 4
  have hhigh_le : σmin ^ 2 * ∑ i ∈ Ihigh, s i ≤ 4 * ‖A * Bᵀ‖ ^ 2 := by
    rw [Finset.mul_sum, hABt_sum, Finset.mul_sum]
    calc
      ∑ i ∈ Ihigh, σmin ^ 2 * s i ≤ ∑ i ∈ Ihigh, 4 * (σA i ^ 2 * s i) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_ge : σmin ^ 2 / 4 ≤ σA i ^ 2 := not_lt.mp (Finset.mem_filter.mp hi).2
        have hmul : σmin ^ 2 ≤ 4 * σA i ^ 2 := by linarith
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hmul (hs_nonneg i)
      _ ≤ ∑ i : Fin r, 4 * (σA i ^ 2 * s i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
          mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hs_nonneg i))
  have hlow_card : (Ilow.card : ℝ) * (9 / 16 * σmin ^ 4) ≤ ‖A * Aᵀ - Dstar * Dstarᵀ‖ ^ 2 := by
    rw [hAA_norm]
    have hsub : ∑ i ∈ Ilow, ∑ j : Fin r, (σA i ^ 2 - d j ^ 2) ^ 2 * UA j i ^ 2 ≤
        ∑ i : Fin r, ∑ j : Fin r, (σA i ^ 2 - d j ^ 2) ^ 2 * UA j i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    refine le_trans ?_ hsub
    have hterm : ∀ i ∈ Ilow,
        (9 / 16 * σmin ^ 4) ≤ ∑ j : Fin r, (σA i ^ 2 - d j ^ 2) ^ 2 * UA j i ^ 2 := by
      intro i hi
      have hi_lt : σA i ^ 2 < σmin ^ 2 / 4 := (Finset.mem_filter.mp hi).2
      have hcol : ∑ j : Fin r, UA j i ^ 2 = 1 := by
        have hii := congrFun (congrFun hUA i) i
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using hii
      calc
        9 / 16 * σmin ^ 4 = ∑ j : Fin r, (9 / 16 * σmin ^ 4) * UA j i ^ 2 := by
          rw [← Finset.mul_sum, hcol, mul_one]
        _ ≤ ∑ j : Fin r, (σA i ^ 2 - d j ^ 2) ^ 2 * UA j i ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hdj : σmin ^ 2 ≤ d j ^ 2 := pow_le_pow_left₀ hσ_pos.le (hd j) 2
          have hgap : 3 / 4 * σmin ^ 2 ≤ d j ^ 2 - σA i ^ 2 := by linarith
          have hsq : 9 / 16 * σmin ^ 4 ≤ (σA i ^ 2 - d j ^ 2) ^ 2 := by
            have h1 : (3 / 4 * σmin ^ 2) ^ 2 ≤ (d j ^ 2 - σA i ^ 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hgap 2
            linarith
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    calc
      (Ilow.card : ℝ) * (9 / 16 * σmin ^ 4) = ∑ _i ∈ Ilow, (9 / 16 * σmin ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Ilow, ∑ j : Fin r, (σA i ^ 2 - d j ^ 2) ^ 2 * UA j i ^ 2 :=
        Finset.sum_le_sum hterm
  have hlow_sq : (∑ i ∈ Ilow, s i) ^ 2 ≤ (Ilow.card : ℝ) * ‖B * Bᵀ‖ ^ 2 := by
    calc
      (∑ i ∈ Ilow, s i) ^ 2 ≤ (Ilow.card : ℝ) * ∑ i ∈ Ilow, s i ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ (Ilow.card : ℝ) * ∑ i : Fin r, s i ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            sq_nonneg _)
          (Nat.cast_nonneg _)
      _ ≤ (Ilow.card : ℝ) * ‖B * Bᵀ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hBBt_bound (Nat.cast_nonneg _)
  have hlow_le :
      σmin ^ 2 * ∑ i ∈ Ilow, s i ≤ ‖A * Aᵀ - Dstar * Dstarᵀ‖ ^ 2 + 2 * ‖B * Bᵀ‖ ^ 2 := by
    have hT_nonneg : 0 ≤ ∑ i ∈ Ilow, s i := Finset.sum_nonneg fun i _ ↦ hs_nonneg i
    have hprod_sq : (σmin ^ 2 * ∑ i ∈ Ilow, s i) ^ 2 ≤
        (2 / 3 * (‖A * Aᵀ - Dstar * Dstarᵀ‖ ^ 2 + ‖B * Bᵀ‖ ^ 2)) ^ 2 := by
      have h1 : (σmin ^ 2 * ∑ i ∈ Ilow, s i) ^ 2 ≤
          ((Ilow.card : ℝ) * σmin ^ 4) * ‖B * Bᵀ‖ ^ 2 := by
        calc
          (σmin ^ 2 * ∑ i ∈ Ilow, s i) ^ 2 = σmin ^ 4 * (∑ i ∈ Ilow, s i) ^ 2 := by ring
          _ ≤ σmin ^ 4 * ((Ilow.card : ℝ) * ‖B * Bᵀ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hlow_sq (by positivity)
          _ = ((Ilow.card : ℝ) * σmin ^ 4) * ‖B * Bᵀ‖ ^ 2 := by ring
      have hcard_bound : (Ilow.card : ℝ) * σmin ^ 4 ≤
          16 / 9 * ‖A * Aᵀ - Dstar * Dstarᵀ‖ ^ 2 := by linarith
      have h2 : ((Ilow.card : ℝ) * σmin ^ 4) * ‖B * Bᵀ‖ ^ 2 ≤
          16 / 9 * ‖A * Aᵀ - Dstar * Dstarᵀ‖ ^ 2 * ‖B * Bᵀ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_bound (sq_nonneg _)
      have h3 : 16 / 9 * ‖A * Aᵀ - Dstar * Dstarᵀ‖ ^ 2 * ‖B * Bᵀ‖ ^ 2 ≤
          (2 / 3 * (‖A * Aᵀ - Dstar * Dstarᵀ‖ ^ 2 + ‖B * Bᵀ‖ ^ 2)) ^ 2 := by
        nlinarith [sq_nonneg (‖A * Aᵀ - Dstar * Dstarᵀ‖ ^ 2 - ‖B * Bᵀ‖ ^ 2)]
      exact h1.trans (h2.trans h3)
    have hlin := (sq_le_sq₀ (mul_nonneg (sq_nonneg _) hT_nonneg) (by positivity)).mp hprod_sq
    nlinarith [sq_nonneg ‖A * Aᵀ - Dstar * Dstarᵀ‖, sq_nonneg ‖B * Bᵀ‖]
  have hB_le : σmin ^ 2 * ‖B‖ ^ 2 ≤
      ‖A * Aᵀ - Dstar * Dstarᵀ‖ ^ 2 + 4 * ‖A * Bᵀ‖ ^ 2 + 2 * ‖B * Bᵀ‖ ^ 2 := by
    have hpart : (∑ i : Fin r, s i) = (∑ i ∈ Ilow, s i) + ∑ i ∈ Ihigh, s i :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin r ↦ σA i ^ 2 < σmin ^ 2 / 4) s).symm
    rw [hB_sum, hpart, mul_add]
    linarith
  have htotal : σmin ^ 2 * ‖X * Qmat - Xstar‖ ^ 2 ≤ 2 * ‖E‖ ^ 2 := by
    rw [hXQ_split, hE_split, mul_add]
    linarith
  refine ⟨⟨Qmat, hQ_mem⟩, ?_⟩
  change ‖X * Qmat - Xstar‖ ^ 2 ≤ (2 : ℝ) / σmin ^ 2 * ‖E‖ ^ 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hσ_pos)]
  linarith

/-- **Symmetric Procrustes factor alignment bound** (Tu et al., 2016): if `1 ≤ r` and
`0 < Xstar.singularValue (r - 1)`, there exists an orthogonal matrix `Q` of size `r × r` such
that
`‖X * Q - Xstar‖ ^ 2 ≤ (2 / Xstar.singularValue (r - 1) ^ 2) * ‖X * Xᵀ - Xstar * Xstarᵀ‖ ^ 2`. -/
theorem symmetric_procrustes_factor_sq_le {n r : ℕ} (hr : 1 ≤ r)
    (X Xstar : Matrix (Fin n) (Fin r) ℝ) (hσ : 0 < Xstar.singularValue (r - 1)) :
    ∃ Q : Matrix.orthogonalGroup (Fin r) ℝ,
      ‖X * (Q : Matrix (Fin r) (Fin r) ℝ) - Xstar‖ ^ 2 ≤
        (2 : ℝ) / Xstar.singularValue (r - 1) ^ 2 * ‖X * Xᵀ - Xstar * Xstarᵀ‖ ^ 2 := by
  have hr_lt_rank : r - 1 < Xstar.rank := (singularValue_pos_iff Xstar (r - 1)).mp hσ
  have hr_le_n : r ≤ n := by
    have hrank_n : Xstar.rank ≤ n := by
      simpa only [Fintype.card_fin] using Xstar.rank_le_card_height
    omega
  let D0 := canonicalThinSVD Xstar
  have hD0 := isOrderedThinSVD_canonicalThinSVD Xstar
  have hmin : min n r = r := min_eq_right hr_le_n
  let D : CompactSVD n r r := D0.castRank hmin
  have hD : D.IsCompactSVD Xstar := hD0.1.castRank hmin
  have hDV_mem : D.V ∈ Matrix.orthogonalGroup (Fin r) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mpr (isOrthonormalCols_iff.mp hD.2.1)
  have hDV_right : D.V * D.Vᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hDV_mem
  have hd_ge : ∀ j : Fin r, Xstar.singularValue (r - 1) ≤ D.s j := by
    intro j
    let j0 : Fin (min n r) := Fin.cast hmin.symm j
    have hds : D.s j = Xstar.singularValue j := by
      change D0.s j0 = Xstar.singularValue j
      rw [hD0.singularValues_eq j0, singularValue_def]
      rfl
    rw [hds]
    exact Xstar.singularValue_antitone (by omega)
  obtain ⟨Q', hQ'⟩ :=
    symmetric_procrustes_factor_sq_le_of_isOrthonormalCols (X * D.V) hD.1 D.s hσ hd_ge
  let Qmat : Matrix (Fin r) (Fin r) ℝ := D.V * (Q' : Matrix (Fin r) (Fin r) ℝ) * D.Vᵀ
  have hQ'_mem : (Q' : Matrix (Fin r) (Fin r) ℝ) ∈ Matrix.orthogonalGroup (Fin r) ℝ := Q'.property
  have hQ_mem : Qmat ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    have hQ'_gram : (Q' : Matrix (Fin r) (Fin r) ℝ)ᵀ * (Q' : Matrix (Fin r) (Fin r) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ'_mem
    have hDV_gram : D.Vᵀ * D.V = 1 := isOrthonormalCols_iff.mp hD.2.1
    calc
      Qmatᵀ * Qmat = D.V * (Q' : Matrix (Fin r) (Fin r) ℝ)ᵀ * (D.Vᵀ * D.V) *
          (Q' : Matrix (Fin r) (Fin r) ℝ) * D.Vᵀ := by
        simp only [Qmat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = D.V * ((Q' : Matrix (Fin r) (Fin r) ℝ)ᵀ * (Q' : Matrix (Fin r) (Fin r) ℝ)) * D.Vᵀ := by
        rw [hDV_gram, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * D.Vᵀ := by rw [hQ'_gram, Matrix.mul_one]
      _ = 1 := hDV_right
  refine ⟨⟨Qmat, hQ_mem⟩, ?_⟩
  have hLHS : ‖X * Qmat - Xstar‖ =
      ‖(X * D.V) * (Q' : Matrix (Fin r) (Fin r) ℝ) - D.U * diagonal D.s‖ := by
    have hfac : X * Qmat - Xstar =
        ((X * D.V) * (Q' : Matrix (Fin r) (Fin r) ℝ) - D.U * diagonal D.s) * D.Vᵀ := by
      have hXst : Xstar = D.U * diagonal D.s * D.Vᵀ := hD.2.2.2
      rw [hXst, Matrix.sub_mul]
      simp only [Qmat, Matrix.mul_assoc]
    rw [hfac]
    exact hD.2.1.frobenius_norm_mul_transpose_right _
  have hRHS : (X * D.V) * (X * D.V)ᵀ - (D.U * diagonal D.s) * (D.U * diagonal D.s)ᵀ =
      X * Xᵀ - Xstar * Xstarᵀ := by
    have h1 : (X * D.V) * (X * D.V)ᵀ = X * Xᵀ := by
      calc
        (X * D.V) * (X * D.V)ᵀ = X * (D.V * D.Vᵀ) * Xᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = X * Xᵀ := by rw [hDV_right, Matrix.mul_one]
    have h2 : (D.U * diagonal D.s) * (D.U * diagonal D.s)ᵀ = Xstar * Xstarᵀ := by
      have hXst : Xstar = (D.U * diagonal D.s) * D.Vᵀ := hD.2.2.2
      calc
        (D.U * diagonal D.s) * (D.U * diagonal D.s)ᵀ =
            (D.U * diagonal D.s) * (D.Vᵀ * D.V) * (D.U * diagonal D.s)ᵀ := by
          rw [isOrthonormalCols_iff.mp hD.2.1, Matrix.mul_one]
        _ = ((D.U * diagonal D.s) * D.Vᵀ) * ((D.U * diagonal D.s) * D.Vᵀ)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = Xstar * Xstarᵀ := by rw [← hXst]
    rw [h1, h2]
  change ‖X * Qmat - Xstar‖ ^ 2 ≤ _
  rw [hLHS]
  simpa only [hRHS] using hQ'

end SymmetricProcrustes

/-! ### 3. Asymmetric Balanced Procrustes Factor Bound -/

section BalancedProcrustes

private def stackCols {n₁ n₂ r : ℕ} (X : Matrix (Fin n₁) (Fin r) ℝ)
    (Y : Matrix (Fin n₂) (Fin r) ℝ) : Matrix (Fin n₁ ⊕ Fin n₂) (Fin r) ℝ :=
  Matrix.of fun i k ↦ Sum.elim (fun a ↦ X a k) (fun b ↦ Y b k) i

private lemma stackCols_mul {n₁ n₂ r : ℕ} (X : Matrix (Fin n₁) (Fin r) ℝ)
    (Y : Matrix (Fin n₂) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ) :
    stackCols X Y * R = stackCols (X * R) (Y * R) := by
  ext (i | j) k <;> simp [stackCols, Matrix.mul_apply]

private lemma stackCols_sub {n₁ n₂ r : ℕ} (X₁ X₂ : Matrix (Fin n₁) (Fin r) ℝ)
    (Y₁ Y₂ : Matrix (Fin n₂) (Fin r) ℝ) :
    stackCols X₁ Y₁ - stackCols X₂ Y₂ = stackCols (X₁ - X₂) (Y₁ - Y₂) := by
  ext (i | j) k <;> simp [stackCols]

private lemma frobenius_norm_sq_stackCols {n₁ n₂ r : ℕ} (X : Matrix (Fin n₁) (Fin r) ℝ)
    (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    ‖stackCols X Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    Fintype.sum_sum_type]
  rfl

private lemma transpose_stackCols_mul_self {n₁ n₂ r : ℕ} (X : Matrix (Fin n₁) (Fin r) ℝ)
    (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    (stackCols X Y)ᵀ * stackCols X Y = Xᵀ * X + Yᵀ * Y := by
  ext k₁ k₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Fintype.sum_sum_type,
    stackCols, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]

private lemma stackCols_mul_transpose_self {n₁ n₂ r : ℕ} (X : Matrix (Fin n₁) (Fin r) ℝ)
    (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    stackCols X Y * (stackCols X Y)ᵀ = fromBlocks (X * Xᵀ) (X * Yᵀ) (Y * Xᵀ) (Y * Yᵀ) := by
  ext (i | i) (j | j) <;>
    simp [stackCols, Matrix.mul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Function.swap]

private lemma frobenius_norm_submatrix_equiv_left {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (e : β ≃ α) (M : Matrix α γ ℝ) : ‖M.submatrix e id‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma frobenius_norm_submatrix_equiv_both {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (M : Matrix α α ℝ) : ‖M.submatrix e e‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  exact Fintype.sum_equiv e _ _ fun i ↦ Fintype.sum_equiv e _ _ fun j ↦ rfl

private def joinCols {Ω κ₁ κ₂ : Type*} (A : Matrix Ω κ₁ ℝ) (B : Matrix Ω κ₂ ℝ) :
    Matrix Ω (κ₁ ⊕ κ₂) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (A i) (B i) j

private lemma transpose_joinCols_mul_joinCols {Ω κ₁ κ₂ : Type*} [Fintype Ω]
    (A : Matrix Ω κ₁ ℝ) (B : Matrix Ω κ₂ ℝ) :
    (joinCols A B)ᵀ * joinCols A B = fromBlocks (Aᵀ * A) (Aᵀ * B) (Bᵀ * A) (Bᵀ * B) := by
  ext (i | i) (j | j) <;>
    simp [joinCols, Matrix.mul_apply, Matrix.transpose_apply, Function.swap]

private lemma joinCols_mul_transpose_joinCols {Ω κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (A : Matrix Ω κ₁ ℝ) (B : Matrix Ω κ₂ ℝ) :
    joinCols A B * (joinCols A B)ᵀ = A * Aᵀ + B * Bᵀ := by
  ext i j
  simp [joinCols, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Function.swap]

private lemma mul_joinCols {Ω κ₁ κ₂ : Type*} [Fintype Ω]
    (M : Matrix Ω Ω ℝ) (A : Matrix Ω κ₁ ℝ) (B : Matrix Ω κ₂ ℝ) :
    M * joinCols A B = joinCols (M * A) (M * B) := by
  ext i (j | j) <;> simp [joinCols, Matrix.mul_apply]

private lemma joinCols_mul_diagonal {Ω κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₁] [DecidableEq κ₂] (A : Matrix Ω κ₁ ℝ) (B : Matrix Ω κ₂ ℝ)
    (d₁ : κ₁ → ℝ) (d₂ : κ₂ → ℝ) :
    joinCols A B * diagonal (Sum.elim d₁ d₂) =
      joinCols (A * diagonal d₁) (B * diagonal d₂) := by
  ext i (j | j) <;> simp [joinCols, Matrix.mul_diagonal]

private def svdDilationEigs {n₁ n₂ r : ℕ} (s : Fin r → ℝ) :
    (Fin r ⊕ Fin r) ⊕ (Fin (n₁ - r) ⊕ Fin (n₂ - r)) → ℝ :=
  Sum.elim (Sum.elim s (fun k ↦ -s k)) (fun _ ↦ 0)

private lemma exists_blockDilation_eigs_basis {n₁ n₂ r : ℕ}
    {M : Matrix (Fin n₁) (Fin n₂) ℝ} {D : CompactSVD n₁ n₂ r} (hD : D.IsCompactSVD M) :
    ∃ P : Matrix (Fin n₁ ⊕ Fin n₂) ((Fin r ⊕ Fin r) ⊕ (Fin (n₁ - r) ⊕ Fin (n₂ - r))) ℝ,
      Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧
      blockDilation M = P * diagonal (svdDilationEigs (n₁ := n₁) (n₂ := n₂) D.s) * Pᵀ ∧
      (stackCols (D.U * diagonal (Real.sqrt ∘ D.s)) (D.V * diagonal (Real.sqrt ∘ D.s))) *
        (stackCols (D.U * diagonal (Real.sqrt ∘ D.s)) (D.V * diagonal (Real.sqrt ∘ D.s)))ᵀ =
        P * diagonal (fun j ↦ 2 * max (svdDilationEigs (n₁ := n₁) (n₂ := n₂) D.s j) 0) * Pᵀ := by
  obtain ⟨Uperp, hUperp, hUorth, hUsum⟩ := exists_isOrthonormalCols_compl hD.1
  obtain ⟨Vperp, hVperp, hVorth, hVsum⟩ := exists_isOrthonormalCols_compl hD.2.1
  have hUU : D.Uᵀ * D.U = 1 := isOrthonormalCols_iff.mp hD.1
  have hVV : D.Vᵀ * D.V = 1 := isOrthonormalCols_iff.mp hD.2.1
  have hUpUp : Uperpᵀ * Uperp = 1 := isOrthonormalCols_iff.mp hUperp
  have hVpVp : Vperpᵀ * Vperp = 1 := isOrthonormalCols_iff.mp hVperp
  have hUorthT : Uperpᵀ * D.U = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hUorth
  have hVorthT : Vperpᵀ * D.V = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hVorth
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c * c = 1 / 2 := by
    dsimp [c]
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let Ppos : Matrix (Fin n₁ ⊕ Fin n₂) (Fin r ⊕ Fin r) ℝ :=
    fromBlocks (c • D.U) (c • D.U) (c • D.V) (-(c • D.V))
  let Pperp : Matrix (Fin n₁ ⊕ Fin n₂) (Fin (n₁ - r) ⊕ Fin (n₂ - r)) ℝ :=
    fromBlocks Uperp 0 0 Vperp
  let P : Matrix (Fin n₁ ⊕ Fin n₂) ((Fin r ⊕ Fin r) ⊕ (Fin (n₁ - r) ⊕ Fin (n₂ - r))) ℝ :=
    joinCols Ppos Pperp
  have hPpos_orth : Pposᵀ * Ppos = 1 := by
    have hT : Pposᵀ = fromBlocks (c • D.Uᵀ) (c • D.Vᵀ) (c • D.Uᵀ) (-(c • D.Vᵀ)) := by
      simp [Ppos, Matrix.fromBlocks_transpose]
    rw [hT, Matrix.fromBlocks_multiply]
    have h11 : (c • D.Uᵀ) * (c • D.U) + (c • D.Vᵀ) * (c • D.V) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, hUU,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, hVV, ← add_smul]
      norm_num
    have h12 : (c • D.Uᵀ) * (c • D.U) + (c • D.Vᵀ) * (-(c • D.V)) = 0 := by
      rw [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, hUU,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, hVV, add_neg_cancel]
    have h21 : (c • D.Uᵀ) * (c • D.U) + (-(c • D.Vᵀ)) * (c • D.V) = 0 := by
      rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, hUU,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, hVV, add_neg_cancel]
    have h22 : (c • D.Uᵀ) * (c • D.U) + (-(c • D.Vᵀ)) * (-(c • D.V)) = 1 := by
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hc2, hUU, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, hVV, ← add_smul]
      norm_num
    rw [h11, h12, h21, h22]
    exact Matrix.fromBlocks_one
  have hPperp_orth : Pperpᵀ * Pperp = 1 := by
    have hT : Pperpᵀ = fromBlocks Uperpᵀ 0 0 Vperpᵀ := by
      simp [Pperp, Matrix.fromBlocks_transpose]
    rw [hT, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hUpUp, hVpVp]
    exact Matrix.fromBlocks_one
  have hPpos_perp : Pposᵀ * Pperp = 0 := by
    have hT : Pposᵀ = fromBlocks (c • D.Uᵀ) (c • D.Vᵀ) (c • D.Uᵀ) (-(c • D.Vᵀ)) := by
      simp [Ppos, Matrix.fromBlocks_transpose]
    rw [hT, Matrix.fromBlocks_multiply]
    simp only [Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_zero, add_zero, hUorth, hVorth,
      smul_zero, neg_zero]
    exact Matrix.fromBlocks_zero
  have hPperp_pos : Pperpᵀ * Ppos = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hPpos_perp
  have hPtP : Pᵀ * P = 1 := by
    rw [show P = joinCols Ppos Pperp from rfl, transpose_joinCols_mul_joinCols,
      hPpos_orth, hPperp_orth, hPpos_perp, hPperp_pos]
    exact Matrix.fromBlocks_one
  have hPPt : P * Pᵀ = 1 := by
    rw [show P = joinCols Ppos Pperp from rfl, joinCols_mul_transpose_joinCols]
    have h1 : Ppos * Pposᵀ = fromBlocks (D.U * D.Uᵀ) 0 0 (D.V * D.Vᵀ) := by
      have hT : Pposᵀ = fromBlocks (c • D.Uᵀ) (c • D.Vᵀ) (c • D.Uᵀ) (-(c • D.Vᵀ)) := by
        simp [Ppos, Matrix.fromBlocks_transpose]
      rw [hT, Matrix.fromBlocks_multiply]
      have ha : (c • D.U) * (c • D.Uᵀ) + (c • D.U) * (c • D.Uᵀ) = D.U * D.Uᵀ := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, ← add_smul]
        norm_num
      have hb : (c • D.U) * (c • D.Vᵀ) + (c • D.U) * (-(c • D.Vᵀ)) = 0 := by
        rw [Matrix.mul_neg, add_neg_cancel]
      have hc : (c • D.V) * (c • D.Uᵀ) + (-(c • D.V)) * (c • D.Uᵀ) = 0 := by
        rw [Matrix.neg_mul, add_neg_cancel]
      have hd : (c • D.V) * (c • D.Vᵀ) + (-(c • D.V)) * (-(c • D.Vᵀ)) = D.V * D.Vᵀ := by
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hc2, ← add_smul]
        norm_num
      rw [ha, hb, hc, hd]
    have h2 : Pperp * Pperpᵀ = fromBlocks (Uperp * Uperpᵀ) 0 0 (Vperp * Vperpᵀ) := by
      have hT : Pperpᵀ = fromBlocks Uperpᵀ 0 0 Vperpᵀ := by
        simp [Pperp, Matrix.fromBlocks_transpose]
      rw [hT, Matrix.fromBlocks_multiply]
      simp
    rw [h1, h2, Matrix.fromBlocks_add, add_zero, zero_add, hUsum, hVsum]
    exact Matrix.fromBlocks_one
  have hM_eq : M = D.U * diagonal D.s * D.Vᵀ := hD.2.2.2
  have hMV : M * D.V = D.U * diagonal D.s := by
    rw [hM_eq, Matrix.mul_assoc, hVV, Matrix.mul_one]
  have hMtU : Mᵀ * D.U = D.V * diagonal D.s := by
    rw [hM_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have hMVp : M * Vperp = 0 := by
    rw [hM_eq, Matrix.mul_assoc, hVorth, Matrix.mul_zero]
  have hMtUp : Mᵀ * Uperp = 0 := by
    rw [hM_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc, Matrix.mul_assoc, hUorth, Matrix.mul_zero,
      Matrix.mul_zero]
  have hS_mul : blockDilation M * P =
      P * diagonal (svdDilationEigs (n₁ := n₁) (n₂ := n₂) D.s) := by
    have hbd : blockDilation M = fromBlocks 0 M Mᵀ 0 := by
      simp [blockDilation_def, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hpos : blockDilation M * Ppos =
        Ppos * fromBlocks (diagonal D.s) 0 0 (-diagonal D.s) := by
      rw [hbd, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, smul_zero, neg_zero, hMV, hMtU]
    have hperp : blockDilation M * Pperp = 0 := by
      rw [hbd, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, hMVp, hMtUp]
      exact Matrix.fromBlocks_zero
    rw [show P = joinCols Ppos Pperp from rfl, mul_joinCols, hpos, hperp]
    have hdiag : diagonal (svdDilationEigs (n₁ := n₁) (n₂ := n₂) D.s) =
        diagonal (Sum.elim (Sum.elim D.s (fun k ↦ -D.s k)) (fun _ ↦ 0)) := rfl
    rw [hdiag, joinCols_mul_diagonal]
    congr 1
    · rw [Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
    · simp
  have hS_eq :
      blockDilation M = P * diagonal (svdDilationEigs (n₁ := n₁) (n₂ := n₂) D.s) * Pᵀ := by
    calc
      blockDilation M = blockDilation M * (P * Pᵀ) := by rw [hPPt, Matrix.mul_one]
      _ = (blockDilation M * P) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = P * diagonal (svdDilationEigs (n₁ := n₁) (n₂ := n₂) D.s) * Pᵀ := by rw [hS_mul]
  let X := D.U * diagonal (Real.sqrt ∘ D.s)
  let Y := D.V * diagonal (Real.sqrt ∘ D.s)
  have hdiag_sqrt :
      diagonal (Real.sqrt ∘ D.s) * (diagonal (Real.sqrt ∘ D.s))ᵀ = diagonal D.s := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    exact Real.mul_self_sqrt (hD.2.2.1 k)
  have hXXt : X * Xᵀ = D.U * diagonal D.s * D.Uᵀ := by
    calc
      X * Xᵀ = D.U * (diagonal (Real.sqrt ∘ D.s) * (diagonal (Real.sqrt ∘ D.s))ᵀ) * D.Uᵀ := by
        simp only [X, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = D.U * diagonal D.s * D.Uᵀ := by rw [hdiag_sqrt]
  have hXYt : X * Yᵀ = D.U * diagonal D.s * D.Vᵀ := by
    calc
      X * Yᵀ = D.U * (diagonal (Real.sqrt ∘ D.s) * (diagonal (Real.sqrt ∘ D.s))ᵀ) * D.Vᵀ := by
        simp only [X, Y, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = D.U * diagonal D.s * D.Vᵀ := by rw [hdiag_sqrt]
  have hYXt : Y * Xᵀ = D.V * diagonal D.s * D.Uᵀ := by
    calc
      Y * Xᵀ = D.V * (diagonal (Real.sqrt ∘ D.s) * (diagonal (Real.sqrt ∘ D.s))ᵀ) * D.Uᵀ := by
        simp only [X, Y, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = D.V * diagonal D.s * D.Uᵀ := by rw [hdiag_sqrt]
  have hYYt : Y * Yᵀ = D.V * diagonal D.s * D.Vᵀ := by
    calc
      Y * Yᵀ = D.V * (diagonal (Real.sqrt ∘ D.s) * (diagonal (Real.sqrt ∘ D.s))ᵀ) * D.Vᵀ := by
        simp only [Y, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = D.V * diagonal D.s * D.Vᵀ := by rw [hdiag_sqrt]
  have hZZt : stackCols X Y * (stackCols X Y)ᵀ =
      fromBlocks (D.U * diagonal D.s * D.Uᵀ) (D.U * diagonal D.s * D.Vᵀ)
        (D.V * diagonal D.s * D.Uᵀ) (D.V * diagonal D.s * D.Vᵀ) := by
    rw [stackCols_mul_transpose_self, hXXt, hXYt, hYXt, hYYt]
  have hZ_mul : stackCols X Y * (stackCols X Y)ᵀ * P =
      P * diagonal (fun j ↦ 2 * max (svdDilationEigs (n₁ := n₁) (n₂ := n₂) D.s j) 0) := by
    have hpos : stackCols X Y * (stackCols X Y)ᵀ * Ppos =
        Ppos * fromBlocks (diagonal (fun k ↦ 2 * D.s k)) 0 0 0 := by
      have ha : (D.U * diagonal D.s * D.Uᵀ) * (c • D.U) +
          (D.U * diagonal D.s * D.Vᵀ) * (c • D.V) =
          (c • D.U) * diagonal (fun k ↦ 2 * D.s k) := by
        rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc _ D.Uᵀ D.U, hUU, Matrix.mul_one,
          Matrix.mul_assoc _ D.Vᵀ D.V, hVV, Matrix.mul_one, Matrix.smul_mul]
        ext i k
        simp [Matrix.mul_diagonal]
        ring
      have hb : (D.U * diagonal D.s * D.Uᵀ) * (c • D.U) +
          (D.U * diagonal D.s * D.Vᵀ) * (-(c • D.V)) = 0 := by
        rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc _ D.Uᵀ D.U, hUU,
          Matrix.mul_one, Matrix.mul_assoc _ D.Vᵀ D.V, hVV, Matrix.mul_one, add_neg_cancel]
      have hc : (D.V * diagonal D.s * D.Uᵀ) * (c • D.U) +
          (D.V * diagonal D.s * D.Vᵀ) * (c • D.V) =
          (c • D.V) * diagonal (fun k ↦ 2 * D.s k) := by
        rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc _ D.Uᵀ D.U, hUU, Matrix.mul_one,
          Matrix.mul_assoc _ D.Vᵀ D.V, hVV, Matrix.mul_one, Matrix.smul_mul]
        ext i k
        simp [Matrix.mul_diagonal]
        ring
      have hd : (D.V * diagonal D.s * D.Uᵀ) * (c • D.U) +
          (D.V * diagonal D.s * D.Vᵀ) * (-(c • D.V)) = 0 := by
        rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc _ D.Uᵀ D.U, hUU,
          Matrix.mul_one, Matrix.mul_assoc _ D.Vᵀ D.V, hVV, Matrix.mul_one, add_neg_cancel]
      rw [hZZt, show Ppos = fromBlocks (c • D.U) (c • D.U) (c • D.V) (-(c • D.V)) from rfl,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, add_zero, ha, hb, hc, hd]
    have hperp : stackCols X Y * (stackCols X Y)ᵀ * Pperp = 0 := by
      rw [hZZt, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, add_zero, Matrix.mul_assoc, hUorth, hVorth]
      exact Matrix.fromBlocks_zero
    rw [show P = joinCols Ppos Pperp from rfl, mul_joinCols, hpos, hperp]
    have hfun : (fun j ↦ 2 * max (svdDilationEigs (n₁ := n₁) (n₂ := n₂) D.s j) 0) =
        Sum.elim (Sum.elim (fun k ↦ 2 * D.s k) (fun _ ↦ 0)) (fun _ ↦ 0) := by
      funext x
      rcases x with (k | k) | (a | b) <;>
        simp [svdDilationEigs, max_eq_left (hD.2.2.1 _),
          max_eq_right (neg_nonpos.mpr (hD.2.2.1 _))]
    rw [hfun, joinCols_mul_diagonal]
    congr 1
    · have hdiag0 :
          fromBlocks (diagonal (fun k ↦ 2 * D.s k)) (0 : Matrix (Fin r) (Fin r) ℝ) 0 0 =
            diagonal (Sum.elim (fun k ↦ 2 * D.s k) (fun _ ↦ 0)) := by
        ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply]
      rw [hdiag0]
    · simp
  have hZ_eq : stackCols X Y * (stackCols X Y)ᵀ =
      P * diagonal (fun j ↦ 2 * max (svdDilationEigs (n₁ := n₁) (n₂ := n₂) D.s j) 0) * Pᵀ := by
    calc
      stackCols X Y * (stackCols X Y)ᵀ = stackCols X Y * (stackCols X Y)ᵀ * (P * Pᵀ) := by
        rw [hPPt, Matrix.mul_one]
      _ = (stackCols X Y * (stackCols X Y)ᵀ * P) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = P * diagonal
          (fun j ↦ 2 * max (svdDilationEigs (n₁ := n₁) (n₂ := n₂) D.s j) 0) * Pᵀ := by
        rw [hZ_mul]
  exact ⟨P, hPtP, hPPt, hS_eq, hZ_eq⟩

/-- **Asymmetric balanced Procrustes factor alignment bound (squared form)** (Tu et al., 2016):
for rank-`r` compact SVDs `D` of `M` and `Dstar` of `Mstar` with `1 ≤ r` and
`0 < σmin ≤ Dstar.s i` for all `i`, balancing `(X, Y) = (D.U √D.s, D.V √D.s)` and
`(Xstar, Ystar) = (Dstar.U √Dstar.s, Dstar.V √Dstar.s)` guarantees an orthogonal `R` such that
`‖X * R - Xstar‖ ^ 2 + ‖Y * R - Ystar‖ ^ 2 ≤ (8 / σmin) * ‖M - Mstar‖ ^ 2`. -/
theorem balanced_procrustes_factor_sq_le {n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    {M Mstar : Matrix (Fin n₁) (Fin n₂) ℝ} {D Dstar : CompactSVD n₁ n₂ r}
    (hD : D.IsCompactSVD M) (hDstar : Dstar.IsCompactSVD Mstar)
    {σmin : ℝ} (hσ_pos : 0 < σmin) (hσ_le : ∀ i : Fin r, σmin ≤ Dstar.s i) :
    let X := D.U * diagonal (Real.sqrt ∘ D.s)
    let Y := D.V * diagonal (Real.sqrt ∘ D.s)
    let Xstar := Dstar.U * diagonal (Real.sqrt ∘ Dstar.s)
    let Ystar := Dstar.V * diagonal (Real.sqrt ∘ Dstar.s)
    ∃ R : Matrix.orthogonalGroup (Fin r) ℝ,
      ‖X * (R : Matrix (Fin r) (Fin r) ℝ) - Xstar‖ ^ 2 +
        ‖Y * (R : Matrix (Fin r) (Fin r) ℝ) - Ystar‖ ^ 2 ≤
        (8 : ℝ) / σmin * ‖M - Mstar‖ ^ 2 := by
  intro X Y Xstar Ystar
  let Z0 := stackCols X Y
  let Zstar0 := stackCols Xstar Ystar
  let Z : Matrix (Fin (n₁ + n₂)) (Fin r) ℝ := Z0.submatrix finSumFinEquiv.symm id
  let Zstar : Matrix (Fin (n₁ + n₂)) (Fin r) ℝ := Zstar0.submatrix finSumFinEquiv.symm id
  have hZstar_gram : Zstarᵀ * Zstar = diagonal (fun k ↦ 2 * Dstar.s k) := by
    have hXst : Xstarᵀ * Xstar = diagonal Dstar.s := by
      calc
        Xstarᵀ * Xstar = diagonal (Real.sqrt ∘ Dstar.s) * (Dstar.Uᵀ * Dstar.U) *
            diagonal (Real.sqrt ∘ Dstar.s) := by
          simp only [Xstar, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = diagonal (Real.sqrt ∘ Dstar.s) * diagonal (Real.sqrt ∘ Dstar.s) := by
          rw [isOrthonormalCols_iff.mp hDstar.1, Matrix.mul_one]
        _ = diagonal Dstar.s := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext k; exact Real.mul_self_sqrt (hDstar.2.2.1 k)
    have hYst : Ystarᵀ * Ystar = diagonal Dstar.s := by
      calc
        Ystarᵀ * Ystar = diagonal (Real.sqrt ∘ Dstar.s) * (Dstar.Vᵀ * Dstar.V) *
            diagonal (Real.sqrt ∘ Dstar.s) := by
          simp only [Ystar, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = diagonal (Real.sqrt ∘ Dstar.s) * diagonal (Real.sqrt ∘ Dstar.s) := by
          rw [isOrthonormalCols_iff.mp hDstar.2.1, Matrix.mul_one]
        _ = diagonal Dstar.s := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext k; exact Real.mul_self_sqrt (hDstar.2.2.1 k)
    ext k₁ k₂
    have hsum : (Zstarᵀ * Zstar) k₁ k₂ = (Zstar0ᵀ * Zstar0) k₁ k₂ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Zstar, Matrix.submatrix_apply, id_eq]
      exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ ↦ rfl
    rw [hsum, transpose_stackCols_mul_self, Matrix.add_apply, hXst, hYst]
    by_cases h : k₁ = k₂ <;> simp [h, two_mul]
  have hσ_lb : Real.sqrt (2 * σmin) ≤ Zstar.singularValue (r - 1) := by
    let T : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (n₁ + n₂)) :=
      LinearMap.toContinuousLinearMap Zstar.toEuclideanLin
    have hrank : ((r - 1 : ℕ) : Cardinal) <
        Module.rank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin r))) := by
      rw [rank_top, ← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
      exact_mod_cast (by omega : r - 1 < r)
    have hcoerc : ∀ x ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin r))),
        Real.sqrt (2 * σmin) * ‖x‖ ≤ ‖T x‖ := by
      intro x _
      refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      have hTsq : ‖T x‖ ^ 2 = ∑ k : Fin r, (2 * Dstar.s k) * ‖x.ofLp k‖ ^ 2 := by
        have hconj : Zstarᵀ = Zstarᴴ := by ext a b; simp [Matrix.conjTranspose_apply]
        have hmul : (Zstarᵀ * Zstar).toEuclideanLin x =
            Zstarᴴ.toEuclideanLin (Zstar.toEuclideanLin x) := by
          rw [← hconj]
          ext a
          exact (congrFun (Matrix.mulVec_mulVec x.ofLp Zstarᵀ Zstar) a).symm
        calc
          ‖T x‖ ^ 2 = ⟪Zstar.toEuclideanLin x, Zstar.toEuclideanLin x⟫_ℝ :=
            (real_inner_self_eq_norm_sq _).symm
          _ = ⟪x, Zstarᴴ.toEuclideanLin (Zstar.toEuclideanLin x)⟫_ℝ := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
          _ = ⟪x, (Zstarᵀ * Zstar).toEuclideanLin x⟫_ℝ := by rw [← hmul]
          _ = ⟪x, (diagonal fun k ↦ 2 * Dstar.s k).toEuclideanLin x⟫_ℝ := by rw [hZstar_gram]
          _ = ∑ k : Fin r, (2 * Dstar.s k) * ‖x.ofLp k‖ ^ 2 := by
            have hdiag :=
              Matrix.re_inner_toEuclideanLin_diagonal_apply_self (fun k ↦ 2 * Dstar.s k) x
            simp only [RCLike.re_to_real, RCLike.ofReal_real_eq_id, id_eq] at hdiag
            rw [real_inner_comm, hdiag]
            exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hTsq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (by linarith [hσ_le k]) (sq_nonneg _)
    have hclm := T.le_singularValue_of_lt_rank hrank hcoerc
    rwa [ContinuousLinearMap.singularValue_eq_linearMap_singularValues] at hclm
  have hσ_Zstar_pos : 0 < Zstar.singularValue (r - 1) :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hσ_lb
  obtain ⟨P, hPtP, hPPt, hS_eq, hZ_eq⟩ := exists_blockDilation_eigs_basis hD
  obtain ⟨Q, hQtQ, hQQt, hSstar_eq, hZstar_eq⟩ := exists_blockDilation_eigs_basis hDstar
  have hPt_orth : Pᵀ.IsOrthonormalCols := isOrthonormalCols_iff.mpr (by simpa using hPPt)
  have hQt_orth : Qᵀ.IsOrthonormalCols := isOrthonormalCols_iff.mpr (by simpa using hQQt)
  have hZ0_bound : ‖Z0 * Z0ᵀ - Zstar0 * Zstar0ᵀ‖ ^ 2 ≤ 8 * ‖M - Mstar‖ ^ 2 := by
    let α := svdDilationEigs (n₁ := n₁) (n₂ := n₂) D.s
    let β := svdDilationEigs (n₁ := n₁) (n₂ := n₂) Dstar.s
    let W := Pᵀ * Q
    have hS_norm : ‖blockDilation M - blockDilation Mstar‖ ^ 2 =
        ∑ i, ∑ j, (α i - β j) ^ 2 * W i j ^ 2 := by
      have hMQ : ‖(blockDilation M - blockDilation Mstar) * Q‖ =
          ‖blockDilation M - blockDilation Mstar‖ := by
        simpa only [Matrix.transpose_transpose] using
          hQt_orth.frobenius_norm_mul_transpose_right (blockDilation M - blockDilation Mstar)
      rw [← hMQ,
        ← hPt_orth.frobenius_norm_mul_left_eq ((blockDilation M - blockDilation Mstar) * Q),
        frobenius_norm_sq_eq_sum_sq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hent : (Pᵀ * ((blockDilation M - blockDilation Mstar) * Q)) i j =
          (α i - β j) * W i j := by
        have h1 : Pᵀ * (blockDilation M * Q) = diagonal α * W := by
          calc
            Pᵀ * (blockDilation M * Q) = (Pᵀ * P) * diagonal α * (Pᵀ * Q) := by
              rw [hS_eq]; dsimp only [α]; simp only [Matrix.mul_assoc]
            _ = diagonal α * W := by rw [hPtP, Matrix.one_mul]
        have h2 : Pᵀ * (blockDilation Mstar * Q) = W * diagonal β := by
          calc
            Pᵀ * (blockDilation Mstar * Q) = (Pᵀ * Q) * diagonal β * (Qᵀ * Q) := by
              rw [hSstar_eq]; dsimp only [β]; simp only [Matrix.mul_assoc]
            _ = W * diagonal β := by rw [hQtQ, Matrix.mul_one]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply, h1, h2, Matrix.diagonal_mul,
          Matrix.mul_diagonal]
        ring
      rw [hent, mul_pow]
    have hZ_norm : ‖Z0 * Z0ᵀ - Zstar0 * Zstar0ᵀ‖ ^ 2 =
        ∑ i, ∑ j, (2 * max (α i) 0 - 2 * max (β j) 0) ^ 2 * W i j ^ 2 := by
      have hZQ : ‖(Z0 * Z0ᵀ - Zstar0 * Zstar0ᵀ) * Q‖ = ‖Z0 * Z0ᵀ - Zstar0 * Zstar0ᵀ‖ := by
        simpa only [Matrix.transpose_transpose] using
          hQt_orth.frobenius_norm_mul_transpose_right (Z0 * Z0ᵀ - Zstar0 * Zstar0ᵀ)
      rw [← hZQ, ← hPt_orth.frobenius_norm_mul_left_eq ((Z0 * Z0ᵀ - Zstar0 * Zstar0ᵀ) * Q),
        frobenius_norm_sq_eq_sum_sq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hent : (Pᵀ * ((Z0 * Z0ᵀ - Zstar0 * Zstar0ᵀ) * Q)) i j =
          (2 * max (α i) 0 - 2 * max (β j) 0) * W i j := by
        have h1 : Pᵀ * ((Z0 * Z0ᵀ) * Q) = diagonal (fun t ↦ 2 * max (α t) 0) * W := by
          calc
            Pᵀ * ((Z0 * Z0ᵀ) * Q) =
                (Pᵀ * P) * diagonal (fun t ↦ 2 * max (α t) 0) * (Pᵀ * Q) := by
              rw [hZ_eq]; dsimp only [α]; simp only [Matrix.mul_assoc]
            _ = diagonal (fun t ↦ 2 * max (α t) 0) * W := by rw [hPtP, Matrix.one_mul]
        have h2 : Pᵀ * ((Zstar0 * Zstar0ᵀ) * Q) = W * diagonal (fun t ↦ 2 * max (β t) 0) := by
          calc
            Pᵀ * ((Zstar0 * Zstar0ᵀ) * Q) =
                (Pᵀ * Q) * diagonal (fun t ↦ 2 * max (β t) 0) * (Qᵀ * Q) := by
              rw [hZstar_eq]; dsimp only [β]; simp only [Matrix.mul_assoc]
            _ = W * diagonal (fun t ↦ 2 * max (β t) 0) := by rw [hQtQ, Matrix.mul_one]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply, h1, h2, Matrix.diagonal_mul,
          Matrix.mul_diagonal]
        ring
      rw [hent, mul_pow]
    have h4 : ‖Z0 * Z0ᵀ - Zstar0 * Zstar0ᵀ‖ ^ 2 ≤
        4 * ‖blockDilation M - blockDilation Mstar‖ ^ 2 := by
      rw [hZ_norm, hS_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hlip : (max (α i) 0 - max (β j) 0) ^ 2 ≤ (α i - β j) ^ 2 := by
        rcases le_total (α i) 0 with ha | ha <;> rcases le_total (β j) 0 with hb | hb
        · simp [max_eq_right ha, max_eq_right hb, sq_nonneg]
        · simp [max_eq_right ha, max_eq_left hb]
          nlinarith
        · simp [max_eq_left ha, max_eq_right hb]
          nlinarith
        · simp [max_eq_left ha, max_eq_left hb]
      have h4lip : (2 * max (α i) 0 - 2 * max (β j) 0) ^ 2 ≤ 4 * (α i - β j) ^ 2 := by linarith
      nlinarith [sq_nonneg (W i j)]
    have hsub_bd : blockDilation M - blockDilation Mstar = blockDilation (M - Mstar) := by
      ext (i | i) (j | j) <;> simp [blockDilation_def]
    have hbd : ‖blockDilation M - blockDilation Mstar‖ ^ 2 = 2 * ‖M - Mstar‖ ^ 2 := by
      rw [hsub_bd, frobenius_norm_sq_blockDilation]
    linarith
  obtain ⟨R, hR⟩ := symmetric_procrustes_factor_sq_le hr Z Zstar hσ_Zstar_pos
  have hLHS : ‖Z * (R : Matrix (Fin r) (Fin r) ℝ) - Zstar‖ ^ 2 =
      ‖X * (R : Matrix (Fin r) (Fin r) ℝ) - Xstar‖ ^ 2 +
        ‖Y * (R : Matrix (Fin r) (Fin r) ℝ) - Ystar‖ ^ 2 := by
    have hsub : Z * (R : Matrix (Fin r) (Fin r) ℝ) - Zstar =
        (stackCols (X * (R : Matrix (Fin r) (Fin r) ℝ) - Xstar)
          (Y * (R : Matrix (Fin r) (Fin r) ℝ) - Ystar)).submatrix finSumFinEquiv.symm id := by
      ext i k
      simp only [Z, Zstar, Z0, Zstar0, Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply,
        id_eq, stackCols, Matrix.of_apply]
      cases h : finSumFinEquiv.symm i <;> simp
    rw [hsub, frobenius_norm_submatrix_equiv_left, frobenius_norm_sq_stackCols]
  have hZZ : ‖Z * Zᵀ - Zstar * Zstarᵀ‖ ^ 2 = ‖Z0 * Z0ᵀ - Zstar0 * Zstar0ᵀ‖ ^ 2 := by
    have hsub : Z * Zᵀ - Zstar * Zstarᵀ =
        (Z0 * Z0ᵀ - Zstar0 * Zstar0ᵀ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext i j
      simp only [Z, Zstar, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq]
    rw [hsub, frobenius_norm_submatrix_equiv_both]
  have hdenom : 2 * σmin ≤ Zstar.singularValue (r - 1) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hσ_lb 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hdiv : (2 : ℝ) / Zstar.singularValue (r - 1) ^ 2 ≤ (2 : ℝ) / (2 * σmin) :=
    div_le_div_of_nonneg_left zero_le_two (by positivity) hdenom
  refine ⟨R, ?_⟩
  calc
    ‖X * (R : Matrix (Fin r) (Fin r) ℝ) - Xstar‖ ^ 2 +
        ‖Y * (R : Matrix (Fin r) (Fin r) ℝ) - Ystar‖ ^ 2
      = ‖Z * (R : Matrix (Fin r) (Fin r) ℝ) - Zstar‖ ^ 2 := hLHS.symm
    _ ≤ (2 : ℝ) / Zstar.singularValue (r - 1) ^ 2 * ‖Z * Zᵀ - Zstar * Zstarᵀ‖ ^ 2 := hR
    _ ≤ (2 : ℝ) / (2 * σmin) * (8 * ‖M - Mstar‖ ^ 2) := by
        rw [hZZ]
        exact mul_le_mul hdiv hZ0_bound (sq_nonneg _) (by positivity)
    _ = (8 : ℝ) / σmin * ‖M - Mstar‖ ^ 2 := by field_simp

/-- **Asymmetric balanced Procrustes factor alignment bound (Euclidean form)** (Tu et al., 2016):
under the hypotheses of `Matrix.balanced_procrustes_factor_sq_le`, there exists an orthogonal
matrix `R` such that
`√(‖X * R - Xstar‖ ^ 2 + ‖Y * R - Ystar‖ ^ 2) ≤ 2 * √2 * ‖M - Mstar‖ / √σmin`. -/
theorem balanced_procrustes_factor_le {n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    {M Mstar : Matrix (Fin n₁) (Fin n₂) ℝ} {D Dstar : CompactSVD n₁ n₂ r}
    (hD : D.IsCompactSVD M) (hDstar : Dstar.IsCompactSVD Mstar)
    {σmin : ℝ} (hσ_pos : 0 < σmin) (hσ_le : ∀ i : Fin r, σmin ≤ Dstar.s i) :
    let X := D.U * diagonal (Real.sqrt ∘ D.s)
    let Y := D.V * diagonal (Real.sqrt ∘ D.s)
    let Xstar := Dstar.U * diagonal (Real.sqrt ∘ Dstar.s)
    let Ystar := Dstar.V * diagonal (Real.sqrt ∘ Dstar.s)
    ∃ R : Matrix.orthogonalGroup (Fin r) ℝ,
      Real.sqrt (‖X * (R : Matrix (Fin r) (Fin r) ℝ) - Xstar‖ ^ 2 +
        ‖Y * (R : Matrix (Fin r) (Fin r) ℝ) - Ystar‖ ^ 2) ≤
        2 * Real.sqrt 2 * ‖M - Mstar‖ / Real.sqrt σmin := by
  intro X Y Xstar Ystar
  obtain ⟨R, hR⟩ := balanced_procrustes_factor_sq_le hr hD hDstar hσ_pos hσ_le
  refine ⟨R, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  have hsq : (2 * Real.sqrt 2 * ‖M - Mstar‖ / Real.sqrt σmin) ^ 2 =
      (8 : ℝ) / σmin * ‖M - Mstar‖ ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hσ_pos.le]
    ring
  rw [hsq]
  exact hR

end BalancedProcrustes

/-! ### 4. Rank-`r` Projected Gradient Descent Contraction under RIP -/

section PGDRIPContraction

/-- **Rank-`r` PGD Frobenius contraction under `4r`-RIP**: if `A` satisfies rank-`4r` RIP with
constant `δ`, `M`, `Mstar`, and `B` have rank at most `r`, and `B` is no further from the
gradient-descent iterate `G = M - A^*(A(M) - A(Mstar))` than `Mstar`, then
`‖B - Mstar‖ ≤ 2 * δ * ‖M - Mstar‖`. -/
theorem pgd_rip_frobenius_contraction {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    {A : ι → Matrix m n ℝ} {r : ℕ} {δ : ℝ} (hRIP : IsMatrixRIP A (4 * r) δ)
    {M Mstar B : Matrix m n ℝ} (hM : M.rank ≤ r) (hMstar : Mstar.rank ≤ r)
    (hB : B.rank ≤ r)
    (hopt :
      ‖(M - matrixRIPAdjoint A (matrixRIPOp A M - matrixRIPOp A Mstar)) - B‖ ≤
        ‖(M - matrixRIPAdjoint A (matrixRIPOp A M - matrixRIPOp A Mstar)) - Mstar‖) :
    ‖B - Mstar‖ ≤ 2 * δ * ‖M - Mstar‖ := by
  let G : Matrix m n ℝ := M - matrixRIPAdjoint A (matrixRIPOp A M - matrixRIPOp A Mstar)
  have hsq : ‖G - B‖ ^ 2 ≤ ‖G - Mstar‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hopt 2
  have hdecomp : ‖G - B‖ ^ 2 =
      ‖G - Mstar‖ ^ 2 - 2 * ⟪G - Mstar, B - Mstar⟫_ℝ + ‖B - Mstar‖ ^ 2 := by
    have hsub : G - B = (G - Mstar) - (B - Mstar) := by abel
    have hexp : ⟪(G - Mstar) - (B - Mstar), (G - Mstar) - (B - Mstar)⟫_ℝ =
        ⟪G - Mstar, G - Mstar⟫_ℝ - 2 * ⟪G - Mstar, B - Mstar⟫_ℝ + ⟪B - Mstar, B - Mstar⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right (G - Mstar) (G - Mstar) (B - Mstar),
        inner_sub_right (B - Mstar) (G - Mstar) (B - Mstar),
        real_inner_comm (B - Mstar) (G - Mstar)]
      ring
    rw [hsub, ← real_inner_self_eq_norm_sq, hexp, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  have hinner_le : ‖B - Mstar‖ ^ 2 ≤ 2 * ⟪G - Mstar, B - Mstar⟫_ℝ := by linarith
  have hG_sub : G - Mstar =
      (M - Mstar) - matrixRIPAdjoint A (matrixRIPOp A (M - Mstar)) := by
    simp only [G, matrixRIPOp_sub]
    abel
  have hinner_eq : ⟪G - Mstar, B - Mstar⟫_ℝ =
      ⟪M - Mstar, B - Mstar⟫_ℝ - matrixRIPOp A (M - Mstar) ⬝ᵥ matrixRIPOp A (B - Mstar) := by
    rw [hG_sub, inner_sub_left, inner_matrixRIPOp_eq_frobenius_inner]
  have hrank_M : (M - Mstar).rank ≤ 2 * r := by
    rw [sub_eq_add_neg]
    exact (Matrix.rank_add_le M (-Mstar)).trans (by rw [Matrix.rank_neg]; omega)
  have hrank_B : (B - Mstar).rank ≤ 2 * r := by
    rw [sub_eq_add_neg]
    exact (Matrix.rank_add_le B (-Mstar)).trans (by rw [Matrix.rank_neg]; omega)
  have hRIP' : IsMatrixRIP A (2 * (2 * r)) δ := by
    simpa only [show 2 * (2 * r) = 4 * r from by ring] using hRIP
  have hrip_inner := hRIP'.abs_inner_sub_le hrank_M hrank_B
  have hrip_bound : ⟪G - Mstar, B - Mstar⟫_ℝ ≤ δ * ‖M - Mstar‖ * ‖B - Mstar‖ := by
    rw [hinner_eq]
    have habs := abs_le.mp hrip_inner
    linarith [habs.1]
  have hquad : ‖B - Mstar‖ ^ 2 ≤ (2 * δ * ‖M - Mstar‖) * ‖B - Mstar‖ := by
    calc
      ‖B - Mstar‖ ^ 2 ≤ 2 * ⟪G - Mstar, B - Mstar⟫_ℝ := hinner_le
      _ ≤ 2 * (δ * ‖M - Mstar‖ * ‖B - Mstar‖) := by linarith
      _ = (2 * δ * ‖M - Mstar‖) * ‖B - Mstar‖ := by ring
  by_cases h0 : ‖B - Mstar‖ = 0
  · rw [h0]
    exact mul_nonneg (mul_nonneg zero_le_two hRIP.delta_nonneg) (norm_nonneg _)
  · have hpos : 0 < ‖B - Mstar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact le_of_mul_le_mul_right (by simpa only [sq] using hquad) hpos

/-- PGD contraction specialized to `Matrix.truncatedSVD r` as the rank-`r` Frobenius
projection. -/
theorem pgd_rip_truncatedSVD_contraction {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] {A : ι → Matrix m n ℝ} {r : ℕ} {δ : ℝ} (hRIP : IsMatrixRIP A (4 * r) δ)
    {M Mstar : Matrix m n ℝ} (hM : M.rank ≤ r) (hMstar : Mstar.rank ≤ r) :
    ‖(M - matrixRIPAdjoint A (matrixRIPOp A M - matrixRIPOp A Mstar)).truncatedSVD r - Mstar‖ ≤
      2 * δ * ‖M - Mstar‖ :=
  pgd_rip_frobenius_contraction hRIP hM hMstar (rank_truncatedSVD_le _ r)
    (PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le _ hMstar)

/-- PGD contraction specialized to `Matrix.balancedFactors` as the rank-`r` Frobenius
projection. -/
theorem pgd_rip_balancedFactors_contraction {ι : Type*} [Fintype ι] {n₁ n₂ r : ℕ}
    (h₁ : r ≤ n₁) (h₂ : r ≤ n₂) {A : ι → Matrix (Fin n₁) (Fin n₂) ℝ} {δ : ℝ}
    (hRIP : IsMatrixRIP A (4 * r) δ) {M Mstar : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hM : M.rank ≤ r) (hMstar : Mstar.rank ≤ r) :
    let G := M - matrixRIPAdjoint A (matrixRIPOp A M - matrixRIPOp A Mstar)
    ‖(balancedFactors h₁ h₂ G).1 * (balancedFactors h₁ h₂ G).2ᵀ - Mstar‖ ≤
      2 * δ * ‖M - Mstar‖ :=
  pgd_rip_frobenius_contraction hRIP hM hMstar (balancedFactors_rank_le h₁ h₂ _)
    (frobenius_norm_sub_balancedFactors_le_of_rank_le h₁ h₂ _ hMstar)

end PGDRIPContraction

/-! ### 5. Non-Vacuity and Sharpness Witnesses (`Fin 2`) -/

section Witnesses

private lemma rank_fin_two_of_isCompactSVD_pos {D : CompactSVD 2 2 2}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.IsCompactSVD M) (hs : ∀ i : Fin 2, 0 < D.s i) :
    M.rank = 2 := by
  have hU_mem : D.U ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr (isOrthonormalCols_iff.mp hD.1)
  have hV_mem : D.V ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr (isOrthonormalCols_iff.mp hD.2.1)
  let N : Matrix (Fin 2) (Fin 2) ℝ := D.V * diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ
  have hNM : N * M = 1 := by
    rw [hD.2.2.2, CompactSVD.eval_def]
    calc
      (D.V * diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ) * (D.U * diagonal D.s * D.Vᵀ)
        = D.V * diagonal (fun i ↦ (D.s i)⁻¹) * (D.Uᵀ * D.U) * diagonal D.s * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = D.V * (diagonal (fun i ↦ (D.s i)⁻¹) * diagonal D.s) * D.Vᵀ := by
          rw [isOrthonormalCols_iff.mp hD.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun i ↦ (D.s i)⁻¹ * D.s i) = fun _ ↦ 1 := funext fun i ↦
            inv_mul_cancel₀ (hs i).ne'
          rw [h1, Matrix.diagonal_one, Matrix.mul_one]
      _ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hV_mem
  have hinj : Function.Injective M.mulVecLin := fun x y hxy ↦ by
    have hmul : (N * M) *ᵥ x = (N * M) *ᵥ y := by
      calc
        (N * M) *ᵥ x = N *ᵥ (M *ᵥ x) := (Matrix.mulVec_mulVec x N M).symm
        _ = N *ᵥ (M *ᵥ y) := congrArg (N *ᵥ ·) hxy
        _ = (N * M) *ᵥ y := Matrix.mulVec_mulVec y N M
    simpa only [hNM, Matrix.one_mulVec] using hmul
  rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Positive non-vacuity witness: explicit non-diagonal rank-`2` matrices `M` and `Mstar` on
`Fin 2 × Fin 2` with `0 < ‖M - Mstar‖` and explicit compact SVDs verifying
`Matrix.balanced_procrustes_factor_le`. -/
theorem exists_balanced_procrustes_fin_two_witness :
    ∃ (M Mstar : Matrix (Fin 2) (Fin 2) ℝ) (D Dstar : CompactSVD 2 2 2),
      M.rank = 2 ∧ Mstar.rank = 2 ∧ M 0 1 ≠ 0 ∧ Mstar 0 1 ≠ 0 ∧ 0 < ‖M - Mstar‖ ∧
      D.IsCompactSVD M ∧ Dstar.IsCompactSVD Mstar ∧
      (∀ i : Fin 2, (1 : ℝ) ≤ Dstar.s i) ∧
      let X := D.U * diagonal (Real.sqrt ∘ D.s)
      let Y := D.V * diagonal (Real.sqrt ∘ D.s)
      let Xstar := Dstar.U * diagonal (Real.sqrt ∘ Dstar.s)
      let Ystar := Dstar.V * diagonal (Real.sqrt ∘ Dstar.s)
      ∃ R : Matrix.orthogonalGroup (Fin 2) ℝ,
        Real.sqrt (‖X * (R : Matrix (Fin 2) (Fin 2) ℝ) - Xstar‖ ^ 2 +
          ‖Y * (R : Matrix (Fin 2) (Fin 2) ℝ) - Ystar‖ ^ 2) ≤
          2 * Real.sqrt 2 * ‖M - Mstar‖ / Real.sqrt 1 := by
  let D : CompactSVD 2 2 2 := ⟨1, ![9, 1], givensFinTwo⟩
  let Dstar : CompactSVD 2 2 2 := ⟨givensFinTwo, ![4, 1], 1⟩
  let M : Matrix (Fin 2) (Fin 2) ℝ := D.eval
  let Mstar : Matrix (Fin 2) (Fin 2) ℝ := Dstar.eval
  have hD : D.IsCompactSVD M :=
    ⟨isOrthonormalCols_one, isOrthonormalCols_givensFinTwo,
      fun i ↦ by dsimp [D]; fin_cases i <;> norm_num, rfl⟩
  have hDstar : Dstar.IsCompactSVD Mstar :=
    ⟨isOrthonormalCols_givensFinTwo, isOrthonormalCols_one,
      fun i ↦ by dsimp [Dstar]; fin_cases i <;> norm_num, rfl⟩
  have hM_rank : M.rank = 2 :=
    rank_fin_two_of_isCompactSVD_pos hD fun i ↦ by dsimp [D]; fin_cases i <;> norm_num
  have hMstar_rank : Mstar.rank = 2 :=
    rank_fin_two_of_isCompactSVD_pos hDstar fun i ↦ by dsimp [Dstar]; fin_cases i <;> norm_num
  have hM01_val : M 0 1 = 36 / 5 := by
    simp [M, D, CompactSVD.eval_apply, givensFinTwo_def]
    norm_num
  have hMstar01_val : Mstar 0 1 = -(4 / 5) := by
    simp [Mstar, Dstar, CompactSVD.eval_apply, givensFinTwo_def]
  have hM01 : M 0 1 ≠ 0 := by rw [hM01_val]; norm_num
  have hMstar01 : Mstar 0 1 ≠ 0 := by rw [hMstar01_val]; norm_num
  have hdiff : 0 < ‖M - Mstar‖ := norm_pos_iff.mpr fun h ↦ by
    have h01 := congrFun (congrFun (sub_eq_zero.mp h) 0) 1
    rw [hM01_val, hMstar01_val] at h01
    norm_num at h01
  have hσ : ∀ i : Fin 2, (1 : ℝ) ≤ Dstar.s i := fun i ↦ by
    dsimp [Dstar]; fin_cases i <;> norm_num
  obtain ⟨R, hR⟩ := balanced_procrustes_factor_le (by omega : 1 ≤ 2) hD hDstar zero_lt_one hσ
  exact ⟨M, Mstar, D, Dstar, hM_rank, hMstar_rank, hM01, hMstar01, hdiff, hD, hDstar, hσ, R, hR⟩

/-- Sharpness witnesses on `Fin 2`:
1. Without the rank bound `M.rank ≤ r`, balanced rank-`1` factorization fails to reconstruct
   `1 : Matrix (Fin 2) (Fin 2) ℝ`.
2. Without a positive uniform lower bound `σmin`, no constant `C` independent of `σmin` can bound
   `‖X * R - Xstar‖ ^ 2 + ‖Y * R - Ystar‖ ^ 2 ≤ C * ‖M - Mstar‖ ^ 2` across orthogonal
   alignments `R`. -/
theorem not_balanced_procrustes_without_rank_bound_fin_two :
    ((balancedFactors (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).1 *
      (balancedFactors (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).2ᵀ ≠
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    ∀ C : ℝ, ∃ (M Mstar : Matrix (Fin 2) (Fin 2) ℝ) (D Dstar : CompactSVD 2 2 2),
      D.IsCompactSVD M ∧ Dstar.IsCompactSVD Mstar ∧ (∀ i : Fin 2, 0 < Dstar.s i) ∧
      0 < ‖M - Mstar‖ ∧
      let X := D.U * diagonal (Real.sqrt ∘ D.s)
      let Y := D.V * diagonal (Real.sqrt ∘ D.s)
      let Xstar := Dstar.U * diagonal (Real.sqrt ∘ Dstar.s)
      let Ystar := Dstar.V * diagonal (Real.sqrt ∘ Dstar.s)
      ∀ R : Matrix.orthogonalGroup (Fin 2) ℝ,
        C * ‖M - Mstar‖ ^ 2 <
          ‖X * (R : Matrix (Fin 2) (Fin 2) ℝ) - Xstar‖ ^ 2 +
            ‖Y * (R : Matrix (Fin 2) (Fin 2) ℝ) - Ystar‖ ^ 2 := by
  refine ⟨fun h ↦ ?_, fun C ↦ ?_⟩
  · have h1 := balancedFactors_rank_le (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
    rw [h, Matrix.rank_one, Fintype.card_fin] at h1
    omega
  · let ε : ℝ := 1 / (2 * max C 1 + 2)
    have hε_pos : 0 < ε := by positivity
    have hε_bound : C * (4 * ε ^ 2) < 2 * ε := by
      have hC_le : C ≤ max C 1 := le_max_left _ _
      have hden : 0 < 2 * max C 1 + 2 := by positivity
      have hmul : C * (2 * ε) ≤ 2 * max C 1 / (2 * max C 1 + 2) := by
        calc
          C * (2 * ε) = 2 * C / (2 * max C 1 + 2) := by dsimp [ε]; ring
          _ ≤ 2 * max C 1 / (2 * max C 1 + 2) :=
            div_le_div_of_nonneg_right (by linarith) hden.le
      have hlt : 2 * max C 1 / (2 * max C 1 + 2) < 1 := by
        rw [div_lt_one hden]
        linarith
      nlinarith
    let U : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
    have hU : U.IsOrthonormalCols := by
      rw [isOrthonormalCols_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    let D : CompactSVD 2 2 2 := ⟨U, ![1, ε], 1⟩
    let Dstar : CompactSVD 2 2 2 := ⟨1, ![1, ε], 1⟩
    let M : Matrix (Fin 2) (Fin 2) ℝ := D.eval
    let Mstar : Matrix (Fin 2) (Fin 2) ℝ := Dstar.eval
    have hD : D.IsCompactSVD M :=
      ⟨hU, isOrthonormalCols_one,
        fun i ↦ by dsimp [D]; fin_cases i <;> [norm_num; exact hε_pos.le], rfl⟩
    have hDstar : Dstar.IsCompactSVD Mstar :=
      ⟨isOrthonormalCols_one, isOrthonormalCols_one,
        fun i ↦ by dsimp [Dstar]; fin_cases i <;> [norm_num; exact hε_pos.le], rfl⟩
    have hs_pos : ∀ i : Fin 2, 0 < Dstar.s i := fun i ↦ by
      dsimp [Dstar]; fin_cases i <;> [norm_num; exact hε_pos]
    have hdiff_mat : M - Mstar = diagonal ![0, -(2 * ε)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, Mstar, D, Dstar, U, CompactSVD.eval_apply]
      ring
    have hdiff_sq : ‖M - Mstar‖ ^ 2 = 4 * ε ^ 2 := by
      rw [hdiff_mat, frobenius_norm_sq_eq_sum_sq]
      simp [Fin.sum_univ_two]
      ring
    have hdiff_pos : 0 < ‖M - Mstar‖ := norm_pos_iff.mpr fun h ↦ by
      rw [h, norm_zero, zero_pow two_ne_zero] at hdiff_sq
      linarith [sq_pos_of_pos hε_pos]
    refine ⟨M, Mstar, D, Dstar, hD, hDstar, hs_pos, hdiff_pos, fun R ↦ ?_⟩
    let Rmat : Matrix (Fin 2) (Fin 2) ℝ := R
    have hX_lb : ((-Real.sqrt ε * Rmat 1 1 - Real.sqrt ε) ^ 2) ≤
        ‖D.U * diagonal (Real.sqrt ∘ D.s) * Rmat -
          Dstar.U * diagonal (Real.sqrt ∘ Dstar.s)‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      have hent : (D.U * diagonal (Real.sqrt ∘ D.s) * Rmat -
          Dstar.U * diagonal (Real.sqrt ∘ Dstar.s)) 1 1 =
          -Real.sqrt ε * Rmat 1 1 - Real.sqrt ε := by
        simp [D, Dstar, U, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← hent]
      have hrow : ∑ j : Fin 2,
          ((D.U * diagonal (Real.sqrt ∘ D.s) * Rmat -
            Dstar.U * diagonal (Real.sqrt ∘ Dstar.s)) 1 j) ^ 2 ≥ _ :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 2))
      exact le_trans hrow (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        sq_nonneg _) (Finset.mem_univ (1 : Fin 2)))
    have hY_lb : ((Real.sqrt ε * Rmat 1 1 - Real.sqrt ε) ^ 2) ≤
        ‖D.V * diagonal (Real.sqrt ∘ D.s) * Rmat -
          Dstar.V * diagonal (Real.sqrt ∘ Dstar.s)‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      have hent : (D.V * diagonal (Real.sqrt ∘ D.s) * Rmat -
          Dstar.V * diagonal (Real.sqrt ∘ Dstar.s)) 1 1 =
          Real.sqrt ε * Rmat 1 1 - Real.sqrt ε := by
        simp [D, Dstar, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← hent]
      have hrow : ∑ j : Fin 2,
          ((D.V * diagonal (Real.sqrt ∘ D.s) * Rmat -
            Dstar.V * diagonal (Real.sqrt ∘ Dstar.s)) 1 j) ^ 2 ≥ _ :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 2))
      exact le_trans hrow (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        sq_nonneg _) (Finset.mem_univ (1 : Fin 2)))
    have hsum_ge : 2 * ε ≤ (-Real.sqrt ε * Rmat 1 1 - Real.sqrt ε) ^ 2 +
        (Real.sqrt ε * Rmat 1 1 - Real.sqrt ε) ^ 2 := by
      have hid : (-Real.sqrt ε * Rmat 1 1 - Real.sqrt ε) ^ 2 +
          (Real.sqrt ε * Rmat 1 1 - Real.sqrt ε) ^ 2 =
          2 * (Real.sqrt ε ^ 2) * (Rmat 1 1 ^ 2 + 1) := by ring
      rw [hid, Real.sq_sqrt hε_pos.le]
      nlinarith [sq_nonneg (Rmat 1 1)]
    rw [hdiff_sq]
    linarith

end Witnesses

end Matrix
