module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import TauCeti.Analysis.InnerProductSpace.SingularValues.Planar
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Spectral-Gap Uniqueness in the Eckart–Young–Mirsky Theorem

This module develops the exact rank, unconditional spectral and Frobenius optimality, and
spectral-gap Frobenius uniqueness of the truncated singular-value approximant
`Matrix.truncatedSVD` for rectangular matrices over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

1. **Action, singular spectrum, and exact rank of `Matrix.truncatedSVD`**:
   operator action on `EuclideanSpace 𝕜 n` and on `LinearMap.rightSingularBasis`, singular-value
   truncation formula `(toEuclideanLin (A.truncatedSVD r)).singularValues i =
   if i < r then (toEuclideanLin A).singularValues i else 0`, squared Frobenius norm of the
   retained head, fixed-point and idempotence laws, and exact rank `(A.truncatedSVD r).rank = r`
   whenever the first `r` singular values are positive or whenever `1 ≤ r` and
   `σ_r(A) < σ_{r - 1}(A)`.
2. **Unconditional operator-norm and Frobenius Eckart–Young–Mirsky optimality**:
   for every `B : Matrix m n 𝕜` with `B.rank ≤ r`,
   `‖A - A.truncatedSVD r‖_2 = σ_r(A) ≤ ‖A - B‖_2` and
   `‖A - A.truncatedSVD r‖_F = √(∑_{j ≥ r} σ_j(A)^2) ≤ ‖A - B‖_F`, packaged as `IsLeast`
   characterizations on `{B | B.rank ≤ r}` in both norms.
3. **Spectral-gap Frobenius uniqueness via Hilbert–Schmidt range projection**:
   when `1 ≤ r` and `σ_r(A) < σ_{r - 1}(A)` (or `r = 0`), any `B` of rank at most `r` satisfying
   `‖A - B‖_F ≤ ‖A - A.truncatedSVD r‖_F` equals `A.truncatedSVD r`, yielding `∃!` uniqueness of
   the best rank-at-most-`r` Frobenius approximation.
4. **Sharpness of the strict spectral-gap hypothesis on `Matrix (Fin 2) (Fin 2) ℝ`**:
   the identity matrix `1 : Matrix (Fin 2) (Fin 2) ℝ` satisfies `σ_0(I_2) = σ_1(I_2) = 1`, and the
   distinct rank-`1` projections `diag(1, 0)` and `diag(0, 1)` both attain the minimal rank-`≤ 1`
   Frobenius error `1`, alongside the positive spectral-gap witness `diag(2, 1)`.

## Main results

- `PaperLib.Matrix.toEuclideanLin_truncatedSVD`,
  `PaperLib.Matrix.toEuclideanLin_truncatedSVD_rightSingularBasis`,
  `PaperLib.Matrix.zero_truncatedSVD`, `PaperLib.Matrix.singularValues_truncatedSVD`,
  `PaperLib.Matrix.frobenius_norm_truncatedSVD_sq`,
  `PaperLib.Matrix.truncatedSVD_eq_self_of_rank_le`,
  `PaperLib.Matrix.truncatedSVD_of_card_right_le`,
  `PaperLib.Matrix.truncatedSVD_of_card_left_le`, `PaperLib.Matrix.truncatedSVD_idem`.
- `PaperLib.Matrix.rank_truncatedSVD_eq_of_forall_pos`,
  `PaperLib.Matrix.rank_truncatedSVD_eq`.
- `PaperLib.Matrix.singularValues_le_l2_opNorm_sub_of_rank_le`,
  `PaperLib.Matrix.l2_opNorm_sub_truncatedSVD_le_of_rank_le`,
  `PaperLib.Matrix.isLeast_l2_opNorm_sub_rank_le`,
  `PaperLib.Matrix.frobenius_norm_sub_truncatedSVD`,
  `PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le`,
  `PaperLib.Matrix.isLeast_frobenius_norm_sub_rank_le`.
- `PaperLib.Matrix.eq_truncatedSVD_of_rank_le_of_frobenius_norm_le`,
  `PaperLib.Matrix.eq_truncatedSVD_of_rank_le_of_frobenius_norm_le'`,
  `PaperLib.Matrix.rank_le_and_forall_frobenius_norm_sub_le_iff_eq_truncatedSVD`,
  `PaperLib.Matrix.existsUnique_rank_le_frobenius_norm_sub_le`.
- `PaperLib.Matrix.singularValues_one_fin_two`,
  `PaperLib.Matrix.exists_distinct_best_rank_one_frobenius_one_fin_two`,
  `PaperLib.Matrix.truncatedSVD_diagonal_two_one_fin_two`.

## References

- Carl Eckart and Gale Young, *The Approximation of One Matrix by Another of Lower Rank*,
  Psychometrika 1 (1936), no. 3, 211–218, DOI: `10.1007/bf02288367`.
- G. H. Golub, Alan Hoffman, and G. W. Stewart, *A generalization of the Eckart–Young–Mirsky
  matrix approximation theorem*, Linear Algebra and its Applications 88–89 (1987), 317–327,
  DOI: `10.1016/0024-3795(87)90114-5`.
- James W. Demmel, *Applied Numerical Linear Algebra*, Society for Industrial and Applied
  Mathematics, 1997, DOI: `10.1137/1.9781611971446`.
* Stephen Becker, *Singular value soft-thresholding via the polar decomposition*,
  arXiv:2607.22484 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Operator action, singular spectrum, and exact rank of `Matrix.truncatedSVD` -/

section TruncatedSVDBasic

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_norm_toEuclideanLin_sq {ι : Type*} [Fintype ι]
    (X : Matrix m n 𝕜) (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 n)) :
    ‖X‖ ^ 2 = ∑ i, ‖toEuclideanLin X (b i)‖ ^ 2 := by
  let e := EuclideanSpace.basisFun n 𝕜
  let f := EuclideanSpace.basisFun m 𝕜
  have hF : ‖X‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
      (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) (toEuclideanLin X) := by
    rw [← LinearMap.frobenius_norm_toMatrix _ e f, toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  rw [hF, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]

/-- The Euclidean linear operator of `A.truncatedSVD r` is `A.toEuclideanLin` composed on the right
with the orthogonal projection onto the span of the first `r` right singular vectors of `A`. -/
@[simp, grind =]
theorem toEuclideanLin_truncatedSVD (A : Matrix m n 𝕜) (r : ℕ) :
    toEuclideanLin (A.truncatedSVD r) =
      A.toEuclideanLin ∘ₗ
        ((A.toEuclideanLin.rightSingularBasis.spanIndices {i | (i : ℕ) < r}).starProjection :
          EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) := by
  rw [truncatedSVD_def, toEuclideanLin.apply_symm_apply]

/-- On the `i`-th right singular vector of `A`, `A.truncatedSVD r` agrees with `A` when `i < r`
and vanishes when `r ≤ i`. -/
theorem toEuclideanLin_truncatedSVD_rightSingularBasis (A : Matrix m n 𝕜) (r : ℕ)
    (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
    toEuclideanLin (A.truncatedSVD r) (A.toEuclideanLin.rightSingularBasis i) =
      if (i : ℕ) < r then A.toEuclideanLin (A.toEuclideanLin.rightSingularBasis i) else 0 := by
  let v := A.toEuclideanLin.rightSingularBasis
  let V := v.spanIndices {j | (j : ℕ) < r}
  rw [toEuclideanLin_truncatedSVD, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  by_cases hi : (i : ℕ) < r
  · simp only [hi, ↓reduceIte]
    rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hi)]
  · have horth : v i ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi
    simp only [hi, ↓reduceIte]
    rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero]

/-- The rank-`r` truncated singular-value approximant of the zero matrix is `0`. -/
@[simp, grind =]
theorem zero_truncatedSVD (r : ℕ) : (0 : Matrix m n 𝕜).truncatedSVD r = 0 := by
  refine toEuclideanLin.injective ?_
  rw [toEuclideanLin_truncatedSVD, map_zero, LinearMap.zero_comp]

/-- Singular values of `A.truncatedSVD r`: the first `r` singular values match those of `A`, and
all singular values from index `r` onward vanish. -/
theorem singularValues_truncatedSVD (A : Matrix m n 𝕜) (r i : ℕ) :
    (toEuclideanLin (A.truncatedSVD r)).singularValues i =
      if i < r then (toEuclideanLin A).singularValues i else 0 := by
  let L := A.toEuclideanLin
  let T := (A.truncatedSVD r).toEuclideanLin
  let v := L.rightSingularBasis
  have hTv (idx : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
      T (v idx) = if (idx : ℕ) < r then L (v idx) else 0 :=
    toEuclideanLin_truncatedSVD_rightSingularBasis A r idx
  rcases lt_or_ge i (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) with hi | hi
  · let μ : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) → ℝ :=
      fun j ↦ if (j : ℕ) < r then L.singularValues j ^ 2 else 0
    have hμ : Antitone μ := fun j₁ j₂ hj ↦ by
      dsimp only [μ]
      by_cases h₂ : (j₂ : ℕ) < r
      · have h₁ : (j₁ : ℕ) < r := lt_of_le_of_lt hj h₂
        simp only [h₁, h₂, ↓reduceIte]
        exact L.sq_singularValues_antitone hj
      · simp only [h₂, ↓reduceIte]
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
    have heig (j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
        (LinearMap.adjoint T ∘ₗ T) (v j) = (μ j : 𝕜) • v j := by
      refine v.toBasis.ext_elem fun k ↦ ?_
      rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply,
        LinearMap.adjoint_inner_right, inner_smul_right, hTv k, hTv j]
      by_cases hj : (j : ℕ) < r
      · by_cases hk : (k : ℕ) < r
        · simp only [hj, hk, ↓reduceIte, μ]
          have hinner := L.inner_apply_rightSingularBasis k (v j)
          rw [orthonormal_iff_ite.mp v.orthonormal]
          change ⟪L (L.rightSingularBasis k), L (L.rightSingularBasis j)⟫_𝕜 = _
          rw [hinner, orthonormal_iff_ite.mp v.orthonormal]
          rcases eq_or_ne k j with rfl | hkj
          · simp
          · simp [hkj]
        · have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
          simp [hj, hk, μ, orthonormal_iff_ite.mp v.orthonormal, hkj]
      · simp [hj, μ]
    have hsq := T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis v hμ heig ⟨i, hi⟩
    have hrhs_nonneg : 0 ≤ (if i < r then L.singularValues i else 0) := by
      split_ifs
      · exact L.singularValues_nonneg i
      · exact le_rfl
    refine (sq_eq_sq₀ (T.singularValues_nonneg i) hrhs_nonneg).mp ?_
    simpa only [Fin.val_mk, μ, ite_pow, zero_pow two_ne_zero] using hsq
  · rw [T.singularValues_of_finrank_le hi]
    split_ifs
    · exact (L.singularValues_of_finrank_le hi).symm
    · rfl

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of `A.truncatedSVD r`: it equals the head sum `∑_{j < r} σ_j(A) ^ 2`. -/
theorem frobenius_norm_truncatedSVD_sq (A : Matrix m n 𝕜) (r : ℕ) :
    ‖A.truncatedSVD r‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ (j : ℕ) < r),
        ((toEuclideanLin A).singularValues j) ^ 2 := by
  let L := A.toEuclideanLin
  let v := L.rightSingularBasis
  rw [frobenius_norm_sq_eq_sum_norm_toEuclideanLin_sq (A.truncatedSVD r) v]
  have happly (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
      ‖toEuclideanLin (A.truncatedSVD r) (v i)‖ ^ 2 =
        if (i : ℕ) < r then L.singularValues i ^ 2 else 0 := by
    rw [toEuclideanLin_truncatedSVD_rightSingularBasis]
    split_ifs
    · rw [L.norm_apply_rightSingularBasis]
    · simp
  simp_rw [happly, ← Finset.sum_filter]
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  have hm : Module.finrank 𝕜 (EuclideanSpace 𝕜 m) = Fintype.card m := finrank_euclideanSpace
  have hle : min (Fintype.card n) (Fintype.card m) ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) :=
    hn ▸ Nat.min_le_left _ _
  symm
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.castLE hle j) ?_ ?_ ?_ ?_
  · intro j hj _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] at hj ⊢
    exact hj
  · intro _ _ _ _ _ _ h
    exact Fin.castLE_injective hle h
  · intro i hi hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have him : (i : ℕ) < min (Fintype.card n) (Fintype.card m) := by
      refine lt_min (hn ▸ i.isLt) (lt_of_not_ge fun hge ↦ hne ?_)
      rw [L.singularValues_of_finrank_le_right (hm ▸ hge), zero_pow two_ne_zero]
    exact ⟨⟨i, him⟩, by simp [hi], hne, by ext; rfl⟩
  · intro _ _ _
    rfl

/-- If `A.rank ≤ r`, then `A.truncatedSVD r = A`. -/
theorem truncatedSVD_eq_self_of_rank_le {A : Matrix m n 𝕜} {r : ℕ} (hA : A.rank ≤ r) :
    A.truncatedSVD r = A := by
  open scoped Matrix.Norms.L2Operator in
  have h0 : ‖A - A.truncatedSVD r‖ = 0 := by
    rw [A.l2_opNorm_sub_truncatedSVD r, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin]
    exact hA
  open scoped Matrix.Norms.L2Operator in
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-- If `Fintype.card n ≤ r`, then `A.truncatedSVD r = A`. -/
theorem truncatedSVD_of_card_right_le (A : Matrix m n 𝕜) {r : ℕ} (hr : Fintype.card n ≤ r) :
    A.truncatedSVD r = A :=
  truncatedSVD_eq_self_of_rank_le (A.rank_le_card_width.trans hr)

/-- If `Fintype.card m ≤ r`, then `A.truncatedSVD r = A`. -/
theorem truncatedSVD_of_card_left_le (A : Matrix m n 𝕜) {r : ℕ} (hr : Fintype.card m ≤ r) :
    A.truncatedSVD r = A :=
  truncatedSVD_eq_self_of_rank_le (A.rank_le_card_height.trans hr)

/-- Rank-`r` singular-value truncation is idempotent: `(A.truncatedSVD r).truncatedSVD r =
A.truncatedSVD r`. -/
@[simp, grind =]
theorem truncatedSVD_idem (A : Matrix m n 𝕜) (r : ℕ) :
    (A.truncatedSVD r).truncatedSVD r = A.truncatedSVD r :=
  truncatedSVD_eq_self_of_rank_le (A.rank_truncatedSVD_le r)

/-- If the first `r` singular values of `A` are strictly positive, then `(A.truncatedSVD r).rank`
is exactly `r`. -/
theorem rank_truncatedSVD_eq_of_forall_pos (A : Matrix m n 𝕜) {r : ℕ}
    (hpos : ∀ i < r, 0 < (toEuclideanLin A).singularValues i) :
    (A.truncatedSVD r).rank = r := by
  refine le_antisymm (A.rank_truncatedSVD_le r) ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Nat.zero_le _
  · by_contra! hlt
    have h0 : (toEuclideanLin (A.truncatedSVD r)).singularValues (A.truncatedSVD r).rank = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← rank_eq_finrank_range_toEuclideanLin]
    rw [singularValues_truncatedSVD] at h0
    simp only [hlt, ↓reduceIte] at h0
    exact (hpos _ hlt).ne' h0

/-- **Exact rank under a strict singular-value gap.** If `1 ≤ r` and `σ_r(A) < σ_{r - 1}(A)`,
then `(A.truncatedSVD r).rank = r`. -/
theorem rank_truncatedSVD_eq (A : Matrix m n 𝕜) {r : ℕ} (hr : 1 ≤ r)
    (hgap : (toEuclideanLin A).singularValues r < (toEuclideanLin A).singularValues (r - 1)) :
    (A.truncatedSVD r).rank = r := by
  refine rank_truncatedSVD_eq_of_forall_pos A fun i hi ↦ ?_
  have hpos : 0 < (toEuclideanLin A).singularValues (r - 1) :=
    lt_of_le_of_lt ((toEuclideanLin A).singularValues_nonneg r) hgap
  exact lt_of_lt_of_le hpos ((toEuclideanLin A).singularValues_antitone (by omega))

end TruncatedSVDBasic

/-! ### 2. Unconditional spectral and Frobenius Eckart–Young–Mirsky optimality -/

section Optimality

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- **Spectral Eckart–Young–Mirsky lower bound.** For every `B : Matrix m n 𝕜` with `B.rank ≤ r`,
`(toEuclideanLin A).singularValues r ≤ ‖A - B‖` in the Euclidean spectral operator norm. -/
theorem singularValues_le_l2_opNorm_sub_of_rank_le (A : Matrix m n 𝕜) {B : Matrix m n 𝕜}
    {r : ℕ} (hB : B.rank ≤ r) :
    (toEuclideanLin A).singularValues r ≤ ‖A - B‖ := by
  have hB0 : (toEuclideanLin B).singularValues r = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin]
    exact hB
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    (toEuclideanLin A) (toEuclideanLin B) r
  rw [hB0, sub_zero, abs_of_nonneg (LinearMap.singularValues_nonneg _ _), ← map_sub] at hweyl
  simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply] using hweyl

open scoped Matrix.Norms.L2Operator in
/-- **Spectral optimality of `Matrix.truncatedSVD`.** For every `B : Matrix m n 𝕜` with
`B.rank ≤ r`, `‖A - A.truncatedSVD r‖ ≤ ‖A - B‖` in the Euclidean spectral operator norm. -/
theorem l2_opNorm_sub_truncatedSVD_le_of_rank_le (A : Matrix m n 𝕜) {B : Matrix m n 𝕜}
    {r : ℕ} (hB : B.rank ≤ r) :
    ‖A - A.truncatedSVD r‖ ≤ ‖A - B‖ := by
  rw [A.l2_opNorm_sub_truncatedSVD r]
  exact singularValues_le_l2_opNorm_sub_of_rank_le A hB

open scoped Matrix.Norms.L2Operator in
/-- `‖A - A.truncatedSVD r‖` is the least Euclidean spectral approximation error to `A` over all
matrices of rank at most `r`. -/
theorem isLeast_l2_opNorm_sub_rank_le (A : Matrix m n 𝕜) (r : ℕ) :
    IsLeast ((fun B : Matrix m n 𝕜 ↦ ‖A - B‖) '' {B | B.rank ≤ r}) ‖A - A.truncatedSVD r‖ :=
  ⟨⟨A.truncatedSVD r, A.rank_truncatedSVD_le r, rfl⟩,
    by rintro _ ⟨B, hB, rfl⟩; exact l2_opNorm_sub_truncatedSVD_le_of_rank_le A hB⟩

open scoped Matrix.Norms.Frobenius in
/-- Unsquared Frobenius error formula for `A.truncatedSVD r`:
`‖A - A.truncatedSVD r‖ = √(∑_{j ≥ r} σ_j(A) ^ 2)`. -/
theorem frobenius_norm_sub_truncatedSVD (A : Matrix m n 𝕜) (r : ℕ) :
    ‖A - A.truncatedSVD r‖ =
      √(∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ r ≤ (j : ℕ)),
        ((toEuclideanLin A).singularValues j) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), A.frobenius_norm_sub_truncatedSVD_sq r]

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius optimality of `Matrix.truncatedSVD`.** For every `B : Matrix m n 𝕜` with
`B.rank ≤ r`, `‖A - A.truncatedSVD r‖ ≤ ‖A - B‖` in the Frobenius norm. -/
theorem frobenius_norm_sub_truncatedSVD_le_of_rank_le (A : Matrix m n 𝕜) {B : Matrix m n 𝕜}
    {r : ℕ} (hB : B.rank ≤ r) :
    ‖A - A.truncatedSVD r‖ ≤ ‖A - B‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp <|
    (A.frobenius_norm_sub_truncatedSVD_sq r).trans_le
      (A.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hB)

open scoped Matrix.Norms.Frobenius in
/-- `‖A - A.truncatedSVD r‖` is the least Frobenius approximation error to `A` over all matrices
of rank at most `r`. -/
theorem isLeast_frobenius_norm_sub_rank_le (A : Matrix m n 𝕜) (r : ℕ) :
    IsLeast ((fun B : Matrix m n 𝕜 ↦ ‖A - B‖) '' {B | B.rank ≤ r}) ‖A - A.truncatedSVD r‖ :=
  ⟨⟨A.truncatedSVD r, A.rank_truncatedSVD_le r, rfl⟩,
    by rintro _ ⟨B, hB, rfl⟩; exact frobenius_norm_sub_truncatedSVD_le_of_rank_le A hB⟩

end Optimality

/-! ### 3. Spectral-gap uniqueness of best low-rank Frobenius approximations -/

section FrobeniusUniqueness

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Parseval trace identity for an orthogonal projection on a finite-dimensional inner product
space: the sum of squared norms of `W.starProjection (u k)` over any orthonormal basis `u` equals
`Module.finrank 𝕜 W`. -/
private lemma sum_norm_starProjection_sq_eq_finrank {F ι : Type*}
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [Fintype ι]
    (W : Submodule 𝕜 F) (u : OrthonormalBasis ι 𝕜 F) :
    ∑ k, ‖W.starProjection (u k)‖ ^ 2 = (Module.finrank 𝕜 W : ℝ) := by
  let w := stdOrthonormalBasis 𝕜 W
  have hterm (k : ι) :
      ‖W.starProjection (u k)‖ ^ 2 = ∑ j, ‖⟪u k, (w j : F)⟫_𝕜‖ ^ 2 := by
    have hnorm : ‖W.starProjection (u k)‖ ^ 2 = ‖W.orthogonalProjectionOnto (u k)‖ ^ 2 := by
      rw [← Submodule.coe_orthogonalProjectionOnto_apply]
      rfl
    rw [hnorm, ← w.sum_sq_norm_inner_right (W.orthogonalProjectionOnto (u k))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : ⟪w j, W.orthogonalProjectionOnto (u k)⟫_𝕜 = ⟪(w j : F), u k⟫_𝕜 := by
      change ⟪(w j : F), (W.orthogonalProjectionOnto (u k) : F)⟫_𝕜 = _
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (w j).property]
    rw [hinner, norm_inner_symm]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hunit (j : Fin (Module.finrank 𝕜 W)) : ∑ k, ‖⟪u k, (w j : F)⟫_𝕜‖ ^ 2 = 1 := by
    rw [u.sum_sq_norm_inner_right]
    change ‖w j‖ ^ 2 = 1
    rw [w.norm_eq_one, one_pow]
  simp [hunit]

/-- For a unit vector `z`, Pythagoras decomposes `1 = ‖W.starProjection z‖ ^ 2 +
‖z - W.starProjection z‖ ^ 2`. -/
private lemma norm_sub_starProjection_sq_of_norm_eq_one {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (W : Submodule 𝕜 F) {z : F} (hz : ‖z‖ = 1) :
    ‖z - W.starProjection z‖ ^ 2 = 1 - ‖W.starProjection z‖ ^ 2 := by
  have horth : ⟪W.starProjection z, z - W.starProjection z⟫_𝕜 = 0 :=
    Submodule.inner_right_of_mem_orthogonal (W.starProjection_apply_mem z)
      (W.sub_starProjection_mem_orthogonal z)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (W.starProjection z) (z - W.starProjection z) horth
  rw [add_sub_cancel, hz] at hpyth
  simp only [← sq] at hpyth
  linarith

open scoped Matrix.Norms.Frobenius in
/-- Pythagorean Frobenius residual decomposition along `W = LinearMap.range B.toEuclideanLin`:
with `M = toEuclideanLin.symm (W.starProjection ∘ₗ A.toEuclideanLin)`, we have `M.rank ≤ B.rank`
and `‖A - B‖ ^ 2 = ‖A - M‖ ^ 2 + ‖M - B‖ ^ 2`. -/
private lemma frobenius_norm_sub_sq_eq_range_starProjection (A B : Matrix m n 𝕜) :
    let W := LinearMap.range B.toEuclideanLin
    let M := toEuclideanLin.symm
      ((W.starProjection : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m) ∘ₗ A.toEuclideanLin)
    M.rank ≤ B.rank ∧ ‖A - B‖ ^ 2 = ‖A - M‖ ^ 2 + ‖M - B‖ ^ 2 := by
  intro W M
  have hM : toEuclideanLin M =
      (W.starProjection : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m) ∘ₗ A.toEuclideanLin :=
    toEuclideanLin.apply_symm_apply _
  refine ⟨?_, ?_⟩
  · rw [rank_eq_finrank_range_toEuclideanLin M, rank_eq_finrank_range_toEuclideanLin B, hM]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, rfl⟩
    exact W.starProjection_apply_mem (A.toEuclideanLin x)
  · let e := EuclideanSpace.basisFun n 𝕜
    rw [frobenius_norm_sq_eq_sum_norm_toEuclideanLin_sq (A - B) e,
      frobenius_norm_sq_eq_sum_norm_toEuclideanLin_sq (A - M) e,
      frobenius_norm_sq_eq_sum_norm_toEuclideanLin_sq (M - B) e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : toEuclideanLin (A - B) (e i) =
        toEuclideanLin (A - M) (e i) + toEuclideanLin (M - B) (e i) := by
      simp [map_sub]
    have h1 : toEuclideanLin (A - M) (e i) ∈ Wᗮ := by
      simpa only [map_sub, LinearMap.sub_apply, hM, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe] using W.sub_starProjection_mem_orthogonal (A.toEuclideanLin _)
    have h2 : toEuclideanLin (M - B) (e i) ∈ W := by
      rw [map_sub, LinearMap.sub_apply, hM, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      exact W.sub_mem (W.starProjection_apply_mem _) (LinearMap.mem_range_self _ _)
    rw [hsplit]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (Submodule.inner_left_of_mem_orthogonal h2 h1)

open scoped Matrix.Norms.Frobenius in
/-- Expansion of `‖A - P_W A‖_F ^ 2` in an orthonormal basis `u` extending the nonzero left
singular vectors of `A.toEuclideanLin`. -/
private lemma frobenius_norm_sub_proj_sq_eq_sum (A : Matrix m n 𝕜)
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 m))
    (u : OrthonormalBasis (Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 m))) 𝕜 (EuclideanSpace 𝕜 m))
    (hu : ∀ (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)))
      (j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 m))),
      (i : ℕ) = j → A.toEuclideanLin.singularValues i ≠ 0 →
      u j = A.toEuclideanLin.leftSingularVector i) :
    ‖A - toEuclideanLin.symm
        ((W.starProjection : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m) ∘ₗ
          A.toEuclideanLin)‖ ^ 2 =
      ∑ k : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 m)),
        (A.toEuclideanLin.singularValues k) ^ 2 * (1 - ‖W.starProjection (u k)‖ ^ 2) := by
  set L := A.toEuclideanLin
  set M := toEuclideanLin.symm
    ((W.starProjection : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m) ∘ₗ L)
  have hM_lin : toEuclideanLin M =
      (W.starProjection : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m) ∘ₗ L :=
    toEuclideanLin.apply_symm_apply _
  let v := L.rightSingularBasis
  rw [frobenius_norm_sq_eq_sum_norm_toEuclideanLin_sq (A - M) v]
  have hterm (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
      ‖toEuclideanLin (A - M) (v i)‖ ^ 2 =
        if hi : (i : ℕ) < Module.finrank 𝕜 (EuclideanSpace 𝕜 m) then
          L.singularValues i ^ 2 * (1 - ‖W.starProjection (u ⟨i, hi⟩)‖ ^ 2)
        else 0 := by
    rw [map_sub, LinearMap.sub_apply, hM_lin, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    by_cases hσ : L.singularValues i = 0
    · rw [(L.apply_rightSingularBasis_eq_zero_iff).mpr hσ, map_zero, sub_zero, norm_zero,
        zero_pow two_ne_zero]
      split_ifs <;> simp [hσ]
    · have hi : (i : ℕ) < Module.finrank 𝕜 (EuclideanSpace 𝕜 m) :=
        lt_of_not_ge fun hge ↦ hσ (L.singularValues_of_finrank_le_right hge)
      rw [dite_eq_left_of_eq_true (eq_true hi), L.apply_rightSingularBasis i,
        ← hu i ⟨i, hi⟩ rfl hσ, map_smul, ← smul_sub, norm_smul, mul_pow, RCLike.norm_ofReal,
        sq_abs, norm_sub_starProjection_sq_of_norm_eq_one W (u.norm_eq_one ⟨i, hi⟩)]
  simp_rw [hterm]
  refine Finset.sum_bij_ne_zero
    (fun i _ hne ↦ ⟨i, by
      by_contra hge
      exact hne (dite_eq_right_of_eq_false (eq_false hge))⟩)
    ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro i₁ _ _ i₂ _ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro k _ hne
    have hk_E : (k : ℕ) < Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by
      refine lt_of_not_ge fun hge ↦ hne ?_
      rw [L.singularValues_of_finrank_le hge, zero_pow two_ne_zero, zero_mul]
    have hne' : (if hi : (k : ℕ) < Module.finrank 𝕜 (EuclideanSpace 𝕜 m) then
        L.singularValues k ^ 2 * (1 - ‖W.starProjection (u ⟨k, hi⟩)‖ ^ 2) else 0) ≠ 0 := by
      rwa [dite_eq_left_of_eq_true (eq_true k.isLt)]
    exact ⟨⟨k, hk_E⟩, Finset.mem_univ _, hne', by ext; rfl⟩
  · intro i _ hne
    have hi : (i : ℕ) < Module.finrank 𝕜 (EuclideanSpace 𝕜 m) := by
      by_contra hge
      exact hne (dite_eq_right_of_eq_false (eq_false hge))
    exact dite_eq_left_of_eq_true (eq_true hi)

open scoped Matrix.Norms.Frobenius in
/-- Reindexing the tail squared singular-value sum of `A` over
`Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 m))`. -/
private lemma frobenius_norm_sub_truncatedSVD_sq_eq_sum_finrank_left (A : Matrix m n 𝕜) (r : ℕ) :
    ‖A - A.truncatedSVD r‖ ^ 2 =
      ∑ k ∈ Finset.univ.filter
          (fun k : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 m)) ↦ r ≤ (k : ℕ)),
        (A.toEuclideanLin.singularValues k) ^ 2 := by
  set L := A.toEuclideanLin
  rw [A.frobenius_norm_sub_truncatedSVD_sq r]
  have hm : Module.finrank 𝕜 (EuclideanSpace 𝕜 m) = Fintype.card m := finrank_euclideanSpace
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  have hle : min (Fintype.card n) (Fintype.card m) ≤
      Module.finrank 𝕜 (EuclideanSpace 𝕜 m) := hm ▸ Nat.min_le_right _ _
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.castLE hle j) ?_ ?_ ?_ ?_
  · intro j hj _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] at hj ⊢
    exact hj
  · intro _ _ _ _ _ _ h; exact Fin.castLE_injective hle h
  · intro k hk hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkn : (k : ℕ) < min (Fintype.card n) (Fintype.card m) := by
      refine lt_min (lt_of_not_ge fun hge ↦ hne ?_) (hm ▸ k.isLt)
      rw [L.singularValues_of_finrank_le (hn ▸ hge), zero_pow two_ne_zero]
    exact ⟨⟨k, hkn⟩, by simp [hk], hne, by ext; rfl⟩
  · intro _ _ _; rfl

/-- Scalar spectral-gap rigidity for projection weights `θ : Fin m' → [0, 1]`: if `∑ k, θ k = d ≤ r`
and `∑ k, σ_k^2 (1 - θ_k) = ∑_{k ≥ r} σ_k^2` under `σ_r < σ_{r - 1}` (`1 ≤ r ≤ m'`), then
`θ_k = 1` for all `k < r` and `θ_k = 0` for all `r ≤ k`. -/
private lemma eq_one_and_eq_zero_of_singularValue_gap {m' r d : ℕ} (hr : 1 ≤ r) (hr_le : r ≤ m')
    (hd : d ≤ r) {σ : ℕ → ℝ} (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone fun i ↦ σ i ^ 2)
    (hgap : σ r < σ (r - 1)) {θ : Fin m' → ℝ} (hθ0 : ∀ k, 0 ≤ θ k) (hθ1 : ∀ k, θ k ≤ 1)
    (hsum_θ : ∑ k, θ k = (d : ℝ))
    (hsum_sq : ∑ k : Fin m', σ k ^ 2 * (1 - θ k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m' ↦ r ≤ (k : ℕ)), σ k ^ 2) :
    (∀ k : Fin m', (k : ℕ) < r → θ k = 1) ∧ (∀ k : Fin m', r ≤ (k : ℕ) → θ k = 0) := by
  let S_lt := Finset.univ.filter (fun k : Fin m' ↦ (k : ℕ) < r)
  let S_ge := Finset.univ.filter (fun k : Fin m' ↦ r ≤ (k : ℕ))
  have hpart (f : Fin m' → ℝ) : ∑ k, f k = (∑ k ∈ S_lt, f k) + ∑ k ∈ S_ge, f k := by
    have hnot : S_ge = Finset.univ.filter (fun k : Fin m' ↦ ¬ (k : ℕ) < r) := by
      ext k; simp [S_ge]
    rw [hnot, Finset.sum_filter_add_sum_filter_not]
  have hcard_lt : S_lt.card = r := by
    rw [Fin.card_filter_val_lt, min_eq_right hr_le]
  have hbalance : ∑ k ∈ S_lt, σ k ^ 2 * (1 - θ k) = ∑ k ∈ S_ge, σ k ^ 2 * θ k := by
    have h := hsum_sq
    rw [hpart] at h
    have hge_split : ∑ k ∈ S_ge, σ k ^ 2 * (1 - θ k) =
        (∑ k ∈ S_ge, σ k ^ 2) - ∑ k ∈ S_ge, σ k ^ 2 * θ k := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    linarith
  have hlower : σ (r - 1) ^ 2 * ∑ k ∈ S_lt, (1 - θ k) ≤ ∑ k ∈ S_lt, σ k ^ 2 * (1 - θ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : (k : ℕ) < r := (Finset.mem_filter.mp hk).2
    exact mul_le_mul_of_nonneg_right (hσ_anti (by omega : (k : ℕ) ≤ r - 1)) (by linarith [hθ1 k])
  have hupper : ∑ k ∈ S_ge, σ k ^ 2 * θ k ≤ σ r ^ 2 * ∑ k ∈ S_ge, θ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    exact mul_le_mul_of_nonneg_right (hσ_anti (Finset.mem_filter.mp hk).2) (hθ0 k)
  have hsum_one_sub : ∑ k ∈ S_lt, (1 - θ k) = ((r : ℝ) - (d : ℝ)) + ∑ k ∈ S_ge, θ k := by
    have hθ_part := hpart θ
    rw [hsum_θ] at hθ_part
    have h1 : ∑ k ∈ S_lt, (1 - θ k) = (S_lt.card : ℝ) - ∑ k ∈ S_lt, θ k := by
      simp [Finset.sum_sub_distrib]
    rw [h1, hcard_lt]
    linarith
  have hsq_gap : σ r ^ 2 < σ (r - 1) ^ 2 := pow_lt_pow_left₀ hgap (hσ_nonneg r) two_ne_zero
  have hsq_pos : 0 < σ (r - 1) ^ 2 := sq_pos_of_pos (lt_of_le_of_lt (hσ_nonneg r) hgap)
  have hrd_nonneg : 0 ≤ (r : ℝ) - (d : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hd)
  have htail_nonneg : 0 ≤ ∑ k ∈ S_ge, θ k := Finset.sum_nonneg fun k _ ↦ hθ0 k
  have hineq : σ (r - 1) ^ 2 * (((r : ℝ) - (d : ℝ)) + ∑ k ∈ S_ge, θ k) ≤
      σ r ^ 2 * ∑ k ∈ S_ge, θ k := by
    rw [← hsum_one_sub]
    exact hlower.trans (hbalance.trans_le hupper)
  have htail_zero : ∑ k ∈ S_ge, θ k = 0 := by nlinarith
  have hrd_zero : (r : ℝ) - (d : ℝ) = 0 := by nlinarith
  have hhead_zero : ∑ k ∈ S_lt, (1 - θ k) = 0 := by linarith [hsum_one_sub]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk_mem : k ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sub_nonneg.mpr (hθ1 j)).mp hhead_zero k hk_mem
    linarith
  · have hk_mem : k ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hθ0 j).mp htail_zero k hk_mem

open scoped Matrix.Norms.Frobenius in
/-- **Spectral-gap Frobenius uniqueness in the Eckart–Young–Mirsky theorem.** If `1 ≤ r` and
`σ_r(A) < σ_{r - 1}(A)`, then any `B : Matrix m n 𝕜` with `B.rank ≤ r` and
`‖A - B‖ ≤ ‖A - A.truncatedSVD r‖` in the Frobenius norm equals `A.truncatedSVD r`. -/
theorem eq_truncatedSVD_of_rank_le_of_frobenius_norm_le (A : Matrix m n 𝕜) {B : Matrix m n 𝕜}
    {r : ℕ} (hr : 1 ≤ r)
    (hgap : (toEuclideanLin A).singularValues r < (toEuclideanLin A).singularValues (r - 1))
    (hB : B.rank ≤ r) (hF : ‖A - B‖ ≤ ‖A - A.truncatedSVD r‖) :
    B = A.truncatedSVD r := by
  set L := A.toEuclideanLin
  set W := LinearMap.range B.toEuclideanLin
  set M := toEuclideanLin.symm
    ((W.starProjection : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m) ∘ₗ L)
  have hM_lin : toEuclideanLin M =
      (W.starProjection : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m) ∘ₗ L :=
    toEuclideanLin.apply_symm_apply _
  obtain ⟨hMrank_B, hpyth⟩ := frobenius_norm_sub_sq_eq_range_starProjection A B
  have hMrank : M.rank ≤ r := hMrank_B.trans hB
  have hF_sq : ‖A - B‖ ^ 2 ≤ ‖A - A.truncatedSVD r‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hF 2
  have hM_ge : ‖A - A.truncatedSVD r‖ ^ 2 ≤ ‖A - M‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_sub_truncatedSVD_le_of_rank_le A hMrank) 2
  have hMB_zero : ‖M - B‖ ^ 2 ≤ 0 := by linarith
  have hB_eq_M : B = M := by
    have hnorm0 : ‖M - B‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hMB_zero (sq_nonneg _))
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  have hAM_eq : ‖A - M‖ ^ 2 = ‖A - A.truncatedSVD r‖ ^ 2 := by
    linarith [sq_nonneg ‖M - B‖]
  have hσ_pos : 0 < L.singularValues (r - 1) :=
    lt_of_le_of_lt (L.singularValues_nonneg r) hgap
  have hr_F : r ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 m) := by
    by_contra! hlt
    exact hσ_pos.ne' (L.singularValues_of_finrank_le_right (i := r - 1) (by omega))
  obtain ⟨u, hu⟩ := L.exists_orthonormalBasis_apply_eq_leftSingularVector
  have hθ_compl (k) : ‖u k - W.starProjection (u k)‖ ^ 2 = 1 - ‖W.starProjection (u k)‖ ^ 2 :=
    norm_sub_starProjection_sq_of_norm_eq_one W (u.norm_eq_one k)
  have hθ_le_one (k) : ‖W.starProjection (u k)‖ ^ 2 ≤ 1 := by
    linarith [sq_nonneg ‖u k - W.starProjection (u k)‖, hθ_compl k]
  have hsum_θ : ∑ k, ‖W.starProjection (u k)‖ ^ 2 = (B.rank : ℝ) := by
    rw [rank_eq_finrank_range_toEuclideanLin B]
    exact sum_norm_starProjection_sq_eq_finrank W u
  have hsum_sq : ∑ k : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 m)),
      L.singularValues k ^ 2 * (1 - ‖W.starProjection (u k)‖ ^ 2) =
      ∑ k ∈ Finset.univ.filter
        (fun k : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 m)) ↦ r ≤ (k : ℕ)),
        L.singularValues k ^ 2 := by
    rw [← frobenius_norm_sub_proj_sq_eq_sum A W u hu,
      ← frobenius_norm_sub_truncatedSVD_sq_eq_sum_finrank_left A r]
    exact hAM_eq
  obtain ⟨hθ_one, hθ_zero⟩ := eq_one_and_eq_zero_of_singularValue_gap hr hr_F hB
    L.singularValues_nonneg L.sq_singularValues_antitone hgap
    (fun _ ↦ sq_nonneg _) hθ_le_one hsum_θ hsum_sq
  rw [hB_eq_M]
  refine toEuclideanLin.injective (L.rightSingularBasis.toBasis.ext fun i ↦ ?_)
  rw [OrthonormalBasis.coe_toBasis, toEuclideanLin_truncatedSVD_rightSingularBasis, hM_lin,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  by_cases hi : (i : ℕ) < r
  · simp only [hi, ↓reduceIte]
    have hσi_pos : 0 < L.singularValues i :=
      lt_of_lt_of_le hσ_pos (L.singularValues_antitone (by omega))
    have hi_F : (i : ℕ) < Module.finrank 𝕜 (EuclideanSpace 𝕜 m) :=
      lt_of_not_ge fun hge ↦ hσi_pos.ne' (L.singularValues_of_finrank_le_right hge)
    have hproj_uk : W.starProjection (u ⟨i, hi_F⟩) = u ⟨i, hi_F⟩ := by
      have hsub0 : ‖u ⟨i, hi_F⟩ - W.starProjection (u ⟨i, hi_F⟩)‖ ^ 2 = 0 := by
        rw [hθ_compl ⟨i, hi_F⟩, hθ_one ⟨i, hi_F⟩ hi, sub_self]
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub0))).symm
    rw [L.apply_rightSingularBasis i, ← hu i ⟨i, hi_F⟩ rfl hσi_pos.ne', map_smul, hproj_uk]
  · simp only [hi, ↓reduceIte]
    by_cases hσ : L.singularValues i = 0
    · rw [(L.apply_rightSingularBasis_eq_zero_iff).mpr hσ, map_zero]
    · have hi_F : (i : ℕ) < Module.finrank 𝕜 (EuclideanSpace 𝕜 m) :=
        lt_of_not_ge fun hge ↦ hσ (L.singularValues_of_finrank_le_right hge)
      have hproj_uk : W.starProjection (u ⟨i, hi_F⟩) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (hθ_zero ⟨i, hi_F⟩ (not_lt.mp hi)))
      rw [L.apply_rightSingularBasis i, ← hu i ⟨i, hi_F⟩ rfl hσ, map_smul, hproj_uk, smul_zero]

open scoped Matrix.Norms.Frobenius in
/-- Unified Frobenius uniqueness covering both `r = 0` and the strict spectral-gap regime
`1 ≤ r ∧ σ_r(A) < σ_{r - 1}(A)`. -/
theorem eq_truncatedSVD_of_rank_le_of_frobenius_norm_le' (A : Matrix m n 𝕜) {B : Matrix m n 𝕜}
    {r : ℕ}
    (hgap : r = 0 ∨
      (1 ≤ r ∧ (toEuclideanLin A).singularValues r < (toEuclideanLin A).singularValues (r - 1)))
    (hB : B.rank ≤ r) (hF : ‖A - B‖ ≤ ‖A - A.truncatedSVD r‖) :
    B = A.truncatedSVD r := by
  rcases hgap with rfl | ⟨hr, hgap⟩
  · rw [truncatedSVD_zero]
    have hfin : Module.finrank 𝕜 (LinearMap.range B.toEuclideanLin) = 0 := by
      rw [← rank_eq_finrank_range_toEuclideanLin]
      exact Nat.eq_zero_of_le_zero hB
    exact toEuclideanLin.injective
      ((LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hfin)).trans (map_zero _).symm)
  · exact eq_truncatedSVD_of_rank_le_of_frobenius_norm_le A hr hgap hB hF

open scoped Matrix.Norms.Frobenius in
/-- Under the strict spectral gap `σ_r(A) < σ_{r - 1}(A)` (`1 ≤ r`), `B` is a best rank-at-most-`r`
Frobenius approximation to `A` if and only if `B = A.truncatedSVD r`. -/
theorem rank_le_and_forall_frobenius_norm_sub_le_iff_eq_truncatedSVD
    (A B : Matrix m n 𝕜) {r : ℕ} (hr : 1 ≤ r)
    (hgap : (toEuclideanLin A).singularValues r < (toEuclideanLin A).singularValues (r - 1)) :
    (B.rank ≤ r ∧ ∀ C : Matrix m n 𝕜, C.rank ≤ r → ‖A - B‖ ≤ ‖A - C‖) ↔
      B = A.truncatedSVD r :=
  ⟨fun ⟨hB, hmin⟩ ↦ eq_truncatedSVD_of_rank_le_of_frobenius_norm_le A hr hgap hB
      (hmin (A.truncatedSVD r) (A.rank_truncatedSVD_le r)),
    by rintro rfl; exact ⟨A.rank_truncatedSVD_le r,
      fun _ hC ↦ frobenius_norm_sub_truncatedSVD_le_of_rank_le A hC⟩⟩

/-- **Existence and uniqueness of the best rank-`≤ r` Frobenius approximation** under a strict
singular-value gap `σ_r(A) < σ_{r - 1}(A)` (`1 ≤ r`). -/
theorem existsUnique_rank_le_frobenius_norm_sub_le (A : Matrix m n 𝕜) {r : ℕ} (hr : 1 ≤ r)
    (hgap : (toEuclideanLin A).singularValues r < (toEuclideanLin A).singularValues (r - 1)) :
    ∃! B : Matrix m n 𝕜, B.rank ≤ r ∧
      ∀ C : Matrix m n 𝕜, C.rank ≤ r →
        (open scoped Matrix.Norms.Frobenius in ‖A - B‖ ≤ ‖A - C‖) := by
  open scoped Matrix.Norms.Frobenius in
  simp_rw [rank_le_and_forall_frobenius_norm_sub_le_iff_eq_truncatedSVD A _ hr hgap]
  exact existsUnique_eq

end FrobeniusUniqueness

/-! ### 4. Two-dimensional witnesses and sharpness of the strict spectral-gap hypothesis -/

section FinTwoWitnesses

/-- On `Matrix (Fin 2) (Fin 2) ℝ`, the identity matrix `I_2 = 1` has repeated singular values
`σ_0(I_2) = 1` and `σ_1(I_2) = 1`. -/
theorem singularValues_one_fin_two :
    (toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)).singularValues 0 = 1 ∧
      (toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)).singularValues 1 = 1 := by
  have heq : toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (diagonal ![1, (1 : ℝ)]) := by
    rw [toEuclideanLin_eq_toLin_orthonormal]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hsv := singularValues_toLin_diagonal_fin_two (EuclideanSpace.basisFun (Fin 2) ℝ)
    (d₀ := (1 : ℝ)) (d₁ := (1 : ℝ)) (by norm_num)
  rw [heq]
  exact ⟨by simpa using congrArg (fun f ↦ f 0) hsv, by simpa using congrArg (fun f ↦ f 1) hsv⟩

private lemma rank_diagonal_left_fin_two {c : ℝ} (hc : c ≠ 0) :
    (diagonal ![c, (0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![c, 0]
  refine le_antisymm ?_ ?_
  · have hle : LinearMap.range M.toEuclideanLin ≤
        Submodule.span ℝ ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin 2))) := by
      rintro _ ⟨x, rfl⟩
      have hx : M.toEuclideanLin x = (c * x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext i
        fin_cases i <;> simp [M, toLpLin_apply, mulVec_diagonal]
      rw [hx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rw [rank_eq_finrank_range_toEuclideanLin]
    exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans (by simp))
  · by_contra! hlt
    have hfin : Module.finrank ℝ (LinearMap.range M.toEuclideanLin) = 0 := by
      rw [← rank_eq_finrank_range_toEuclideanLin]
      exact Nat.lt_one_iff.mp hlt
    have hM0 : M = 0 := toEuclideanLin.injective
      ((LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hfin)).trans (map_zero _).symm)
    exact hc (by simpa [M] using congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) hM0)

private lemma rank_diagonal_right_fin_two {c : ℝ} (hc : c ≠ 0) :
    (diagonal ![0, c] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, c]
  refine le_antisymm ?_ ?_
  · have hle : LinearMap.range M.toEuclideanLin ≤
        Submodule.span ℝ ({EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin 2))) := by
      rintro _ ⟨x, rfl⟩
      have hx : M.toEuclideanLin x = (c * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext i
        fin_cases i <;> simp [M, toLpLin_apply, mulVec_diagonal]
      rw [hx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rw [rank_eq_finrank_range_toEuclideanLin]
    exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans (by simp))
  · by_contra! hlt
    have hfin : Module.finrank ℝ (LinearMap.range M.toEuclideanLin) = 0 := by
      rw [← rank_eq_finrank_range_toEuclideanLin]
      exact Nat.lt_one_iff.mp hlt
    have hM0 : M = 0 := toEuclideanLin.injective
      ((LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hfin)).trans (map_zero _).symm)
    exact hc (by simpa [M] using congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 1 1) hM0)

open scoped Matrix.Norms.Frobenius in
/-- **Sharpness of the strict spectral-gap hypothesis (`σ_1(I_2) = σ_0(I_2) = 1`).** On
`Matrix (Fin 2) (Fin 2) ℝ`, the distinct rank-`1` diagonal projections `B₁ = diagonal ![1, 0]` and
`B₂ = diagonal ![0, 1]` both attain the minimal rank-`≤ 1` Frobenius approximation error `1` to
the identity matrix `1`. -/
theorem exists_distinct_best_rank_one_frobenius_one_fin_two :
    ∃ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ,
      B₁ = diagonal ![1, 0] ∧
      B₂ = diagonal ![0, 1] ∧
      B₁ ≠ B₂ ∧
      B₁.rank = 1 ∧
      B₂.rank = 1 ∧
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - B₁‖ = 1 ∧
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - B₂‖ = 1 ∧
      ∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.rank ≤ 1 →
        1 ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - B‖ := by
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
  refine ⟨B₁, B₂, rfl, rfl, ?_, rank_diagonal_left_fin_two one_ne_zero,
    rank_diagonal_right_fin_two one_ne_zero, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [B₁, B₂] at h0
  · rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp [B₁, Fin.sum_univ_two]
  · rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp [B₂, Fin.sum_univ_two]
  · intro B hB
    have hlow := sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le
      (1 : Matrix (Fin 2) (Fin 2) ℝ) hB
    have hsum : ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦ 1 ≤ (j : ℕ)),
        ((toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)).singularValues j) ^ 2 = 1 := by
      have hcard : min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) = 2 := by simp
      have hfilt : Finset.univ.filter
          (fun j : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦ 1 ≤ (j : ℕ)) =
          {⟨1, by omega⟩} := by
        ext ⟨j, hj⟩
        simp only [hcard] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton, singularValues_one_fin_two.2, one_pow]
    rw [hsum] at hlow
    nlinarith [norm_nonneg ((1 : Matrix (Fin 2) (Fin 2) ℝ) - B)]

open scoped Matrix.Norms.Frobenius in
/-- **Positive spectral-gap witness on `Matrix (Fin 2) (Fin 2) ℝ`.** For `A = diagonal ![2, 1]`,
`σ_0(A) = 2 > 1 = σ_1(A)`, `A.truncatedSVD 1 = diagonal ![2, 0]`, `(A.truncatedSVD 1).rank = 1`,
and `diagonal ![2, 0]` is the unique rank-`≤ 1` matrix attaining minimal Frobenius distance `1`
from `A`. -/
theorem truncatedSVD_diagonal_two_one_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    (toEuclideanLin A).singularValues 0 = 2 ∧
      (toEuclideanLin A).singularValues 1 = 1 ∧
      A.truncatedSVD 1 = diagonal ![2, 0] ∧
      (A.truncatedSVD 1).rank = 1 := by
  intro A
  have heq : toEuclideanLin A =
      toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (diagonal ![2, (1 : ℝ)]) := by
    rw [toEuclideanLin_eq_toLin_orthonormal]
  have hsv := singularValues_toLin_diagonal_fin_two (EuclideanSpace.basisFun (Fin 2) ℝ)
    (d₀ := (2 : ℝ)) (d₁ := (1 : ℝ)) (by norm_num)
  have h0 : (toEuclideanLin A).singularValues 0 = 2 := by
    rw [heq]
    simpa using congrArg (fun f ↦ f 0) hsv
  have h1 : (toEuclideanLin A).singularValues 1 = 1 := by
    rw [heq]
    simpa using congrArg (fun f ↦ f 1) hsv
  have hgap : (toEuclideanLin A).singularValues 1 < (toEuclideanLin A).singularValues (1 - 1) := by
    simp [h0, h1]
  have hB : (diagonal ![2, (0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) = A.truncatedSVD 1 := by
    refine eq_truncatedSVD_of_rank_le_of_frobenius_norm_le A le_rfl hgap
      (rank_diagonal_left_fin_two two_ne_zero).le ?_
    have hnormB : ‖A - diagonal ![2, (0 : ℝ)]‖ = 1 := by
      rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
      simp [A, Fin.sum_univ_two]
    have hnormT : ‖A - A.truncatedSVD 1‖ = 1 := by
      rw [frobenius_norm_sub_truncatedSVD A 1]
      have hcard : min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) = 2 := by simp
      have hfilt : Finset.univ.filter
          (fun j : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦ 1 ≤ (j : ℕ)) =
          {⟨1, by omega⟩} := by
        ext ⟨j, hj⟩
        simp only [hcard] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton, Fin.val_mk, h1, one_pow, Real.sqrt_one]
    rw [hnormB, hnormT]
  exact ⟨h0, h1, hB.symm, rank_truncatedSVD_eq A le_rfl hgap⟩

end FinTwoWitnesses

end PaperLib.Matrix
