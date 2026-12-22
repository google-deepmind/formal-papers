/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Topology.Instances.Matrix

/-!
# Invertible-Transform Alignment of Low-Rank Matrix Factors

For low-rank matrix factorizations $M = X Y^\top$ invariant under
$(X, Y) \mapsto (X P, Y P^{-\top})$ for invertible $P \in \mathbb{R}^{r \times r}$, this module
defines the Frobenius alignment objective
$g(P) = \|X P - X_\star\|_{\mathrm{F}}^2 + \|Y P^{-\top} - Y_\star\|_{\mathrm{F}}^2$, optimal
alignment matrices $Q$, and the invertible-transform alignment distance $\mathrm{dist}$, and proves
under standard Lean axioms:

1. Existence and Frobenius/spectral localization of an optimal alignment matrix $Q$ near any
   well-conditioned invertible transform $P$.
2. The first-order stationarity identity $\tilde{X}^\top(\tilde{X} - X_\star) =
   (\tilde{Y} - Y_\star)^\top \tilde{Y}$ for aligned factors $\tilde{X} = X Q$,
   $\tilde{Y} = Y Q^{-\top}$.

## Main definitions

- `Matrix.invertibleAlignObj`: the squared Frobenius misalignment
  `‖X * P - Xstar‖ ^ 2 + ‖Y * (P⁻¹)ᵀ - Ystar‖ ^ 2`.
- `Matrix.IsOptimalAlignment`: predicate asserting that `Q` is invertible and minimizes
  `Matrix.invertibleAlignObj` over all invertible `r × r` matrices.
- `Matrix.invertibleAlignDist`: the infimal alignment distance
  `sInf { √(invertibleAlignObj X Xstar Y Ystar P) | P.det ≠ 0 }`.

## Main results

- `Matrix.IsOptimalAlignment.invertibleAlignDist_eq`,
  `Matrix.IsOptimalAlignment.invertibleAlignDist_sq_eq`: attainment of `Matrix.invertibleAlignDist`
  at any optimal alignment matrix.
- `Matrix.exists_isOptimalAlignment_of_near_wellConditioned`: existence of an optimal alignment
  matrix `Q` satisfying
  `Matrix.spectralNorm (P - Q) ≤ ‖P - Q‖ ≤ 5 * δ / Xstar.singularValue (r - 1)`.
- `Matrix.IsOptimalAlignment.aligned_gram_eq`: first-order stationarity identity for optimal
  alignment.

## References

- P.-A. Absil, R. Mahony, and R. Sepulchre, *Optimization Algorithms on Matrix Manifolds*,
  Princeton University Press, 2008. `doi:10.1515/9781400830244`
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2012. `doi:10.56021/9781421407944`
- J. C. Gower and G. B. Dijksterhuis, *Procrustes Problems*, Oxford University Press, 2004.
  `doi:10.1093/acprof:oso/9780198510581.001.0001`
- D. Park, A. Kyrillidis, C. Caramanis, and S. Sanghavi, *Finding Low-Rank Solutions via Nonconvex
  Matrix Factorization, Efficiently and Provably*, SIAM J. Imaging Sci. 11(4), 2165–2204, 2018.
  `doi:10.1137/17M1150189`
- P. H. Schönemann, *A Generalized Solution of the Orthogonal Procrustes Problem*, Psychometrika
  31(1), 1–10, 1966. `doi:10.1007/BF02289451`
* Cong Ma, Yuanxin Li, Yuejie Chi, *Beyond Procrustes: Balancing-Free Gradient Descent for
  Asymmetric Low-Rank Matrix Sensing*, arXiv:2101.05113 (2021) (source licensed under CC BY
  4.0).

## Tags

matrix alignment, low-rank factorization, Frobenius norm, Procrustes
-/

public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Matrix

section AlignmentDefs

variable {n₁ n₂ r : Type*} [Fintype n₁] [Fintype n₂] [Fintype r] [DecidableEq r]

/-- Invertible-transform alignment objective
`‖X * P - Xstar‖ ^ 2 + ‖Y * (P⁻¹)ᵀ - Ystar‖ ^ 2` in the Frobenius norm. -/
@[expose]
noncomputable def invertibleAlignObj (X Xstar : Matrix n₁ r ℝ) (Y Ystar : Matrix n₂ r ℝ)
    (P : Matrix r r ℝ) : ℝ :=
  ‖X * P - Xstar‖ ^ 2 + ‖Y * (P⁻¹)ᵀ - Ystar‖ ^ 2

/-- Definitional expansion of `Matrix.invertibleAlignObj`. -/
theorem invertibleAlignObj_def (X Xstar : Matrix n₁ r ℝ) (Y Ystar : Matrix n₂ r ℝ)
    (P : Matrix r r ℝ) :
    invertibleAlignObj X Xstar Y Ystar P =
      ‖X * P - Xstar‖ ^ 2 + ‖Y * (P⁻¹)ᵀ - Ystar‖ ^ 2 := rfl

/-- Nonnegativity of `Matrix.invertibleAlignObj`. -/
theorem invertibleAlignObj_nonneg (X Xstar : Matrix n₁ r ℝ) (Y Ystar : Matrix n₂ r ℝ)
    (P : Matrix r r ℝ) : 0 ≤ invertibleAlignObj X Xstar Y Ystar P := by
  rw [invertibleAlignObj_def]; positivity

/-- `Q : Matrix r r ℝ` is an optimal invertible alignment matrix between `(X, Y)` and
`(Xstar, Ystar)` if `Q.det ≠ 0` and `Q` minimizes `invertibleAlignObj X Xstar Y Ystar`
over all invertible `r × r` matrices. -/
@[expose]
def IsOptimalAlignment (X Xstar : Matrix n₁ r ℝ) (Y Ystar : Matrix n₂ r ℝ)
    (Q : Matrix r r ℝ) : Prop :=
  Q.det ≠ 0 ∧ ∀ P : Matrix r r ℝ, P.det ≠ 0 →
    invertibleAlignObj X Xstar Y Ystar Q ≤ invertibleAlignObj X Xstar Y Ystar P

/-- Definitional expansion of `Matrix.IsOptimalAlignment`. -/
theorem isOptimalAlignment_def (X Xstar : Matrix n₁ r ℝ) (Y Ystar : Matrix n₂ r ℝ)
    (Q : Matrix r r ℝ) :
    IsOptimalAlignment X Xstar Y Ystar Q =
      (Q.det ≠ 0 ∧ ∀ P : Matrix r r ℝ, P.det ≠ 0 →
        invertibleAlignObj X Xstar Y Ystar Q ≤ invertibleAlignObj X Xstar Y Ystar P) := rfl

/-- Characterization of `Matrix.IsOptimalAlignment`. -/
@[simp, grind =]
theorem isOptimalAlignment_iff {X Xstar : Matrix n₁ r ℝ} {Y Ystar : Matrix n₂ r ℝ}
    {Q : Matrix r r ℝ} :
    IsOptimalAlignment X Xstar Y Ystar Q ↔
      Q.det ≠ 0 ∧ ∀ P : Matrix r r ℝ, P.det ≠ 0 →
        invertibleAlignObj X Xstar Y Ystar Q ≤ invertibleAlignObj X Xstar Y Ystar P := Iff.rfl

/-- Invertible-transform alignment distance
`inf { √(invertibleAlignObj X Xstar Y Ystar P) | P.det ≠ 0 }`. -/
@[expose]
noncomputable def invertibleAlignDist (X Xstar : Matrix n₁ r ℝ) (Y Ystar : Matrix n₂ r ℝ) : ℝ :=
  sInf { d : ℝ | ∃ P : Matrix r r ℝ, P.det ≠ 0 ∧
    d = Real.sqrt (invertibleAlignObj X Xstar Y Ystar P) }

/-- Definitional expansion of `Matrix.invertibleAlignDist`. -/
theorem invertibleAlignDist_def (X Xstar : Matrix n₁ r ℝ) (Y Ystar : Matrix n₂ r ℝ) :
    invertibleAlignDist X Xstar Y Ystar =
      sInf { d : ℝ | ∃ P : Matrix r r ℝ, P.det ≠ 0 ∧
        d = Real.sqrt (invertibleAlignObj X Xstar Y Ystar P) } := rfl

private lemma invertibleAlignSet_bddBelow (X Xstar : Matrix n₁ r ℝ) (Y Ystar : Matrix n₂ r ℝ) :
    BddBelow { d : ℝ | ∃ P : Matrix r r ℝ, P.det ≠ 0 ∧
      d = Real.sqrt (invertibleAlignObj X Xstar Y Ystar P) } :=
  ⟨0, by rintro _ ⟨P, -, rfl⟩; exact Real.sqrt_nonneg _⟩

private lemma invertibleAlignSet_nonempty (X Xstar : Matrix n₁ r ℝ) (Y Ystar : Matrix n₂ r ℝ) :
    { d : ℝ | ∃ P : Matrix r r ℝ, P.det ≠ 0 ∧
      d = Real.sqrt (invertibleAlignObj X Xstar Y Ystar P) }.Nonempty :=
  ⟨_, 1, Matrix.det_one (R := ℝ) (n := r) ▸ one_ne_zero, rfl⟩

/-- Nonnegativity of `Matrix.invertibleAlignDist`. -/
theorem invertibleAlignDist_nonneg (X Xstar : Matrix n₁ r ℝ) (Y Ystar : Matrix n₂ r ℝ) :
    0 ≤ invertibleAlignDist X Xstar Y Ystar :=
  le_csInf (invertibleAlignSet_nonempty X Xstar Y Ystar) fun _ ⟨_, _, h⟩ ↦ h ▸ Real.sqrt_nonneg _

/-- Upper bound `invertibleAlignDist ≤ √(invertibleAlignObj ... P)` for any invertible `P`. -/
theorem invertibleAlignDist_le_sqrt_of_det_ne_zero (X Xstar : Matrix n₁ r ℝ)
    (Y Ystar : Matrix n₂ r ℝ) {P : Matrix r r ℝ} (hP : P.det ≠ 0) :
    invertibleAlignDist X Xstar Y Ystar ≤
      Real.sqrt (invertibleAlignObj X Xstar Y Ystar P) :=
  csInf_le (invertibleAlignSet_bddBelow X Xstar Y Ystar) ⟨P, hP, rfl⟩

/-- Squared alignment distance bound for any invertible `P`. -/
theorem invertibleAlignDist_sq_le_of_det_ne_zero (X Xstar : Matrix n₁ r ℝ)
    (Y Ystar : Matrix n₂ r ℝ) {P : Matrix r r ℝ} (hP : P.det ≠ 0) :
    invertibleAlignDist X Xstar Y Ystar ^ 2 ≤ invertibleAlignObj X Xstar Y Ystar P := by
  have h1 := invertibleAlignDist_le_sqrt_of_det_ne_zero X Xstar Y Ystar hP
  have h2 := pow_le_pow_left₀ (invertibleAlignDist_nonneg X Xstar Y Ystar) h1 2
  rwa [Real.sq_sqrt (invertibleAlignObj_nonneg X Xstar Y Ystar P)] at h2

/-- If `Q` is an optimal alignment matrix, `invertibleAlignDist` attains
`√(invertibleAlignObj Q)`. -/
theorem IsOptimalAlignment.invertibleAlignDist_eq {X Xstar : Matrix n₁ r ℝ}
    {Y Ystar : Matrix n₂ r ℝ} {Q : Matrix r r ℝ}
    (hQ : IsOptimalAlignment X Xstar Y Ystar Q) :
    invertibleAlignDist X Xstar Y Ystar =
      Real.sqrt (invertibleAlignObj X Xstar Y Ystar Q) := by
  refine le_antisymm (invertibleAlignDist_le_sqrt_of_det_ne_zero X Xstar Y Ystar hQ.1) ?_
  refine le_csInf (invertibleAlignSet_nonempty X Xstar Y Ystar) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact Real.sqrt_le_sqrt (hQ.2 P hP)

/-- Squared alignment distance equals `invertibleAlignObj Q` at an optimal alignment `Q`. -/
theorem IsOptimalAlignment.invertibleAlignDist_sq_eq {X Xstar : Matrix n₁ r ℝ}
    {Y Ystar : Matrix n₂ r ℝ} {Q : Matrix r r ℝ}
    (hQ : IsOptimalAlignment X Xstar Y Ystar Q) :
    invertibleAlignDist X Xstar Y Ystar ^ 2 = invertibleAlignObj X Xstar Y Ystar Q := by
  rw [hQ.invertibleAlignDist_eq, Real.sq_sqrt (invertibleAlignObj_nonneg X Xstar Y Ystar Q)]

end AlignmentDefs

section ExistenceNearWellConditioned

private lemma frobenius_norm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

private lemma frobenius_norm_sq_sum_cols {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    ‖A‖ ^ 2 = ∑ j : Fin r, ∑ i : Fin m, A i j ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]

private lemma frobenius_norm_mul_ge_singularValue_min_mul {m r : ℕ}
    (hr : 1 ≤ r) (X : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin r) ℝ) :
    X.singularValue (r - 1) * ‖B‖ ≤ ‖X * B‖ := by
  refine (sq_le_sq₀ (mul_nonneg (X.singularValue_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp ?_
  rw [mul_pow, frobenius_norm_sq_sum_cols, frobenius_norm_sq_sum_cols, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun k ↦ B k j
  have hv : ‖v‖ ^ 2 = ∑ k : Fin r, B k j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v]
  have hXv : ‖X.toEuclideanLin v‖ ^ 2 = ∑ i : Fin m, (X * B) i j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Real.norm_eq_abs]
  rw [← hv, ← hXv, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (X.singularValue_nonneg _) (norm_nonneg _))
    (Matrix.singularValue_min_mul_norm_le_norm_apply hr X v) 2

private lemma singularValue_min_mul_le_mul {m r : ℕ} (hr : 1 ≤ r)
    (X : Matrix (Fin m) (Fin r) ℝ) (P : Matrix (Fin r) (Fin r) ℝ) :
    (X * P).singularValue (r - 1) ≤ X.singularValue (r - 1) * Matrix.spectralNorm P := by
  by_cases hXP : (X * P).singularValue (r - 1) = 0
  · rw [hXP]; exact mul_nonneg (X.singularValue_nonneg _) (Matrix.spectralNorm_nonneg _)
  have hXP_pos : 0 < (X * P).singularValue (r - 1) :=
    lt_of_le_of_ne ((X * P).singularValue_nonneg _) (Ne.symm hXP)
  have hXPrank : (X * P).rank = r := le_antisymm
    (by simpa [Fintype.card_fin] using Matrix.rank_le_card_width (X * P)) <| by
      have hlt := (Matrix.singularValue_pos_iff (X * P) (r - 1)).mp hXP_pos; omega
  have hXrank : X.rank = r := le_antisymm
    (by simpa [Fintype.card_fin] using Matrix.rank_le_card_width X) <| by
      have hle : (X * P).rank ≤ X.rank := Matrix.rank_mul_le_left X P
      omega
  have hPrank : P.rank = r := le_antisymm
    (by simpa [Fintype.card_fin] using Matrix.rank_le_card_width P) <| by
      have hle : (X * P).rank ≤ P.rank := Matrix.rank_mul_le_right X P
      omega
  let T : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearMap.toContinuousLinearMap X.toEuclideanLin
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have hX0 : X = 0 := Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ by
      have hx := ContinuousLinearMap.ext_iff.mp h0 x
      simpa [T] using hx)
    subst hX0; simp at hXrank; omega
  have hT_rank : Module.finrank ℝ (LinearMap.range T.toLinearMap) = r := by
    change Module.finrank ℝ (LinearMap.range X.toEuclideanLin) = r
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]; exact hXrank
  obtain ⟨v, _, hv_norm, hv_apply⟩ :=
    ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq (A := T) hT_ne
  have hT_sv : T.smallestNonzeroSingularValue = X.singularValue (r - 1) := by
    rw [ContinuousLinearMap.smallestNonzeroSingularValue_def, hT_rank, ite_eq_right (by omega),
      Matrix.singularValue_def]
    rfl
  rw [← hT_sv, ← hv_apply]
  have hPrange : LinearMap.range P.toEuclideanLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hPrank, finrank_euclideanSpace,
        Fintype.card_fin])
  obtain ⟨u, hu⟩ : v ∈ LinearMap.range P.toEuclideanLin := by rw [hPrange]; trivial
  have hXu : (X * P).toEuclideanLin u = T v := by
    rw [← hu]
    ext i
    exact (congrFun (Matrix.mulVec_mulVec u.ofLp X P) i).symm
  have hlow := Matrix.singularValue_min_mul_norm_le_norm_apply hr (X * P) u
  rw [hXu] at hlow
  have hv_le : 1 ≤ Matrix.spectralNorm P * ‖u‖ := by
    rw [← hv_norm, ← hu]
    exact Matrix.norm_toEuclideanLin_le_spectralNorm P u
  calc
    (X * P).singularValue (r - 1)
        = (X * P).singularValue (r - 1) * 1 := (mul_one _).symm
    _ ≤ (X * P).singularValue (r - 1) * (Matrix.spectralNorm P * ‖u‖) :=
        mul_le_mul_of_nonneg_left hv_le ((X * P).singularValue_nonneg _)
    _ = Matrix.spectralNorm P * ((X * P).singularValue (r - 1) * ‖u‖) := by ring
    _ ≤ Matrix.spectralNorm P * ‖T v‖ :=
        mul_le_mul_of_nonneg_left hlow (Matrix.spectralNorm_nonneg _)
    _ = ‖T v‖ * Matrix.spectralNorm P := mul_comm _ _

private lemma det_ne_zero_of_singularValue_min_pos {r : ℕ} (hr : 1 ≤ r)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ_sv_pos : 0 < Q.singularValue (r - 1)) :
    Q.det ≠ 0 := by
  intro hQ_det
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hQ_det
  let w : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun h ↦ hv_ne (congrArg WithLp.ofLp h)
  have hQw : Q.toEuclideanLin w = 0 := by ext i; exact congrFun hv0 i
  have hlow := Matrix.singularValue_min_mul_norm_le_norm_apply hr Q w
  rw [hQw, norm_zero] at hlow
  have hpos : 0 < Q.singularValue (r - 1) * ‖w‖ := mul_pos hQ_sv_pos (norm_pos_iff.mpr hw_ne)
  linarith

private lemma continuousOn_invertibleAlignObj {n₁ n₂ r : ℕ}
    (X Xstar : Matrix (Fin n₁) (Fin r) ℝ) (Y Ystar : Matrix (Fin n₂) (Fin r) ℝ)
    {K : Set (Matrix (Fin r) (Fin r) ℝ)} (hK_det : ∀ Q ∈ K, Q.det ≠ 0) :
    ContinuousOn (invertibleAlignObj X Xstar Y Ystar) K := by
  have h_entry : ∀ i j : Fin r, Continuous (fun Q : Matrix (Fin r) (Fin r) ℝ ↦ Q i j) :=
    fun i j ↦ continuous_iff_continuousAt.mpr fun Q ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun Q' hQ' ↦ (Matrix.norm_apply_le_frobenius_norm (Q' - Q) i j).trans_lt hQ'⟩
  have hid_prod : @Continuous (Matrix (Fin r) (Fin r) ℝ) (Matrix (Fin r) (Fin r) ℝ)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace instTopologicalSpaceMatrix id :=
    continuous_matrix h_entry
  refine ContinuousOn.add ?_ ?_
  · have h1 : Continuous (fun Q : Matrix (Fin r) (Fin r) ℝ ↦ ‖X * Q - Xstar‖ ^ 2) := by
      have heq : (fun Q : Matrix (Fin r) (Fin r) ℝ ↦ ‖X * Q - Xstar‖ ^ 2) =
          fun Q ↦ ∑ i : Fin n₁, ∑ j : Fin r, (X * Q - Xstar) i j ^ 2 :=
        funext fun Q ↦ frobenius_norm_sq_eq_sum _
      rw [heq]
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      fun_prop
    exact h1.continuousOn
  · have hinv_prod : @ContinuousOn (Matrix (Fin r) (Fin r) ℝ) (Matrix (Fin r) (Fin r) ℝ)
        instTopologicalSpaceMatrix instTopologicalSpaceMatrix (fun Q ↦ Q⁻¹) (id '' K) := by
      rintro _ ⟨Q, hQ, rfl⟩
      exact (ContinuousAt.matrix_inv continuousAt_id (hK_det Q hQ)).continuousWithinAt
    have hinvT : @ContinuousOn (Matrix (Fin r) (Fin r) ℝ) (Matrix (Fin r) (Fin r) ℝ)
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace instTopologicalSpaceMatrix
        (fun Q ↦ (Q⁻¹)ᵀ) K :=
      (continuous_id.matrix_transpose.comp_continuousOn hinv_prod).comp
        hid_prod.continuousOn (Set.mapsTo_image id K)
    have h_invT_entry : ∀ k j : Fin r,
        ContinuousOn (fun Q : Matrix (Fin r) (Fin r) ℝ ↦ ((Q⁻¹)ᵀ) k j) K :=
      fun k j ↦ (continuous_apply_apply k j).comp_continuousOn hinvT
    have heq : (fun Q : Matrix (Fin r) (Fin r) ℝ ↦ ‖Y * (Q⁻¹)ᵀ - Ystar‖ ^ 2) =
        fun Q ↦ ∑ i : Fin n₂, ∑ j : Fin r, (Y * (Q⁻¹)ᵀ - Ystar) i j ^ 2 :=
      funext fun Q ↦ frobenius_norm_sq_eq_sum _
    rw [heq]
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    fun_prop

/-- **Existence and localization of optimal invertible alignment**:
if `r ≥ 1`, `0 < Xstar.singularValue (r - 1)`, `P` satisfies
`1 / 2 ≤ P.singularValue (r - 1)` and `Matrix.spectralNorm P ≤ 3 / 2`, and
`max ‖X * P - Xstar‖ ‖Y * (P⁻¹)ᵀ - Ystar‖ ≤ δ ≤ Xstar.singularValue (r - 1) / 80`,
then there exists an optimal alignment matrix `Q` between `(X, Y)` and `(Xstar, Ystar)` with
`Matrix.spectralNorm (P - Q) ≤ ‖P - Q‖ ≤ 5 * δ / Xstar.singularValue (r - 1)`. -/
theorem exists_isOptimalAlignment_of_near_wellConditioned {n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    {X Xstar : Matrix (Fin n₁) (Fin r) ℝ} {Y Ystar : Matrix (Fin n₂) (Fin r) ℝ}
    {P : Matrix (Fin r) (Fin r) ℝ} {δ : ℝ}
    (hσ_pos : 0 < Xstar.singularValue (r - 1))
    (hP_min : (1 : ℝ) / 2 ≤ P.singularValue (r - 1))
    (hP_max : Matrix.spectralNorm P ≤ (3 : ℝ) / 2)
    (hX_close : ‖X * P - Xstar‖ ≤ δ)
    (hY_close : ‖Y * (P⁻¹)ᵀ - Ystar‖ ≤ δ)
    (hδ_small : δ ≤ Xstar.singularValue (r - 1) / 80) :
    ∃ Q : Matrix (Fin r) (Fin r) ℝ,
      IsOptimalAlignment X Xstar Y Ystar Q ∧
      Matrix.spectralNorm (P - Q) ≤ ‖P - Q‖ ∧
      ‖P - Q‖ ≤ 5 * δ / Xstar.singularValue (r - 1) := by
  have hδ_nonneg : 0 ≤ δ := (norm_nonneg _).trans hX_close
  set σmin : ℝ := Xstar.singularValue (r - 1)
  set rad : ℝ := 5 * δ / σmin
  have hrad_nonneg : 0 ≤ rad := div_nonneg (by positivity) hσ_pos.le
  have hrad_le : rad ≤ 1 / 16 := by
    rw [div_le_iff₀ hσ_pos]; linarith
  -- Step 1: Compact ball `K` around `P` consists solely of invertible matrices.
  let K : Set (Matrix (Fin r) (Fin r) ℝ) := Metric.closedBall P rad
  have hK_compact : IsCompact K := isCompact_closedBall P rad
  have hP_mem : P ∈ K := Metric.mem_closedBall_self hrad_nonneg
  have hK_det : ∀ Q ∈ K, Q.det ≠ 0 := by
    intro Q hQ
    have hQP_frob : ‖Q - P‖ ≤ rad := by simpa [K, dist_eq_norm] using hQ
    have hQP_spec : Matrix.spectralNorm (Q - P) ≤ 1 / 16 :=
      (Matrix.spectralNorm_le_frobenius_norm (Q - P)).trans (hQP_frob.trans hrad_le)
    have hweyl := (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le Q P (r - 1))).2
    exact det_ne_zero_of_singularValue_min_pos hr (by linarith)
  -- Step 2: Obtain a minimizer `Q₁` of `invertibleAlignObj` on the compact ball `K`.
  have hg_cont : ContinuousOn (invertibleAlignObj X Xstar Y Ystar) K :=
    continuousOn_invertibleAlignObj X Xstar Y Ystar hK_det
  obtain ⟨Q₁, hQ₁_mem, hQ₁_min⟩ := hK_compact.exists_isMinOn ⟨P, hP_mem⟩ hg_cont
  have hgP_le : invertibleAlignObj X Xstar Y Ystar P ≤ 2 * δ ^ 2 := by
    rw [invertibleAlignObj_def]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hX_close 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hY_close 2
    linarith
  have hgQ₁_le : invertibleAlignObj X Xstar Y Ystar Q₁ ≤ 2 * δ ^ 2 :=
    (hQ₁_min hP_mem).trans hgP_le
  -- Step 3: Show every matrix in the `2 * δ ^ 2` sublevel set lies in `K`.
  have hX_sv_low : σmin / 2 ≤ X.singularValue (r - 1) := by
    have hweyl := (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le (X * P) Xstar (r - 1))).2
    have h1 : 3 / 4 * σmin ≤ (X * P).singularValue (r - 1) := by
      have := (Matrix.spectralNorm_le_frobenius_norm (X * P - Xstar)).trans hX_close
      linarith
    have h2 : (X * P).singularValue (r - 1) ≤ X.singularValue (r - 1) * (3 / 2) :=
      (singularValue_min_mul_le_mul hr X P).trans
        (mul_le_mul_of_nonneg_left hP_max (X.singularValue_nonneg _))
    linarith
  have h_sublevel_in_K : ∀ Q : Matrix (Fin r) (Fin r) ℝ,
      invertibleAlignObj X Xstar Y Ystar Q ≤ 2 * δ ^ 2 → Q ∈ K := by
    intro Q hQg
    have hXQ_sq : ‖X * Q - Xstar‖ ^ 2 ≤ 2 * δ ^ 2 := by
      rw [invertibleAlignObj_def] at hQg; linarith [sq_nonneg ‖Y * (Q⁻¹)ᵀ - Ystar‖]
    have hXQ_le : ‖X * Q - Xstar‖ ≤ Real.sqrt 2 * δ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt zero_le_two]; exact hXQ_sq
    have hXQP : ‖X * (Q - P)‖ ≤ (1 + Real.sqrt 2) * δ := by
      have hid : X * (Q - P) = (X * Q - Xstar) - (X * P - Xstar) := by
        rw [Matrix.mul_sub]; abel
      rw [hid]
      exact (norm_sub_le _ _).trans (by linarith)
    have hQP_mul : (σmin / 2) * ‖Q - P‖ ≤ (1 + Real.sqrt 2) * δ :=
      (mul_le_mul_of_nonneg_right hX_sv_low (norm_nonneg _)).trans
        ((frobenius_norm_mul_ge_singularValue_min_mul hr X (Q - P)).trans hXQP)
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp ?_
      rw [Real.sq_sqrt zero_le_two]; norm_num
    have hQP_le : ‖Q - P‖ ≤ rad := by
      rw [le_div_iff₀ hσ_pos]
      nlinarith [norm_nonneg (Q - P)]
    simpa [K, dist_eq_norm] using hQP_le
  -- Step 4: Conclude global optimality and localization of `Q₁`.
  refine ⟨Q₁, ⟨hK_det Q₁ hQ₁_mem, fun P' _ ↦ ?_⟩,
    Matrix.spectralNorm_le_frobenius_norm (P - Q₁), ?_⟩
  · by_cases hP'g : invertibleAlignObj X Xstar Y Ystar P' ≤ 2 * δ ^ 2
    · exact hQ₁_min (h_sublevel_in_K P' hP'g)
    · push Not at hP'g
      linarith
  · rw [← norm_neg, neg_sub]
    simpa [K, dist_eq_norm] using hQ₁_mem

end ExistenceNearWellConditioned

section FirstOrderOptimality

variable {n₁ n₂ r : Type*} [Fintype n₁] [Fintype n₂] [Fintype r] [DecidableEq r]

private lemma eventually_det_one_add_smul_ne_zero (H : Matrix r r ℝ) :
    ∀ᶠ t : ℝ in nhds 0, (1 + t • H).det ≠ 0 := by
  have hcont : Continuous fun t : ℝ ↦ (1 + t • H).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  exact (isOpen_ne.preimage hcont).mem_nhds (by simp)

private lemma hasDerivAt_const_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : V) : HasDerivAt (fun t : ℝ ↦ a + t • b) b 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t • b) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
  simpa using h1.const_add a

private lemma hasDerivAt_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun t : ℝ ↦ ‖f t‖ ^ 2) (2 * ⟪f 0, f'⟫_ℝ) 0 := by
  have heq : (fun t : ℝ ↦ ‖f t‖ ^ 2) = fun t ↦ ∑ i : m, ∑ j : n, f t i j ^ 2 :=
    funext fun t ↦ frobenius_norm_sq_eq_sum (f t)
  rw [heq]
  have hsum : HasDerivAt (fun t ↦ ∑ i : m, ∑ j : n, f t i j ^ 2)
      (∑ i : m, ∑ j : n, 2 * f 0 i j * f' i j) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    let proj : Matrix m n ℝ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun M ↦ M i j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        cont := continuous_apply_apply i j }
    have hij : HasDerivAt (fun t ↦ f t i j) (f' i j) 0 :=
      proj.hasFDerivAt.comp_hasDerivAt 0 hf
    have hmul : HasDerivAt (fun t ↦ f t i j ^ 2) (f' i j * f 0 i j + f 0 i j * f' i j) 0 := by
      simpa only [sq] using hij.fun_mul hij
    exact hmul.congr_deriv (by ring)
  refine hsum.congr_deriv ?_
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inv_one_add_smul_hasDerivAt (H : Matrix r r ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t • H)⁻¹) (-H) 0 := by
  let L : EuclideanSpace ℝ r ≃L[ℝ] EuclideanSpace ℝ r := ContinuousLinearEquiv.refl ℝ _
  let A : ℝ → EuclideanSpace ℝ r →L[ℝ] EuclideanSpace ℝ r :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + t • H)
  have hA0 : A 0 = (L : EuclideanSpace ℝ r →L[ℝ] EuclideanSpace ℝ r) := by
    ext x; simp [A, L]
  have hA_deriv : HasDerivAt A (Matrix.toEuclideanCLM (𝕜 := ℝ) H) 0 := by
    have hlin : A = fun t : ℝ ↦
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ r) +
          t • Matrix.toEuclideanCLM (𝕜 := ℝ) H) := by
      ext t x i; simp [A, map_add, map_smul]
    rw [hlin]
    exact hasDerivAt_const_add_smul
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ r)) (Matrix.toEuclideanCLM (𝕜 := ℝ) H)
  have hinv_clm : HasDerivAt (fun t : ℝ ↦ (A t).inverse)
      (-((A 0).inverse.comp ((Matrix.toEuclideanCLM (𝕜 := ℝ) H).comp (A 0).inverse))) 0 :=
    hA_deriv.clm_inverse_of_completeSpace
      (by rw [hA0]; exact ContinuousLinearMap.isInvertible_equiv)
  have hA0_inv : (A 0).inverse = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ r) := by
    rw [hA0]; exact ContinuousLinearMap.inverse_equiv L
  rw [hA0_inv] at hinv_clm
  have hloc : ∀ᶠ t : ℝ in nhds 0,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + t • H)⁻¹ = (A t).inverse := by
    filter_upwards [eventually_det_one_add_smul_ne_zero H] with t ht
    let Et : EuclideanSpace ℝ r ≃L[ℝ] EuclideanSpace ℝ r :=
      Matrix.toEuclideanCLE (1 + t • H) ht
    have hEt : (Et : EuclideanSpace ℝ r →L[ℝ] EuclideanSpace ℝ r) = A t := by
      ext x; simp [Et, A]
    rw [← hEt, ContinuousLinearMap.inverse_equiv]
    ext x; simp [Et]
  have hclm_eq : HasDerivAt (fun t : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + t • H)⁻¹)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-H)) 0 := by
    refine (hinv_clm.congr_of_eventuallyEq hloc).congr_deriv ?_
    ext x; simp
  let eLin : (EuclideanSpace ℝ r →L[ℝ] EuclideanSpace ℝ r) →ₗ[ℝ] Matrix r r ℝ :=
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := r) (n := r)).trans
      LinearMap.toContinuousLinearMap).symm.toLinearMap
  let eCLM : (EuclideanSpace ℝ r →L[ℝ] EuclideanSpace ℝ r) →L[ℝ] Matrix r r ℝ :=
    ⟨eLin, eLin.continuous_of_finiteDimensional⟩
  have he_apply : ∀ M : Matrix r r ℝ, eCLM (Matrix.toEuclideanCLM (𝕜 := ℝ) M) = M :=
    fun M ↦ LinearEquiv.symm_apply_apply _ M
  have hcomp := eCLM.hasFDerivAt.comp_hasDerivAt 0 hclm_eq
  rw [show (⇑eCLM ∘ fun t : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + t • H)⁻¹) =
      fun t : ℝ ↦ (1 + t • H)⁻¹ from funext fun t ↦ he_apply _] at hcomp
  exact hcomp.congr_deriv (he_apply (-H))

/-- **First-order optimality condition for invertible alignment**:
if `Q : Matrix r r ℝ` is an optimal alignment matrix between `(X, Y)` and `(Xstar, Ystar)`,
then for `Xtilde = X * Q` and `Ytilde = Y * (Q⁻¹)ᵀ`,
`Xtildeᵀ * (Xtilde - Xstar) = (Ytilde - Ystar)ᵀ * Ytilde`. -/
theorem IsOptimalAlignment.aligned_gram_eq {X Xstar : Matrix n₁ r ℝ} {Y Ystar : Matrix n₂ r ℝ}
    {Q : Matrix r r ℝ} (hQ : IsOptimalAlignment X Xstar Y Ystar Q) :
    (X * Q)ᵀ * (X * Q - Xstar) = (Y * (Q⁻¹)ᵀ - Ystar)ᵀ * (Y * (Q⁻¹)ᵀ) := by
  let Xtilde := X * Q
  let Ytilde := Y * (Q⁻¹)ᵀ
  let R : Matrix r r ℝ := Xtildeᵀ * (Xtilde - Xstar) - (Ytilde - Ystar)ᵀ * Ytilde
  suffices hR : R = 0 from sub_eq_zero.mp hR
  let H : Matrix r r ℝ := R
  let φ : ℝ → ℝ := fun t ↦ invertibleAlignObj X Xstar Y Ystar (Q * (1 + t • H))
  -- Step 1: `φ` has a local minimum at `0`.
  have hloc_min : IsLocalMin φ 0 := by
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff]
    filter_upwards [eventually_det_one_add_smul_ne_zero H] with t ht
    have hdet : (Q * (1 + t • H)).det ≠ 0 := by
      rw [Matrix.det_mul]; exact mul_ne_zero hQ.1 ht
    simpa [φ] using hQ.2 (Q * (1 + t • H)) hdet
  -- Step 2: Differentiate both Frobenius-norm-squared terms at `t = 0`.
  have hterm1 : HasDerivAt (fun t : ℝ ↦ ‖X * (Q * (1 + t • H)) - Xstar‖ ^ 2)
      (2 * ⟪Xtilde - Xstar, Xtilde * H⟫_ℝ) 0 := by
    have hf : HasDerivAt (fun t : ℝ ↦ X * (Q * (1 + t • H)) - Xstar) (Xtilde * H) 0 := by
      have heq : (fun t : ℝ ↦ X * (Q * (1 + t • H)) - Xstar) =
          fun t ↦ (Xtilde - Xstar) + t • (Xtilde * H) := funext fun t ↦ by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul,
          ← Matrix.mul_assoc]
        dsimp only [Xtilde]
        abel
      rw [heq]
      exact hasDerivAt_const_add_smul (Xtilde - Xstar) (Xtilde * H)
    simpa [Xtilde] using hasDerivAt_frobenius_norm_sq hf
  have hterm2 : HasDerivAt (fun t : ℝ ↦ ‖Y * ((Q * (1 + t • H))⁻¹)ᵀ - Ystar‖ ^ 2)
      (2 * ⟪Ytilde - Ystar, Ytilde * (-Hᵀ)⟫_ℝ) 0 := by
    let rightMulTLin : Matrix r r ℝ →ₗ[ℝ] Matrix n₂ r ℝ :=
      { toFun := fun M ↦ Ytilde * Mᵀ
        map_add' := fun A B ↦ by rw [Matrix.transpose_add, Matrix.mul_add]
        map_smul' := fun c A ↦ by rw [Matrix.transpose_smul, Matrix.mul_smul, RingHom.id_apply] }
    let rightMulTCLM : Matrix r r ℝ →L[ℝ] Matrix n₂ r ℝ :=
      ⟨rightMulTLin, rightMulTLin.continuous_of_finiteDimensional⟩
    have hg : HasDerivAt (fun t : ℝ ↦ Y * ((Q * (1 + t • H))⁻¹)ᵀ - Ystar)
        (Ytilde * (-Hᵀ)) 0 := by
      have heq : (fun t : ℝ ↦ Y * ((Q * (1 + t • H))⁻¹)ᵀ - Ystar) =
          fun t ↦ rightMulTCLM (1 + t • H)⁻¹ - Ystar := funext fun t ↦ by
        change Y * ((Q * (1 + t • H))⁻¹)ᵀ - Ystar = Ytilde * ((1 + t • H)⁻¹)ᵀ - Ystar
        simp only [Ytilde, Matrix.mul_inv_rev, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [heq]
      have hcomp := (rightMulTCLM.hasFDerivAt.comp_hasDerivAt 0
        (inv_one_add_smul_hasDerivAt H)).sub_const Ystar
      exact hcomp.congr_deriv (by
        change Ytilde * (-H)ᵀ = Ytilde * (-Hᵀ)
        rw [Matrix.transpose_neg])
    simpa [Ytilde] using hasDerivAt_frobenius_norm_sq hg
  -- Step 3: Set the derivative at `0` to zero and rewrite as `tr (Rᵀ * H) = 0`.
  have hφ_deriv : HasDerivAt φ
      (2 * ⟪Xtilde - Xstar, Xtilde * H⟫_ℝ + 2 * ⟪Ytilde - Ystar, Ytilde * (-Hᵀ)⟫_ℝ) 0 :=
    hterm1.add hterm2
  have hderiv_zero :
      2 * ⟪Xtilde - Xstar, Xtilde * H⟫_ℝ + 2 * ⟪Ytilde - Ystar, Ytilde * (-Hᵀ)⟫_ℝ = 0 :=
    IsLocalMin.hasDerivAt_eq_zero hloc_min hφ_deriv
  have htr : (Rᵀ * H).trace = 0 := by
    have h1 : ⟪Xtilde - Xstar, Xtilde * H⟫_ℝ = ((Xtilde - Xstar)ᵀ * Xtilde * H).trace := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
      have hconj : (Xtilde - Xstar)ᴴ = (Xtilde - Xstar)ᵀ := by simp
      rw [hconj, ← Matrix.mul_assoc]
    have h2 : ⟪Ytilde - Ystar, Ytilde * (-Hᵀ)⟫_ℝ = -(Ytildeᵀ * (Ytilde - Ystar) * H).trace := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
      have hconj : (Ytilde - Ystar)ᴴ = (Ytilde - Ystar)ᵀ := by simp
      rw [hconj, Matrix.mul_neg, Matrix.mul_neg]
      simp only [Matrix.trace, Matrix.diag_neg, Pi.neg_apply, Finset.sum_neg_distrib]
      rw [neg_inj]
      change ((Ytilde - Ystar)ᵀ * (Ytilde * Hᵀ)).trace = (Ytildeᵀ * (Ytilde - Ystar) * H).trace
      rw [← Matrix.trace_transpose,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc H, Matrix.trace_mul_comm H]
    have hsub_tr : (Rᵀ * H).trace =
        ((Xtilde - Xstar)ᵀ * Xtilde * H).trace - (Ytildeᵀ * (Ytilde - Ystar) * H).trace := by
      simp [R, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.trace_sub]
    linarith
  -- Step 4: Since `H = R`, `‖R‖ ^ 2 = tr (Rᵀ * R) = 0`, so `R = 0`.
  have hR_norm_sq : ‖R‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simpa [H] using htr
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hR_norm_sq)

end FirstOrderOptimality

end Matrix
