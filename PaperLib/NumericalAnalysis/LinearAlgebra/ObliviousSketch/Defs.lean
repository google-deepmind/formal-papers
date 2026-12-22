module

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Rank-Relative Condition Number, Norm Subspace Embeddings, and Oblivious Subspace Embeddings

This module introduces the rank-relative Euclidean condition number `Matrix.rankCondNumber`,
norm-form subspace embeddings `Matrix.IsNormSubspaceEmbedding`, and oblivious subspace embeddings
`Matrix.IsObliviousSubspaceEmbedding` over real and complex finite-dimensional Euclidean spaces:

1. **Rank-relative condition number (`Matrix.rankCondNumber`)**: defined as
   $\kappa_r(A) = \|A\|_{2 \to 2} / \sigma_{\min}^+(A)$ (`‖A‖ / A.minPosSingularValue`) under
   `Matrix.Norms.L2Operator`. For nonzero matrices, $1 \le \kappa_r(A)$, and for nonsingular square
   matrices $\kappa_r(A) = \kappa_2(A)$ (`Matrix.l2CondNumber`). Includes concrete `Fin 2`
   witnesses for both nonsingular and rank-1 matrices.
2. **Norm subspace embeddings (`Matrix.IsNormSubspaceEmbedding`)**: two-sided linear-norm
   distortion bounds $(1 - \varepsilon)\|y\|_2 \le \|\Theta y\|_2 \le (1 + \varepsilon)\|y\|_2$
   for $0 \le \varepsilon < 1$ and $y \in Y$, squared-norm bounds, monotonicity, injectivity,
   bidirectional conversion with squared-norm subspace embeddings (`Matrix.IsSubspaceEmbedding`),
   orthonormal-column singular-value characterization, closedness, and Borel measurability on
   `Matrix (Fin s) (Fin m) ℝ`.
3. **Oblivious subspace embeddings (`Matrix.IsObliviousSubspaceEmbedding`)**: probability measures
   $\mu$ on `Matrix (Fin s) (Fin m) ℝ` guaranteeing `IsNormSubspaceEmbedding W ε` with probability
   at least $1 - \delta$ for every $r$-dimensional subspace `W` of `EuclideanSpace ℝ (Fin m)`,
   monotonicity in `ε`, `δ`, and rank `r' ≤ r ≤ m`, orthonormal-column basis characterization for
   `r ≤ m`, and concrete `Fin 2` witnesses.

## Main declarations

- `Matrix.rankCondNumber`, `Matrix.rankCondNumber_def`, `Matrix.rankCondNumber_zero`,
  `Matrix.rankCondNumber_nonneg`, `Matrix.one_le_rankCondNumber_of_ne_zero`,
  `Matrix.rankCondNumber_eq_div_singularValues`, `Matrix.rankCondNumber_eq_l2CondNumber_of_isUnit`,
  `Matrix.rankCondNumber_diagonal_three_one_fin_two`, `Matrix.rankCondNumber_rank_one_fin_two`.
- `Matrix.IsNormSubspaceEmbedding`, `Matrix.isNormSubspaceEmbedding_def`,
  `Matrix.isNormSubspaceEmbedding_iff`, `Matrix.IsNormSubspaceEmbedding.nonneg`,
  `Matrix.IsNormSubspaceEmbedding.lt_one`, `Matrix.IsNormSubspaceEmbedding.one_sub_pos`,
  `Matrix.IsNormSubspaceEmbedding.le_norm`, `Matrix.IsNormSubspaceEmbedding.norm_le`,
  `Matrix.IsNormSubspaceEmbedding.le_norm_sq`, `Matrix.IsNormSubspaceEmbedding.norm_sq_le`,
  `Matrix.IsNormSubspaceEmbedding.mono`, `Matrix.IsNormSubspaceEmbedding.mono_eps`,
  `Matrix.IsNormSubspaceEmbedding.eq_zero_of_apply_eq_zero`,
  `Matrix.IsNormSubspaceEmbedding.injOn`, `Matrix.isNormSubspaceEmbedding_one`,
  `Matrix.IsSubspaceEmbedding.to_isNormSubspaceEmbedding`,
  `Matrix.IsNormSubspaceEmbedding.to_isSubspaceEmbedding_of_lt`,
  `Matrix.isNormSubspaceEmbedding_range_iff_singularValues`,
  `Matrix.isClosed_setOf_isNormSubspaceEmbedding`,
  `Matrix.measurableSet_setOf_isNormSubspaceEmbedding`.
- `Matrix.IsObliviousSubspaceEmbedding`, `Matrix.isObliviousSubspaceEmbedding_def`,
  `Matrix.isObliviousSubspaceEmbedding_iff`,
  `Matrix.IsObliviousSubspaceEmbedding.isProbabilityMeasure`,
  `Matrix.IsObliviousSubspaceEmbedding.eps_nonneg`,
  `Matrix.IsObliviousSubspaceEmbedding.eps_lt_one`,
  `Matrix.IsObliviousSubspaceEmbedding.delta_nonneg`,
  `Matrix.IsObliviousSubspaceEmbedding.delta_le_one`,
  `Matrix.IsObliviousSubspaceEmbedding.prob_subspace_ge`,
  `Matrix.IsObliviousSubspaceEmbedding.mono_eps`,
  `Matrix.IsObliviousSubspaceEmbedding.mono_delta`,
  `Matrix.IsObliviousSubspaceEmbedding.mono_rank`,
  `Matrix.isObliviousSubspaceEmbedding_iff_orthonormal_cols`,
  `Matrix.exists_isNormSubspaceEmbedding_fin_two`,
  `Matrix.not_isNormSubspaceEmbedding_fin_two_proj`,
  `Matrix.isObliviousSubspaceEmbedding_dirac_one_fin_two`.

## References

* John M. Mango, Ronald Katende, *Preserving Extreme Singular Values with One Oblivious Sketch*,
  arXiv:2511.12802 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Rank-relative Euclidean condition number -/

section RankCondNumber

open scoped Matrix.Norms.L2Operator

section RectangularRankCond
variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The *rank-relative Euclidean condition number*
$\kappa_r(A) = \|A\|_{2 \to 2} / \sigma_{\min}^+(A)$ of a rectangular matrix
`A : Matrix m n 𝕜` (evaluating to `0` when `A = 0`). -/
noncomputable def rankCondNumber (A : Matrix m n 𝕜) : ℝ :=
  ‖A‖ / A.minPosSingularValue

/-- Definitional expansion of `Matrix.rankCondNumber`. -/
theorem rankCondNumber_def (A : Matrix m n 𝕜) :
    A.rankCondNumber = ‖A‖ / A.minPosSingularValue :=
  rfl

/-- The rank-relative condition number of the zero matrix is `0`. -/
@[simp, grind =]
theorem rankCondNumber_zero : (0 : Matrix m n 𝕜).rankCondNumber = 0 := by
  simp [rankCondNumber_def]

/-- `Matrix.rankCondNumber` is unconditionally nonnegative. -/
theorem rankCondNumber_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.rankCondNumber :=
  div_nonneg (norm_nonneg A) A.minPosSingularValue_nonneg

/-- Any nonzero matrix has rank-relative condition number at least `1`. -/
theorem one_le_rankCondNumber_of_ne_zero {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    1 ≤ A.rankCondNumber := by
  rw [rankCondNumber_def, one_le_div (minPosSingularValue_pos_iff.mpr hA)]
  exact A.minPosSingularValue_le_opNorm

/-- Singular-value ratio formula for `Matrix.rankCondNumber`:
`A.rankCondNumber` equals
`(toEuclideanLin A).singularValues 0 / (toEuclideanLin A).singularValues (A.rank - 1)`. -/
theorem rankCondNumber_eq_div_singularValues (A : Matrix m n 𝕜) :
    A.rankCondNumber =
      (toEuclideanLin A).singularValues 0 / (toEuclideanLin A).singularValues (A.rank - 1) := by
  rw [rankCondNumber_def, l2_opNorm_eq_singularValues_zero, minPosSingularValue_def]

end RectangularRankCond

section SquareRankCond
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For a nonsingular square matrix `A : Matrix n n 𝕜`, `A.rankCondNumber = A.l2CondNumber`. -/
theorem rankCondNumber_eq_l2CondNumber_of_isUnit {A : Matrix n n 𝕜} (hA : IsUnit A) :
    A.rankCondNumber = A.l2CondNumber := by
  by_cases hn : IsEmpty n
  · have hA0 : A = 0 := Subsingleton.elim A 0
    rw [hA0, rankCondNumber_zero, l2CondNumber_zero]
  · have : Nonempty n := not_isEmpty_iff.mp hn
    have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
    have hAinvA : A⁻¹ * A = 1 := nonsing_inv_mul A hdet
    have hAAinv : A * A⁻¹ = 1 := mul_nonsing_inv A hdet
    have hlin_left (x : EuclideanSpace 𝕜 n) : A⁻¹.toEuclideanLin (A.toEuclideanLin x) = x := by
      apply WithLp.ofLp_injective 2
      change A⁻¹ *ᵥ (A *ᵥ x.ofLp) = x.ofLp
      rw [mulVec_mulVec, hAinvA, one_mulVec]
    have hlin_right (y : EuclideanSpace 𝕜 n) : A.toEuclideanLin (A⁻¹.toEuclideanLin y) = y := by
      apply WithLp.ofLp_injective 2
      change A *ᵥ (A⁻¹ *ᵥ y.ofLp) = y.ofLp
      rw [mulVec_mulVec, hAAinv, one_mulVec]
    have hinj : Function.Injective A.toEuclideanLin :=
      Function.LeftInverse.injective hlin_left
    have hmin_eq : A.minPosSingularValue = A.minSingularValue :=
      A.minPosSingularValue_eq_minSingularValue_of_injective hinj
    have hmin_pos : 0 < A.minSingularValue :=
      A.minSingularValue_pos_iff.mpr ⟨‹Nonempty n›, hinj⟩
    have hnorm_inv : ‖A⁻¹‖ = A.minSingularValue⁻¹ := by
      refine le_antisymm ?_ ?_
      · rw [l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hmin_pos.le) fun y ↦ ?_
        change ‖A⁻¹.toEuclideanLin y‖ ≤ A.minSingularValue⁻¹ * ‖y‖
        have hcoerc := A.minSingularValue_mul_norm_le (A⁻¹.toEuclideanLin y)
        rw [hlin_right y] at hcoerc
        exact (le_inv_mul_iff₀ hmin_pos).mpr hcoerc
      · let i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) :=
          ⟨Fintype.card n - 1, by
            rw [finrank_euclideanSpace]
            exact Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
        let v := A.toEuclideanLin.rightSingularBasis i
        have hv1 : ‖v‖ = 1 := A.toEuclideanLin.rightSingularBasis.norm_eq_one i
        have hAv : ‖A.toEuclideanLin v‖ = A.minSingularValue := by
          rw [LinearMap.norm_apply_rightSingularBasis, minSingularValue_def]
        have hbound := A⁻¹.l2_opNorm_mulVec (A.toEuclideanLin v)
        change ‖A⁻¹.toEuclideanLin (A.toEuclideanLin v)‖ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin v‖ at hbound
        rw [hlin_left v, hv1, hAv] at hbound
        rw [← one_div, div_le_iff₀ hmin_pos]
        exact hbound
    rw [rankCondNumber_def, l2CondNumber_def, hmin_eq, hnorm_inv, div_eq_mul_inv]

end SquareRankCond

section RankCondWitnesses

/-- Nonsingular `Fin 2` witness for `Matrix.rankCondNumber`: `diagonal ![3, 1]` is nonsingular
with `rankCondNumber = 3` and `l2CondNumber = 3`. -/
theorem rankCondNumber_diagonal_three_one_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
    IsUnit A ∧ A.rankCondNumber = 3 ∧ A.l2CondNumber = 3 := by
  intro A
  have hdet : A.det = 3 := by simp [A, det_diagonal, Fin.prod_univ_two]
  have hunit : IsUnit A := A.isUnit_iff_isUnit_det.mpr (by rw [hdet]; norm_num)
  have hAinv : A⁻¹ = diagonal ![(3⁻¹ : ℝ), 1] := Matrix.inv_eq_right_inv <| by
    rw [show A = diagonal ![3, 1] from rfl, diagonal_mul_diagonal]
    have hmul : (fun i : Fin 2 ↦ (![3, 1] i : ℝ) * (![(3⁻¹ : ℝ), 1] i)) = 1 := by
      funext i
      fin_cases i <;> norm_num
    rw [hmul]
    rfl
  have hnormA : ‖A‖ = 3 := by
    rw [show A = diagonal ![3, 1] from rfl, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (![3, 1] : Fin 2 → ℝ) 0
  have hnormAinv : ‖A⁻¹‖ = 1 := by
    rw [hAinv, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_)
      (by simpa using norm_le_pi_norm (![(3⁻¹ : ℝ), 1] : Fin 2 → ℝ) 1)
    fin_cases i <;> norm_num
  have hcond : A.l2CondNumber = 3 := by rw [A.l2CondNumber_def, hnormA, hnormAinv, mul_one]
  exact ⟨hunit, (rankCondNumber_eq_l2CondNumber_of_isUnit hunit).trans hcond, hcond⟩

/-- Rank-1 `Fin 2` witness for `Matrix.rankCondNumber`: `Matrix.of ![![2, 0], ![0, 0]]` has
`rank = 1` and `rankCondNumber = 1`. -/
theorem rankCondNumber_rank_one_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 0]]
    A.rank = 1 ∧ A.rankCondNumber = 1 := by
  intro A
  have hAne : A ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp [A] at h00
  have hrank_pos : 0 < A.rank := by
    classical
    rw [Nat.pos_iff_ne_zero, ne_eq, Matrix.rank_eq_finrank_range_toEuclideanLin,
      Submodule.finrank_eq_zero, LinearMap.range_eq_bot, LinearEquiv.map_eq_zero_iff]
    exact hAne
  have hrank_le : A.rank ≤ 1 := by
    have hfact : A = (Matrix.of ![![(2 : ℝ)], ![0]]) * (Matrix.of ![![(1 : ℝ), 0]]) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
    rw [hfact]
    exact (Matrix.rank_mul_le_left _ _).trans
      (by simpa using (Matrix.of ![![(2 : ℝ)], ![0]]).rank_le_card_width)
  have hrank : A.rank = 1 := Nat.le_antisymm hrank_le hrank_pos
  have hnorm_ne : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hAne
  have hcond : A.rankCondNumber = 1 := by
    rw [rankCondNumber_eq_div_singularValues, hrank, Nat.sub_self,
      ← l2_opNorm_eq_singularValues_zero]
    exact div_self hnorm_ne
  exact ⟨hrank, hcond⟩

end RankCondWitnesses

end RankCondNumber

/-! ### Norm-form subspace embeddings -/

section NormSubspaceEmbedding

section Defs
variable {s m 𝕜 : Type*} [RCLike 𝕜] [Fintype s] [Fintype m] [DecidableEq m]

/-- A matrix `Θ : Matrix s m 𝕜` is a norm-form `ε`-*subspace embedding* for a subspace
`Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)` if `0 ≤ ε < 1` and
`(1 - ε) * ‖y‖ ≤ ‖Θ.toEuclideanLin y‖ ≤ (1 + ε) * ‖y‖` for every `y ∈ Y`. -/
def IsNormSubspaceEmbedding (Θ : Matrix s m 𝕜) (Y : Submodule 𝕜 (EuclideanSpace 𝕜 m))
    (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ε < 1 ∧ ∀ y ∈ Y,
    (1 - ε) * ‖y‖ ≤ ‖Θ.toEuclideanLin y‖ ∧ ‖Θ.toEuclideanLin y‖ ≤ (1 + ε) * ‖y‖

/-- Definitional unfolding of `Matrix.IsNormSubspaceEmbedding`. -/
theorem isNormSubspaceEmbedding_def (Θ : Matrix s m 𝕜) (Y : Submodule 𝕜 (EuclideanSpace 𝕜 m))
    (ε : ℝ) :
    Θ.IsNormSubspaceEmbedding Y ε ↔
      0 ≤ ε ∧ ε < 1 ∧ ∀ y ∈ Y,
        (1 - ε) * ‖y‖ ≤ ‖Θ.toEuclideanLin y‖ ∧ ‖Θ.toEuclideanLin y‖ ≤ (1 + ε) * ‖y‖ :=
  Iff.rfl

/-- Simplification characterization of `Matrix.IsNormSubspaceEmbedding`. -/
@[simp, grind =]
theorem isNormSubspaceEmbedding_iff {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε : ℝ} :
    Θ.IsNormSubspaceEmbedding Y ε ↔
      0 ≤ ε ∧ ε < 1 ∧ ∀ y ∈ Y,
        (1 - ε) * ‖y‖ ≤ ‖Θ.toEuclideanLin y‖ ∧ ‖Θ.toEuclideanLin y‖ ≤ (1 + ε) * ‖y‖ :=
  Iff.rfl

/-- The distortion parameter `ε` of a norm subspace embedding is nonnegative. -/
theorem IsNormSubspaceEmbedding.nonneg {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε : ℝ} (hΘ : Θ.IsNormSubspaceEmbedding Y ε) : 0 ≤ ε :=
  hΘ.1

/-- The distortion parameter `ε` of a norm subspace embedding is strictly less than `1`. -/
theorem IsNormSubspaceEmbedding.lt_one {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε : ℝ} (hΘ : Θ.IsNormSubspaceEmbedding Y ε) : ε < 1 :=
  hΘ.2.1

/-- The lower distortion factor `1 - ε` of a norm subspace embedding is strictly positive. -/
theorem IsNormSubspaceEmbedding.one_sub_pos {Θ : Matrix s m 𝕜}
    {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ} (hΘ : Θ.IsNormSubspaceEmbedding Y ε) :
    0 < 1 - ε :=
  sub_pos.mpr hΘ.lt_one

/-- Lower Euclidean-norm distortion bound `(1 - ε) * ‖y‖ ≤ ‖Θ y‖` for `y ∈ Y`. -/
theorem IsNormSubspaceEmbedding.le_norm {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε : ℝ} (hΘ : Θ.IsNormSubspaceEmbedding Y ε) {y : EuclideanSpace 𝕜 m} (hy : y ∈ Y) :
    (1 - ε) * ‖y‖ ≤ ‖Θ.toEuclideanLin y‖ :=
  (hΘ.2.2 y hy).1

/-- Upper Euclidean-norm distortion bound `‖Θ y‖ ≤ (1 + ε) * ‖y‖` for `y ∈ Y`. -/
theorem IsNormSubspaceEmbedding.norm_le {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε : ℝ} (hΘ : Θ.IsNormSubspaceEmbedding Y ε) {y : EuclideanSpace 𝕜 m} (hy : y ∈ Y) :
    ‖Θ.toEuclideanLin y‖ ≤ (1 + ε) * ‖y‖ :=
  (hΘ.2.2 y hy).2

/-- Lower squared-norm distortion bound `(1 - ε) ^ 2 * ‖y‖ ^ 2 ≤ ‖Θ y‖ ^ 2` for `y ∈ Y`. -/
theorem IsNormSubspaceEmbedding.le_norm_sq {Θ : Matrix s m 𝕜}
    {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ} (hΘ : Θ.IsNormSubspaceEmbedding Y ε)
    {y : EuclideanSpace 𝕜 m} (hy : y ∈ Y) :
    (1 - ε) ^ 2 * ‖y‖ ^ 2 ≤ ‖Θ.toEuclideanLin y‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hΘ.one_sub_pos.le (norm_nonneg y)) (hΘ.le_norm hy) 2

/-- Upper squared-norm distortion bound `‖Θ y‖ ^ 2 ≤ (1 + ε) ^ 2 * ‖y‖ ^ 2` for `y ∈ Y`. -/
theorem IsNormSubspaceEmbedding.norm_sq_le {Θ : Matrix s m 𝕜}
    {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ} (hΘ : Θ.IsNormSubspaceEmbedding Y ε)
    {y : EuclideanSpace 𝕜 m} (hy : y ∈ Y) :
    ‖Θ.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) ^ 2 * ‖y‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hΘ.norm_le hy) 2

/-- Restricting a norm subspace embedding from `Y` to any smaller subspace `Y' ≤ Y`. -/
theorem IsNormSubspaceEmbedding.mono {Θ : Matrix s m 𝕜}
    {Y Y' : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ}
    (hΘ : Θ.IsNormSubspaceEmbedding Y ε) (hY : Y' ≤ Y) :
    Θ.IsNormSubspaceEmbedding Y' ε :=
  ⟨hΘ.nonneg, hΘ.lt_one, fun y hy ↦ hΘ.2.2 y (hY hy)⟩

/-- Monotonicity of a norm subspace embedding in the distortion parameter `ε ≤ ε' < 1`. -/
theorem IsNormSubspaceEmbedding.mono_eps {Θ : Matrix s m 𝕜}
    {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε ε' : ℝ}
    (hΘ : Θ.IsNormSubspaceEmbedding Y ε) (hε : ε ≤ ε') (hε' : ε' < 1) :
    Θ.IsNormSubspaceEmbedding Y ε' := by
  refine ⟨hΘ.nonneg.trans hε, hε', fun y hy ↦ ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)).trans (hΘ.le_norm hy)
  · exact (hΘ.norm_le hy).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y))

/-- A norm subspace embedding has trivial kernel on `Y`: `y ∈ Y` and `Θ y = 0` imply `y = 0`. -/
theorem IsNormSubspaceEmbedding.eq_zero_of_apply_eq_zero {Θ : Matrix s m 𝕜}
    {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ} (hΘ : Θ.IsNormSubspaceEmbedding Y ε)
    {y : EuclideanSpace 𝕜 m} (hy : y ∈ Y) (h0 : Θ.toEuclideanLin y = 0) :
    y = 0 := by
  have hle := hΘ.le_norm hy
  rw [h0, norm_zero] at hle
  exact norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hΘ.one_sub_pos) (norm_nonneg y))

/-- A norm subspace embedding `Θ` acts injectively on `Y`. -/
theorem IsNormSubspaceEmbedding.injOn {Θ : Matrix s m 𝕜} {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    {ε : ℝ} (hΘ : Θ.IsNormSubspaceEmbedding Y ε) :
    Set.InjOn Θ.toEuclideanLin Y := fun x hx y hy hxy ↦ by
  have hsub : Θ.toEuclideanLin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hΘ.eq_zero_of_apply_eq_zero (Y.sub_mem hx hy) hsub)

/-- Converting a squared-norm `ε`-subspace embedding into a norm-form
`ε`-subspace embedding. -/
theorem IsSubspaceEmbedding.to_isNormSubspaceEmbedding {Θ : Matrix s m 𝕜}
    {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding Y ε) :
    Θ.IsNormSubspaceEmbedding Y ε := by
  refine ⟨hΘ.nonneg, hΘ.lt_one, fun y hy ↦ ⟨?_, ?_⟩⟩
  · have h1m : 1 - ε ≤ Real.sqrt (1 - ε) := by
      refine (Real.le_sqrt (sub_pos.mpr hΘ.lt_one).le (sub_pos.mpr hΘ.lt_one).le).mpr ?_
      nlinarith [hΘ.nonneg, hΘ.lt_one]
    exact (mul_le_mul_of_nonneg_right h1m (norm_nonneg y)).trans (hΘ.sqrt_mul_norm_le hy)
  · have h1p : Real.sqrt (1 + ε) ≤ 1 + ε := by
      refine (Real.sqrt_le_iff).mpr ⟨by linarith [hΘ.nonneg], ?_⟩
      nlinarith [hΘ.nonneg]
    exact (hΘ.norm_le_sqrt_mul hy).trans (mul_le_mul_of_nonneg_right h1p (norm_nonneg y))

/-- Converting a norm-form `ε`-subspace embedding with `ε < 1 / 3` into a squared-norm
`(3 * ε)`-subspace embedding. -/
theorem IsNormSubspaceEmbedding.to_isSubspaceEmbedding_of_lt {Θ : Matrix s m 𝕜}
    {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ} (hΘ : Θ.IsNormSubspaceEmbedding Y ε)
    (hε : ε < 1 / 3) :
    Θ.IsSubspaceEmbedding Y (3 * ε) := by
  rw [isSubspaceEmbedding_iff]
  refine ⟨by linarith [hΘ.nonneg], by linarith, fun y hy ↦ ⟨?_, ?_⟩⟩
  · have hlo : 1 - 3 * ε ≤ (1 - ε) ^ 2 := by nlinarith [hΘ.nonneg]
    exact (mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖y‖)).trans (hΘ.le_norm_sq hy)
  · have hhi : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by nlinarith [hΘ.nonneg, hε]
    exact (hΘ.norm_sq_le hy).trans (mul_le_mul_of_nonneg_right hhi (sq_nonneg ‖y‖))

end Defs

section Identity
variable {m 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- The identity matrix is a norm `ε`-subspace embedding for any subspace `Y` and `0 ≤ ε < 1`. -/
theorem isNormSubspaceEmbedding_one {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε < 1) :
    (1 : Matrix m m 𝕜).IsNormSubspaceEmbedding Y ε := by
  refine ⟨h0, h1, fun y _ ↦ ?_⟩
  simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply]
  exact ⟨by nlinarith [norm_nonneg y], by nlinarith [norm_nonneg y]⟩

end Identity

section OrthonormalRange
variable {s m r 𝕜 : Type*} [RCLike 𝕜] [Fintype s] [Fintype m]
  [Fintype r] [DecidableEq r]

private lemma norm_toEuclideanLin_eq_of_conjTranspose_mul_eq_one {U : Matrix m r 𝕜}
    (hU : Uᴴ * U = 1) (x : EuclideanSpace 𝕜 r) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  classical
  have hinner := Matrix.inner_toEuclideanLin_toEuclideanLin U 1 x
  simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one, hU] at hinner
  have hre := congrArg RCLike.re hinner
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.ofReal_re] at hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre

/-- Singular-value characterization of `Matrix.IsNormSubspaceEmbedding` on the column space of an
orthonormal-column matrix `U : Matrix m r 𝕜` (`Uᴴ * U = 1`). -/
theorem isNormSubspaceEmbedding_range_iff_singularValues [DecidableEq m] {Θ : Matrix s m 𝕜}
    {U : Matrix m r 𝕜} {ε : ℝ} (hU : Uᴴ * U = 1) :
    Θ.IsNormSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε ↔
      0 ≤ ε ∧ ε < 1 ∧
        ∀ i : Fin (Fintype.card r),
          1 - ε ≤ (Θ * U).toEuclideanLin.singularValues i ∧
            (Θ * U).toEuclideanLin.singularValues i ≤ 1 + ε := by
  have hcomp (x : EuclideanSpace 𝕜 r) :
      (Θ * U).toEuclideanLin x = Θ.toEuclideanLin (U.toEuclideanLin x) := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  have hnorm_U (x : EuclideanSpace 𝕜 r) : ‖U.toEuclideanLin x‖ = ‖x‖ :=
    norm_toEuclideanLin_eq_of_conjTranspose_mul_eq_one hU x
  constructor
  · rintro ⟨h0, h1, hbound⟩
    refine ⟨h0, h1, fun i ↦ ?_⟩
    let j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 r)) :=
      i.cast finrank_euclideanSpace.symm
    let v : EuclideanSpace 𝕜 r := (Θ * U).toEuclideanLin.rightSingularBasis j
    have hv1 : ‖v‖ = 1 := (Θ * U).toEuclideanLin.rightSingularBasis.norm_eq_one j
    have hσ : ‖(Θ * U).toEuclideanLin v‖ = (Θ * U).toEuclideanLin.singularValues i := by
      rw [LinearMap.norm_apply_rightSingularBasis]
      rfl
    have hbv := hbound (U.toEuclideanLin v) ⟨v, rfl⟩
    rw [← hcomp, hnorm_U, hv1, hσ, mul_one, mul_one] at hbv
    exact hbv
  · rintro ⟨h0, h1, hσ⟩
    refine ⟨h0, h1, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [← hcomp, hnorm_U]
    rcases Nat.eq_zero_or_pos (Fintype.card r) with hr0 | hr_pos
    · have : Subsingleton (EuclideanSpace 𝕜 r) := by
        have hfin : Module.finrank 𝕜 (EuclideanSpace 𝕜 r) = 0 :=
          finrank_euclideanSpace.trans hr0
        exact Module.finrank_zero_iff.mp hfin
      have hx0 : x = 0 := Subsingleton.elim x 0
      simp [hx0]
    · constructor
      · let n : ℕ := Fintype.card r - 1
        have hn_lt : n < Fintype.card r := Nat.sub_lt hr_pos Nat.one_pos
        have h1m : 1 - ε ≤ (Θ * U).toEuclideanLin.singularValues n := (hσ ⟨n, hn_lt⟩).1
        have hmem : x ∈ (Θ * U).toEuclideanLin.rightSingularBasis.spanIndices
            {i | (i : ℕ) ≤ n} := by
          rw [OrthonormalBasis.mem_spanIndices_iff]
          intro i hi
          exfalso
          apply hi
          have hilt : (i : ℕ) < Fintype.card r := by
            simpa [finrank_euclideanSpace] using i.isLt
          exact Nat.le_sub_one_of_lt hilt
        exact (mul_le_mul_of_nonneg_right h1m (norm_nonneg x)).trans
          ((Θ * U).toEuclideanLin.singularValues_mul_norm_le_norm_apply hmem)
      · open scoped Matrix.Norms.L2Operator in
        have h0_le : (Θ * U).toEuclideanLin.singularValues 0 ≤ 1 + ε :=
          (hσ ⟨0, hr_pos⟩).2
        open scoped Matrix.Norms.L2Operator in
        have hclm : ‖(Θ * U).toEuclideanLin x‖ ≤ ‖Θ * U‖ * ‖x‖ :=
          (Θ * U).l2_opNorm_mulVec x
        open scoped Matrix.Norms.L2Operator in
        rw [l2_opNorm_eq_singularValues_zero] at hclm
        exact hclm.trans (mul_le_mul_of_nonneg_right h0_le (norm_nonneg x))

end OrthonormalRange

section TopologyAndMeasurability

/-- For any subspace `Y ≤ EuclideanSpace ℝ (Fin m)` and `ε : ℝ`, the set of matrices
`S : Matrix (Fin s) (Fin m) ℝ` satisfying `S.IsNormSubspaceEmbedding Y ε` is closed. -/
theorem isClosed_setOf_isNormSubspaceEmbedding {s m : ℕ}
    (Y : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (ε : ℝ) :
    IsClosed {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding Y ε} := by
  by_cases hε : 0 ≤ ε ∧ ε < 1
  · have hset : {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding Y ε} =
        ⋂ y : EuclideanSpace ℝ (Fin m), ⋂ (_ : y ∈ Y),
          {S : Matrix (Fin s) (Fin m) ℝ |
            (1 - ε) * ‖y‖ ≤ ‖S.toEuclideanLin y‖ ∧ ‖S.toEuclideanLin y‖ ≤ (1 + ε) * ‖y‖} := by
      ext S
      simp [isNormSubspaceEmbedding_iff, hε]
    rw [hset]
    refine isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_
    have hcont : Continuous fun S : Matrix (Fin s) (Fin m) ℝ ↦ ‖S.toEuclideanLin y‖ := by
      refine Continuous.norm ?_
      refine (PiLp.continuous_toLp 2 (fun _ : Fin s ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      change Continuous fun S : Matrix (Fin s) (Fin m) ℝ ↦ ∑ j : Fin m, S i j * y.ofLp j
      fun_prop
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  · have hset : {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding Y ε} = ∅ := by
      ext S
      simp only [Set.mem_ofPred_eq, isNormSubspaceEmbedding_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      exact fun h0 h1 _ ↦ hε ⟨h0, h1⟩
    rw [hset]
    exact isClosed_empty

/-- For any subspace `Y ≤ EuclideanSpace ℝ (Fin m)` and `ε : ℝ`, the set of matrices
`S : Matrix (Fin s) (Fin m) ℝ` satisfying `S.IsNormSubspaceEmbedding Y ε` is Borel measurable. -/
theorem measurableSet_setOf_isNormSubspaceEmbedding {s m : ℕ}
    (Y : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (ε : ℝ) :
    MeasurableSet {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding Y ε} :=
  (isClosed_setOf_isNormSubspaceEmbedding Y ε).measurableSet

end TopologyAndMeasurability

end NormSubspaceEmbedding

/-! ### Oblivious subspace embeddings -/

section ObliviousSubspaceEmbedding

open MeasureTheory
open scoped InnerProductSpace

/-- A probability measure `μ` on `Matrix (Fin s) (Fin m) ℝ` is an `(r, ε, δ)`-*oblivious subspace
embedding* if `0 ≤ ε < 1`, `0 ≤ δ ≤ 1`, and for every `r`-dimensional subspace
`W : Submodule ℝ (EuclideanSpace ℝ (Fin m))`, `S.IsNormSubspaceEmbedding W ε` holds with
`μ`-probability at least `1 - δ`. -/
def IsObliviousSubspaceEmbedding {s m : ℕ} (μ : Measure (Matrix (Fin s) (Fin m) ℝ))
    (r : ℕ) (ε δ : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ 0 ≤ ε ∧ ε < 1 ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
    ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin m)), Module.finrank ℝ W = r →
      1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding W ε}

/-- Definitional unfolding of `Matrix.IsObliviousSubspaceEmbedding`. -/
theorem isObliviousSubspaceEmbedding_def {s m : ℕ} (μ : Measure (Matrix (Fin s) (Fin m) ℝ))
    (r : ℕ) (ε δ : ℝ) :
    IsObliviousSubspaceEmbedding μ r ε δ ↔
      IsProbabilityMeasure μ ∧ 0 ≤ ε ∧ ε < 1 ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
        ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin m)), Module.finrank ℝ W = r →
          1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding W ε} :=
  Iff.rfl

/-- Simplification characterization of `Matrix.IsObliviousSubspaceEmbedding`. -/
@[simp, grind =]
theorem isObliviousSubspaceEmbedding_iff {s m : ℕ} {μ : Measure (Matrix (Fin s) (Fin m) ℝ)}
    {r : ℕ} {ε δ : ℝ} :
    IsObliviousSubspaceEmbedding μ r ε δ ↔
      IsProbabilityMeasure μ ∧ 0 ≤ ε ∧ ε < 1 ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
        ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin m)), Module.finrank ℝ W = r →
          1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding W ε} :=
  Iff.rfl

/-- An oblivious subspace embedding measure is a probability measure. -/
theorem IsObliviousSubspaceEmbedding.isProbabilityMeasure {s m r : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) : IsProbabilityMeasure μ :=
  hμ.1

/-- The distortion parameter `ε` of an oblivious subspace embedding is nonnegative. -/
theorem IsObliviousSubspaceEmbedding.eps_nonneg {s m r : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) : 0 ≤ ε :=
  hμ.2.1

/-- The distortion parameter `ε` of an oblivious subspace embedding is strictly less than `1`. -/
theorem IsObliviousSubspaceEmbedding.eps_lt_one {s m r : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) : ε < 1 :=
  hμ.2.2.1

/-- The failure probability `δ` of an oblivious subspace embedding is nonnegative. -/
theorem IsObliviousSubspaceEmbedding.delta_nonneg {s m r : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) : 0 ≤ δ :=
  hμ.2.2.2.1

/-- The failure probability `δ` of an oblivious subspace embedding is at most `1`. -/
theorem IsObliviousSubspaceEmbedding.delta_le_one {s m r : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) : δ ≤ 1 :=
  hμ.2.2.2.2.1

/-- Success-probability lower bound `1 - δ ≤ μ.real {S | S.IsNormSubspaceEmbedding W ε}` for any
`r`-dimensional subspace `W`. -/
theorem IsObliviousSubspaceEmbedding.prob_subspace_ge {s m r : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin m))} (hW : Module.finrank ℝ W = r) :
    1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding W ε} :=
  hμ.2.2.2.2.2 W hW

/-- Monotonicity of an oblivious subspace embedding in the distortion parameter `ε ≤ ε' < 1`. -/
theorem IsObliviousSubspaceEmbedding.mono_eps {s m r : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε ε' δ : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) (hε : ε ≤ ε') (hε' : ε' < 1) :
    IsObliviousSubspaceEmbedding μ r ε' δ := by
  have := hμ.isProbabilityMeasure
  refine ⟨hμ.isProbabilityMeasure, hμ.eps_nonneg.trans hε, hε', hμ.delta_nonneg, hμ.delta_le_one,
    fun W hW ↦ ?_⟩
  have hsub : {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding W ε} ⊆
      {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding W ε'} :=
    fun _ hS ↦ hS.mono_eps hε hε'
  exact (hμ.prob_subspace_ge hW).trans (measureReal_mono hsub)

/-- Monotonicity of an oblivious subspace embedding in the failure probability `δ ≤ δ' ≤ 1`. -/
theorem IsObliviousSubspaceEmbedding.mono_delta {s m r : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ δ' : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) (hδ : δ ≤ δ') (hδ' : δ' ≤ 1) :
    IsObliviousSubspaceEmbedding μ r ε δ' :=
  ⟨hμ.isProbabilityMeasure, hμ.eps_nonneg, hμ.eps_lt_one, hμ.delta_nonneg.trans hδ, hδ',
    fun W hW ↦ (by linarith : 1 - δ' ≤ 1 - δ).trans (hμ.prob_subspace_ge hW)⟩

private lemma exists_le_submodule_finrank_eq {m r r' : ℕ}
    (W' : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (hW' : Module.finrank ℝ W' = r')
    (hr' : r' ≤ r) (hr : r ≤ m) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin m)), W' ≤ W ∧ Module.finrank ℝ W = r := by
  have hsum : Module.finrank ℝ W' + Module.finrank ℝ W'ᗮ =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) :=
    Submodule.finrank_add_finrank_orthogonal W'
  rw [finrank_euclideanSpace_fin, hW'] at hsum
  have hle : r - r' ≤ Module.finrank ℝ W'ᗮ := by omega
  let b := Module.finBasis ℝ W'ᗮ
  let v : Fin (r - r') → EuclideanSpace ℝ (Fin m) := fun j ↦ (b (Fin.castLE hle j) : _)
  have hv_lin : LinearIndependent ℝ v := by
    have hb := b.linearIndependent.comp (Fin.castLE hle) (Fin.castLE_injective hle)
    exact hb.map' W'ᗮ.subtype W'ᗮ.ker_subtype
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ (Set.range v)
  have hK_rank : Module.finrank ℝ K = r - r' := by
    dsimp only [K]
    rw [finrank_span_eq_card hv_lin, Fintype.card_fin]
  have hK_le : K ≤ W'ᗮ := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ (b _).property)
  have hdisj : W' ⊓ K = ⊥ :=
    eq_bot_iff.mpr fun x ⟨hxW', hxK⟩ ↦ W'.orthogonal_disjoint.le_bot ⟨hxW', hK_le hxK⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W' K
  rw [hW', hK_rank, hdisj, finrank_bot, add_zero] at hsup
  refine ⟨W' ⊔ K, le_sup_left, ?_⟩
  omega

/-- Monotonicity of an oblivious subspace embedding in the subspace dimension `r' ≤ r ≤ m`. -/
theorem IsObliviousSubspaceEmbedding.mono_rank {s m r r' : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) (hr' : r' ≤ r) (hr : r ≤ m) :
    IsObliviousSubspaceEmbedding μ r' ε δ := by
  have := hμ.isProbabilityMeasure
  refine ⟨hμ.isProbabilityMeasure, hμ.eps_nonneg, hμ.eps_lt_one, hμ.delta_nonneg, hμ.delta_le_one,
    fun W' hW' ↦ ?_⟩
  obtain ⟨W, hW_le, hW_rank⟩ := exists_le_submodule_finrank_eq W' hW' hr' hr
  have hsub : {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding W ε} ⊆
      {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding W' ε} :=
    fun _ hS ↦ hS.mono hW_le
  exact (hμ.prob_subspace_ge hW_rank).trans (measureReal_mono hsub)

private lemma exists_orthonormalCols_range_eq {m r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (hW : Module.finrank ℝ W = r) :
    ∃ U : Matrix (Fin m) (Fin r) ℝ, Uᵀ * U = 1 ∧ LinearMap.range U.toEuclideanLin = W := by
  let e : OrthonormalBasis (Fin r) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let U : Matrix (Fin m) (Fin r) ℝ :=
    Matrix.of fun i j ↦ (e j : EuclideanSpace ℝ (Fin m)).ofLp i
  have hU_ortho : Uᵀ * U = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ⟪e j₁, e j₂⟫_ℝ = ∑ i : Fin m, U i j₁ * U i j₂ := by
      rw [Submodule.coe_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [U, mul_comm]
    simp only [Matrix.transpose_apply]
    rw [← hinner, orthonormal_iff_ite.mp e.orthonormal]
  have hU_apply (x : EuclideanSpace ℝ (Fin r)) :
      U.toEuclideanLin x = ∑ j : Fin r, x.ofLp j • (e j : EuclideanSpace ℝ (Fin m)) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [U, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hrange : LinearMap.range U.toEuclideanLin = W := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hU_apply]
      exact Submodule.sum_mem W fun j _ ↦ W.smul_mem _ (e j).property
    · intro w hw
      refine ⟨WithLp.toLp 2 (fun j ↦ e.repr ⟨w, hw⟩ j), ?_⟩
      rw [hU_apply]
      have hrepr : (⟨w, hw⟩ : W) = ∑ j : Fin r, e.repr ⟨w, hw⟩ j • e j :=
        (e.sum_repr ⟨w, hw⟩).symm
      simpa using congrArg Subtype.val hrepr.symm
  exact ⟨U, hU_ortho, hrange⟩

/-- Orthonormal-column matrix equivalence for `Matrix.IsObliviousSubspaceEmbedding`. -/
theorem isObliviousSubspaceEmbedding_iff_orthonormal_cols {s m r : ℕ}
    (μ : Measure (Matrix (Fin s) (Fin m) ℝ)) (ε δ : ℝ) :
    IsObliviousSubspaceEmbedding μ r ε δ ↔
      IsProbabilityMeasure μ ∧ 0 ≤ ε ∧ ε < 1 ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
        ∀ U : Matrix (Fin m) (Fin r) ℝ, Uᵀ * U = 1 →
          1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
            S.IsNormSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε} := by
  constructor
  · intro hμ
    refine ⟨hμ.isProbabilityMeasure, hμ.eps_nonneg, hμ.eps_lt_one, hμ.delta_nonneg,
      hμ.delta_le_one, fun U hU ↦ ?_⟩
    have hU' : Uᴴ * U = 1 := by
      rwa [conjTranspose_eq_transpose_of_trivial]
    have hinj : Function.Injective U.toEuclideanLin := fun x y hxy ↦ by
      have hsub : ‖U.toEuclideanLin (x - y)‖ = ‖x - y‖ :=
        norm_toEuclideanLin_eq_of_conjTranspose_mul_eq_one hU' (x - y)
      rw [map_sub, hxy, sub_self, norm_zero] at hsub
      exact sub_eq_zero.mp (norm_eq_zero.mp hsub.symm)
    have hrank : Module.finrank ℝ (LinearMap.range U.toEuclideanLin) = r := by
      rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
    exact hμ.prob_subspace_ge hrank
  · rintro ⟨hprob, h0, h1, hd0, hd1, hcols⟩
    refine ⟨hprob, h0, h1, hd0, hd1, fun W hW ↦ ?_⟩
    obtain ⟨U, hU_ortho, hU_range⟩ := exists_orthonormalCols_range_eq W hW
    simpa only [hU_range] using hcols U hU_ortho

end ObliviousSubspaceEmbedding

/-! ### Non-vacuity and separation witnesses on `Fin 2` -/

section Witnesses

section NormWitnesses
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Positive `Fin 2` witness for `Matrix.IsNormSubspaceEmbedding`: `diag(1, 1/2)` is a norm
`(3/4)`-subspace embedding of `⊤` over any `𝕜 ∈ {ℝ, ℂ}` with `diag(1, 1/2) ≠ 1`. -/
theorem exists_isNormSubspaceEmbedding_fin_two :
    ∃ (Θ : Matrix (Fin 2) (Fin 2) 𝕜) (ε : ℝ),
      Θ ≠ 1 ∧ 0 < ε ∧ ε < 1 ∧ Θ.IsNormSubspaceEmbedding ⊤ ε :=
  ⟨diagonal ![(1 : 𝕜), ((2⁻¹ : ℝ) : 𝕜)], 3 / 4, isSubspaceEmbedding_fin_two_diagonal.1,
    by norm_num, by norm_num, isSubspaceEmbedding_fin_two_diagonal.2.to_isNormSubspaceEmbedding⟩

/-- Negative `Fin 2` witness for `Matrix.IsNormSubspaceEmbedding`: the rank-1 coordinate
projector `diag(1, 0)` is nonzero yet fails to be a norm `ε`-subspace embedding of `⊤` for every
`ε : ℝ`. -/
theorem not_isNormSubspaceEmbedding_fin_two_proj :
    let Θ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(1 : 𝕜), 0]
    Θ ≠ 0 ∧ ∀ ε : ℝ, ¬ Θ.IsNormSubspaceEmbedding ⊤ ε := by
  intro Θ
  refine ⟨not_isSubspaceEmbedding_fin_two_proj.1, fun ε hΘ ↦ ?_⟩
  let y : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
  have hker : Θ.toEuclideanLin y = 0 := by
    ext i
    fin_cases i <;> simp [Θ, y, toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
  have hy0 := hΘ.eq_zero_of_apply_eq_zero Submodule.mem_top hker
  have hy1 := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 1) hy0
  simp [y, EuclideanSpace.single] at hy1

end NormWitnesses

section ObliviousWitnesses

open MeasureTheory

/-- Concrete `Fin 2` non-vacuity witness for `Matrix.IsObliviousSubspaceEmbedding`: the Dirac
distribution on `1 : Matrix (Fin 2) (Fin 2) ℝ` is an `(r, ε, δ)`-oblivious subspace embedding
for all `r : ℕ`, `0 ≤ ε < 1`, and `0 ≤ δ ≤ 1`. -/
theorem isObliviousSubspaceEmbedding_dirac_one_fin_two (r : ℕ) {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsObliviousSubspaceEmbedding (Measure.dirac (1 : Matrix (Fin 2) (Fin 2) ℝ)) r ε δ := by
  refine ⟨inferInstance, hε0, hε1, hδ0, hδ1, fun W _ ↦ ?_⟩
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
      {S : Matrix (Fin 2) (Fin 2) ℝ | S.IsNormSubspaceEmbedding W ε} :=
    isNormSubspaceEmbedding_one hε0 hε1
  rw [Measure.real_def, Measure.dirac_apply' _ (measurableSet_setOf_isNormSubspaceEmbedding W ε),
    Set.indicator_of_mem h1, Pi.one_apply, ENNReal.toReal_one]
  linarith

end ObliviousWitnesses

end Witnesses

end Matrix
