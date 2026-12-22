module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Gaussian Randomized Range Finder Expected Spectral-Norm Bounds

Under standard Lean axioms, deterministic and expected Euclidean operator-norm (`ℓ² → ℓ²`)
bounds for the Halko–Martinsson–Tropp Gaussian randomized range finder
`A - (A * Ω).rangeProjector * A = (A * Ω).complRangeProjector * A` under
`Ω ~ stdGaussianMatrix n (k + p)` (with no upper bound on `k` or `p` relative to `m` or `n`):
tail Frobenius norm `Matrix.tailFrobeniusNorm` and equality with `‖A - A.truncatedSVD k‖_F`,
deterministic block spectral range-finder bound via `w = Ω₁.pinv *ᵥ u` and symmetric two-sided
compression, almost-sure exactness when `A.rank ≤ k`, global Bochner integrability, mixed and pure
singular-value (`1 + 4 * √(min m n * (k + p)) / (p - 1)`) expectation bounds for `2 ≤ p`, adaptive
tolerance guarantee, and a concrete `Fin 2` witness.

## Main declarations

- `Matrix.tailFrobeniusNorm`, `Matrix.tailFrobeniusNorm_eq_frobenius_norm_sub_truncatedSVD`,
  `Matrix.tailFrobeniusNorm_le_sqrt_sub_mul_singularValues`,
  `Matrix.tailFrobeniusNorm_le_sqrt_min_mul_singularValues`.
- `Matrix.sub_rangeProjector_mul_eq_complRangeProjector_mul`, `Matrix.opNorm_rangeProjector_mul_le`,
  `Matrix.opNorm_complRangeProjector_mul_le`, `Matrix.opNorm_complRangeProjector_mul_fromBlocks_le`,
  `Matrix.opNorm_sq_complRangeProjector_mul_fromBlocks_le`,
  `Matrix.IsSymm.opNorm_sub_rangeProjector_mul_self_le`,
  `Matrix.IsSymm.opNorm_sub_mul_rangeProjector_mul_le`.
- `Matrix.integrable_opNorm_complRangeProjector_mul`,
  `Matrix.integrable_opNorm_sub_rangeProjector_mul`,
  `Matrix.ae_complRangeProjector_mul_eq_zero_of_rank_le`,
  `Matrix.ae_complRangeProjector_mul_eq_zero_of_min_le`,
  `Matrix.integral_opNorm_complRangeProjector_mul_le_hmt`,
  `Matrix.integral_opNorm_complRangeProjector_mul_le_hmt_truncatedSVD`,
  `Matrix.integral_opNorm_sub_rangeProjector_mul_le_hmt`,
  `Matrix.integral_opNorm_sub_rangeProjector_mul_le_hmt_sq`,
  `Matrix.integral_opNorm_sub_rangeProjector_mul_le_of_tol`,
  `Matrix.IsSymm.integral_opNorm_sub_mul_rangeProjector_mul_le_hmt`,
  `Matrix.exists_spectralRangeFinder_witness_fin_two`.

## References

* Thomas O'Leary-Roseberry, Umberto Villa, Peng Chen, Omar Ghattas, *Derivative-Informed
  Projected Neural Networks for High-Dimensional Parametric Maps Governed by PDEs*,
  arXiv:2011.15110 (2020) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace

namespace Matrix

/-! ### 1. Tail Frobenius Norm and Singular-Value Decay Bridges -/

section TailFrobenius

/-- The **tail Frobenius norm** `√(∑_{j ≥ k} σ_j(A)²)` of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def tailFrobeniusNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ)),
    ((toEuclideanLin A).singularValues j) ^ 2)

/-- Definitional formula for `Matrix.tailFrobeniusNorm`. -/
theorem tailFrobeniusNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    A.tailFrobeniusNorm k = Real.sqrt (∑ j ∈ Finset.univ.filter
      (fun j : Fin (min m n) ↦ k ≤ (j : ℕ)), ((toEuclideanLin A).singularValues j) ^ 2) := by rfl

@[simp, grind =] theorem tailFrobeniusNorm_zero_left {m n : ℕ} (k : ℕ) :
    (0 : Matrix (Fin m) (Fin n) ℝ).tailFrobeniusNorm k = 0 := by simp [tailFrobeniusNorm_def]

/-- Nonnegativity of `Matrix.tailFrobeniusNorm`. -/
theorem tailFrobeniusNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    0 ≤ A.tailFrobeniusNorm k := Real.sqrt_nonneg _

/-- Squared tail Frobenius norm as the sum of squared singular values from index `k` onward. -/
theorem tailFrobeniusNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    A.tailFrobeniusNorm k ^ 2 = ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ)),
      ((toEuclideanLin A).singularValues j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- When `A.rank ≤ k`, all singular values from index `k` onward vanish. -/
theorem tailFrobeniusNorm_eq_zero_of_rank_le {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hr : A.rank ≤ k) : A.tailFrobeniusNorm k = 0 := by
  rw [tailFrobeniusNorm_def, Finset.sum_eq_zero, Real.sqrt_zero]; intro j hj
  have hzero : (toEuclideanLin A).singularValues j = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← A.rank_eq_finrank_range_toEuclideanLin]; exact hr.trans (Finset.mem_filter.mp hj).2
  rw [hzero, zero_pow two_ne_zero]

/-- When `min m n ≤ k`, `A.tailFrobeniusNorm k = 0`. -/
theorem tailFrobeniusNorm_eq_zero_of_min_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hmk : min m n ≤ k) : A.tailFrobeniusNorm k = 0 :=
  A.tailFrobeniusNorm_eq_zero_of_rank_le <|
    (le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)).trans hmk

open scoped Matrix.Norms.Frobenius in
/-- Identification of `A.tailFrobeniusNorm k` with `‖A - A.truncatedSVD k‖_F`. -/
theorem tailFrobeniusNorm_eq_frobenius_norm_sub_truncatedSVD {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : A.tailFrobeniusNorm k = ‖A - A.truncatedSVD k‖ := by
  refine (sq_eq_sq₀ (A.tailFrobeniusNorm_nonneg k) (norm_nonneg _)).mp ?_
  rw [tailFrobeniusNorm_sq, frobenius_norm_sub_truncatedSVD_sq]
  have hcard : min (Fintype.card (Fin n)) (Fintype.card (Fin m)) = min m n := by
    rw [Fintype.card_fin, Fintype.card_fin, min_comm]
  symm; simpa only [Finset.sum_filter] using Fintype.sum_equiv (finCongr hcard)
    (fun j ↦ if k ≤ (j : ℕ) then ((toEuclideanLin A).singularValues j) ^ 2 else 0)
    (fun j ↦ if k ≤ (j : ℕ) then ((toEuclideanLin A).singularValues j) ^ 2 else 0) (fun j ↦ by simp)

/-- Singular-value decay bound `A.tailFrobeniusNorm k ≤ √(min m n - k) * σ_k(A)`. -/
theorem tailFrobeniusNorm_le_sqrt_sub_mul_singularValues {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) : A.tailFrobeniusNorm k ≤
      Real.sqrt ((min m n - k : ℕ) : ℝ) * (toEuclideanLin A).singularValues k := by
  let S := Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ))
  have hcard_le : S.card ≤ min m n - k := by
    have hcompl : S = (Finset.univ.filter (fun j : Fin (min m n) ↦ (j : ℕ) < k))ᶜ := by
      ext j; simp [S]
    rw [hcompl, Finset.card_compl, Fintype.card_fin, Fin.card_filter_val_lt]; omega
  have hsum_le : ∑ j ∈ S, ((toEuclideanLin A).singularValues j) ^ 2 ≤
      ((min m n - k : ℕ) : ℝ) * ((toEuclideanLin A).singularValues k) ^ 2 := by
    calc ∑ j ∈ S, ((toEuclideanLin A).singularValues j) ^ 2
        ≤ ∑ _j ∈ S, ((toEuclideanLin A).singularValues k) ^ 2 := Finset.sum_le_sum fun j hj ↦
          pow_le_pow_left₀ ((toEuclideanLin A).singularValues_nonneg j)
            ((toEuclideanLin A).singularValues_antitone (Finset.mem_filter.mp hj).2) 2
      _ = (S.card : ℝ) * ((toEuclideanLin A).singularValues k) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((min m n - k : ℕ) : ℝ) * ((toEuclideanLin A).singularValues k) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (sq_nonneg _)
  refine (Real.sqrt_le_sqrt hsum_le).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq ((toEuclideanLin A).singularValues_nonneg k)]

/-- Dimension-level tail bound `A.tailFrobeniusNorm k ≤ √(min m n) * σ_k(A)`. -/
theorem tailFrobeniusNorm_le_sqrt_min_mul_singularValues {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) : A.tailFrobeniusNorm k ≤
      Real.sqrt (min m n : ℝ) * (toEuclideanLin A).singularValues k := by
  rw [← Nat.cast_min]; exact (A.tailFrobeniusNorm_le_sqrt_sub_mul_singularValues k).trans <|
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le _ _)))
      ((toEuclideanLin A).singularValues_nonneg k)

end TailFrobenius

/-! ### 2. Deterministic Block Spectral Range-Finder Bound and Symmetric Compression -/

section DeterministicSpectral

/-- Algebraic rewrite `A - B.rangeProjector * A = B.complRangeProjector * A`. -/
theorem sub_rangeProjector_mul_eq_complRangeProjector_mul {m n l : Type*} [Fintype m]
    [DecidableEq m] [Fintype l] (B : Matrix m l ℝ) (A : Matrix m n ℝ) :
    A - B.rangeProjector * A = B.complRangeProjector * A := by
  rw [complRangeProjector_eq_one_sub, Matrix.sub_mul, Matrix.one_mul]

private lemma l2_opNorm_le_one_of_symm_idem {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℝ} (hPsymm : Pᵀ = P) (hPidem : P * P = P) :
    ‖P.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [conjTranspose_eq_transpose_of_trivial, hPsymm, hPidem] at h
  have hle : ‖P‖ ≤ 1 := by nlinarith [norm_nonneg P]
  rwa [Matrix.l2_opNorm_def, LinearEquiv.trans_apply] at hle

/-- Left multiplication by `B.complRangeProjector` contracts the Euclidean operator norm. -/
theorem opNorm_complRangeProjector_mul_le {m n l : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype l] (B : Matrix m l ℝ) (A : Matrix m n ℝ) :
    ‖(B.complRangeProjector * A).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hP := l2_opNorm_le_one_of_symm_idem (transpose_complRangeProjector B)
    (complRangeProjector_mul_self B)
  rw [← LinearEquiv.trans_apply, ← Matrix.l2_opNorm_def] at hP
  have h := (Matrix.l2_opNorm_mul B.complRangeProjector A).trans
    ((mul_le_mul_of_nonneg_right hP (norm_nonneg A)).trans_eq (one_mul _))
  rwa [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply] at h

/-- Left multiplication by `B.rangeProjector` contracts the Euclidean operator norm. -/
theorem opNorm_rangeProjector_mul_le {m n l : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [Fintype l] (B : Matrix m l ℝ) (A : Matrix m n ℝ) :
    ‖(B.rangeProjector * A).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  classical
  open scoped Matrix.Norms.L2Operator in
  have hP := l2_opNorm_le_one_of_symm_idem (transpose_rangeProjector B) (rangeProjector_mul_self B)
  rw [← LinearEquiv.trans_apply, ← Matrix.l2_opNorm_def] at hP
  have h := (Matrix.l2_opNorm_mul B.rangeProjector A).trans
    ((mul_le_mul_of_nonneg_right hP (norm_nonneg A)).trans_eq (one_mul _))
  rwa [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply] at h

/-- **Deterministic block spectral range-finder squared bound**: for block-diagonal
`S_mat = diag(D₁, D₂)` (without invertibility or symmetry of `D₁`) and `Ω' = [Ω₁; Ω₂]` with
`(Ω₁ * Ω₁ᵀ).PosDef`, `‖((S_mat * Ω').complRangeProjector * S_mat)‖₂² ≤ ‖D₂‖₂² +
‖D₂ * Ω₂ * Ω₁.pinv‖₂²`. -/
theorem opNorm_sq_complRangeProjector_mul_fromBlocks_le {k s r l : ℕ}
    (D₁ : Matrix (Fin k) (Fin k) ℝ) (D₂ : Matrix (Fin s) (Fin r) ℝ)
    {Ω₁ : Matrix (Fin k) (Fin l) ℝ} (hΩ₁ : (Ω₁ * Ω₁ᵀ).PosDef) (Ω₂ : Matrix (Fin r) (Fin l) ℝ) :
    let S_mat : Matrix (Fin (k + s)) (Fin (k + r)) ℝ :=
      (fromBlocks D₁ 0 0 D₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let Ω' : Matrix (Fin (k + r)) (Fin l) ℝ := (fromRows Ω₁ Ω₂).submatrix finSumFinEquiv.symm id
    ‖((S_mat * Ω').complRangeProjector * S_mat).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      ‖D₂.toEuclideanLin.toContinuousLinearMap‖ ^ 2 +
        ‖(D₂ * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  intro S_mat Ω'; let Y : Matrix (Fin (k + s)) (Fin l) ℝ := S_mat * Ω'
  let T₁ := D₂.toEuclideanLin.toContinuousLinearMap
  let T₂ := (D₂ * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap
  set C : ℝ := Real.sqrt (‖T₁‖ ^ 2 + ‖T₂‖ ^ 2)
  have hΩ₁_pinv : Ω₁ * Ω₁.pinv = 1 := (pinv_eq_of_posDef_mul_transpose hΩ₁).2.2.1
  have hY_pinv : Y * Ω₁.pinv =
      (fromRows D₁ (D₂ * Ω₂ * Ω₁.pinv)).submatrix finSumFinEquiv.symm id := by
    have hprod : Y = (fromBlocks D₁ 0 0 D₂ * fromRows Ω₁ Ω₂).submatrix finSumFinEquiv.symm id := by
      ext j c; simp only [Y, S_mat, Ω', Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      rw [← Equiv.sum_comp finSumFinEquiv]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [Equiv.symm_apply_apply]
    have hfb : fromBlocks D₁ (0 : Matrix (Fin k) (Fin r) ℝ) 0 D₂ * fromRows Ω₁ Ω₂ * Ω₁.pinv =
        fromRows D₁ (D₂ * Ω₂ * Ω₁.pinv) := by
      rw [fromBlocks_mul_fromRows]; simp only [Matrix.zero_mul, add_zero, zero_add, fromRows_mul]
      congr 1; rw [Matrix.mul_assoc, hΩ₁_pinv, Matrix.mul_one]
    rw [show Y * Ω₁.pinv =
        (fromBlocks D₁ 0 0 D₂ * fromRows Ω₁ Ω₂ * Ω₁.pinv).submatrix finSumFinEquiv.symm id by
      rw [hprod]; ext j c; simp [Matrix.mul_apply], hfb]
  have hop_le : ‖(Y.complRangeProjector * S_mat).toEuclideanLin.toContinuousLinearMap‖ ≤ C := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i ↦ x.ofLp (finSumFinEquiv (Sum.inl i))
    let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun j ↦ x.ofLp (finSumFinEquiv (Sum.inr j))
    let b := S_mat.toEuclideanLin x; let w := Ω₁.pinv.toEuclideanLin u
    have hproj_eq : ((Y.complRangeProjector * S_mat).toEuclideanLin.toContinuousLinearMap x) =
        (1 - Y * Y.pinv).toEuclideanLin b := by
      change (Y.complRangeProjector * S_mat).toEuclideanLin x = _
      rw [complRangeProjector_def, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    have hpyth := norm_toEuclideanLin_sub_sq_eq_pinv Y b w
    have hbest : ‖(1 - Y * Y.pinv).toEuclideanLin b‖ ^ 2 ≤ ‖Y.toEuclideanLin w - b‖ ^ 2 := by
      linarith [sq_nonneg ‖Y.toEuclideanLin (w - Y.pinv.toEuclideanLin b)‖]
    have hYw_eq : Y.toEuclideanLin w = (Y * Ω₁.pinv).toEuclideanLin u := by
      simp only [w, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
    have hdiff_inl (a : Fin k) :
        (Y.toEuclideanLin w - b).ofLp (finSumFinEquiv (Sum.inl a)) = 0 := by
      rw [hYw_eq, hY_pinv]; simp only [b, S_mat, PiLp.sub_apply, toEuclideanLin, toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply,
        fromRows_apply_inl]
      have hsum_x : (∑ idx : Fin (k + r),
          (fromBlocks D₁ 0 0 D₂) (Sum.inl a) (finSumFinEquiv.symm idx) * x.ofLp idx) =
          ∑ i : Fin k, D₁ a i * u.ofLp i := by
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]; simp [u]
      rw [hsum_x, sub_self]
    have hdiff_inr (c : Fin s) :
        (Y.toEuclideanLin w - b).ofLp (finSumFinEquiv (Sum.inr c)) = (T₂ u - T₁ v).ofLp c := by
      rw [hYw_eq, hY_pinv]; simp only [b, S_mat, T₁, T₂, LinearMap.coe_toContinuousLinearMap',
        PiLp.sub_apply, toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply, fromRows_apply_inr]
      have hsum_x : (∑ idx : Fin (k + r),
          (fromBlocks D₁ 0 0 D₂) (Sum.inr c) (finSumFinEquiv.symm idx) * x.ofLp idx) =
          ∑ j : Fin r, D₂ c j * v.ofLp j := by
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]; simp [v]
      rw [hsum_x]
    have hres_sq : ‖Y.toEuclideanLin w - b‖ ^ 2 = ‖T₂ u - T₁ v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp_rw [hdiff_inl, hdiff_inr, zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]
    have hx_sq : ‖v‖ ^ 2 + ‖u‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
        add_comm]
    have htri : ‖T₂ u - T₁ v‖ ≤ ‖T₁‖ * ‖v‖ + ‖T₂‖ * ‖u‖ :=
      (norm_sub_le _ _).trans <| (add_comm _ _).trans_le <|
        add_le_add (T₁.le_opNorm v) (T₂.le_opNorm u)
    have hcs_sq : ‖T₂ u - T₁ v‖ ^ 2 ≤ (‖T₁‖ ^ 2 + ‖T₂‖ ^ 2) * ‖x‖ ^ 2 := by
      rw [← hx_sq]; exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (by nlinarith [sq_nonneg (‖T₁‖ * ‖u‖ - ‖T₂‖ * ‖v‖)])
    have htot_sq : ‖((Y.complRangeProjector * S_mat).toEuclideanLin.toContinuousLinearMap x)‖ ^ 2 ≤
        C ^ 2 * ‖x‖ ^ 2 := by
      rw [hproj_eq, Real.sq_sqrt (by positivity)]; exact hbest.trans (hres_sq.trans_le hcs_sq)
    have hsq := Real.sqrt_le_sqrt htot_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg C),
      Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsq
  exact (pow_le_pow_left₀ (norm_nonneg _) hop_le 2).trans_eq (Real.sq_sqrt (by positivity))

/-- **Deterministic block spectral range-finder subadditive bound**: under `(Ω₁ * Ω₁ᵀ).PosDef`,
`‖((S_mat * Ω').complRangeProjector * S_mat)‖₂ ≤ ‖D₂‖₂ + ‖D₂ * Ω₂ * Ω₁.pinv‖₂`. -/
theorem opNorm_complRangeProjector_mul_fromBlocks_le {k s r l : ℕ}
    (D₁ : Matrix (Fin k) (Fin k) ℝ) (D₂ : Matrix (Fin s) (Fin r) ℝ)
    {Ω₁ : Matrix (Fin k) (Fin l) ℝ} (hΩ₁ : (Ω₁ * Ω₁ᵀ).PosDef) (Ω₂ : Matrix (Fin r) (Fin l) ℝ) :
    let S_mat : Matrix (Fin (k + s)) (Fin (k + r)) ℝ :=
      (fromBlocks D₁ 0 0 D₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let Ω' : Matrix (Fin (k + r)) (Fin l) ℝ := (fromRows Ω₁ Ω₂).submatrix finSumFinEquiv.symm id
    ‖((S_mat * Ω').complRangeProjector * S_mat).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖D₂.toEuclideanLin.toContinuousLinearMap‖ +
        ‖(D₂ * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖ := by
  intro S_mat Ω'; have hsq := opNorm_sq_complRangeProjector_mul_fromBlocks_le D₁ D₂ hΩ₁ Ω₂
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.trans ?_)
  nlinarith [norm_nonneg D₂.toEuclideanLin.toContinuousLinearMap,
    norm_nonneg (D₂ * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap]

private lemma l2_opNorm_transpose_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) :
    ‖Mᵀ.toEuclideanLin.toContinuousLinearMap‖ = ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  open scoped Matrix.Norms.L2Operator in
  have h := Matrix.l2_opNorm_conjTranspose M
  rwa [conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply] at h

/-- **Symmetric two-sided range-projector compression bound**: for symmetric `A : Matrix m m ℝ`,
`‖A - B.rangeProjector * A * B.rangeProjector‖₂ ≤ 2 * ‖B.complRangeProjector * A‖₂`. -/
theorem IsSymm.opNorm_sub_rangeProjector_mul_self_le {m l : Type*} [Fintype m] [DecidableEq m]
    [Fintype l] {A : Matrix m m ℝ} (hA : A.IsSymm) (B : Matrix m l ℝ) :
    ‖(A - B.rangeProjector * A * B.rangeProjector).toEuclideanLin.toContinuousLinearMap‖ ≤
      2 * ‖(B.complRangeProjector * A).toEuclideanLin.toContinuousLinearMap‖ := by
  let P := B.rangeProjector; let Q := B.complRangeProjector
  have hsplit : A - P * A * P = Q * A + P * (A * Q) := by
    dsimp only [P, Q]; rw [complRangeProjector_eq_one_sub, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, ← Matrix.mul_assoc]; abel
  have hAQ : A * Q = (Q * A)ᵀ := by rw [transpose_mul, hA.eq, transpose_complRangeProjector]
  rw [hsplit, map_add, map_add]
  exact (norm_add_le _ _).trans <| (add_le_add_right (opNorm_rangeProjector_mul_le B (A * Q))
    _).trans_eq <| by rw [hAQ, l2_opNorm_transpose_eq]; ring

/-- **Symmetric single-pass sketched compression bound**: for symmetric `A : Matrix m m ℝ`,
`‖A - (A * Ω).rangeProjector * A * (A * Ω).rangeProjector‖₂ ≤
 2 * ‖(A * Ω).complRangeProjector * A‖₂`. -/
theorem IsSymm.opNorm_sub_mul_rangeProjector_mul_le {m l : Type*} [Fintype m] [DecidableEq m]
    [Fintype l] {A : Matrix m m ℝ} (hA : A.IsSymm) (Ω : Matrix m l ℝ) :
    ‖(A - (A * Ω).rangeProjector * A *
        (A * Ω).rangeProjector).toEuclideanLin.toContinuousLinearMap‖ ≤
      2 * ‖((A * Ω).complRangeProjector * A).toEuclideanLin.toContinuousLinearMap‖ :=
  hA.opNorm_sub_rangeProjector_mul_self_le (A * Ω)

end DeterministicSpectral

/-! ### 3. Almost-Sure Low-Rank Exactness and Expected Spectral-Norm Bounds -/

section GaussianSpectralBounds

private lemma continuous_l2OpNorm_matrix (m n : ℕ) :
    Continuous fun M : Matrix (Fin m) (Fin n) ℝ ↦ ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  let φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)

private lemma measurable_opNorm_complRangeProjector_mul {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
      ‖((A * Ω).complRangeProjector * A).toEuclideanLin.toContinuousLinearMap‖ :=
  (continuous_l2OpNorm_matrix m n).measurable.comp <|
    TauCeti.measurable_matrix_mul.comp ((Matrix.measurable_complRangeProjector.comp
      (continuous_const.matrix_mul continuous_id).measurable).prodMk measurable_const)

/-- Global Bochner integrability of `‖(A * Ω).complRangeProjector * A‖₂`. -/
theorem integrable_opNorm_complRangeProjector_mul {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
      ‖((A * Ω).complRangeProjector * A).toEuclideanLin.toContinuousLinearMap‖)
      (stdGaussianMatrix n l) := by
  refine Integrable.of_bound (measurable_opNorm_complRangeProjector_mul A).aestronglyMeasurable
    ‖A.toEuclideanLin.toContinuousLinearMap‖ (ae_of_all _ fun Ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact opNorm_complRangeProjector_mul_le (A * Ω) A

/-- Global Bochner integrability of `‖A - (A * Ω).rangeProjector * A‖₂`. -/
theorem integrable_opNorm_sub_rangeProjector_mul {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
      ‖(A - (A * Ω).rangeProjector * A).toEuclideanLin.toContinuousLinearMap‖)
      (stdGaussianMatrix n l) := by
  simpa only [sub_rangeProjector_mul_eq_complRangeProjector_mul] using
    integrable_opNorm_complRangeProjector_mul (l := l) A

private lemma complRangeProjector_orthogonal_mul_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {U : Matrix m m ℝ} (hU : U ∈ Matrix.orthogonalGroup m ℝ) (B : Matrix m n ℝ) :
    (U * B).complRangeProjector = U * B.complRangeProjector * Uᵀ := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' m ℝ).mp hU
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff m ℝ).mp hU
  have hpinv : (U * B).pinv = B.pinv * Uᵀ := by
    refine (IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, ?_, ?_⟩).symm
    · calc (U * B) * (B.pinv * Uᵀ) * (U * B)
          = U * (B * B.pinv) * (Uᵀ * U) * B := by simp only [Matrix.mul_assoc]
        _ = U * B := by rw [hUtU, Matrix.mul_one, Matrix.mul_assoc, mul_pinv_mul_self]
    · calc (B.pinv * Uᵀ) * (U * B) * (B.pinv * Uᵀ)
          = B.pinv * (Uᵀ * U) * (B * B.pinv) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = B.pinv * Uᵀ := by
            rw [hUtU, Matrix.mul_one, ← Matrix.mul_assoc B.pinv, pinv_mul_self_mul_pinv]
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
        transpose_mul, transpose_transpose]
      have hbp : (B * B.pinv)ᵀ = B * B.pinv := by
        simpa [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv B).eq
      calc U * B.pinvᵀ * (Bᵀ * Uᵀ) = U * (B * B.pinv)ᵀ * Uᵀ := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (U * B) * (B.pinv * Uᵀ) := by rw [hbp]; simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUtU, Matrix.one_mul]
      exact (isHermitian_pinv_mul B).eq
  rw [complRangeProjector_def, complRangeProjector_def, hpinv, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, hUU]; simp only [Matrix.mul_assoc]

private lemma l2_opNorm_orthogonal_mul_left_right {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    ‖(U * B * Vᵀ).toEuclideanLin.toContinuousLinearMap‖ =
      ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  open scoped Matrix.Norms.L2Operator in
  have horth_left {p q : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ} (hQtQ : Qᵀ * Q = 1)
      (M : Matrix (Fin p) (Fin q) ℝ) : ‖Q * M‖ = ‖M‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (Q * M)
    have h2 := Matrix.l2_opNorm_conjTranspose_mul_self M
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᵀ, hQtQ, Matrix.one_mul, ← conjTranspose_eq_transpose_of_trivial,
      h2] at h1; simpa only [sq] using h1.symm
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have h : ‖U * B * Vᵀ‖ = ‖B‖ := by
    calc ‖U * B * Vᵀ‖ = ‖(U * B * Vᵀ)ᴴ‖ := (Matrix.l2_opNorm_conjTranspose _).symm
      _ = ‖V * (U * B)ᴴ‖ := by rw [conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_transpose, conjTranspose_eq_transpose_of_trivial]
      _ = ‖(U * B)ᴴ‖ := horth_left hVtV _
      _ = ‖U * B‖ := Matrix.l2_opNorm_conjTranspose _
      _ = ‖B‖ := horth_left hUtU B
  rwa [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply] at h

private lemma finSumFinEquiv_symm_lt {k s : ℕ} {x : Fin (k + s)} (hx : (x : ℕ) < k) :
    finSumFinEquiv.symm x = Sum.inl ⟨x, hx⟩ :=
  finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [finSumFinEquiv])

private lemma finSumFinEquiv_symm_ge {k s : ℕ} {x : Fin (k + s)} (hx : ¬ (x : ℕ) < k) :
    finSumFinEquiv.symm x = Sum.inr ⟨(x : ℕ) - k, by omega⟩ :=
  finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [finSumFinEquiv]; omega)

private lemma measurePreserving_topBlock_stdGaussianMatrix (k r l : ℕ) :
    MeasurePreserving (fun Ω : Matrix (Fin (k + r)) (Fin l) ℝ ↦ Ω.submatrix (Fin.castAdd r) id)
      (stdGaussianMatrix (k + r) l) (stdGaussianMatrix k l) := by
  have hmp := measurePreserving_splitRows_stdGaussianMatrix k r l
  refine ⟨measurable_fst.comp hmp.measurable, ?_⟩
  have hcomp : (fun Ω : Matrix (Fin (k + r)) (Fin l) ℝ ↦ Ω.submatrix (Fin.castAdd r) id) =
      Prod.fst ∘ fun Ω ↦ (Ω.submatrix (Fin.castAdd r) id, Ω.submatrix (Fin.natAdd k) id) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst hmp.measurable, hmp.map_eq, Measure.map_fst_prod]
  simp

/-- **Almost-sure exact low-rank recovery**: whenever `A.rank ≤ k`,
`∀ᵐ Ω ∂stdGaussianMatrix n (k + p), (A * Ω).complRangeProjector * A = 0`. -/
theorem ae_complRangeProjector_mul_eq_zero_of_rank_le {m n k p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hr : A.rank ≤ k) :
    ∀ᵐ Ω ∂stdGaussianMatrix n (k + p), (A * Ω).complRangeProjector * A = 0 := by
  by_cases hnk : n ≤ k
  · filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (k := n) (n := k + p) (by omega)]
      with Ω hΩ
    rw [complRangeProjector_eq_one_sub,
      rangeProjector_mul_eq_of_vecMul_injective A (pinv_eq_of_posDef_mul_transpose hΩ).1,
      ← complRangeProjector_eq_one_sub, complRangeProjector_mul_eq_zero]
  · push Not at hnk; obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, (Nat.add_sub_of_le hnk.le).symm⟩
    let D := canonicalFullSVD A; have hD : D.IsFullSVD A := isFullSVD_canonicalFullSVD A
    rcases hD with ⟨hU, hV, hs_nn, hs_anti, hA_eq⟩
    have hD_full : D.IsFullSVD A := ⟨hU, hV, hs_nn, hs_anti, hA_eq⟩
    let S_mat := D.sigmaMatrix
    let S₁ : Matrix (Fin m) (Fin k) ℝ := S_mat.submatrix id (Fin.castAdd r)
    have hS_zero (j : Fin m) (i : Fin (k + r)) (hi : k ≤ (i : ℕ)) : S_mat j i = 0 := by
      simp only [S_mat, FullSVD.sigmaMatrix_apply]; split_ifs with hji
      · let idx : Fin (min m (k + r)) := ⟨j.val, Nat.lt_min.mpr ⟨j.isLt, by omega⟩⟩
        rw [hD_full.singularValues_eq idx, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
          ← A.rank_eq_finrank_range_toEuclideanLin]; exact hr.trans (by dsimp [idx]; omega)
      · rfl
    have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (k + r)) ℝ).mp hV
    have hmp1 := (measurePreserving_topBlock_stdGaussianMatrix k r (k + p)).comp
      (measurePreserving_transpose_mul_stdGaussianMatrix (n := k + p) hVtV)
    filter_upwards [hmp1.quasiMeasurePreserving.ae
      (ae_posDef_mul_transpose_stdGaussianMatrix (Nat.le_add_right k p))] with Ω hΩ₁
    let Ω' := D.Vᵀ * Ω; let Ω₁ := Ω'.submatrix (Fin.castAdd r) id
    have hΩ₁_pd : (Ω₁ * Ω₁ᵀ).PosDef := hΩ₁
    have hprod_S : S_mat * Ω' = S₁ * Ω₁ := by
      ext j c; simp only [Matrix.mul_apply, S₁, Ω₁, Matrix.submatrix_apply, id_eq]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      have hR : ∑ i : Fin r, S_mat j (finSumFinEquiv (Sum.inr i)) *
          Ω' (finSumFinEquiv (Sum.inr i)) c = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hS_zero j _ (by simp [finSumFinEquiv]), zero_mul]
      rw [hR, add_zero]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hproj_S : (S_mat * Ω').complRangeProjector = S₁.complRangeProjector := by
      rw [hprod_S, complRangeProjector_eq_one_sub, complRangeProjector_eq_one_sub,
        rangeProjector_mul_eq_of_vecMul_injective S₁ (pinv_eq_of_posDef_mul_transpose hΩ₁_pd).1]
    have hS_ann : (S_mat * Ω').complRangeProjector * S_mat = 0 := by
      rw [hproj_S]; ext j i; rw [Matrix.mul_apply, Matrix.zero_apply]
      by_cases hi : (i : ℕ) < k
      · have hcol : (S₁.complRangeProjector * S₁) j ⟨i, hi⟩ = 0 := by
          rw [complRangeProjector_mul_eq_zero, Matrix.zero_apply]
        exact (Matrix.mul_apply (M := S₁.complRangeProjector) (N := S₁)).symm.trans hcol
      · exact Finset.sum_eq_zero fun a _ ↦ by rw [hS_zero a i (not_lt.mp hi), mul_zero]
    have hAΩ : A * Ω = D.U * (S_mat * Ω') := by
      rw [hA_eq, FullSVD.eval_def]; simp only [Matrix.mul_assoc, S_mat, Ω']
    have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
    rw [hAΩ, complRangeProjector_orthogonal_mul_left hU, hA_eq, FullSVD.eval_def]
    calc (D.U * (S_mat * Ω').complRangeProjector * D.Uᵀ) * (D.U * S_mat * D.Vᵀ)
        = D.U * ((S_mat * Ω').complRangeProjector * (D.Uᵀ * D.U) * S_mat) * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hUtU, Matrix.mul_one, hS_ann, Matrix.mul_zero, Matrix.zero_mul]

/-- When `min m n ≤ k`, `(A * Ω).complRangeProjector * A = 0` almost surely. -/
theorem ae_complRangeProjector_mul_eq_zero_of_min_le {m n k p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hmk : min m n ≤ k) :
    ∀ᵐ Ω ∂stdGaussianMatrix n (k + p), (A * Ω).complRangeProjector * A = 0 :=
  ae_complRangeProjector_mul_eq_zero_of_rank_le <|
    (le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)).trans hmk

private lemma svd_tail_blocks {k s r : ℕ} (A : Matrix (Fin (k + s)) (Fin (k + r)) ℝ)
    (D : FullSVD (k + s) (k + r)) (hD_full : D.IsFullSVD A) :
    ∃ (D₁ : Matrix (Fin k) (Fin k) ℝ) (D₂ : Matrix (Fin s) (Fin r) ℝ),
      D.sigmaMatrix = (fromBlocks D₁ 0 0 D₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm ∧
      ‖D₂.toEuclideanLin.toContinuousLinearMap‖ ≤ (toEuclideanLin A).singularValues k ∧
      Real.sqrt (D₂ᵀ * D₂).trace = A.tailFrobeniusNorm k := by
  have hs_nn := hD_full.2.2.1
  let D₁ : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.diagonal fun a ↦ D.s ⟨a.val, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩
  let D₂ : Matrix (Fin s) (Fin r) ℝ := Matrix.of fun a b ↦ if hab : (a : ℕ) = (b : ℕ) then
    D.s ⟨k + a.val, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩ else 0
  refine ⟨D₁, D₂, ?_, ?_, ?_⟩
  · ext x y; simp only [FullSVD.sigmaMatrix_apply, Matrix.submatrix_apply]
    by_cases hx : (x : ℕ) < k <;> by_cases hy : (y : ℕ) < k
    · rw [finSumFinEquiv_symm_lt hx, finSumFinEquiv_symm_lt hy]
      simp only [fromBlocks_apply₁₁, D₁, Matrix.diagonal_apply, Fin.ext_iff]
      by_cases hxy : (x : ℕ) = (y : ℕ) <;> simp [hxy]
    · rw [finSumFinEquiv_symm_lt hx, finSumFinEquiv_symm_ge hy]
      simp only [fromBlocks_apply₁₂, Matrix.zero_apply, dite_eq_right_iff]; omega
    · rw [finSumFinEquiv_symm_ge hx, finSumFinEquiv_symm_lt hy]
      simp only [fromBlocks_apply₂₁, Matrix.zero_apply, dite_eq_right_iff]; omega
    · rw [finSumFinEquiv_symm_ge hx, finSumFinEquiv_symm_ge hy]
      simp only [fromBlocks_apply₂₂, D₂, Matrix.of_apply]
      by_cases hxy : (x : ℕ) = (y : ℕ)
      · have hsub : (x : ℕ) - k = (y : ℕ) - k := by omega
        rw [dite_eq_left hxy, dite_eq_left hsub]; congr 1; ext; dsimp; omega
      · have hsub : (x : ℕ) - k ≠ (y : ℕ) - k := by omega
        simp [hxy, hsub]
  · let σk := (toEuclideanLin A).singularValues k
    have hσk_nn : 0 ≤ σk := (toEuclideanLin A).singularValues_nonneg k
    refine ContinuousLinearMap.opNorm_le_bound _ hσk_nn fun v ↦ ?_
    have hsq : ‖D₂.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 ≤ σk ^ 2 * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      have hrow (a : Fin s) : ((D₂ *ᵥ v.ofLp) a) ^ 2 ≤
          ∑ b : Fin r, if (a : ℕ) = (b : ℕ) then σk ^ 2 * (v.ofLp b) ^ 2 else 0 := by
        by_cases ha : (a : ℕ) < r
        · rw [Finset.sum_eq_single ⟨a.val, ha⟩]
          · simp only [↓reduceIte, Matrix.mulVec, dotProduct]; rw [Finset.sum_eq_single ⟨a.val, ha⟩]
            · let idx : Fin (min (k + s) (k + r)) :=
                ⟨k + a.val, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩
              have hle : D.s idx ≤ σk := (hD_full.singularValues_eq idx).trans_le
                ((toEuclideanLin A).singularValues_antitone (Nat.le_add_right k a.val))
              simp only [D₂, Matrix.of_apply, ↓reduceDIte, mul_pow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hs_nn idx) hle 2) (sq_nonneg _)
            · intro b _ hb; simp [D₂, show (a : ℕ) ≠ (b : ℕ) from fun h ↦ hb (Fin.ext h.symm)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hb; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hb
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]
          have hz : (D₂ *ᵥ v.ofLp) a = 0 := by
            rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun b _ ↦ ?_
            have hne : (a : ℕ) ≠ (b : ℕ) := by omega
            simp [D₂, hne]
          rw [hz, zero_pow two_ne_zero]
      refine (Finset.sum_le_sum fun a _ ↦ hrow a).trans (Finset.sum_comm.trans_le ?_)
      refine Finset.sum_le_sum fun b _ ↦ ?_
      by_cases hb : (b : ℕ) < s
      · rw [Finset.sum_eq_single ⟨b.val, hb⟩]
        · simp
        · intro a _ ha; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) ha
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]; positivity
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg σk),
      Real.sqrt_sq hσk_nn, Real.sqrt_sq (norm_nonneg _)] at hrt
  · refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (A.tailFrobeniusNorm_nonneg k)).mp ?_
    have htr_sum : (D₂ᵀ * D₂).trace = ∑ a : Fin s, ∑ b : Fin r, (D₂ a b) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      exact Finset.sum_comm
    have htr_nn : 0 ≤ (D₂ᵀ * D₂).trace := by
      rw [htr_sum]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.sq_sqrt htr_nn, tailFrobeniusNorm_sq, htr_sum]
    have hrow (a : Fin s) : ∑ b : Fin r, (D₂ a b) ^ 2 =
        if (a : ℕ) < r then ((toEuclideanLin A).singularValues (k + a.val)) ^ 2 else 0 := by
      split_ifs with ha
      · rw [Finset.sum_eq_single ⟨a.val, ha⟩]
        · let idx : Fin (min (k + s) (k + r)) := ⟨k + a.val, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩
          simpa [D₂] using congrArg (· ^ 2) (hD_full.singularValues_eq idx)
        · intro b _ hb; simp [D₂, show (a : ℕ) ≠ (b : ℕ) from fun h ↦ hb (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : (a : ℕ) ≠ (b : ℕ) := by omega
        simp [D₂, hne]
    simp_rw [hrow, ← Finset.sum_filter]
    refine Finset.sum_bij (fun a ha ↦ ⟨k + a.val, Nat.lt_min.mpr
        ⟨by omega, by have := (Finset.mem_filter.mp ha).2; omega⟩⟩)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj ↦ ⟨⟨j.val - k, by
          have := lt_of_lt_of_le j.isLt (min_le_left _ _); have :=
              (Finset.mem_filter.mp hj).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := lt_of_lt_of_le j.isLt (min_le_right _ _)
          have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩,
        Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩) (fun _ _ ↦ rfl)

/-- **Unconditional expected spectral-norm range-finder bound**: for `2 ≤ p`,
`𝔼[‖(A * Ω).complRangeProjector * A‖₂] ≤ (1 + √(k / (p - 1))) * σ_k(A) +
(e * √(k + p) / p) * A.tailFrobeniusNorm k`. -/
theorem integral_opNorm_complRangeProjector_mul_le_hmt {m n k p : ℕ} (hp : 2 ≤ p)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ,
        ‖((A * Ω).complRangeProjector * A).toEuclideanLin.toContinuousLinearMap‖
        ∂(stdGaussianMatrix n (k + p)) ≤
      (1 + Real.sqrt ((k : ℝ) / ((p : ℝ) - 1))) * (toEuclideanLin A).singularValues k +
        (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) * A.tailFrobeniusNorm k := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  by_cases hmk : min m n ≤ k
  · have hae : ∀ᵐ Ω ∂stdGaussianMatrix n (k + p),
        ‖((A * Ω).complRangeProjector * A).toEuclideanLin.toContinuousLinearMap‖ = 0 := by
      filter_upwards [ae_complRangeProjector_mul_eq_zero_of_min_le (p := p) A hmk] with Ω hΩ
      simp [hΩ]
    rw [integral_eq_zero_of_ae hae]
    have hσ : 0 ≤ (toEuclideanLin A).singularValues k := (toEuclideanLin A).singularValues_nonneg k
    have ht : 0 ≤ A.tailFrobeniusNorm k := A.tailFrobeniusNorm_nonneg k
    have hdiv : 0 ≤ (k : ℝ) / ((p : ℝ) - 1) := div_nonneg (Nat.cast_nonneg k) (by linarith)
    positivity
  · push Not at hmk
    have hkm : k < m := lt_of_lt_of_le hmk (min_le_left m n)
    have hkn : k < n := lt_of_lt_of_le hmk (min_le_right m n)
    obtain ⟨s, rfl⟩ : ∃ s, m = k + s := ⟨m - k, (Nat.add_sub_of_le hkm.le).symm⟩
    obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, (Nat.add_sub_of_le hkn.le).symm⟩
    let D := canonicalFullSVD A; have hD : D.IsFullSVD A := isFullSVD_canonicalFullSVD A
    obtain ⟨D₁, D₂, hS_eq, hD₂_op, hD₂_tr⟩ := svd_tail_blocks A D hD
    rcases hD with ⟨hU, hV, _, _, hA_eq⟩
    let S_mat : Matrix (Fin (k + s)) (Fin (k + r)) ℝ :=
      (fromBlocks D₁ 0 0 D₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    change D.sigmaMatrix = S_mat at hS_eq; let μn := stdGaussianMatrix (k + r) (k + p)
    have hnorm_eq (Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ) :
        ‖((A * Ω).complRangeProjector * A).toEuclideanLin.toContinuousLinearMap‖ =
          ‖((S_mat * (D.Vᵀ * Ω)).complRangeProjector *
            S_mat).toEuclideanLin.toContinuousLinearMap‖ := by
      have hAΩ : A * Ω = D.U * (S_mat * (D.Vᵀ * Ω)) := by
        rw [hA_eq, FullSVD.eval_def, hS_eq]; simp only [Matrix.mul_assoc]
      have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (k + s)) ℝ).mp hU
      rw [hAΩ, complRangeProjector_orthogonal_mul_left hU, hA_eq, FullSVD.eval_def, hS_eq]
      have hassoc : (D.U * (S_mat * (D.Vᵀ * Ω)).complRangeProjector * D.Uᵀ) *
          (D.U * S_mat * D.Vᵀ) =
          D.U * ((S_mat * (D.Vᵀ * Ω)).complRangeProjector * S_mat) * D.Vᵀ := by
        calc _ = D.U * (S_mat * (D.Vᵀ * Ω)).complRangeProjector * (D.Uᵀ * D.U) *
              S_mat * D.Vᵀ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hassoc, l2_opNorm_orthogonal_mul_left_right hU hV]
    have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (k + r)) ℝ).mp hV
    have hmpV := measurePreserving_transpose_mul_stdGaussianMatrix (n := k + p) hVtV
    have hint_rot :
        ∫ Ω, ‖((A * Ω).complRangeProjector * A).toEuclideanLin.toContinuousLinearMap‖ ∂μn =
          ∫ Ω', ‖((S_mat * Ω').complRangeProjector * S_mat).toEuclideanLin.toContinuousLinearMap‖
            ∂μn := by
      simp_rw [hnorm_eq]; have him := integral_map (μ := μn) hmpV.measurable.aemeasurable
        (measurable_opNorm_complRangeProjector_mul (l := k + p) S_mat).aestronglyMeasurable
      rw [hmpV.map_eq] at him; exact him.symm
    rw [hint_rot]
    let g : Matrix (Fin (k + r)) (Fin (k + p)) ℝ → ℝ := fun Ω' ↦
      ‖(D₂ * Ω'.submatrix (Fin.natAdd k) id *
        (Ω'.submatrix (Fin.castAdd r) id).pinv).toEuclideanLin.toContinuousLinearMap‖
    have hg_meas : Measurable g :=
      (continuous_l2OpNorm_matrix s k).measurable.comp <| TauCeti.measurable_matrix_mul.comp <|
        (((continuous_const.matrix_mul continuous_id).measurable.comp
            (Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply)).prodMk
          (Matrix.measurable_pinv.comp
            (Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply)))
    have hg_int : Integrable g μn :=
      ((memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable).mpr
        ((integrable_opNorm_mul_mul_pinv_sq_splitRows (k := k) hp D₂).congr
          (ae_of_all _ fun Ω' ↦ by dsimp [g]; exact (sq_abs _).symm))).integrable one_le_two
    have hae_le : ∀ᵐ Ω' ∂μn,
        ‖((S_mat * Ω').complRangeProjector * S_mat).toEuclideanLin.toContinuousLinearMap‖ ≤
          ‖D₂.toEuclideanLin.toContinuousLinearMap‖ + g Ω' := by
      filter_upwards [(measurePreserving_topBlock_stdGaussianMatrix k r
          (k + p)).quasiMeasurePreserving.ae
        (ae_posDef_mul_transpose_stdGaussianMatrix (Nat.le_add_right k p))] with Ω' hΩ₁
      have hrows : Ω' = (fromRows (Ω'.submatrix (Fin.castAdd r) id)
          (Ω'.submatrix (Fin.natAdd k) id)).submatrix finSumFinEquiv.symm id := by
        ext i j; simp only [Matrix.submatrix_apply, id_eq]
        by_cases hi : (i : ℕ) < k
        · rw [finSumFinEquiv_symm_lt hi]; rfl
        · rw [finSumFinEquiv_symm_ge hi, fromRows_apply_inr]
          simp only [Matrix.submatrix_apply, Fin.natAdd, id_eq]
          exact congrArg (fun idx ↦ Ω' idx j) (Fin.ext (by dsimp; omega))
      conv_lhs => rw [hrows]
      exact opNorm_complRangeProjector_mul_fromBlocks_le D₁ D₂ hΩ₁ _
    have hg_le := integral_opNorm_mul_mul_pinv_splitRows_le (k := k) hp D₂; rw [hD₂_tr] at hg_le
    have hmono := integral_mono_ae (integrable_opNorm_complRangeProjector_mul S_mat)
      ((integrable_const _).add hg_int) hae_le
    simp only [Pi.add_apply] at hmono
    rw [integral_add (integrable_const _) hg_int, integral_const, probReal_univ, one_smul] at hmono
    have hfac : 0 ≤ 1 + Real.sqrt ((k : ℝ) / ((p : ℝ) - 1)) := by
      have : 0 ≤ (k : ℝ) / ((p : ℝ) - 1) := div_nonneg (Nat.cast_nonneg k) (by linarith)
      positivity
    linarith [mul_le_mul_of_nonneg_left hD₂_op hfac]

open scoped Matrix.Norms.Frobenius in
/-- **Unconditional expected spectral-norm range-finder bound (`Matrix.truncatedSVD` form)**:
for `2 ≤ p`, `𝔼[‖(A * Ω).complRangeProjector * A‖₂] ≤ (1 + √(k / (p - 1))) * σ_k(A) +
(e * √(k + p) / p) * ‖A - A.truncatedSVD k‖_F`. -/
theorem integral_opNorm_complRangeProjector_mul_le_hmt_truncatedSVD {m n k p : ℕ} (hp : 2 ≤ p)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ,
        ‖((A * Ω).complRangeProjector * A).toEuclideanLin.toContinuousLinearMap‖
        ∂(stdGaussianMatrix n (k + p)) ≤
      (1 + Real.sqrt ((k : ℝ) / ((p : ℝ) - 1))) * (toEuclideanLin A).singularValues k +
        (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) * ‖A - A.truncatedSVD k‖ := by
  rw [← A.tailFrobeniusNorm_eq_frobenius_norm_sub_truncatedSVD k]
  exact integral_opNorm_complRangeProjector_mul_le_hmt hp A

/-- **Pure singular-value expected spectral-norm range-finder bound**: for `2 ≤ p`,
`𝔼[‖A - (A * Ω).rangeProjector * A‖₂] ≤ (1 + 4 * (√(min m n * (k + p)) / (p - 1))) * σ_k(A)`. -/
theorem integral_opNorm_sub_rangeProjector_mul_le_hmt {m n k p : ℕ} (hp : 2 ≤ p)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ,
        ‖(A - (A * Ω).rangeProjector * A).toEuclideanLin.toContinuousLinearMap‖
        ∂(stdGaussianMatrix n (k + p)) ≤
      (1 + 4 * (Real.sqrt ((min m n : ℝ) * ((k : ℝ) + p)) / ((p : ℝ) - 1))) *
        (toEuclideanLin A).singularValues k := by
  simp_rw [sub_rangeProjector_mul_eq_complRangeProjector_mul]; rw [← Nat.cast_min]
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  set M : ℝ := ((min m n : ℕ) : ℝ); set K : ℝ := (k : ℝ); set P : ℝ := (p : ℝ)
  set σ : ℝ := (toEuclideanLin A).singularValues k
  have hM_nn : 0 ≤ M := Nat.cast_nonneg _
  have hσ_nn : 0 ≤ σ := (toEuclideanLin A).singularValues_nonneg k
  by_cases hmk : min m n ≤ k
  · have hae : ∀ᵐ Ω ∂stdGaussianMatrix n (k + p),
        ‖((A * Ω).complRangeProjector * A).toEuclideanLin.toContinuousLinearMap‖ = 0 := by
      filter_upwards [ae_complRangeProjector_mul_eq_zero_of_min_le (p := p) A hmk] with Ω hΩ
      simp [hΩ]
    rw [integral_eq_zero_of_ae hae]; positivity
  · push Not at hmk; have hKM : K ≤ M := Nat.cast_le.mpr hmk.le
    have hbase := integral_opNorm_complRangeProjector_mul_le_hmt (k := k) hp A
    have htail : A.tailFrobeniusNorm k ≤ Real.sqrt M * σ := by
      have h := A.tailFrobeniusNorm_le_sqrt_min_mul_singularValues k; rwa [← Nat.cast_min] at h
    have hterm1 : Real.sqrt (K / (P - 1)) ≤ Real.sqrt (M * (K + P)) / (P - 1) := by
      have hmul : K * (P - 1) ≤ M * (K + P) :=
        mul_le_mul hKM (by have : 0 ≤ K := Nat.cast_nonneg k; linarith) hp1_pos.le hM_nn
      have hdiv : K / (P - 1) ≤ (M * (K + P)) / (P - 1) ^ 2 := by
        rw [show K / (P - 1) = (K * (P - 1)) / (P - 1) ^ 2 by
          rw [sq, mul_div_mul_right _ _ hp1_pos.ne']]
        exact div_le_div_of_nonneg_right hmul (sq_nonneg _)
      exact (Real.sqrt_le_sqrt hdiv).trans_eq <| by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hp1_pos.le]
    have hterm2 : (Real.exp 1 * Real.sqrt (K + P) / P) * Real.sqrt M ≤
        Real.exp 1 * (Real.sqrt (M * (K + P)) / (P - 1)) := by
      have hsqrt_mul : Real.sqrt (K + P) * Real.sqrt M = Real.sqrt (M * (K + P)) := by
        rw [mul_comm, ← Real.sqrt_mul hM_nn]
      calc (Real.exp 1 * Real.sqrt (K + P) / P) * Real.sqrt M
          = (Real.exp 1 * Real.sqrt (M * (K + P))) / P := by
              rw [div_mul_eq_mul_div, mul_assoc, hsqrt_mul]
        _ ≤ (Real.exp 1 * Real.sqrt (M * (K + P))) / (P - 1) :=
            div_le_div_of_nonneg_left (by positivity) hp1_pos (by linarith)
        _ = Real.exp 1 * (Real.sqrt (M * (K + P)) / (P - 1)) := mul_div_assoc _ _ _
    have hexp4 : 1 + Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have hcoeff : (1 + Real.sqrt (K / (P - 1))) + (Real.exp 1 * Real.sqrt (K + P) / P) * Real.sqrt M
        ≤ 1 + 4 * (Real.sqrt (M * (K + P)) / (P - 1)) := by
      have hq_nn : 0 ≤ Real.sqrt (M * (K + P)) / (P - 1) :=
        div_nonneg (Real.sqrt_nonneg _) hp1_pos.le
      linarith [mul_le_mul_of_nonneg_right hexp4 hq_nn]
    calc ∫ Ω, ‖((A * Ω).complRangeProjector * A).toEuclideanLin.toContinuousLinearMap‖
            ∂(stdGaussianMatrix n (k + p))
        ≤ (1 + Real.sqrt (K / (P - 1))) * σ +
            (Real.exp 1 * Real.sqrt (K + P) / P) * (Real.sqrt M * σ) :=
          hbase.trans (add_le_add_right (mul_le_mul_of_nonneg_left htail (by positivity)) _)
      _ = ((1 + Real.sqrt (K / (P - 1))) +
            (Real.exp 1 * Real.sqrt (K + P) / P) * Real.sqrt M) * σ := by ring
      _ ≤ (1 + 4 * (Real.sqrt (M * (K + P)) / (P - 1))) * σ :=
          mul_le_mul_of_nonneg_right hcoeff hσ_nn

/-- **Square-matrix pure singular-value expected spectral-norm bound**: for `2 ≤ p`,
`𝔼[‖A - (A * Ω).rangeProjector * A‖₂] ≤ (1 + 4 * (√(n * (k + p)) / (p - 1))) * σ_k(A)`. -/
theorem integral_opNorm_sub_rangeProjector_mul_le_hmt_sq {n k p : ℕ} (hp : 2 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ,
        ‖(A - (A * Ω).rangeProjector * A).toEuclideanLin.toContinuousLinearMap‖
        ∂(stdGaussianMatrix n (k + p)) ≤
      (1 + 4 * (Real.sqrt ((n : ℝ) * ((k : ℝ) + p)) / ((p : ℝ) - 1))) *
        (toEuclideanLin A).singularValues k := by
  simpa only [min_self] using integral_opNorm_sub_rangeProjector_mul_le_hmt (k := k) hp A

/-- **Adaptive tolerance guarantee**: if `(1 + 4 * (√(n * (k + p)) / (p - 1))) * σ_k(A) ≤ ε` with
`2 ≤ p`, then the expected spectral approximation error is at most `ε`. -/
theorem integral_opNorm_sub_rangeProjector_mul_le_of_tol {n k p : ℕ} (hp : 2 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ}
    (hε : (1 + 4 * (Real.sqrt ((n : ℝ) * ((k : ℝ) + p)) / ((p : ℝ) - 1))) *
      (toEuclideanLin A).singularValues k ≤ ε) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ,
        ‖(A - (A * Ω).rangeProjector * A).toEuclideanLin.toContinuousLinearMap‖
        ∂(stdGaussianMatrix n (k + p)) ≤ ε :=
  (integral_opNorm_sub_rangeProjector_mul_le_hmt_sq hp A).trans hε

/-- **Expected symmetric single-pass two-sided compression bound**: for symmetric `A` and `2 ≤ p`,
`𝔼[‖A - (A * Ω).rangeProjector * A * (A * Ω).rangeProjector‖₂] ≤ 2 * (1 + √(k / (p - 1))) *
σ_k(A) + 2 * (e * √(k + p) / p) * A.tailFrobeniusNorm k`. -/
theorem IsSymm.integral_opNorm_sub_mul_rangeProjector_mul_le_hmt {n k p : ℕ} (hp : 2 ≤ p)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ,
        ‖(A - (A * Ω).rangeProjector * A *
          (A * Ω).rangeProjector).toEuclideanLin.toContinuousLinearMap‖
        ∂(stdGaussianMatrix n (k + p)) ≤
      2 * (1 + Real.sqrt ((k : ℝ) / ((p : ℝ) - 1))) * (toEuclideanLin A).singularValues k +
        2 * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) * A.tailFrobeniusNorm k := by
  have hm_two : Measurable fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦
      A - (A * Ω).rangeProjector * A * (A * Ω).rangeProjector := by
    have hmP : Measurable fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦ (A * Ω).rangeProjector :=
      Matrix.measurable_rangeProjector.comp (continuous_const.matrix_mul continuous_id).measurable
    have hmPAP : Measurable fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦
        (A * Ω).rangeProjector * A * (A * Ω).rangeProjector :=
      TauCeti.measurable_matrix_mul.comp
        ((TauCeti.measurable_matrix_mul.comp (hmP.prodMk measurable_const)).prodMk hmP)
    exact Measurable.of_eval_matrix _ fun i j ↦
      measurable_const.sub ((Matrix.measurable_apply (i := i) (j := j)).comp hmPAP)
  have hint_lhs : Integrable (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦
      ‖(A - (A * Ω).rangeProjector * A *
        (A * Ω).rangeProjector).toEuclideanLin.toContinuousLinearMap‖)
      (stdGaussianMatrix n (k + p)) := by
    refine ((integrable_opNorm_complRangeProjector_mul (l := k + p) A).const_mul 2).mono'
      ((continuous_l2OpNorm_matrix n n).measurable.comp hm_two).aestronglyMeasurable
      (ae_of_all _ fun Ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hA.opNorm_sub_mul_rangeProjector_mul_le Ω
  have hmono := integral_mono hint_lhs
    ((integrable_opNorm_complRangeProjector_mul (l := k + p) A).const_mul 2)
    (fun Ω ↦ hA.opNorm_sub_mul_rangeProjector_mul_le Ω)
  rw [integral_const_mul] at hmono
  linarith [integral_opNorm_complRangeProjector_mul_le_hmt (k := k) hp A]

/-! ### 4. Concrete Two-Dimensional Non-Vacuity Witness -/

/-- Concrete `Fin 2` witness `A = diag(5, 1)` verifying `A.IsSymm`, `σ_1(A) = 1`,
`A.tailFrobeniusNorm 1 = 1`, nontriviality of the `k = 1, p = 2` expected spectral-norm bounds,
and exact almost-sure recovery at `k = 2`. -/
theorem exists_spectralRangeFinder_witness_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ A ≠ 0 ∧ (toEuclideanLin A).singularValues 1 = 1 ∧ A.tailFrobeniusNorm 1 = 1 ∧
      (∫ Ω : Matrix (Fin 2) (Fin 3) ℝ,
          ‖((A * Ω).complRangeProjector * A).toEuclideanLin.toContinuousLinearMap‖
          ∂(stdGaussianMatrix 2 3) ≤ 2 + Real.exp 1 * Real.sqrt 3 / 2) ∧
      (∫ Ω : Matrix (Fin 2) (Fin 3) ℝ,
          ‖(A - (A * Ω).rangeProjector * A).toEuclideanLin.toContinuousLinearMap‖
          ∂(stdGaussianMatrix 2 3) ≤ 1 + 4 * Real.sqrt 6) ∧
      (∀ᵐ Ω ∂stdGaussianMatrix 2 4, (A * Ω).complRangeProjector * A = 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5, 1]
  have hsymm : A.IsSymm := Matrix.isSymm_diagonal _
  have hne : A ≠ 0 := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 0
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : CompactSVD 2 2 (min 2 2) := ⟨I₂, ![5, 1], I₂⟩
  have hthin : D.IsOrderedThinSVD A := by
    rw [CompactSVD.isOrderedThinSVD_iff, CompactSVD.isCompactSVD_iff]
    refine ⟨⟨by simp [D, I₂], by simp [D, I₂], fun i ↦ by fin_cases i <;> norm_num [D], ?_⟩, ?_⟩
    · simp [A, D, I₂, CompactSVD.eval_def]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [D]
  have hsv1 : (toEuclideanLin A).singularValues 1 = 1 := by
    simpa [D] using (hthin.singularValues_eq ⟨1, by decide⟩).symm
  have htail1 : A.tailFrobeniusNorm 1 = 1 := by
    have hfilt : Finset.univ.filter (fun j : Fin (min 2 2) ↦ 1 ≤ (j : ℕ)) = {⟨1, by decide⟩} := by
      ext j; fin_cases j <;> decide
    rw [tailFrobeniusNorm_def, hfilt, Finset.sum_singleton]
    change Real.sqrt (((toEuclideanLin A).singularValues 1) ^ 2) = 1; rw [hsv1]; norm_num
  have hb1 := integral_opNorm_complRangeProjector_mul_le_hmt (k := 1) (p := 2) le_rfl A
  rw [hsv1, htail1] at hb1
  have hb2 := integral_opNorm_sub_rangeProjector_mul_le_hmt_sq (k := 1) (p := 2) le_rfl A
  rw [hsv1] at hb2
  exact ⟨A, hsymm, hne, hsv1, htail1, hb1.trans_eq (by norm_num), hb2.trans_eq (by norm_num),
    ae_complRangeProjector_mul_eq_zero_of_min_le (k := 2) (p := 2) A (by decide)⟩

end GaussianSpectralBounds

end Matrix
