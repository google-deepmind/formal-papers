module

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockCholesky
public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Probability.Filtering.UnscentedTransform
public import TauCeti.Analysis.Matrix.LDL

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Unscented Filter Bridges, Julier–Uhlmann Sigma-Point Indexing, and Affine Kalman Reductions

This module builds on the canonical outer Cholesky factor and left matrix square roots in
`PaperLib.NumericalAnalysis.LinearAlgebra.BlockCholesky` together with the unscented transform,
weighted sample moments, and unscented Kalman filter operators in
`PaperLib.Probability.Filtering.UnscentedTransform` and linear Kalman recursion in
`PaperLib.Probability.Filtering.KalmanRecursion`. It develops:

- An `LDL`-bridge characterization of the lower-triangular Cholesky factor `Matrix.choleskyFactor`
  delegating to `Matrix.PosDef.choleskyFactor`.
- The inductive Julier–Uhlmann sigma-point index type `ProbabilityTheory.SigmaPointIdx`, its
  equivalences to `UTIdx` and `Fin (2 * n + 1)`, and the factored weights `ukfWeight` and spread
  sigma points `ukfSigmaPoint` with exact moment-matching identities.
- Forecast sigma-point propagation `ukfForecastPts`, single-pass and two-stage redrawn affine
  reductions to the linear Kalman filter, and a coupled two-state nonlinear UKF benchmark on
  `Fin 2`.

## Main declarations

- `Matrix.choleskyFactor`, `Matrix.choleskyFactor_eq_posDef_choleskyFactor`,
  `Matrix.choleskyFactor_def`, `Matrix.isLowerTriangular_choleskyFactor`,
  `Matrix.choleskyFactor_diag_pos`, `Matrix.choleskyFactor_mul_transpose`,
  `Matrix.eq_choleskyFactor_iff`, `Matrix.det_choleskyFactor_pos`,
  `Matrix.isUnit_choleskyFactor`, `Matrix.isLeftSqrt_choleskyFactor`: lower-triangular positive-
  diagonal Cholesky factor delegating to `Matrix.PosDef.choleskyFactor` and its `LDL` formula.
- `ProbabilityTheory.SigmaPointIdx`, `ProbabilityTheory.sigmaPointIdxEquivOptionSum`,
  `ProbabilityTheory.card_sigmaPointIdx`, `ProbabilityTheory.sum_sigmaPointIdx`,
  `ProbabilityTheory.finSigmaPointIdxEquiv`, `ProbabilityTheory.ukfWeight`,
  `ProbabilityTheory.ukfWeight_eq_utMeanWeight`, `ProbabilityTheory.ukfSigmaPoint`,
  `ProbabilityTheory.ukfSigmaPoint_eq_utSpreadSigmaPoint`,
  `ProbabilityTheory.weightedVecMean_ukfSigmaPoint`,
  `ProbabilityTheory.weightedSampleCov_ukfSigmaPoint`,
  `ProbabilityTheory.weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt`: symmetric `2 * |ι| + 1`
  Julier–Uhlmann sigma-point indexing, weights, and exact moment matching factored onto
  `UnscentedTransform`.
- `ProbabilityTheory.ukfForecastPts`, `ProbabilityTheory.weightedVecMean_ukfForecastPts_affine`,
  `ProbabilityTheory.ukfPredCov_affine`, `ProbabilityTheory.weightedVecMean_ukfRedrawn_affine`,
  `ProbabilityTheory.ukfCrossCov_affine`, `ProbabilityTheory.ukfInnovCov_affine`,
  `ProbabilityTheory.ukfGain_affine`, `ProbabilityTheory.ukfAnalysisState_affine`,
  `ProbabilityTheory.ukfAnalysisCov_affine`, `ProbabilityTheory.ukfCrossCov_redrawn_affine`,
  `ProbabilityTheory.ukfInnovCov_redrawn_affine`, `ProbabilityTheory.ukfGain_redrawn_affine`,
  `ProbabilityTheory.ukfAnalysisState_redrawn_affine`,
  `ProbabilityTheory.ukfAnalysisCov_redrawn_affine`,
  `ProbabilityTheory.exists_nonlinear_ukf_benchmark_fin_two`: forecast propagation, single-pass
  and two-stage redrawn affine Kalman bridges, and coupled nonlinear `Fin 2` benchmark.

## References

* Wei Kang, Liang Xu, *Sparsity-Based Kalman Filters for Data Assimilation*, arXiv:1810.04236
  (2018) (source licensed under CC0 1.0).
-/

public section

open scoped Matrix

/-! ### Part A. Cholesky factor delegation and `LDL` characterization -/

namespace Matrix

section CholeskyFactor

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The unique lower-triangular positive-diagonal Cholesky factor $L$ of a symmetric
positive-definite matrix $S \in \mathbb{R}^{\iota \times \iota}$ satisfying $L L^\top = S$,
delegating to `Matrix.PosDef.choleskyFactor`. -/
noncomputable def choleskyFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) : Matrix ι ι ℝ :=
  hS.choleskyFactor

/-- `Matrix.choleskyFactor hS` coincides with the canonical `hS.choleskyFactor`. -/
theorem choleskyFactor_eq_posDef_choleskyFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    choleskyFactor hS = hS.choleskyFactor := by
  rfl

/-- Explicit `LDL` characterization of `choleskyFactor hS`: on a finite linear order with a
bottom element, `choleskyFactor hS` equals
`LDL.lower hS * Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS i))`. -/
theorem choleskyFactor_def [LocallyFiniteOrderBot ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    choleskyFactor hS =
      LDL.lower hS * Matrix.diagonal fun i ↦ Real.sqrt (LDL.diagEntries hS i) := by
  rw [choleskyFactor_eq_posDef_choleskyFactor]
  refine (hS.eq_choleskyFactor_of_isLowerTriangular ?_ ?_ ?_).symm
  · exact (LDL.isLowerTriangular_lower hS).mul (blockTriangular_diagonal _)
  · intro i
    rw [Matrix.mul_diagonal]
    simpa [LDL.lower_apply_diag hS i] using Real.sqrt_pos.mpr (LDL.diagEntries_pos hS i)
  · have hdsq : Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS i)) = LDL.diag hS := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [LDL.diag, Real.mul_self_sqrt (LDL.diagEntries_pos hS i).le]
      · simp [LDL.diag, hij]
    calc (LDL.lower hS * Matrix.diagonal fun i ↦ Real.sqrt (LDL.diagEntries hS i)) *
          (LDL.lower hS * Matrix.diagonal fun i ↦ Real.sqrt (LDL.diagEntries hS i))ᵀ
      _ = LDL.lower hS *
          (Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS i)) *
            Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS i))) * (LDL.lower hS)ᵀ := by
        simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = S := by
        rw [hdsq]; simpa [conjTranspose_eq_transpose_of_trivial] using LDL.lower_conj_diag hS

/-- The direct Cholesky factor `choleskyFactor hS` is lower triangular. -/
theorem isLowerTriangular_choleskyFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (choleskyFactor hS).IsLowerTriangular :=
  hS.isLowerTriangular_choleskyFactor

/-- Every diagonal entry of `choleskyFactor hS` is strictly positive. -/
theorem choleskyFactor_diag_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    0 < choleskyFactor hS i i :=
  hS.choleskyFactor_diag_pos i

/-- Direct Cholesky reconstruction identity `choleskyFactor hS * (choleskyFactor hS)ᵀ = S`. -/
@[simp, grind =] theorem choleskyFactor_mul_transpose {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    choleskyFactor hS * (choleskyFactor hS)ᵀ = S :=
  hS.choleskyFactor_mul_transpose

/-- Global uniqueness of the direct Cholesky factor: `L = choleskyFactor hS` holds if and only if
`L` is lower triangular with strictly positive diagonal entries and satisfies `L * Lᵀ = S`. -/
theorem eq_choleskyFactor_iff {S L : Matrix ι ι ℝ} (hS : S.PosDef) :
    L = choleskyFactor hS ↔ L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = S :=
  hS.eq_choleskyFactor_iff

/-- The determinant of `choleskyFactor hS` is strictly positive. -/
theorem det_choleskyFactor_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    0 < (choleskyFactor hS).det :=
  hS.det_choleskyFactor_pos

/-- The direct Cholesky factor `choleskyFactor hS` is an invertible matrix unit. -/
theorem isUnit_choleskyFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsUnit (choleskyFactor hS) :=
  hS.isUnit_choleskyFactor

/-- For a symmetric positive-definite matrix `S` on a finite linear order, `choleskyFactor hS` is a
left matrix square root of `S`. -/
theorem isLeftSqrt_choleskyFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (choleskyFactor hS).IsLeftSqrt S :=
  hS.isLeftSqrt_choleskyFactor

end CholeskyFactor

end Matrix

/-! ### Part B. Julier–Uhlmann sigma-point indexing and moment matching -/

namespace ProbabilityTheory

/-- Index type for the `2 * |ι| + 1` symmetric Julier–Uhlmann sigma points associated with a state
coordinate type `ι`: one central node `center` together with positive and negative directional
nodes `pos j` and `neg j` for each `j : ι`. -/
inductive SigmaPointIdx (ι : Type*)
  | center | pos (j : ι) | neg (j : ι)
  deriving DecidableEq

/-- Canonical equivalence between `SigmaPointIdx ι` and `Option (ι ⊕ ι)`. -/
@[expose] def sigmaPointIdxEquivOptionSum (ι : Type*) : SigmaPointIdx ι ≃ Option (ι ⊕ ι) where
  toFun | .center => none | .pos j => some (.inl j) | .neg j => some (.inr j)
  invFun | none => .center | some (.inl j) => .pos j | some (.inr j) => .neg j
  left_inv s := by cases s <;> rfl
  right_inv o := by rcases o with _ | (_ | _) <;> rfl

@[simp, grind =] theorem sigmaPointIdxEquivOptionSum_center (ι : Type*) :
    sigmaPointIdxEquivOptionSum ι .center = none := rfl

@[simp, grind =] theorem sigmaPointIdxEquivOptionSum_pos {ι : Type*} (j : ι) :
    sigmaPointIdxEquivOptionSum ι (.pos j) = some (.inl j) := rfl

@[simp, grind =] theorem sigmaPointIdxEquivOptionSum_neg {ι : Type*} (j : ι) :
    sigmaPointIdxEquivOptionSum ι (.neg j) = some (.inr j) := rfl

@[simp, grind =] theorem sigmaPointIdxEquivOptionSum_symm_none (ι : Type*) :
    (sigmaPointIdxEquivOptionSum ι).symm none = .center := rfl

@[simp, grind =] theorem sigmaPointIdxEquivOptionSum_symm_some_inl {ι : Type*} (j : ι) :
    (sigmaPointIdxEquivOptionSum ι).symm (some (.inl j)) = .pos j := rfl

@[simp, grind =] theorem sigmaPointIdxEquivOptionSum_symm_some_inr {ι : Type*} (j : ι) :
    (sigmaPointIdxEquivOptionSum ι).symm (some (.inr j)) = .neg j := rfl

/-- Finite enumeration of `SigmaPointIdx ι` induced by `sigmaPointIdxEquivOptionSum`. -/
instance instFintypeSigmaPointIdx {ι : Type*} [Fintype ι] : Fintype (SigmaPointIdx ι) :=
  Fintype.ofEquiv (Option (ι ⊕ ι)) (sigmaPointIdxEquivOptionSum ι).symm

/-- A finite state space of dimension `|ι|` generates `2 * |ι| + 1` sigma-point indices. -/
@[simp, grind =] theorem card_sigmaPointIdx (ι : Type*) [Fintype ι] :
    Fintype.card (SigmaPointIdx ι) = 2 * Fintype.card ι + 1 := by
  rw [Fintype.card_congr (sigmaPointIdxEquivOptionSum ι)]
  exact card_utIdx ι

/-- Decomposition of a finite sum over `SigmaPointIdx ι` into the central node and the positive and
negative coordinate branches. -/
theorem sum_sigmaPointIdx {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (f : SigmaPointIdx ι → M) :
    ∑ s : SigmaPointIdx ι, f s =
      f .center + (∑ j : ι, f (.pos j)) + ∑ j : ι, f (.neg j) := by
  rw [← (sigmaPointIdxEquivOptionSum ι).symm.sum_comp f, sum_utIdx]; rfl

/-- Canonical bijection between `Fin (2 * n + 1)` and `SigmaPointIdx (Fin n)` sending `0` to
`center`, `j + 1` to `pos j`, and `j + 1 + n` to `neg j`, factored through `utIdxFinEquiv`. -/
def finSigmaPointIdxEquiv (n : ℕ) : Fin (2 * n + 1) ≃ SigmaPointIdx (Fin n) :=
  (utIdxFinEquiv n).symm.trans (sigmaPointIdxEquivOptionSum (Fin n)).symm

/-- Definitional unfolding of `finSigmaPointIdxEquiv n`. -/
theorem finSigmaPointIdxEquiv_def (n : ℕ) :
    finSigmaPointIdxEquiv n =
      (utIdxFinEquiv n).symm.trans (sigmaPointIdxEquivOptionSum (Fin n)).symm := by
  rfl

@[simp, grind =] theorem finSigmaPointIdxEquiv_zero (n : ℕ) :
    finSigmaPointIdxEquiv n 0 = .center := by
  simp [finSigmaPointIdxEquiv_def]

@[simp, grind =] theorem finSigmaPointIdxEquiv_symm_center (n : ℕ) :
    (finSigmaPointIdxEquiv n).symm .center = 0 := by
  simp [finSigmaPointIdxEquiv_def]

@[simp, grind =] theorem finSigmaPointIdxEquiv_symm_pos {n : ℕ} (j : Fin n) :
    (finSigmaPointIdxEquiv n).symm (.pos j) = ⟨j.val + 1, by omega⟩ := by
  simp [finSigmaPointIdxEquiv_def]

@[simp, grind =] theorem finSigmaPointIdxEquiv_symm_neg {n : ℕ} (j : Fin n) :
    (finSigmaPointIdxEquiv n).symm (.neg j) = ⟨j.val + 1 + n, by omega⟩ := by
  ext; simp [finSigmaPointIdxEquiv_def]; omega

@[simp, grind =] theorem finSigmaPointIdxEquiv_pos {n : ℕ} (j : Fin n) :
    finSigmaPointIdxEquiv n ⟨j.val + 1, by omega⟩ = .pos j :=
  (finSigmaPointIdxEquiv n).apply_symm_apply (.pos j)

@[simp, grind =] theorem finSigmaPointIdxEquiv_neg {n : ℕ} (j : Fin n) :
    finSigmaPointIdxEquiv n ⟨j.val + 1 + n, by omega⟩ = .neg j := by
  rw [← finSigmaPointIdxEquiv_symm_neg j, Equiv.apply_symm_apply]

/-- Symmetric Julier–Uhlmann quadrature weights on `SigmaPointIdx ι` with scaling parameter `κ`,
factored onto `utMeanWeight`: `κ / (|ι| + κ)` at `center` and `1 / (2 * (|ι| + κ))` along each
positive and negative branch. -/
noncomputable def ukfWeight (ι : Type*) [Fintype ι] (κ : ℝ) (s : SigmaPointIdx ι) : ℝ :=
  utMeanWeight ι κ (sigmaPointIdxEquivOptionSum ι s)

/-- `ukfWeight` transports `utMeanWeight` across `sigmaPointIdxEquivOptionSum`. -/
theorem ukfWeight_eq_utMeanWeight (ι : Type*) [Fintype ι] (κ : ℝ) (s : SigmaPointIdx ι) :
    ukfWeight ι κ s = utMeanWeight ι κ (sigmaPointIdxEquivOptionSum ι s) := by
  rfl

@[simp, grind =] theorem ukfWeight_center (ι : Type*) [Fintype ι] (κ : ℝ) :
    ukfWeight ι κ .center = κ / ((Fintype.card ι : ℝ) + κ) := by
  rw [ukfWeight_eq_utMeanWeight]; simp [utMeanWeight0_def]

@[simp, grind =] theorem ukfWeight_pos {ι : Type*} [Fintype ι] (κ : ℝ) (j : ι) :
    ukfWeight ι κ (.pos j) = 1 / (2 * ((Fintype.card ι : ℝ) + κ)) := by
  rw [ukfWeight_eq_utMeanWeight]; simp [utSideWeight_def]

@[simp, grind =] theorem ukfWeight_neg {ι : Type*} [Fintype ι] (κ : ℝ) (j : ι) :
    ukfWeight ι κ (.neg j) = 1 / (2 * ((Fintype.card ι : ℝ) + κ)) := by
  rw [ukfWeight_eq_utMeanWeight]; simp [utSideWeight_def]

/-- Definitional unfolding of `ukfWeight ι κ s`. -/
theorem ukfWeight_def (ι : Type*) [Fintype ι] (κ : ℝ) (s : SigmaPointIdx ι) :
    ukfWeight ι κ s = match s with
      | .center => κ / ((Fintype.card ι : ℝ) + κ)
      | .pos _ => 1 / (2 * ((Fintype.card ι : ℝ) + κ))
      | .neg _ => 1 / (2 * ((Fintype.card ι : ℝ) + κ)) := by
  cases s <;> simp

/-- Whenever `(|ι| : ℝ) + κ ≠ 0`, the Julier–Uhlmann weights sum to `1`. -/
theorem sum_ukfWeight_eq_one {ι : Type*} [Fintype ι] {κ : ℝ}
    (hκ : (Fintype.card ι : ℝ) + κ ≠ 0) : ∑ s : SigmaPointIdx ι, ukfWeight ι κ s = 1 := by
  simp_rw [ukfWeight_eq_utMeanWeight]
  rw [(sigmaPointIdxEquivOptionSum ι).sum_comp (utMeanWeight ι κ)]
  exact sum_utMeanWeight_eq_one hκ

/-- When `0 ≤ κ` and `0 < (|ι| : ℝ) + κ`, every Julier–Uhlmann weight is nonnegative. -/
theorem ukfWeight_nonneg {ι : Type*} [Fintype ι] {κ : ℝ} (hκ₀ : 0 ≤ κ)
    (hκ : 0 < (Fintype.card ι : ℝ) + κ) (s : SigmaPointIdx ι) : 0 ≤ ukfWeight ι κ s :=
  utMeanWeight_nonneg hκ₀ hκ (sigmaPointIdxEquivOptionSum ι s)

/-- Specialization of `ukfWeight` at `κ = 0`: the central weight vanishes and each directional
branch carries weight `1 / (2 * |ι|)`. -/
theorem ukfWeight_zero (ι : Type*) [Fintype ι] (s : SigmaPointIdx ι) :
    ukfWeight ι 0 s = match s with
      | .center => 0
      | .pos _ => 1 / (2 * (Fintype.card ι : ℝ))
      | .neg _ => 1 / (2 * (Fintype.card ι : ℝ)) := by
  cases s <;> simp

/-- Julier–Uhlmann sigma-point ensemble around reference state `xa` perturbed by the columns of the
spread matrix `Xa`, factored onto `utSpreadSigmaPoint`: `xa` at `center`, `xa + Xa_{:, j}` at
`pos j`, and `xa - Xa_{:, j}` at `neg j`. -/
def ukfSigmaPoint {ι : Type*} (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (s : SigmaPointIdx ι) : ι → ℝ :=
  utSpreadSigmaPoint xa Xa (sigmaPointIdxEquivOptionSum ι s)

/-- `ukfSigmaPoint` transports `utSpreadSigmaPoint` across `sigmaPointIdxEquivOptionSum`. -/
theorem ukfSigmaPoint_eq_utSpreadSigmaPoint {ι : Type*} (xa : ι → ℝ) (Xa : Matrix ι ι ℝ)
    (s : SigmaPointIdx ι) :
    ukfSigmaPoint xa Xa s = utSpreadSigmaPoint xa Xa (sigmaPointIdxEquivOptionSum ι s) := by
  rfl

@[simp, grind =] theorem ukfSigmaPoint_center {ι : Type*} (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    ukfSigmaPoint xa Xa .center = xa := by
  rw [ukfSigmaPoint_eq_utSpreadSigmaPoint]; simp

@[simp, grind =] theorem ukfSigmaPoint_pos {ι : Type*} (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (j : ι) :
    ukfSigmaPoint xa Xa (.pos j) = xa + fun i ↦ Xa i j := by
  rw [ukfSigmaPoint_eq_utSpreadSigmaPoint]; simp

@[simp, grind =] theorem ukfSigmaPoint_neg {ι : Type*} (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (j : ι) :
    ukfSigmaPoint xa Xa (.neg j) = xa - fun i ↦ Xa i j := by
  rw [ukfSigmaPoint_eq_utSpreadSigmaPoint]; simp

/-- Definitional unfolding of `ukfSigmaPoint xa Xa s`. -/
theorem ukfSigmaPoint_def {ι : Type*} (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (s : SigmaPointIdx ι) :
    ukfSigmaPoint xa Xa s = match s with
      | .center => xa
      | .pos j => xa + fun i ↦ Xa i j
      | .neg j => xa - fun i ↦ Xa i j := by
  cases s <;> simp

section MomentMatching

variable {ι : Type*} [Fintype ι]

/-- Exact unscented mean matching: whenever `(|ι| : ℝ) + κ ≠ 0`, the weighted mean of
`ukfSigmaPoint xa Xa` under `ukfWeight ι κ` equals `xa`. -/
theorem weightedVecMean_ukfSigmaPoint {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + κ ≠ 0)
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    weightedVecMean (ukfWeight ι κ) (ukfSigmaPoint xa Xa) = xa := by
  rw [weightedVecMean_def]
  simp_rw [ukfWeight_eq_utMeanWeight, ukfSigmaPoint_eq_utSpreadSigmaPoint]
  rw [(sigmaPointIdxEquivOptionSum ι).sum_comp
    (fun o : UTIdx ι ↦ utMeanWeight ι κ o • utSpreadSigmaPoint xa Xa o), ← weightedVecMean_def]
  exact weightedVecMean_utSpreadSigmaPoint hκ xa Xa

/-- Exact unscented covariance formula: whenever `(|ι| : ℝ) + κ ≠ 0`, the weighted sample
covariance of `ukfSigmaPoint xa Xa` under `ukfWeight ι κ` equals `((|ι| : ℝ) + κ)⁻¹ • (Xa * Xaᵀ)`.
-/
theorem weightedSampleCov_ukfSigmaPoint {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + κ ≠ 0)
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    weightedSampleCov (ukfWeight ι κ) (ukfSigmaPoint xa Xa) (ukfSigmaPoint xa Xa) =
      ((Fintype.card ι : ℝ) + κ)⁻¹ • (Xa * Xaᵀ) := by
  rw [weightedSampleCov_def, weightedVecMean_ukfSigmaPoint hκ]
  simp_rw [ukfWeight_eq_utMeanWeight, ukfSigmaPoint_eq_utSpreadSigmaPoint]
  rw [(sigmaPointIdxEquivOptionSum ι).sum_comp
    (fun o : UTIdx ι ↦ utMeanWeight ι κ o • Matrix.vecMulVec
      (utSpreadSigmaPoint xa Xa o - xa) (utSpreadSigmaPoint xa Xa o - xa))]
  have hcov := weightedSampleCov_utSpreadSigmaPoint hκ xa Xa
  rwa [weightedSampleCov_def, weightedVecMean_utSpreadSigmaPoint hκ] at hcov

/-- Exact second-order moment matching: if `(|ι| : ℝ) + κ ≠ 0` and `Xa` is a left matrix square
root of `((|ι| : ℝ) + κ) • Pa`, then the sample covariance of `ukfSigmaPoint xa Xa` equals `Pa`. -/
theorem weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt {κ : ℝ}
    (hκ : (Fintype.card ι : ℝ) + κ ≠ 0) (xa : ι → ℝ) {Xa Pa : Matrix ι ι ℝ}
    (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa)) :
    weightedSampleCov (ukfWeight ι κ) (ukfSigmaPoint xa Xa) (ukfSigmaPoint xa Xa) = Pa := by
  rw [weightedSampleCov_ukfSigmaPoint hκ, Matrix.isLeftSqrt_iff.mp hXa, inv_smul_smul₀ hκ]

end MomentMatching

/-! ### Part C. Forecast sigma-point propagation and affine Kalman bridges -/

section ForecastPropagation

/-- Propagated forecast sigma-point ensemble `s ↦ M (ukfSigmaPoint xa Xa s)` under a state
transition map `M : (ι → ℝ) → (ι → ℝ)`. -/
def ukfForecastPts {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    SigmaPointIdx ι → (ι → ℝ) := fun s ↦ M (ukfSigmaPoint xa Xa s)

/-- Definitional unfolding of `ukfForecastPts M xa Xa`. -/
theorem ukfForecastPts_def {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (xa : ι → ℝ)
    (Xa : Matrix ι ι ℝ) : ukfForecastPts M xa Xa = fun s ↦ M (ukfSigmaPoint xa Xa s) := by
  rfl

@[simp, grind =] theorem ukfForecastPts_apply {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (xa : ι → ℝ)
    (Xa : Matrix ι ι ℝ) (s : SigmaPointIdx ι) :
    ukfForecastPts M xa Xa s = M (ukfSigmaPoint xa Xa s) := by
  rfl

end ForecastPropagation

/-! ### Affine/linear Kalman filter bridges -/

section AffineKalmanBridges
variable {ι μ : Type*} [Fintype ι]
private lemma isSymm_of_isLeftSqrt_smul {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + κ ≠ 0)
    {X P : Matrix ι ι ℝ} (hX : X.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • P)) : P.IsSymm := by
  rw [← inv_smul_smul₀ hκ P]; exact hX.isSymm.smul _

private lemma weightedSampleCov_right_affine {σ : Type*} [Fintype σ] {w : σ → ℝ}
    (hw : ∑ s, w s = 1) (C : Matrix μ ι ℝ) (c : μ → ℝ) (u : σ → (ι → ℝ)) :
    weightedSampleCov w u (fun s ↦ C *ᵥ u s + c) = weightedSampleCov w u u * Cᵀ := by
  classical
  have hid : u = fun s ↦ (1 : Matrix ι ι ℝ) *ᵥ u s + 0 := by ext s i; simp
  conv_lhs => arg 2; rw [hid]
  rw [weightedSampleCov_mulVec_add hw (1 : Matrix ι ι ℝ) 0 C c u u, Matrix.one_mul]
section ForecastOnly
variable {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + κ ≠ 0) (F : Matrix ι ι ℝ) (d xa : ι → ℝ)
include hκ
/-- Single-pass affine UKF forecast mean: `weightedVecMean w (ukfForecastPts M xa Xa) = F *ᵥ xa + d`
for `M(x) = F *ᵥ x + d` when `(|ι| : ℝ) + κ ≠ 0`. -/
theorem weightedVecMean_ukfForecastPts_affine (Xa : Matrix ι ι ℝ) :
    weightedVecMean (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa) = F *ᵥ xa + d := by
  rw [ukfForecastPts_def, weightedVecMean_affine (sum_ukfWeight_eq_one hκ),
    weightedVecMean_ukfSigmaPoint hκ]

/-- Single-pass affine UKF predicted covariance: `ukfPredCov = F * Pa * Fᵀ + Q`. -/
theorem ukfPredCov_affine {Xa Pa : Matrix ι ι ℝ}
    (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa)) (Q : Matrix ι ι ℝ) :
    ukfPredCov (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa) Q =
      F * Pa * Fᵀ + Q := by
  rw [ukfPredCov_def, ukfForecastPts_def, weightedSampleCov_mulVec_add (sum_ukfWeight_eq_one hκ),
    weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hκ xa hXa]

/-- Two-stage redrawn affine UKF forecast mean equals `F *ᵥ xa + d`. -/
theorem weightedVecMean_ukfRedrawn_affine (Xa Xpred : Matrix ι ι ℝ) :
    weightedVecMean (ukfWeight ι κ)
        (ukfSigmaPoint
          (weightedVecMean (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) Xpred) =
      F *ᵥ xa + d := by
  rw [weightedVecMean_ukfSigmaPoint hκ, weightedVecMean_ukfForecastPts_affine hκ]
end ForecastOnly
section ObsBridges
variable {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + κ ≠ 0) (F : Matrix ι ι ℝ) (d : ι → ℝ)
  (C : Matrix μ ι ℝ) (c : μ → ℝ) (xa : ι → ℝ)
include hκ
/-- Single-pass affine UKF observation mean equals `C *ᵥ (F *ᵥ xa + d) + c`. -/
theorem weightedVecMean_ukfObsPts_affine (Xa : Matrix ι ι ℝ) :
    weightedVecMean (ukfWeight ι κ)
        (ukfObsPts (fun x ↦ C *ᵥ x + c) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) =
      C *ᵥ (F *ᵥ xa + d) + c := by
  rw [ukfObsPts_def, weightedVecMean_affine (sum_ukfWeight_eq_one hκ),
    weightedVecMean_ukfForecastPts_affine hκ]

/-- Two-stage redrawn affine UKF observation mean equals `C *ᵥ (F *ᵥ xa + d) + c`. -/
theorem weightedVecMean_ukfObsPts_redrawn_affine (Xa Xpred : Matrix ι ι ℝ) :
    weightedVecMean (ukfWeight ι κ)
        (ukfObsPts (fun x ↦ C *ᵥ x + c)
          (ukfSigmaPoint
            (weightedVecMean (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) Xpred)) =
      C *ᵥ (F *ᵥ xa + d) + c := by
  rw [ukfObsPts_def, weightedVecMean_affine (sum_ukfWeight_eq_one hκ),
    weightedVecMean_ukfRedrawn_affine hκ]

section SinglePassCov
variable {Xa Pa : Matrix ι ι ℝ} (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa))
include hXa
/-- Single-pass affine UKF cross-covariance: `ukfCrossCov = (F * Pa * Fᵀ) * Cᵀ`. -/
theorem ukfCrossCov_affine :
    ukfCrossCov (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)
        (ukfObsPts (fun x ↦ C *ᵥ x + c) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) =
      (F * Pa * Fᵀ) * Cᵀ := by
  rw [ukfCrossCov_def, ukfObsPts_def, weightedSampleCov_right_affine (sum_ukfWeight_eq_one hκ),
    ukfForecastPts_def, weightedSampleCov_mulVec_add (sum_ukfWeight_eq_one hκ),
    weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hκ xa hXa]

/-- Single-pass affine UKF innovation covariance equals `kalmanInnovCov C R (F * Pa * Fᵀ)`. -/
theorem ukfInnovCov_affine (R : Matrix μ μ ℝ) :
    ukfInnovCov (ukfWeight ι κ)
        (ukfObsPts (fun x ↦ C *ᵥ x + c) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) R =
      kalmanInnovCov C R (F * Pa * Fᵀ) := by
  rw [ukfInnovCov_def, ukfObsPts_def, weightedSampleCov_mulVec_add (sum_ukfWeight_eq_one hκ),
    ukfForecastPts_def, weightedSampleCov_mulVec_add (sum_ukfWeight_eq_one hκ),
    weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hκ xa hXa, kalmanInnovCov_def]
end SinglePassCov

section RedrawnCov
variable {Xa Pa Q Xpred : Matrix ι ι ℝ} (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa))
  (hXpred : Xpred.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) •
    ukfPredCov (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa) Q))
include hXa hXpred
/-- Two-stage redrawn affine UKF cross-covariance equals `(F * Pa * Fᵀ + Q) * Cᵀ`. -/
theorem ukfCrossCov_redrawn_affine :
    let w := ukfWeight ι κ; let xb := ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa
    let xbPred := ukfSigmaPoint (weightedVecMean w xb) Xpred
    ukfCrossCov w xbPred (ukfObsPts (fun x ↦ C *ᵥ x + c) xbPred) = (F * Pa * Fᵀ + Q) * Cᵀ := by
  dsimp only
  rw [ukfCrossCov_def, ukfObsPts_def, weightedSampleCov_right_affine (sum_ukfWeight_eq_one hκ),
    weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hκ _ hXpred, ukfPredCov_affine hκ F d xa hXa Q]

/-- Two-stage redrawn affine UKF innovation covariance equals
`kalmanInnovCov C R (F * Pa * Fᵀ + Q)`. -/
theorem ukfInnovCov_redrawn_affine (R : Matrix μ μ ℝ) :
    let w := ukfWeight ι κ; let xb := ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa
    let xbPred := ukfSigmaPoint (weightedVecMean w xb) Xpred
    ukfInnovCov w (ukfObsPts (fun x ↦ C *ᵥ x + c) xbPred) R =
      kalmanInnovCov C R (F * Pa * Fᵀ + Q) := by
  dsimp only
  rw [ukfInnovCov_def, ukfObsPts_def, weightedSampleCov_mulVec_add (sum_ukfWeight_eq_one hκ),
    weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hκ _ hXpred,
    ukfPredCov_affine hκ F d xa hXa Q, kalmanInnovCov_def]
end RedrawnCov
end ObsBridges

section GainAndUpdateBridges
variable [Fintype μ] [DecidableEq μ] {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + κ ≠ 0)
  (F : Matrix ι ι ℝ) (d : ι → ℝ) (C : Matrix μ ι ℝ) (c : μ → ℝ) (xa : ι → ℝ)
include hκ

section SinglePassUpdate
variable {Xa Pa : Matrix ι ι ℝ} (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa))
include hXa
/-- Single-pass affine UKF gain equals `kalmanFilterGain C R (F * Pa * Fᵀ)`. -/
theorem ukfGain_affine (R : Matrix μ μ ℝ) :
    ukfGain (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)
        (ukfObsPts (fun x ↦ C *ᵥ x + c) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) R =
      kalmanFilterGain C R (F * Pa * Fᵀ) := by
  rw [ukfGain_def, ukfCrossCov_affine hκ F d C c xa hXa,
    ukfInnovCov_affine hκ F d C c xa hXa R, kalmanFilterGain_eq_mul_inv_kalmanInnovCov]

/-- Single-pass affine UKF analysis state reduces to the linear Kalman measurement update for prior
covariance `F * Pa * Fᵀ`. -/
theorem ukfAnalysisState_affine (R : Matrix μ μ ℝ) (yobs : μ → ℝ) :
    ukfAnalysisState (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)
        (ukfObsPts (fun x ↦ C *ᵥ x + c) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) R yobs =
      (F *ᵥ xa + d) +
        kalmanFilterGain C R (F * Pa * Fᵀ) *ᵥ (yobs - (C *ᵥ (F *ᵥ xa + d) + c)) := by
  rw [ukfAnalysisState_def, weightedVecMean_ukfForecastPts_affine hκ,
    weightedVecMean_ukfObsPts_affine hκ, ukfGain_affine hκ F d C c xa hXa R]
end SinglePassUpdate

section RedrawnUpdate
variable {Xa Pa Q Xpred : Matrix ι ι ℝ} (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa))
  (hXpred : Xpred.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) •
    ukfPredCov (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa) Q))
include hXa hXpred
/-- Two-stage redrawn affine UKF gain equals `kalmanFilterGain C R (F * Pa * Fᵀ + Q)`. -/
theorem ukfGain_redrawn_affine (R : Matrix μ μ ℝ) :
    let w := ukfWeight ι κ; let xb := ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa
    let xbPred := ukfSigmaPoint (weightedVecMean w xb) Xpred
    ukfGain w xbPred (ukfObsPts (fun x ↦ C *ᵥ x + c) xbPred) R =
      kalmanFilterGain C R (F * Pa * Fᵀ + Q) := by
  dsimp only
  rw [ukfGain_def, ukfCrossCov_redrawn_affine hκ F d C c xa hXa hXpred,
    ukfInnovCov_redrawn_affine hκ F d C c xa hXa hXpred R,
    kalmanFilterGain_eq_mul_inv_kalmanInnovCov]

/-- Two-stage redrawn affine UKF analysis state recovers the exact two-stage linear Kalman state
update for predicted covariance `F * Pa * Fᵀ + Q`. -/
theorem ukfAnalysisState_redrawn_affine (R : Matrix μ μ ℝ) (yobs : μ → ℝ) :
    let w := ukfWeight ι κ; let xb := ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa
    let xbPred := ukfSigmaPoint (weightedVecMean w xb) Xpred
    ukfAnalysisState w xbPred (ukfObsPts (fun x ↦ C *ᵥ x + c) xbPred) R yobs =
      (F *ᵥ xa + d) +
        kalmanFilterGain C R (F * Pa * Fᵀ + Q) *ᵥ (yobs - (C *ᵥ (F *ᵥ xa + d) + c)) := by
  dsimp only
  rw [ukfAnalysisState_def, weightedVecMean_ukfRedrawn_affine hκ,
    weightedVecMean_ukfObsPts_redrawn_affine hκ, ukfGain_redrawn_affine hκ F d C c xa hXa hXpred R]
end RedrawnUpdate
end GainAndUpdateBridges

section AnalysisCovBridges
variable [DecidableEq ι] [Fintype μ] [DecidableEq μ] {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + κ ≠ 0)
  (F : Matrix ι ι ℝ) (d : ι → ℝ) (C : Matrix μ ι ℝ) (c : μ → ℝ) (xa : ι → ℝ)
include hκ
/-- Single-pass affine UKF analysis covariance equals `kalmanMeasUpdateCov C R (F * Pa * Fᵀ) + Q`.
-/
theorem ukfAnalysisCov_affine {Xa Pa : Matrix ι ι ℝ}
    (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa)) (Q : Matrix ι ι ℝ)
    (R : Matrix μ μ ℝ) :
    ukfAnalysisCov (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)
        (ukfObsPts (fun x ↦ C *ᵥ x + c) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) Q R =
      kalmanMeasUpdateCov C R (F * Pa * Fᵀ) + Q := by
  have hPa_symm : Pa.IsSymm := isSymm_of_isLeftSqrt_smul hκ hXa
  have hFPF_symm : (F * Pa * Fᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hPa_symm.eq, Matrix.mul_assoc]
  rw [ukfAnalysisCov_def, ukfPredCov_affine hκ F d xa hXa Q,
    ukfGain_affine hκ F d C c xa hXa R, ukfCrossCov_affine hκ F d C c xa hXa,
    Matrix.transpose_mul, Matrix.transpose_transpose, hFPF_symm.eq, ← Matrix.mul_assoc,
    kalmanMeasUpdateCov_eq_sub]; abel

/-- Two-stage redrawn affine UKF analysis covariance recovers the exact two-stage linear Kalman
measurement-updated covariance `kalmanMeasUpdateCov C R (F * Pa * Fᵀ + Q)`. -/
theorem ukfAnalysisCov_redrawn_affine {Xa Pa Q Xpred : Matrix ι ι ℝ}
    (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa))
    (hXpred : Xpred.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) •
      ukfPredCov (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa) Q))
    (R : Matrix μ μ ℝ) :
    let w := ukfWeight ι κ; let xb := ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa
    let xbPred := ukfSigmaPoint (weightedVecMean w xb) Xpred
    ukfAnalysisCov w xbPred (ukfObsPts (fun x ↦ C *ᵥ x + c) xbPred) 0 R =
      kalmanMeasUpdateCov C R (F * Pa * Fᵀ + Q) := by
  dsimp only
  have hPpred_eq : ukfPredCov (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa) Q =
      F * Pa * Fᵀ + Q := ukfPredCov_affine hκ F d xa hXa Q
  have hPpred_symm : (F * Pa * Fᵀ + Q).IsSymm := by
    rw [← hPpred_eq]; exact isSymm_of_isLeftSqrt_smul hκ hXpred
  rw [ukfAnalysisCov_def, ukfPredCov_def, add_zero,
    weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hκ _ hXpred, hPpred_eq,
    ukfGain_redrawn_affine hκ F d C c xa hXa hXpred R,
    ukfCrossCov_redrawn_affine hκ F d C c xa hXa hXpred,
    Matrix.transpose_mul, Matrix.transpose_transpose, hPpred_symm.eq,
    ← Matrix.mul_assoc, kalmanMeasUpdateCov_eq_sub]
end AnalysisCovBridges
end AffineKalmanBridges

/-! ### Coupled two-state nonlinear UKF benchmark on `Fin 2` -/

/-- Non-degenerate coupled two-state nonlinear UKF benchmark on `Fin 2`: there exist a prior state
`xa`, a non-diagonal positive-definite prior covariance `Pa` (`Pa 0 1 ≠ 0`), positive-definite
process and observation noise covariances `Q` and `R`, a positive scaling parameter `κ > 0`, and
genuinely nonlinear dynamics and observation maps `M, h : (Fin 2 → ℝ) → (Fin 2 → ℝ)` such that the
scaled Cholesky spread `Xa = √(2 + κ) • choleskyFactor hPa` matches `xa` and `Pa` exactly, the
unscented forecast mean strictly differs from the plug-in EKF point forecast `M xa`, and both the
innovation covariance and analysis covariance are strictly positive definite. -/
theorem exists_nonlinear_ukf_benchmark_fin_two :
    ∃ (xa : Fin 2 → ℝ) (Pa : Matrix (Fin 2) (Fin 2) ℝ) (hPa : Pa.PosDef)
      (Q R : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) (M h : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      0 < κ ∧ Pa 0 1 ≠ 0 ∧ Q.PosDef ∧ R.PosDef ∧
      (let c := (Fintype.card (Fin 2) : ℝ) + κ; let Xa := Real.sqrt c • Matrix.choleskyFactor hPa
       let w := ukfWeight (Fin 2) κ; let xb := ukfForecastPts M xa Xa; let yb := ukfObsPts h xb
       Xa.IsLeftSqrt (c • Pa) ∧ weightedVecMean w (ukfSigmaPoint xa Xa) = xa ∧
       weightedSampleCov w (ukfSigmaPoint xa Xa) (ukfSigmaPoint xa Xa) = Pa ∧
       weightedVecMean w xb ≠ M xa ∧ (ukfInnovCov w yb R).PosDef ∧
       (ukfAnalysisCov w xb yb Q R).PosDef) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
  let Pa : Matrix (Fin 2) (Fin 2) ℝ := L * Lᵀ
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij; change i < j at hij; fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢
  have hL_pos : ∀ i : Fin 2, 0 < L i i := by intro i; fin_cases i <;> norm_num [L]
  have hL_det : L.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hL_pos i).ne'
  have hL_inj : Function.Injective L.vecMul :=
    Matrix.vecMul_injective_of_isUnit (L.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hL_det))
  have hPa : Pa.PosDef := by
    simpa [Pa, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self L hL_inj
  have hChol : Matrix.choleskyFactor hPa = L :=
    ((Matrix.eq_choleskyFactor_iff hPa).mpr ⟨hL_tri, hL_pos, rfl⟩).symm
  have hPa01 : Pa 0 1 ≠ 0 := by
    rw [show Pa 0 1 = ∑ k : Fin 2, L 0 k * L 1 k from Matrix.mul_apply]
    norm_num [L, Fin.sum_univ_two]
  let xa : Fin 2 → ℝ := ![1, 0]
  let M : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0 + x 1 ^ 2, x 0 * x 1 + x 1]
  let h : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0 ^ 2, x 1]
  refine ⟨xa, Pa, hPa, 1, 1, 2, M, h, by norm_num, hPa01, Matrix.PosDef.one, Matrix.PosDef.one, ?_⟩
  dsimp only
  have hc_pos : 0 < (Fintype.card (Fin 2) : ℝ) + 2 := by simp
  have hXa : (Real.sqrt ((Fintype.card (Fin 2) : ℝ) + 2) • Matrix.choleskyFactor hPa).IsLeftSqrt
      (((Fintype.card (Fin 2) : ℝ) + 2) • Pa) :=
    Matrix.isLeftSqrt_smul hc_pos.le (Matrix.isLeftSqrt_choleskyFactor hPa)
  have hw_nonneg : ∀ s, 0 ≤ ukfWeight (Fin 2) 2 s := ukfWeight_nonneg (by norm_num) hc_pos
  refine ⟨hXa, weightedVecMean_ukfSigmaPoint hc_pos.ne' _ _,
    weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hc_pos.ne' _ hXa, ?_,
    posDef_ukfInnovCov hw_nonneg _ Matrix.PosDef.one,
    posDef_ukfAnalysisCov hw_nonneg _ _ Matrix.PosDef.one Matrix.PosDef.one⟩
  intro heq; have heq0 := congr_fun heq 0
  have hsqrt : Real.sqrt ((Fintype.card (Fin 2) : ℝ) + 2) = 2 := by
    rw [show (Fintype.card (Fin 2) : ℝ) + 2 = 2 ^ 2 by norm_num [Fintype.card_fin],
      Real.sqrt_sq (by norm_num)]
  rw [weightedVecMean_apply, sum_sigmaPointIdx, hsqrt, hChol] at heq0
  norm_num [Fin.sum_univ_two, xa, L, M] at heq0
end ProbabilityTheory
