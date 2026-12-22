module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Matrix Quadratic Gain Loss and Correlated-Noise Single-Step Kalman Filtering

General matrix quadratic gain-loss identities, Loewner/trace optimality, Fréchet trace calculus,
and single-step Kalman filtering with prior-measurement cross-covariance `C`.

## Main declarations

`Matrix.traceMulTransposeCLM`, `ProbabilityTheory.quadGainLoss` (completion of squares, Loewner
and trace optimality, exact `fderiv`), `kalmanCorrInnovCov`, `kalmanCorrFilterGain`,
`kalmanCorrMeasUpdateCov`, `kalmanCorrJosephCov` (block factorizations, optimality, `fderiv`,
and `Fin 2` positive/negative sharpness witnesses).

## References

* Tara Mina, Lindsey Marinello, John Christian, *Remarks on stochastic cloning and delayed-state
  filtering*, arXiv:2508.21260 (2026) (source licensed under CC BY 4.0).
-/

public section

open Matrix

namespace Matrix
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Continuous linear functional $\Delta \mapsto \mathrm{tr}(A \Delta^\top)$ on `Matrix m n ℝ`. -/
noncomputable def traceMulTransposeCLM (A : Matrix m n ℝ) : Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Δ ↦ (A * Δᵀ).trace
      map_add' := fun _ _ ↦ by simp [Matrix.transpose_add, Matrix.mul_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.transpose_smul, Matrix.mul_smul] }

/-- Definitional expansion of `Matrix.traceMulTransposeCLM`. -/
lemma traceMulTransposeCLM_def (A : Matrix m n ℝ) :
    traceMulTransposeCLM A = LinearMap.toContinuousLinearMap
      { toFun := fun Δ ↦ (A * Δᵀ).trace
        map_add' := fun _ _ ↦ by simp [Matrix.transpose_add, Matrix.mul_add]
        map_smul' := fun _ _ ↦ by simp [Matrix.transpose_smul, Matrix.mul_smul] } := by rfl

/-- Evaluation of `Matrix.traceMulTransposeCLM A` at `Δ`. -/
@[simp, grind =] lemma traceMulTransposeCLM_apply (A Δ : Matrix m n ℝ) :
    traceMulTransposeCLM A Δ = (A * Δᵀ).trace := by rfl

/-- `Matrix.traceMulTransposeCLM A` vanishes identically if and only if `A = 0`. -/
theorem traceMulTransposeCLM_eq_zero_iff (A : Matrix m n ℝ) :
    traceMulTransposeCLM A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext Δ; simp [h]⟩
  have hsum : ∑ i : m, ∑ j : n, A i j ^ 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq] using DFunLike.congr_fun h A
  ext i j
  have hi : ∑ j' : n, A i j' ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    hi j (Finset.mem_univ j))

end Matrix

namespace ProbabilityTheory

/-! ### 1. General Matrix Quadratic Gain Loss -/

section QuadGainLoss

section RawQuadGainLoss
variable {nx nz R : Type*} [Fintype nz] [NonUnitalNonAssocRing R]

/-- General matrix quadratic gain-loss operator $P - M^\top K^\top - K M + K L K^\top$. -/
def quadGainLoss (P : Matrix nx nx R) (M : Matrix nz nx R) (L : Matrix nz nz R)
    (K : Matrix nx nz R) : Matrix nx nx R := P - Mᵀ * Kᵀ - K * M + K * L * Kᵀ

/-- Definitional unfolding of `ProbabilityTheory.quadGainLoss`. -/
lemma quadGainLoss_def (P : Matrix nx nx R) (M : Matrix nz nx R) (L : Matrix nz nz R)
    (K : Matrix nx nz R) : quadGainLoss P M L K = P - Mᵀ * Kᵀ - K * M + K * L * Kᵀ := by rfl

/-- Entry `(i, j)` of `ProbabilityTheory.quadGainLoss P M L K`. -/
@[simp, grind =] lemma quadGainLoss_apply (P : Matrix nx nx R) (M : Matrix nz nx R)
    (L : Matrix nz nz R) (K : Matrix nx nz R) (i j : nx) :
    quadGainLoss P M L K i j = (P - Mᵀ * Kᵀ - K * M + K * L * Kᵀ) i j := by rfl
end RawQuadGainLoss

section RingQuadGainLoss
variable {nx nz R : Type*} [Fintype nz] [CommRing R]

/-- Symmetry of `quadGainLoss P M L K` whenever `P` and `L` are symmetric. -/
theorem isSymm_quadGainLoss {P : Matrix nx nx R} {L : Matrix nz nz R} (hP : P.IsSymm)
    (hL : L.IsSymm) (M : Matrix nz nx R) (K : Matrix nx nz R) : (quadGainLoss P M L K).IsSymm := by
  rw [quadGainLoss_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
    hP.eq, hL.eq, Matrix.mul_assoc]; abel
variable [DecidableEq nz]
/-- Completion-of-squares identity for `quadGainLoss` when `L` is symmetric and invertible. -/
theorem quadGainLoss_completion_of_squares (P : Matrix nx nx R) (M : Matrix nz nx R)
    {L : Matrix nz nz R} (hL : L.IsSymm) (hLu : IsUnit L) (K : Matrix nx nz R) :
    quadGainLoss P M L K = (P - Mᵀ * L⁻¹ * M) + (K - Mᵀ * L⁻¹) * L * (K - Mᵀ * L⁻¹)ᵀ := by
  have hdet : IsUnit L.det := (L.isUnit_iff_isUnit_det).mp hLu
  have hLinvSymm : L⁻¹ᵀ = L⁻¹ := by rw [Matrix.transpose_nonsing_inv, hL.eq]
  rw [quadGainLoss_def, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    hLinvSymm]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc L⁻¹ L Kᵀ, Matrix.nonsing_inv_mul L hdet, Matrix.one_mul,
    ← Matrix.mul_assoc L L⁻¹ M, Matrix.mul_nonsing_inv L hdet, Matrix.one_mul]; abel

/-- Evaluation of `quadGainLoss P M L` at the optimal gain `Mᵀ * L⁻¹`. -/
theorem quadGainLoss_opt (P : Matrix nx nx R) (M : Matrix nz nx R) {L : Matrix nz nz R}
    (hL : L.IsSymm) (hLu : IsUnit L) : quadGainLoss P M L (Mᵀ * L⁻¹) = P - Mᵀ * L⁻¹ * M := by
  rw [quadGainLoss_completion_of_squares P M hL hLu (Mᵀ * L⁻¹), sub_self,
    Matrix.zero_mul, Matrix.zero_mul, add_zero]

/-- Excess loss relative to the optimal gain `Mᵀ * L⁻¹`. -/
theorem quadGainLoss_sub_opt (P : Matrix nx nx R) (M : Matrix nz nx R) {L : Matrix nz nz R}
    (hL : L.IsSymm) (hLu : IsUnit L) (K : Matrix nx nz R) :
    quadGainLoss P M L K - quadGainLoss P M L (Mᵀ * L⁻¹) =
      (K - Mᵀ * L⁻¹) * L * (K - Mᵀ * L⁻¹)ᵀ := by
  rw [quadGainLoss_completion_of_squares P M hL hLu K, quadGainLoss_opt P M hL hLu,
    add_sub_cancel_left]
end RingQuadGainLoss

section RealQuadGainLoss
variable {nx nz : Type*} [Fintype nz]
private lemma eq_zero_of_mul_posDef_mul_transpose_eq_zero {L : Matrix nz nz ℝ} (hL : L.PosDef)
    {A : Matrix nx nz ℝ} (hA : A * L * Aᵀ = 0) : A = 0 := by
  ext i j; by_contra hij
  have hquad : A i ⬝ᵥ (L *ᵥ A i) = 0 := by
    have hdiag : (A * L * Aᵀ) i i = 0 := by rw [hA, Matrix.zero_apply]
    calc A i ⬝ᵥ (L *ᵥ A i) = ∑ k : nz, ∑ l : nz, (A i k * L k l) * A i l := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      _ = ∑ l : nz, (∑ k : nz, A i k * L k l) * A i l := by
          rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ = 0 := by simpa [Matrix.mul_apply] using hdiag
  exact absurd hquad (ne_of_gt (hL.dotProduct_mulVec_pos fun hrow ↦ hij (congr_fun hrow j)))

/-- Uniqueness of the matrix-valued minimizer for `quadGainLoss` when `L.PosDef`. -/
theorem quadGainLoss_eq_opt_iff [DecidableEq nz] (P : Matrix nx nx ℝ) (M : Matrix nz nx ℝ)
    {L : Matrix nz nz ℝ} (hL : L.PosDef) (K : Matrix nx nz ℝ) :
    quadGainLoss P M L K = quadGainLoss P M L (Mᵀ * L⁻¹) ↔ K = Mᵀ * L⁻¹ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hsub : (K - Mᵀ * L⁻¹) * L * (K - Mᵀ * L⁻¹)ᵀ = 0 := by
    rw [← quadGainLoss_sub_opt P M hL.isHermitian.isSymm hL.isUnit K, h, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_mul_posDef_mul_transpose_eq_zero hL hsub)

/-- Positive semidefiniteness of the excess loss relative to `Mᵀ * L⁻¹` when `L.PosDef`. -/
theorem posSemidef_quadGainLoss_sub [Finite nx] [DecidableEq nz] (P : Matrix nx nx ℝ)
    (M : Matrix nz nx ℝ) {L : Matrix nz nz ℝ} (hL : L.PosDef) (K : Matrix nx nz ℝ) :
    (quadGainLoss P M L K - quadGainLoss P M L (Mᵀ * L⁻¹)).PosSemidef := by
  rw [quadGainLoss_sub_opt P M hL.isHermitian.isSymm hL.isUnit K]
  exact hL.posSemidef.mul_mul_conjTranspose_same (K - Mᵀ * L⁻¹)

/-- Loewner optimality of `Mᵀ * L⁻¹` for `quadGainLoss` when `L.PosDef`. -/
theorem quadGainLoss_le [Finite nx] [DecidableEq nz] (P : Matrix nx nx ℝ) (M : Matrix nz nx ℝ)
    {L : Matrix nz nz ℝ} (hL : L.PosDef) (K : Matrix nx nz ℝ) :
    open scoped MatrixOrder in quadGainLoss P M L (Mᵀ * L⁻¹) ≤ quadGainLoss P M L K :=
  posSemidef_quadGainLoss_sub P M hL K
variable [Fintype nx] [DecidableEq nz]
/-- Trace optimality of `Mᵀ * L⁻¹` for `quadGainLoss` when `L.PosDef`. -/
theorem trace_quadGainLoss_opt_le (P : Matrix nx nx ℝ) (M : Matrix nz nx ℝ)
    {L : Matrix nz nz ℝ} (hL : L.PosDef) (K : Matrix nx nz ℝ) :
    (quadGainLoss P M L (Mᵀ * L⁻¹)).trace ≤ (quadGainLoss P M L K).trace := by
  have htr := (posSemidef_quadGainLoss_sub P M hL K).trace_nonneg; rw [Matrix.trace_sub] at htr
  linarith

/-- Uniqueness of the trace minimizer for `quadGainLoss` when `L.PosDef`. -/
theorem trace_quadGainLoss_eq_opt_iff (P : Matrix nx nx ℝ) (M : Matrix nz nx ℝ)
    {L : Matrix nz nz ℝ} (hL : L.PosDef) (K : Matrix nx nz ℝ) :
    (quadGainLoss P M L K).trace = (quadGainLoss P M L (Mᵀ * L⁻¹)).trace ↔ K = Mᵀ * L⁻¹ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have htr : (quadGainLoss P M L K - quadGainLoss P M L (Mᵀ * L⁻¹)).trace = 0 := by
    rw [Matrix.trace_sub, h, sub_self]
  have hzero := (Matrix.PosSemidef.trace_eq_zero_iff (posSemidef_quadGainLoss_sub P M hL K)).mp htr
  rw [quadGainLoss_sub_opt P M hL.isHermitian.isSymm hL.isUnit K] at hzero
  exact sub_eq_zero.mp (eq_zero_of_mul_posDef_mul_transpose_eq_zero hL hzero)
end RealQuadGainLoss

section QuadGainLossCalculus
variable {nx nz : Type*} [Fintype nx] [Fintype nz]
private lemma hasFDerivAt_trace_quadGainLoss_general (P : Matrix nx nx ℝ) (M : Matrix nz nx ℝ)
    (L : Matrix nz nz ℝ) (K : Matrix nx nz ℝ) : HasFDerivAt (fun K' ↦ (quadGainLoss P M L K').trace)
      (Matrix.traceMulTransposeCLM (K * (L + Lᵀ) - (2 : ℝ) • Mᵀ)) K := by
  let _ : NormedAddCommGroup (Matrix nx nz ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nz ℝ) := Matrix.normedSpace
  let Lclm : Matrix nx nz ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (-Mᵀ * Xᵀ - X * M).trace
      map_add' := fun _ _ ↦ by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]; ring
      map_smul' := fun _ _ ↦ by
        simp [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]; ring }
  let Bclm : Matrix nx nz ℝ →L[ℝ] Matrix nx nz ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ LinearMap.toContinuousLinearMap
        { toFun := fun Y ↦ (X * L * Yᵀ).trace
          map_add' := fun _ _ ↦ by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun _ _ ↦ by simp [Matrix.transpose_smul, Matrix.mul_smul] }
      map_add' := fun _ _ ↦ by ext _; simp [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun _ _ ↦ by ext _; simp [Matrix.smul_mul] }
  have hsum := ((hasFDerivAt_const P.trace K).add Lclm.hasFDerivAt).add
    (Bclm.hasFDerivAt_of_bilinear (hasFDerivAt_id K) (hasFDerivAt_id K))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun X ↦ ?_)).congr_fderiv ?_
  · change (quadGainLoss P M L X).trace = P.trace + (-Mᵀ * Xᵀ - X * M).trace + (X * L * Xᵀ).trace
    simp only [quadGainLoss_def, Matrix.trace_add, Matrix.trace_sub, Matrix.neg_mul,
      Matrix.trace_neg]; ring
  · ext Δ
    change 0 + (-Mᵀ * Δᵀ - Δ * M).trace + ((K * L * Δᵀ).trace + (Δ * L * Kᵀ).trace) =
      ((K * (L + Lᵀ) - (2 : ℝ) • Mᵀ) * Δᵀ).trace
    have hM2 : (Δ * M).trace = (Mᵀ * Δᵀ).trace := by
      rw [← Matrix.trace_transpose (Δ * M), Matrix.transpose_mul]
    have hL1 : (Δ * (L * Kᵀ)).trace = (K * (Lᵀ * Δᵀ)).trace := by
      rw [← Matrix.trace_transpose (Δ * (L * Kᵀ)), Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    simp only [Matrix.trace_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
      Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      hM2, hL1, Matrix.mul_assoc]; ring

/-- Exact Fréchet derivative of $K \mapsto \mathrm{tr}(\mathcal{Q}(P, M, L, K))$ when `L.IsSymm`. -/
theorem hasFDerivAt_trace_quadGainLoss (P : Matrix nx nx ℝ) (M : Matrix nz nx ℝ)
    {L : Matrix nz nz ℝ} (hL : L.IsSymm) (K : Matrix nx nz ℝ) :
    HasFDerivAt (fun K' ↦ (quadGainLoss P M L K').trace)
      ((2 : ℝ) • Matrix.traceMulTransposeCLM (K * L - Mᵀ)) K := by
  convert hasFDerivAt_trace_quadGainLoss_general P M L K using 1; ext Δ
  simp [hL.eq, ← two_smul ℝ L, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul,
    Matrix.trace_sub, Matrix.trace_smul]; ring

/-- Exact `fderiv` formula for $K \mapsto \mathrm{tr}(\mathcal{Q}(P, M, L, K))$ when `L.IsSymm`. -/
theorem fderiv_trace_quadGainLoss (P : Matrix nx nx ℝ) (M : Matrix nz nx ℝ)
    {L : Matrix nz nz ℝ} (hL : L.IsSymm) (K : Matrix nx nz ℝ) :
    fderiv ℝ (fun K' ↦ (quadGainLoss P M L K').trace) K =
      (2 : ℝ) • Matrix.traceMulTransposeCLM (K * L - Mᵀ) :=
  (hasFDerivAt_trace_quadGainLoss P M hL K).fderiv

/-- First-order characterization of the trace minimizer for `quadGainLoss` when `L.PosDef`. -/
theorem fderiv_trace_quadGainLoss_eq_zero_iff [DecidableEq nz] (P : Matrix nx nx ℝ)
    (M : Matrix nz nx ℝ) {L : Matrix nz nz ℝ} (hL : L.PosDef) (K : Matrix nx nz ℝ) :
    fderiv ℝ (fun K' ↦ (quadGainLoss P M L K').trace) K = 0 ↔ K = Mᵀ * L⁻¹ := by
  rw [fderiv_trace_quadGainLoss P M hL.isHermitian.isSymm K, smul_eq_zero,
    or_iff_right (by norm_num), Matrix.traceMulTransposeCLM_eq_zero_iff, sub_eq_zero]
  have hdet : IsUnit L.det := (L.isUnit_iff_isUnit_det).mp hL.isUnit
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h, Matrix.mul_assoc, Matrix.nonsing_inv_mul L hdet, Matrix.mul_one]⟩
  rw [← Matrix.mul_one K, ← Matrix.mul_nonsing_inv L hdet, ← Matrix.mul_assoc, h]
end QuadGainLossCalculus

end QuadGainLoss

/-! ### 2. Correlated-Noise Single-Step Kalman Operators -/

section CorrelatedSingleStepOperators

section RawCorrOperators
variable {nx nz : Type*} [Fintype nx]

/-- Correlated-noise innovation covariance $H P H^\top + H C + C^\top H^\top + R$. -/
def kalmanCorrInnovCov (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (C : Matrix nx nz ℝ)
    (P : Matrix nx nx ℝ) : Matrix nz nz ℝ := H * P * Hᵀ + H * C + Cᵀ * Hᵀ + R

/-- Definitional unfolding of `ProbabilityTheory.kalmanCorrInnovCov`. -/
lemma kalmanCorrInnovCov_def (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (C : Matrix nx nz ℝ)
    (P : Matrix nx nx ℝ) : kalmanCorrInnovCov H R C P = H * P * Hᵀ + H * C + Cᵀ * Hᵀ + R := by rfl

/-- Entry `(i, j)` of `ProbabilityTheory.kalmanCorrInnovCov`. -/
@[simp, grind =] lemma kalmanCorrInnovCov_apply (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (C : Matrix nx nz ℝ) (P : Matrix nx nx ℝ) (i j : nz) :
    kalmanCorrInnovCov H R C P i j = (H * P * Hᵀ + H * C + Cᵀ * Hᵀ + R) i j := by rfl

/-- Reduction of `kalmanCorrInnovCov` at `C = 0` to `kalmanInnovCov`. -/
@[simp] lemma kalmanCorrInnovCov_zero (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) : kalmanCorrInnovCov H R 0 P = kalmanInnovCov H R P := by
  rw [kalmanCorrInnovCov_def, kalmanInnovCov_def]; simp

/-- Symmetry of `kalmanCorrInnovCov` whenever `P` and `R` are symmetric. -/
theorem isSymm_kalmanCorrInnovCov (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (C : Matrix nx nz ℝ)
    {P : Matrix nx nx ℝ} (hP : P.IsSymm) (hR : R.IsSymm) :
    (kalmanCorrInnovCov H R C P).IsSymm := by
  rw [kalmanCorrInnovCov_def, Matrix.IsSymm]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    hP.eq, hR.eq, Matrix.mul_assoc]; abel
end RawCorrOperators

section GainAndUpdates
variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]

/-- Optimal correlated-noise Kalman gain $(P H^\top + C) S(H, R, C, P)^{-1}$. -/
noncomputable def kalmanCorrFilterGain (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (C : Matrix nx nz ℝ) (P : Matrix nx nx ℝ) : Matrix nx nz ℝ :=
  (P * Hᵀ + C) * (kalmanCorrInnovCov H R C P)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.kalmanCorrFilterGain`. -/
lemma kalmanCorrFilterGain_def (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (C : Matrix nx nz ℝ)
    (P : Matrix nx nx ℝ) :
    kalmanCorrFilterGain H R C P = (P * Hᵀ + C) * (kalmanCorrInnovCov H R C P)⁻¹ := by rfl

/-- Entry `(i, j)` of `ProbabilityTheory.kalmanCorrFilterGain`. -/
@[simp, grind =] lemma kalmanCorrFilterGain_apply (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (C : Matrix nx nz ℝ) (P : Matrix nx nx ℝ) (i : nx) (j : nz) :
    kalmanCorrFilterGain H R C P i j =
      ((P * Hᵀ + C) * (kalmanCorrInnovCov H R C P)⁻¹) i j := by rfl

/-- Reduction of `kalmanCorrFilterGain` at `C = 0` to `kalmanFilterGain`. -/
@[simp] lemma kalmanCorrFilterGain_zero (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) : kalmanCorrFilterGain H R 0 P = kalmanFilterGain H R P := by
  rw [kalmanCorrFilterGain_def, kalmanCorrInnovCov_zero, kalmanInnovCov_def,
    kalmanFilterGain_def, add_zero]

/-- Whenever `kalmanCorrInnovCov H R C P` is invertible, `K^* S = P Hᵀ + C`. -/
theorem kalmanCorrFilterGain_mul_kalmanCorrInnovCov (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (C : Matrix nx nz ℝ) {P : Matrix nx nx ℝ} (hS : IsUnit (kalmanCorrInnovCov H R C P)) :
    kalmanCorrFilterGain H R C P * kalmanCorrInnovCov H R C P = P * Hᵀ + C := by
  have hinv := Matrix.nonsing_inv_mul _ ((kalmanCorrInnovCov H R C P).isUnit_iff_isUnit_det.mp hS)
  rw [kalmanCorrFilterGain_def, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- Whenever `P, R` are symmetric and `S` is invertible, `S * (K^*)ᵀ = H * P + Cᵀ`. -/
theorem kalmanCorrInnovCov_mul_transpose_kalmanCorrFilterGain (H : Matrix nz nx ℝ)
    {R : Matrix nz nz ℝ} (C : Matrix nx nz ℝ) {P : Matrix nx nx ℝ} (hP : P.IsSymm)
    (hR : R.IsSymm) (hS : IsUnit (kalmanCorrInnovCov H R C P)) :
    kalmanCorrInnovCov H R C P * (kalmanCorrFilterGain H R C P)ᵀ = H * P + Cᵀ := by
  have hS_symm := isSymm_kalmanCorrInnovCov H C hP hR
  simpa only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose,
    hS_symm.eq, hP.eq] using
    congr_arg Matrix.transpose (kalmanCorrFilterGain_mul_kalmanCorrInnovCov H C hS)

variable [DecidableEq nx]

/-- Correlated-noise conventional measurement-update covariance $(I - K^* H) P - K^* C^\top$. -/
noncomputable def kalmanCorrMeasUpdateCov (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (C : Matrix nx nz ℝ) (P : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  (1 - kalmanCorrFilterGain H R C P * H) * P - kalmanCorrFilterGain H R C P * Cᵀ

/-- Definitional unfolding of `ProbabilityTheory.kalmanCorrMeasUpdateCov`. -/
lemma kalmanCorrMeasUpdateCov_def (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (C : Matrix nx nz ℝ)
    (P : Matrix nx nx ℝ) : kalmanCorrMeasUpdateCov H R C P =
      (1 - kalmanCorrFilterGain H R C P * H) * P - kalmanCorrFilterGain H R C P * Cᵀ := by rfl

/-- Entry `(i, j)` of `ProbabilityTheory.kalmanCorrMeasUpdateCov`. -/
@[simp, grind =] lemma kalmanCorrMeasUpdateCov_apply (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (C : Matrix nx nz ℝ) (P : Matrix nx nx ℝ) (i j : nx) :
    kalmanCorrMeasUpdateCov H R C P i j = (((1 : Matrix nx nx ℝ) -
      kalmanCorrFilterGain H R C P * H) * P - kalmanCorrFilterGain H R C P * Cᵀ) i j := by rfl

/-- Reduction of `kalmanCorrMeasUpdateCov` at `C = 0` to `kalmanMeasUpdateCov`. -/
@[simp] lemma kalmanCorrMeasUpdateCov_zero (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) : kalmanCorrMeasUpdateCov H R 0 P = kalmanMeasUpdateCov H R P := by
  rw [kalmanCorrMeasUpdateCov_def, kalmanCorrFilterGain_zero, kalmanMeasUpdateCov_def]; simp

/-- Expanded form `P - K^* (H P + Cᵀ)` of `kalmanCorrMeasUpdateCov`. -/
theorem kalmanCorrMeasUpdateCov_eq_sub (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (C : Matrix nx nz ℝ) (P : Matrix nx nx ℝ) :
    kalmanCorrMeasUpdateCov H R C P = P - kalmanCorrFilterGain H R C P * (H * P + Cᵀ) := by
  rw [kalmanCorrMeasUpdateCov_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel
end GainAndUpdates

section JosephForm
variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx]

/-- Correlated-noise Joseph-stabilized posterior covariance for an arbitrary gain `K`. -/
def kalmanCorrJosephCov (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (C : Matrix nx nz ℝ)
    (P : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) : Matrix nx nx ℝ :=
  (1 - K * H) * P * (1 - K * H)ᵀ - (1 - K * H) * C * Kᵀ - K * Cᵀ * (1 - K * H)ᵀ + K * R * Kᵀ

/-- Definitional unfolding of `ProbabilityTheory.kalmanCorrJosephCov`. -/
lemma kalmanCorrJosephCov_def (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (C : Matrix nx nz ℝ)
    (P : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) :
    kalmanCorrJosephCov H R C P K = (1 - K * H) * P * (1 - K * H)ᵀ -
      (1 - K * H) * C * Kᵀ - K * Cᵀ * (1 - K * H)ᵀ + K * R * Kᵀ := by rfl

/-- Entry `(i, j)` of `ProbabilityTheory.kalmanCorrJosephCov`. -/
@[simp, grind =] lemma kalmanCorrJosephCov_apply (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (C : Matrix nx nz ℝ) (P : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) (i j : nx) :
    kalmanCorrJosephCov H R C P K i j = (((1 : Matrix nx nx ℝ) - K * H) * P *
      ((1 : Matrix nx nx ℝ) - K * H)ᵀ - ((1 : Matrix nx nx ℝ) - K * H) * C * Kᵀ -
        K * Cᵀ * ((1 : Matrix nx nx ℝ) - K * H)ᵀ + K * R * Kᵀ) i j := by rfl

/-- Reduction of `kalmanCorrJosephCov` at `C = 0` to the standard Joseph covariance form. -/
@[simp] lemma kalmanCorrJosephCov_zero (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) :
    kalmanCorrJosephCov H R 0 P K = (1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ := by
  rw [kalmanCorrJosephCov_def]; simp

/-- Symmetry of `kalmanCorrJosephCov` whenever `P` and `R` are symmetric. -/
theorem isSymm_kalmanCorrJosephCov (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (C : Matrix nx nz ℝ)
    {P : Matrix nx nx ℝ} (hP : P.IsSymm) (hR : R.IsSymm) (K : Matrix nx nz ℝ) :
    (kalmanCorrJosephCov H R C P K).IsSymm := by
  rw [kalmanCorrJosephCov_def, Matrix.IsSymm]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, hP.eq, hR.eq, Matrix.mul_assoc]; abel
end JosephForm

end CorrelatedSingleStepOperators

/-! ### 3. Block-Matrix Factorizations and Positivity -/

section BlockFactorization

private lemma vecMul_fromCols_one_injective {nx nz : Type*} [Fintype nz] [DecidableEq nz]
    (H : Matrix nz nx ℝ) : Function.Injective (Matrix.fromCols H (1 : Matrix nz nz ℝ)).vecMul := by
  intro v₁ v₂ h; dsimp only at h
  have hv : (v₁ - v₂) ᵥ* Matrix.fromCols H (1 : Matrix nz nz ℝ) = 0 := by
    rw [Matrix.sub_vecMul, h, sub_self]
  rw [Matrix.vecMul_fromCols] at hv
  have h2 : (v₁ - v₂) ᵥ* (1 : Matrix nz nz ℝ) = 0 := by ext j; simpa using congr_fun hv (Sum.inr j)
  simpa only [Matrix.vecMul_one, sub_eq_zero] using h2

private lemma vecMul_fromCols_one_sub_injective {nx nz : Type*} [Fintype nx] [Fintype nz]
    [DecidableEq nx] (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) :
    Function.Injective (Matrix.fromCols (1 - K * H) (-K)).vecMul := by
  intro v₁ v₂ h; dsimp only at h
  have hv : (v₁ - v₂) ᵥ* Matrix.fromCols (1 - K * H) (-K) = 0 := by
    rw [Matrix.sub_vecMul, h, sub_self]
  rw [Matrix.vecMul_fromCols] at hv
  have hv1 : (v₁ - v₂) ᵥ* (1 - K * H) = 0 := by ext i; simpa using congr_fun hv (Sum.inl i)
  have hK : (v₁ - v₂) ᵥ* K = 0 := by
    have hv2 : (v₁ - v₂) ᵥ* (-K) = 0 := by ext j; simpa using congr_fun hv (Sum.inr j)
    rwa [Matrix.vecMul_neg, neg_eq_zero] at hv2
  have h1 := congrArg₂ (· + ·) hv1 (congrArg (· ᵥ* H) hK)
  rw [Matrix.vecMul_vecMul, ← Matrix.vecMul_add, sub_add_cancel, Matrix.zero_vecMul, add_zero,
    Matrix.vecMul_one, sub_eq_zero] at h1
  exact h1

/-- Block factorization `kalmanCorrInnovCov H R C P = [H | I] * [P, C; Cᵀ, R] * [H | I]ᵀ`. -/
theorem kalmanCorrInnovCov_eq_fromBlocks {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (C : Matrix nx nz ℝ) (P : Matrix nx nx ℝ) :
    kalmanCorrInnovCov H R C P = Matrix.fromCols H (1 : Matrix nz nz ℝ) *
      Matrix.fromBlocks P C Cᵀ R * (Matrix.fromCols H (1 : Matrix nz nz ℝ))ᵀ := by
  rw [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    kalmanCorrInnovCov_def]
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- Block factorization of `kalmanCorrJosephCov` via `[I - K H | -K]`. -/
theorem kalmanCorrJosephCov_eq_fromBlocks {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx]
    (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (C : Matrix nx nz ℝ) (P : Matrix nx nx ℝ)
    (K : Matrix nx nz ℝ) : kalmanCorrJosephCov H R C P K = Matrix.fromCols (1 - K * H) (-K) *
      Matrix.fromBlocks P C Cᵀ R * (Matrix.fromCols (1 - K * H) (-K))ᵀ := by
  rw [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    kalmanCorrJosephCov_def]
  simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- Positive semidefiniteness of `kalmanCorrInnovCov` when `fromBlocks P C Cᵀ R` is PSD. -/
theorem posSemidef_kalmanCorrInnovCov {nx nz : Type*} [Fintype nx] [Finite nz]
    (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {C : Matrix nx nz ℝ} {P : Matrix nx nx ℝ}
    (hJ : (Matrix.fromBlocks P C Cᵀ R).PosSemidef) : (kalmanCorrInnovCov H R C P).PosSemidef := by
  classical
  let _ := Fintype.ofFinite nz
  rw [kalmanCorrInnovCov_eq_fromBlocks]
  exact hJ.mul_mul_conjTranspose_same (Matrix.fromCols H (1 : Matrix nz nz ℝ))

/-- Positive semidefiniteness of `kalmanCorrJosephCov` when `fromBlocks P C Cᵀ R` is PSD. -/
theorem posSemidef_kalmanCorrJosephCov {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx]
    (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {C : Matrix nx nz ℝ} {P : Matrix nx nx ℝ}
    (hJ : (Matrix.fromBlocks P C Cᵀ R).PosSemidef) (K : Matrix nx nz ℝ) :
    (kalmanCorrJosephCov H R C P K).PosSemidef := by
  rw [kalmanCorrJosephCov_eq_fromBlocks]
  exact hJ.mul_mul_conjTranspose_same (Matrix.fromCols (1 - K * H) (-K))

/-- Positive definiteness of `kalmanCorrInnovCov` when `fromBlocks P C Cᵀ R` is PD. -/
theorem posDef_kalmanCorrInnovCov_of_fromBlocks {nx nz : Type*} [Fintype nx] [Finite nz]
    (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {C : Matrix nx nz ℝ} {P : Matrix nx nx ℝ}
    (hJ : (Matrix.fromBlocks P C Cᵀ R).PosDef) : (kalmanCorrInnovCov H R C P).PosDef := by
  classical
  let _ := Fintype.ofFinite nz
  rw [kalmanCorrInnovCov_eq_fromBlocks]
  exact hJ.mul_mul_conjTranspose_same (vecMul_fromCols_one_injective H)

/-- Positive definiteness of `kalmanCorrInnovCov` when the joint block is PSD and the Schur
complement `R - Cᵀ * P.pinv * C` is positive definite. -/
theorem posDef_kalmanCorrInnovCov_of_fromBlocks_posSemidef {nx nz : Type*} [Fintype nx]
    [Finite nz] (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {C : Matrix nx nz ℝ}
    {P : Matrix nx nx ℝ} (hJ : (Matrix.fromBlocks P C Cᵀ R).PosSemidef)
    (hSchur : (R - Cᵀ * P.pinv * C).PosDef) : (kalmanCorrInnovCov H R C P).PosDef := by
  classical
  let _ := Fintype.ofFinite nz
  have hP : P.PosSemidef := hJ.submatrix Sum.inl
  have hPC : P * P.pinv * C = C := by
    have hC := ((hP.fromBlocks_transpose_iff_pinv₁₁ C R).mp hJ).1
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hC; exact hC.symm
  have hPinv : P.pinv.PosSemidef := hP.pinv
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hCP : Cᵀ * P.pinv * P = Cᵀ := by
    have ht := congr_arg Matrix.transpose hPC
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hPinv.isHermitian.isSymm.eq, hPsymm.eq] at ht
    rwa [Matrix.mul_assoc]
  have hsplit : kalmanCorrInnovCov H R C P =
      (R - Cᵀ * P.pinv * C) + (P * Hᵀ + C)ᵀ * P.pinv * (P * Hᵀ + C) := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hPsymm.eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    have h1 : H * (P * (P.pinv * (P * Hᵀ))) = H * P * Hᵀ := by
      rw [← Matrix.mul_assoc P.pinv P Hᵀ, ← Matrix.mul_assoc P (P.pinv * P) Hᵀ,
        ← Matrix.mul_assoc P P.pinv P, Matrix.mul_pinv_mul_self P, Matrix.mul_assoc]
    have h2 : H * (P * (P.pinv * C)) = H * C := by rw [← Matrix.mul_assoc P P.pinv C, hPC]
    have h3 : Cᵀ * (P.pinv * (P * Hᵀ)) = Cᵀ * Hᵀ := by
      rw [← Matrix.mul_assoc P.pinv P Hᵀ, ← Matrix.mul_assoc Cᵀ (P.pinv * P) Hᵀ,
        ← Matrix.mul_assoc Cᵀ P.pinv P, hCP]
    have h4 : Cᵀ * (P.pinv * C) = Cᵀ * P.pinv * C := by rw [← Matrix.mul_assoc]
    rw [h1, h2, h3, h4, kalmanCorrInnovCov_def]; abel
  rw [hsplit]; exact hSchur.add_posSemidef (hPinv.conjTranspose_mul_mul_same (P * Hᵀ + C))

/-- Positive definiteness of `kalmanCorrInnovCov` under `P.PosDef` and
`(R - Cᵀ * P⁻¹ * C).PosDef`. -/
theorem posDef_kalmanCorrInnovCov_of_schur {nx nz : Type*} [Fintype nx] [Finite nz] [DecidableEq nx]
    (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {C : Matrix nx nz ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosDef) (hSchur : (R - Cᵀ * P⁻¹ * C).PosDef) : (kalmanCorrInnovCov H R C P).PosDef := by
  classical
  let _ := Fintype.ofFinite nz
  have hJ : (Matrix.fromBlocks P C Cᵀ R).PosDef := by
    have hC : Cᵀ = Cᴴ := rfl
    rw [hC, Matrix.PosDef.fromBlocks_iff_pinv₁₁, hP.isUnit.pinv_eq_inv]; exact ⟨hP, hSchur⟩
  exact posDef_kalmanCorrInnovCov_of_fromBlocks H hJ

/-- Positive definiteness of `kalmanCorrJosephCov` when `fromBlocks P C Cᵀ R` is PD. -/
theorem posDef_kalmanCorrJosephCov {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx]
    (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {C : Matrix nx nz ℝ} {P : Matrix nx nx ℝ}
    (hJ : (Matrix.fromBlocks P C Cᵀ R).PosDef) (K : Matrix nx nz ℝ) :
    (kalmanCorrJosephCov H R C P K).PosDef := by
  rw [kalmanCorrJosephCov_eq_fromBlocks]
  exact hJ.mul_mul_conjTranspose_same (vecMul_fromCols_one_sub_injective H K)
end BlockFactorization

/-! ### 4. Equivalence with `quadGainLoss`, Completion of Squares, and Optimality -/

section OptimalityAndCalculus

section EqAndDeriv
variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx]

/-- Equivalence between `kalmanCorrJosephCov` and `quadGainLoss P (H * P + Cᵀ) S K`. -/
theorem kalmanCorrJosephCov_eq_quadGainLoss (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (C : Matrix nx nz ℝ) {P : Matrix nx nx ℝ} (hP : P.IsSymm) (K : Matrix nx nz ℝ) :
    kalmanCorrJosephCov H R C P K =
      quadGainLoss P (H * P + Cᵀ) (kalmanCorrInnovCov H R C P) K := by
  rw [kalmanCorrJosephCov_def, quadGainLoss_def, kalmanCorrInnovCov_def, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, hP.eq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc]; abel

/-- Exact Fréchet derivative of $K \mapsto \mathrm{tr}(\mathrm{Joseph}_{H, R, C, P}(K))$. -/
theorem hasFDerivAt_trace_kalmanCorrJosephCov (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (C : Matrix nx nz ℝ) {P : Matrix nx nx ℝ} (hP : P.IsSymm) (hR : R.IsSymm)
    (K : Matrix nx nz ℝ) : HasFDerivAt (fun K' ↦ (kalmanCorrJosephCov H R C P K').trace)
      ((2 : ℝ) • Matrix.traceMulTransposeCLM
        (K * kalmanCorrInnovCov H R C P - (P * Hᵀ + C))) K := by
  have hfun : (fun K' ↦ (kalmanCorrJosephCov H R C P K').trace) =
      fun K' ↦ (quadGainLoss P (H * P + Cᵀ) (kalmanCorrInnovCov H R C P) K').trace := by
    ext K'; rw [kalmanCorrJosephCov_eq_quadGainLoss H R C hP K']
  have hM : (H * P + Cᵀ)ᵀ = P * Hᵀ + C := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq]
  rw [hfun, ← hM]
  exact hasFDerivAt_trace_quadGainLoss P (H * P + Cᵀ) (isSymm_kalmanCorrInnovCov H C hP hR) K
end EqAndDeriv

private lemma transpose_cross_mul_inv_eq_gain {nx nz : Type*} [Fintype nx] [Fintype nz]
    [DecidableEq nz] (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (C : Matrix nx nz ℝ)
    {P : Matrix nx nx ℝ} (hP : P.IsSymm) :
    (H * P + Cᵀ)ᵀ * (kalmanCorrInnovCov H R C P)⁻¹ = kalmanCorrFilterGain H R C P := by
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq,
    kalmanCorrFilterGain_def]

variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]

private lemma kalmanCorrMeasUpdateCov_eq_quadGainLoss_opt (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (C : Matrix nx nz ℝ) {P : Matrix nx nx ℝ} (hP : P.IsSymm)
    (hSs : (kalmanCorrInnovCov H R C P).IsSymm) (hSu : IsUnit (kalmanCorrInnovCov H R C P)) :
    kalmanCorrMeasUpdateCov H R C P = quadGainLoss P (H * P + Cᵀ) (kalmanCorrInnovCov H R C P)
      ((H * P + Cᵀ)ᵀ * (kalmanCorrInnovCov H R C P)⁻¹) := by
  rw [quadGainLoss_opt P (H * P + Cᵀ) hSs hSu, transpose_cross_mul_inv_eq_gain H R C hP,
    ← kalmanCorrMeasUpdateCov_eq_sub]

private lemma kalmanCorr_completion_of_squares_aux (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (C : Matrix nx nz ℝ) {P : Matrix nx nx ℝ} (hP : P.IsSymm)
    (hSs : (kalmanCorrInnovCov H R C P).IsSymm) (hSu : IsUnit (kalmanCorrInnovCov H R C P))
    (K : Matrix nx nz ℝ) :
    kalmanCorrJosephCov H R C P K = kalmanCorrMeasUpdateCov H R C P +
      (K - kalmanCorrFilterGain H R C P) * kalmanCorrInnovCov H R C P *
        (K - kalmanCorrFilterGain H R C P)ᵀ := by
  rw [kalmanCorrJosephCov_eq_quadGainLoss H R C hP K,
    quadGainLoss_completion_of_squares P (H * P + Cᵀ) hSs hSu K,
    transpose_cross_mul_inv_eq_gain H R C hP, ← kalmanCorrMeasUpdateCov_eq_sub]

/-- Completion-of-squares identity for `kalmanCorrJosephCov` when `P, R` are symmetric and
`kalmanCorrInnovCov H R C P` is invertible. -/
theorem kalmanCorr_completion_of_squares (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (C : Matrix nx nz ℝ) {P : Matrix nx nx ℝ} (hP : P.IsSymm) (hR : R.IsSymm)
    (hS : IsUnit (kalmanCorrInnovCov H R C P)) (K : Matrix nx nz ℝ) :
    kalmanCorrJosephCov H R C P K = kalmanCorrMeasUpdateCov H R C P +
      (K - kalmanCorrFilterGain H R C P) * kalmanCorrInnovCov H R C P *
        (K - kalmanCorrFilterGain H R C P)ᵀ :=
  kalmanCorr_completion_of_squares_aux H R C hP (isSymm_kalmanCorrInnovCov H C hP hR) hS K

/-- Stabilized Joseph identity: `kalmanCorrMeasUpdateCov` equals `kalmanCorrJosephCov` at `K^*`. -/
theorem kalmanCorrMeasUpdateCov_eq_joseph (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (C : Matrix nx nz ℝ) {P : Matrix nx nx ℝ} (hP : P.IsSymm) (hR : R.IsSymm)
    (hS : IsUnit (kalmanCorrInnovCov H R C P)) :
    kalmanCorrMeasUpdateCov H R C P =
      kalmanCorrJosephCov H R C P (kalmanCorrFilterGain H R C P) := by
  rw [kalmanCorr_completion_of_squares H C hP hR hS (kalmanCorrFilterGain H R C P), sub_self,
    Matrix.zero_mul, Matrix.zero_mul, add_zero]

/-- Symmetry of `kalmanCorrMeasUpdateCov` under symmetry of `P, R` and invertibility of `S`. -/
theorem isSymm_kalmanCorrMeasUpdateCov (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (C : Matrix nx nz ℝ) {P : Matrix nx nx ℝ} (hP : P.IsSymm) (hR : R.IsSymm)
    (hS : IsUnit (kalmanCorrInnovCov H R C P)) : (kalmanCorrMeasUpdateCov H R C P).IsSymm := by
  rw [kalmanCorrMeasUpdateCov_eq_joseph H C hP hR hS]; exact isSymm_kalmanCorrJosephCov H C hP hR _

/-- Positive semidefiniteness of `kalmanCorrMeasUpdateCov` when `fromBlocks P C Cᵀ R` is PSD and
`kalmanCorrInnovCov H R C P` is invertible. -/
theorem posSemidef_kalmanCorrMeasUpdateCov (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {C : Matrix nx nz ℝ} {P : Matrix nx nx ℝ} (hJ : (Matrix.fromBlocks P C Cᵀ R).PosSemidef)
    (hS : IsUnit (kalmanCorrInnovCov H R C P)) : (kalmanCorrMeasUpdateCov H R C P).PosSemidef := by
  have hP : P.IsSymm := (hJ.submatrix Sum.inl).isHermitian.isSymm
  have hR : R.IsSymm := (hJ.submatrix Sum.inr).isHermitian.isSymm
  rw [kalmanCorrMeasUpdateCov_eq_joseph H C hP hR hS]; exact posSemidef_kalmanCorrJosephCov H hJ _

/-- Positive definiteness of `kalmanCorrMeasUpdateCov` when `fromBlocks P C Cᵀ R` is PD. -/
theorem posDef_kalmanCorrMeasUpdateCov (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {C : Matrix nx nz ℝ} {P : Matrix nx nx ℝ} (hJ : (Matrix.fromBlocks P C Cᵀ R).PosDef) :
    (kalmanCorrMeasUpdateCov H R C P).PosDef := by
  have hP : P.IsSymm := (hJ.submatrix Sum.inl_injective).isHermitian.isSymm
  have hR : R.IsSymm := (hJ.submatrix Sum.inr_injective).isHermitian.isSymm
  rw [kalmanCorrMeasUpdateCov_eq_joseph H C hP hR
    (posDef_kalmanCorrInnovCov_of_fromBlocks H hJ).isUnit]
  exact posDef_kalmanCorrJosephCov H hJ _

/-- Positive semidefiniteness of the Joseph excess covariance when `S.PosDef`. -/
theorem posSemidef_kalmanCorrJosephCov_sub (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (C : Matrix nx nz ℝ) {P : Matrix nx nx ℝ} (hP : P.IsSymm)
    (hS : (kalmanCorrInnovCov H R C P).PosDef) (K : Matrix nx nz ℝ) :
    (kalmanCorrJosephCov H R C P K - kalmanCorrMeasUpdateCov H R C P).PosSemidef := by
  rw [kalmanCorr_completion_of_squares_aux H R C hP hS.isHermitian.isSymm hS.isUnit K,
    add_sub_cancel_left]
  exact hS.posSemidef.mul_mul_conjTranspose_same (K - kalmanCorrFilterGain H R C P)

/-- Loewner optimality of `kalmanCorrFilterGain H R C P` among all linear gains `K`. -/
theorem kalmanCorr_loewner_le (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (C : Matrix nx nz ℝ)
    {P : Matrix nx nx ℝ} (hP : P.IsSymm) (hS : (kalmanCorrInnovCov H R C P).PosDef)
    (K : Matrix nx nz ℝ) :
    open scoped MatrixOrder in kalmanCorrMeasUpdateCov H R C P ≤ kalmanCorrJosephCov H R C P K :=
  posSemidef_kalmanCorrJosephCov_sub H R C hP hS K

/-- Equality in the Loewner bound holds if and only if `K = kalmanCorrFilterGain H R C P`. -/
theorem kalmanCorrJosephCov_eq_measUpdateCov_iff (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (C : Matrix nx nz ℝ) {P : Matrix nx nx ℝ} (hP : P.IsSymm)
    (hS : (kalmanCorrInnovCov H R C P).PosDef) (K : Matrix nx nz ℝ) :
    kalmanCorrJosephCov H R C P K = kalmanCorrMeasUpdateCov H R C P ↔
      K = kalmanCorrFilterGain H R C P := by
  rw [kalmanCorrJosephCov_eq_quadGainLoss H R C hP K,
    kalmanCorrMeasUpdateCov_eq_quadGainLoss_opt H R C hP hS.isHermitian.isSymm hS.isUnit,
    quadGainLoss_eq_opt_iff P (H * P + Cᵀ) hS K, transpose_cross_mul_inv_eq_gain H R C hP]

/-- Minimum-variance trace optimality of `kalmanCorrFilterGain H R C P`. -/
theorem trace_kalmanCorrMeasUpdateCov_le (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (C : Matrix nx nz ℝ) {P : Matrix nx nx ℝ} (hP : P.IsSymm)
    (hS : (kalmanCorrInnovCov H R C P).PosDef) (K : Matrix nx nz ℝ) :
    (kalmanCorrMeasUpdateCov H R C P).trace ≤ (kalmanCorrJosephCov H R C P K).trace := by
  have htr := (posSemidef_kalmanCorrJosephCov_sub H R C hP hS K).trace_nonneg
  rw [Matrix.trace_sub] at htr; linarith

/-- Uniqueness of the minimum-trace gain `kalmanCorrFilterGain H R C P`. -/
theorem trace_kalmanCorrJosephCov_eq_measUpdateCov_iff (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (C : Matrix nx nz ℝ) {P : Matrix nx nx ℝ} (hP : P.IsSymm)
    (hS : (kalmanCorrInnovCov H R C P).PosDef) (K : Matrix nx nz ℝ) :
    (kalmanCorrJosephCov H R C P K).trace = (kalmanCorrMeasUpdateCov H R C P).trace ↔
      K = kalmanCorrFilterGain H R C P := by
  rw [kalmanCorrJosephCov_eq_quadGainLoss H R C hP K,
    kalmanCorrMeasUpdateCov_eq_quadGainLoss_opt H R C hP hS.isHermitian.isSymm hS.isUnit,
    trace_quadGainLoss_eq_opt_iff P (H * P + Cᵀ) hS K, transpose_cross_mul_inv_eq_gain H R C hP]

/-- First-order characterization: `fderiv` of the trace Joseph loss vanishes iff `K = K^*`. -/
theorem fderiv_trace_kalmanCorrJosephCov_eq_zero_iff (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (C : Matrix nx nz ℝ) {P : Matrix nx nx ℝ} (hP : P.IsSymm)
    (hS : (kalmanCorrInnovCov H R C P).PosDef) (K : Matrix nx nz ℝ) :
    fderiv ℝ (fun K' ↦ (kalmanCorrJosephCov H R C P K').trace) K = 0 ↔
      K = kalmanCorrFilterGain H R C P := by
  have hfun : (fun K' ↦ (kalmanCorrJosephCov H R C P K').trace) =
      fun K' ↦ (quadGainLoss P (H * P + Cᵀ) (kalmanCorrInnovCov H R C P) K').trace := by
    ext K'; rw [kalmanCorrJosephCov_eq_quadGainLoss H R C hP K']
  rw [hfun, fderiv_trace_quadGainLoss_eq_zero_iff P (H * P + Cᵀ) hS K,
    transpose_cross_mul_inv_eq_gain H R C hP]

end OptimalityAndCalculus

/-! ### 5. Coupled `Fin 2` Positive and Negative Sharpness Witnesses -/

section FinTwoWitnesses

private def witnessP : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 3 else 1

private def witnessC : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
  match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1

private def witnessH : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
  match i, j with | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 1

private def witnessCoupledTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private lemma posDef_witnessCoupledTwo : witnessCoupledTwo.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessCoupledTwo], fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ witnessCoupledTwo *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, witnessCoupledTwo,
      Matrix.of_apply, Fin.isValue]; norm_num; ring
  rw [hquad]; by_contra! hle
  have h0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)])
  have h1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)])
  exact hx (funext fun i ↦ by fin_cases i <;> [exact h0; exact h1])

private lemma posDef_witnessBlock :
    (Matrix.fromBlocks witnessP witnessC witnessCᵀ witnessP).PosDef := by
  have hsymm : (Matrix.fromBlocks witnessP witnessC witnessCᵀ witnessP).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    refine Matrix.IsSymm.fromBlocks ?_ rfl ?_ <;>
      · ext i j; fin_cases i <;> fin_cases j <;> simp [witnessP]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun z hz ↦ ?_⟩
  let x₀ := z (Sum.inl 0); let x₁ := z (Sum.inl 1)
  let y₀ := z (Sum.inr 0); let y₁ := z (Sum.inr 1)
  have hquad : star z ⬝ᵥ (Matrix.fromBlocks witnessP witnessC witnessCᵀ witnessP) *ᵥ z =
      (x₀ + x₁) ^ 2 + (y₀ + y₁) ^ 2 + (x₀ + y₀) ^ 2 + (x₀ + y₁) ^ 2 + (x₁ + y₁) ^ 2 +
        x₁ ^ 2 + y₀ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, witnessP, witnessC,
      Matrix.of_apply, Fin.isValue, x₀, x₁, y₀, y₁]; norm_num; ring
  rw [hquad]; by_contra! hle
  have sq0 {t : ℝ} (ht : t ^ 2 ≤ 0) : t = 0 := sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg t))
  have s01 := sq_nonneg (x₀ + x₁); have s23 := sq_nonneg (y₀ + y₁); have sx0 := sq_nonneg (x₀ + y₀)
  have sx1 := sq_nonneg (x₀ + y₁); have sy1 := sq_nonneg (x₁ + y₁)
  have hx1 : x₁ = 0 := sq0 (by nlinarith [sq_nonneg y₀])
  have hy0 : y₀ = 0 := sq0 (by nlinarith [sq_nonneg x₁])
  have hx01 : x₀ + x₁ = 0 := sq0 (by nlinarith [sq_nonneg x₁, sq_nonneg y₀])
  have hy01 : y₀ + y₁ = 0 := sq0 (by nlinarith [sq_nonneg x₁, sq_nonneg y₀])
  apply hz; ext a; rcases a with i | j
  · fin_cases i <;> [exact (by linarith : x₀ = 0); exact hx1]
  · fin_cases j <;> [exact hy0; exact (by linarith : y₁ = 0)]

/-- Positive witness on `Fin 2`: coupled non-diagonal `H, R, C, P` with `C ≠ 0` and
`(fromBlocks P C Cᵀ R).PosDef`, showing `kalmanCorrFilterGain ≠ kalmanFilterGain`. -/
theorem exists_kalmanCorr_posDef_fin_two :
    ∃ H R C P : Matrix (Fin 2) (Fin 2) ℝ,
      P 0 1 ≠ 0 ∧ R 0 1 ≠ 0 ∧ C ≠ 0 ∧ C 0 1 ≠ 0 ∧ H ≠ 1 ∧ H 0 1 ≠ 0 ∧
      (Matrix.fromBlocks P C Cᵀ R).PosDef ∧ (kalmanCorrInnovCov H R C P).PosDef ∧
      (kalmanCorrMeasUpdateCov H R C P).PosDef ∧
      kalmanCorrFilterGain H R C P ≠ kalmanFilterGain H R P := by
  refine ⟨witnessH, witnessP, witnessC, witnessP, by simp [witnessP], by simp [witnessP],
    fun h ↦ by simpa [witnessC] using congr_fun (congr_fun h 0) 0, by simp [witnessC],
    fun h ↦ by simpa [witnessH] using congr_fun (congr_fun h 0) 1, by simp [witnessH],
    posDef_witnessBlock, posDef_kalmanCorrInnovCov_of_fromBlocks witnessH posDef_witnessBlock,
    posDef_kalmanCorrMeasUpdateCov witnessH posDef_witnessBlock, fun hEq ↦ ?_⟩
  have hP : witnessP.PosSemidef := (posDef_witnessBlock.submatrix Sum.inl_injective).posSemidef
  have hR : witnessP.PosDef := posDef_witnessBlock.submatrix Sum.inr_injective
  have hScorr : IsUnit (kalmanCorrInnovCov witnessH witnessP witnessC witnessP) :=
    (posDef_kalmanCorrInnovCov_of_fromBlocks witnessH posDef_witnessBlock).isUnit
  have hK0 := kalmanFilterGain_mul_kalmanInnovCov witnessH (isUnit_kalmanInnovCov witnessH hP hR)
  have hmul : witnessP * witnessHᵀ + witnessC = kalmanFilterGain witnessH witnessP witnessP *
      kalmanCorrInnovCov witnessH witnessP witnessC witnessP := by
    rw [← hEq]; exact (kalmanCorrFilterGain_mul_kalmanCorrInnovCov witnessH witnessC hScorr).symm
  have hdiff : witnessC = kalmanFilterGain witnessH witnessP witnessP *
      (witnessH * witnessC + witnessCᵀ * witnessHᵀ) := by
    have hsplit : kalmanCorrInnovCov witnessH witnessP witnessC witnessP =
        kalmanInnovCov witnessH witnessP witnessP +
          (witnessH * witnessC + witnessCᵀ * witnessHᵀ) := by
      rw [kalmanCorrInnovCov_def, kalmanInnovCov_def]; abel
    rw [hsplit, Matrix.mul_add, hK0] at hmul
    simpa only [add_sub_cancel_left] using congrArg (· - witnessP * witnessHᵀ) hmul
  have e1 := congr_fun (congr_fun hK0 1) 0; have e2 := congr_fun (congr_fun hK0 1) 1
  have e3 := congr_fun (congr_fun hdiff 1) 0
  simp [-kalmanFilterGain_apply, Function.swap, witnessH, witnessP, witnessC, kalmanInnovCov_apply,
    Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
  linarith

/-- Negative sharpness witness on `Fin 2`: coupled positive-definite `P, R` with an uncalibrated
cross-covariance `C` violating joint PSD and making `kalmanCorrInnovCov H R C P` fail PSD. -/
theorem exists_not_posSemidef_kalmanCorrInnovCov_fin_two :
    ∃ H R C P : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosDef ∧ R.PosDef ∧ P 0 1 ≠ 0 ∧ R 0 1 ≠ 0 ∧ H 0 1 ≠ 0 ∧
      ¬ (kalmanCorrInnovCov H R C P).PosSemidef ∧
      ¬ (Matrix.fromBlocks P C Cᵀ R).PosSemidef := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then (-5 : ℝ) else 0
  have hnot : ¬ (kalmanCorrInnovCov witnessH witnessCoupledTwo C witnessCoupledTwo).PosSemidef := by
    intro hpsd; have hdiag := hpsd.diag_nonneg (i := (1 : Fin 2))
    simp only [kalmanCorrInnovCov_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      witnessH, witnessCoupledTwo, C, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue] at hdiag
    norm_num at hdiag
  exact ⟨witnessH, witnessCoupledTwo, C, witnessCoupledTwo, posDef_witnessCoupledTwo,
    posDef_witnessCoupledTwo, by simp [witnessCoupledTwo], by simp [witnessCoupledTwo],
    by simp [witnessH], hnot, fun hJ ↦ hnot (posSemidef_kalmanCorrInnovCov witnessH hJ)⟩

end FinTwoWitnesses

end ProbabilityTheory
