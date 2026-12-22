module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Matrix SVD Proper Orthogonal Decomposition and Autoencoder Model Reduction

Reusable infrastructure for matrix-SVD Proper Orthogonal Decomposition (POD) and
non-intrusive autoencoder / deep-learning reduced-order modeling (POD-DL-ROM):
1. **Matrix POD**: `trajectoryMatrix`, `snapshotEnsembleMatrix`, `podMatrixEncode`,
   `podMatrixDecode`, `podMatrixProj`, `podProject` bridge, and Stiefel
   (`Matrix.IsOrthonormalCols`) isometry and Pythagorean identities.
2. **Stiefel Eckart–Young Frobenius optimality**: `leftSingularBasis`, tail singular-value
   residuals, Stiefel optimality, and relative residual energy characterizations.
3. **Autoencoder & POD-DL schemes**: `Autoencoder`, `PodDLScheme`, `PiecewisePodDLScheme`, and
   `NeuralNetwork.ANN` constructors.
4. **Error bounds**: three-stage error (`PiLp 1`, `EuclideanSpace ℝ`, `L^∞`), `relVecError`,
   Euclidean `L^2` compound bound, and Lipschitz decoder propagation.
5. **Dimension monotonicity & separation**: constancy of `podApprox` / `podRelError`, antitonicity
   in `N` and `n`, `linearTruncAutoencoder` subsumption, and strict nonlinear separation on `ℝ^2`.

## Main declarations

- `PaperLib.ReducedOrder.trajectoryMatrix`, `PaperLib.ReducedOrder.snapshotEnsembleMatrix`,
  `PaperLib.ReducedOrder.podMatrixEncode`, `PaperLib.ReducedOrder.podMatrixDecode`,
  `PaperLib.ReducedOrder.podMatrixProj`, `PaperLib.ReducedOrder.leftSingularBasis`,
  `PaperLib.ReducedOrder.frobenius_norm_sub_leftSingularBasis_proj_sq`,
  `PaperLib.ReducedOrder.frobenius_norm_sub_leftSingularBasis_proj_le`.
- `PaperLib.ReducedOrder.Autoencoder`, `PaperLib.ReducedOrder.PodDLScheme`,
  `PaperLib.ReducedOrder.PiecewisePodDLScheme`, `PaperLib.ReducedOrder.relVecError`,
  `PaperLib.ReducedOrder.PodDLScheme.podDLRelError_l2_le`,
  `PaperLib.ReducedOrder.linearTruncAutoencoder`, `PaperLib.ReducedOrder.infPodAEError`,
  `PaperLib.ReducedOrder.infPodDLError`,
  `PaperLib.ReducedOrder.exists_podDLScheme_zero_error_lt_linearPod`,
  `PaperLib.ReducedOrder.exists_piecewisePodDLScheme_zero_error`.

## References

* Martina Cracco, Giovanni Stabile, Andrea Lario, Armin Sheidani, Martin Larcher, et al., *Deep
  learning-based reduced-order methods for fast transient dynamics*, arXiv:2212.07737 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace BigOperators Matrix

namespace PaperLib.ReducedOrder

/-! ### 1. Snapshot and Trajectory Matrices and Matrix POD Operators -/

section MatrixPod

/-- The `N_h × N_t` single-trajectory matrix whose `j`-th column is `u j ∈ ℝ^{N_h}`. -/
def trajectoryMatrix {N_h N_t : ℕ} (u : Fin N_t → Fin N_h → ℝ) : Matrix (Fin N_h) (Fin N_t) ℝ :=
  Matrix.of fun i j ↦ u j i

theorem trajectoryMatrix_def {N_h N_t : ℕ} (u : Fin N_t → Fin N_h → ℝ) :
    trajectoryMatrix u = Matrix.of fun i j ↦ u j i := by rfl

@[simp, grind =] theorem trajectoryMatrix_apply {N_h N_t : ℕ} (u : Fin N_t → Fin N_h → ℝ)
    (i : Fin N_h) (j : Fin N_t) : trajectoryMatrix u i j = u j i := by rfl

@[simp, grind =] theorem col_trajectoryMatrix {N_h N_t : ℕ} (u : Fin N_t → Fin N_h → ℝ)
    (j : Fin N_t) : (trajectoryMatrix u).col j = u j := by rfl

/-- The `N_h × (N_μ * N_t)` snapshot matrix assembled via `snapshotEnsemble N_μ N_t u`. -/
def snapshotEnsembleMatrix {N_h N_μ N_t : ℕ} (u : Fin N_μ → Fin N_t → Fin N_h → ℝ) :
    Matrix (Fin N_h) (Fin (N_μ * N_t)) ℝ := Matrix.of fun i m ↦ snapshotEnsemble N_μ N_t u m i

theorem snapshotEnsembleMatrix_def {N_h N_μ N_t : ℕ} (u : Fin N_μ → Fin N_t → Fin N_h → ℝ) :
    snapshotEnsembleMatrix u = Matrix.of fun i m ↦ snapshotEnsemble N_μ N_t u m i := by rfl

@[simp, grind =] theorem snapshotEnsembleMatrix_apply {N_h N_μ N_t : ℕ}
    (u : Fin N_μ → Fin N_t → Fin N_h → ℝ) (i : Fin N_h) (m : Fin (N_μ * N_t)) :
    snapshotEnsembleMatrix u i m = snapshotEnsemble N_μ N_t u m i := by rfl

@[simp, grind =] theorem col_snapshotEnsembleMatrix {N_h N_μ N_t : ℕ}
    (u : Fin N_μ → Fin N_t → Fin N_h → ℝ) (m : Fin (N_μ * N_t)) :
    (snapshotEnsembleMatrix u).col m = snapshotEnsemble N_μ N_t u m := by rfl

/-- Column `snapshotIndexEquiv N_μ N_t (k, j)` of `snapshotEnsembleMatrix u` equals `u k j`. -/
theorem col_snapshotEnsembleMatrix_snapshotIndexEquiv {N_h N_μ N_t : ℕ}
    (u : Fin N_μ → Fin N_t → Fin N_h → ℝ) (k : Fin N_μ) (j : Fin N_t) :
    (snapshotEnsembleMatrix u).col (snapshotIndexEquiv N_μ N_t (k, j)) = u k j := by simp

variable {N_h N : ℕ}

section Operators
variable (V : Matrix (Fin N_h) (Fin N) ℝ)
/-- Linear matrix POD encoding `u ↦ Vᵀ *ᵥ u ∈ ℝ^N`. -/
def podMatrixEncode (u : Fin N_h → ℝ) : Fin N → ℝ := Vᵀ *ᵥ u

theorem podMatrixEncode_def (u : Fin N_h → ℝ) : podMatrixEncode V u = Vᵀ *ᵥ u := by rfl

@[simp, grind =] theorem podMatrixEncode_apply (u : Fin N_h → ℝ) (i : Fin N) :
    podMatrixEncode V u i = (Vᵀ *ᵥ u) i := by rfl

/-- Linear matrix POD decoding `c ↦ V *ᵥ c ∈ ℝ^{N_h}`. -/
def podMatrixDecode (c : Fin N → ℝ) : Fin N_h → ℝ := V *ᵥ c

theorem podMatrixDecode_def (c : Fin N → ℝ) : podMatrixDecode V c = V *ᵥ c := by rfl

@[simp, grind =] theorem podMatrixDecode_apply (c : Fin N → ℝ) (i : Fin N_h) :
    podMatrixDecode V c i = (V *ᵥ c) i := by rfl

/-- Subtraction linearity of `podMatrixDecode V`. -/
theorem podMatrixDecode_sub (c d : Fin N → ℝ) :
    podMatrixDecode V (c - d) = podMatrixDecode V c - podMatrixDecode V d := by
  simp [podMatrixDecode_def, Matrix.mulVec_sub]

/-- Linear matrix POD projection `u ↦ (V * Vᵀ) *ᵥ u ∈ ℝ^{N_h}`. -/
def podMatrixProj (u : Fin N_h → ℝ) : Fin N_h → ℝ := (V * Vᵀ) *ᵥ u

theorem podMatrixProj_def (u : Fin N_h → ℝ) : podMatrixProj V u = (V * Vᵀ) *ᵥ u := by rfl

@[simp, grind =] theorem podMatrixProj_apply (u : Fin N_h → ℝ) (i : Fin N_h) :
    podMatrixProj V u i = ((V * Vᵀ) *ᵥ u) i := by rfl

/-- Expansion of `podMatrixDecode V c` as a linear combination of the columns of `V`. -/
theorem podMatrixDecode_eq_sum_smul_col (c : Fin N → ℝ) :
    podMatrixDecode V c = ∑ i : Fin N, c i • V.col i := by
  ext j; simp only [podMatrixDecode_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
    Pi.smul_apply, Matrix.col_apply, smul_eq_mul, mul_comm]

/-- Decoding `podMatrixEncode V u` yields `podMatrixProj V u`. -/
@[simp, grind =] theorem podMatrixDecode_podMatrixEncode (u : Fin N_h → ℝ) :
    podMatrixDecode V (podMatrixEncode V u) = podMatrixProj V u := by
  rw [podMatrixDecode_def, podMatrixEncode_def, podMatrixProj_def, Matrix.mulVec_mulVec]

/-- Column `m` of `Vᵀ * S` equals `podMatrixEncode V (S.col m)`. -/
theorem col_transpose_mul_eq_podMatrixEncode {M : ℕ} (S : Matrix (Fin N_h) (Fin M) ℝ) (m : Fin M) :
    (Vᵀ * S).col m = podMatrixEncode V (S.col m) := by
  ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma inner_toLp_col_eq_podMatrixEncode (u : Fin N_h → ℝ) (i : Fin N) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 (V.col i)⟫_ℝ = podMatrixEncode V u i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, podMatrixEncode_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply]

/-- Bridge identifying `podMatrixProj V u` in `EuclideanSpace ℝ (Fin N_h)` with `podProject`. -/
theorem toLp_podMatrixProj_eq_podProject (u : Fin N_h → ℝ) :
    WithLp.toLp 2 (podMatrixProj V u) =
      podProject (fun i : Fin N ↦ WithLp.toLp 2 (V.col i)) (WithLp.toLp 2 u) := by
  rw [← podMatrixDecode_podMatrixEncode, podMatrixDecode_eq_sum_smul_col, podProject_def]
  ext j; simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    inner_toLp_col_eq_podMatrixEncode]
end Operators

section OrthonormalCols
variable {V : Matrix (Fin N_h) (Fin N) ℝ}

/-- If `V.IsOrthonormalCols`, the columns of `V` are orthonormal in `EuclideanSpace ℝ (Fin N_h)`. -/
theorem orthonormal_toLp_col (hV : V.IsOrthonormalCols) :
    Orthonormal ℝ (fun i : Fin N ↦ (WithLp.toLp 2 (V.col i) : EuclideanSpace ℝ (Fin N_h))) := by
  rw [orthonormal_iff_ite]; intro i j
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.col_apply, Matrix.one_apply, mul_comm] using
    congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hV) i) j

/-- Left-inverse identity `podMatrixEncode V (podMatrixDecode V c) = c` for orthonormal `V`. -/
theorem podMatrixEncode_podMatrixDecode (hV : V.IsOrthonormalCols) (c : Fin N → ℝ) :
    podMatrixEncode V (podMatrixDecode V c) = c := by
  rw [podMatrixEncode_def, podMatrixDecode_def, Matrix.mulVec_mulVec,
    Matrix.isOrthonormalCols_iff.mp hV, Matrix.one_mulVec]

/-- Idempotence of `podMatrixProj V` under `V.IsOrthonormalCols`. -/
theorem podMatrixProj_idem (hV : V.IsOrthonormalCols) (u : Fin N_h → ℝ) :
    podMatrixProj V (podMatrixProj V u) = podMatrixProj V u := by
  rw [← podMatrixDecode_podMatrixEncode, ← podMatrixDecode_podMatrixEncode V u,
    podMatrixEncode_podMatrixDecode hV]

/-- Euclidean `L^2` isometry `‖toLp 2 (podMatrixDecode V c)‖ = ‖toLp 2 c‖` for orthonormal `V`. -/
theorem norm_toLp_podMatrixDecode (hV : V.IsOrthonormalCols) (c : Fin N → ℝ) :
    ‖WithLp.toLp 2 (podMatrixDecode V c)‖ = ‖WithLp.toLp 2 c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hgram : (V *ᵥ c) ⬝ᵥ (V *ᵥ c) = c ⬝ᵥ c := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      Matrix.isOrthonormalCols_iff.mp hV, Matrix.vecMul_one]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, podMatrixDecode_def,
    dotProduct, mul_comm] using hgram

/-- Euclidean Pythagorean decomposition of `‖toLp 2 (u - podMatrixDecode V c)‖ ^ 2`. -/
theorem norm_toLp_sub_podMatrixDecode_sq (hV : V.IsOrthonormalCols) (u : Fin N_h → ℝ)
    (c : Fin N → ℝ) :
    ‖WithLp.toLp 2 (u - podMatrixDecode V c)‖ ^ 2 =
      ‖WithLp.toLp 2 (u - podMatrixProj V u)‖ ^ 2 +
        ‖WithLp.toLp 2 (podMatrixEncode V u - c)‖ ^ 2 := by
  have hdec : WithLp.toLp 2 (podMatrixDecode V c) =
      ∑ i : Fin N, c i • WithLp.toLp 2 (V.col i) := by
    rw [podMatrixDecode_eq_sum_smul_col]; ext j; simp
  have hnorm_enc : ‖(WithLp.toLp 2 (podMatrixEncode V u - c) : EuclideanSpace ℝ (Fin N))‖ ^ 2 =
      ∑ i : Fin N, (podMatrixEncode V u i - c i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl
  change ‖WithLp.toLp 2 u - WithLp.toLp 2 (podMatrixDecode V c)‖ ^ 2 =
    ‖WithLp.toLp 2 u - WithLp.toLp 2 (podMatrixProj V u)‖ ^ 2 + _
  rw [hdec, norm_sub_sum_smul_sq (orthonormal_toLp_col hV), ← toLp_podMatrixProj_eq_podProject]
  simp_rw [inner_toLp_col_eq_podMatrixEncode]
  exact congrArg (‖WithLp.toLp 2 u - WithLp.toLp 2 (podMatrixProj V u)‖ ^ 2 + ·) hnorm_enc.symm

/-- Euclidean contraction bound `‖toLp 2 (podMatrixProj V u)‖ ≤ ‖toLp 2 u‖` for orthonormal `V`. -/
theorem norm_toLp_podMatrixProj_le (hV : V.IsOrthonormalCols) (u : Fin N_h → ℝ) :
    ‖WithLp.toLp 2 (podMatrixProj V u)‖ ≤ ‖WithLp.toLp 2 u‖ := by
  rw [toLp_podMatrixProj_eq_podProject]
  exact norm_podProject_le (orthonormal_toLp_col hV) (WithLp.toLp 2 u)

/-- Euclidean residual contraction `‖toLp 2 (u - podMatrixProj V u)‖ ≤ ‖toLp 2 u‖`. -/
theorem norm_toLp_sub_podMatrixProj_le (hV : V.IsOrthonormalCols) (u : Fin N_h → ℝ) :
    ‖WithLp.toLp 2 (u - podMatrixProj V u)‖ ≤ ‖WithLp.toLp 2 u‖ := by
  change ‖WithLp.toLp 2 u - WithLp.toLp 2 (podMatrixProj V u)‖ ≤ _
  rw [toLp_podMatrixProj_eq_podProject]
  exact norm_sub_podProject_le (orthonormal_toLp_col hV) (WithLp.toLp 2 u)
end OrthonormalCols

end MatrixPod

/-! ### 2. Truncated Left-Singular Basis and Stiefel Eckart–Young Frobenius Theorem -/

section StiefelEckartYoung

open scoped Matrix.Norms.Frobenius
variable {N_h N_s : ℕ}

/-- Leading `N`-column left-singular basis `D.U.submatrix id (Fin.castLE hN)` for `N ≤ N_h`. -/
def leftSingularBasis (D : Matrix.FullSVD N_h N_s) (N : ℕ) (hN : N ≤ N_h) :
    Matrix (Fin N_h) (Fin N) ℝ := D.U.submatrix id (Fin.castLE hN)

theorem leftSingularBasis_def (D : Matrix.FullSVD N_h N_s) (N : ℕ) (hN : N ≤ N_h) :
    leftSingularBasis D N hN = D.U.submatrix id (Fin.castLE hN) := by rfl

@[simp, grind =] theorem leftSingularBasis_apply (D : Matrix.FullSVD N_h N_s) (N : ℕ)
    (hN : N ≤ N_h) (i : Fin N_h) (j : Fin N) :
    leftSingularBasis D N hN i j = D.U i (Fin.castLE hN j) := by rfl

@[simp, grind =] theorem col_leftSingularBasis (D : Matrix.FullSVD N_h N_s) (N : ℕ)
    (hN : N ≤ N_h) (j : Fin N) :
    (leftSingularBasis D N hN).col j = D.U.col (Fin.castLE hN j) := by rfl

private lemma leftSingularBasis_mul_transpose (D : Matrix.FullSVD N_h N_s) (N : ℕ) (hN : N ≤ N_h) :
    leftSingularBasis D N hN * (leftSingularBasis D N hN)ᵀ =
      D.U * Matrix.diagonal (fun a : Fin N_h ↦ if a.val < N then (1 : ℝ) else 0) * D.Uᵀ := by
  ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
  have hrhs : ∑ a : Fin N_h,
      (D.U * Matrix.diagonal (fun c : Fin N_h ↦ if c.val < N then (1 : ℝ) else 0)) i a * D.Uᵀ a j =
      ∑ a ∈ Finset.univ.filter (fun a : Fin N_h ↦ a.val < N), D.U i a * D.U j a := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]; split_ifs <;> ring
  rw [hrhs]
  exact Finset.sum_nbij (fun b : Fin N ↦ Fin.castLE hN b)
    (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hN h)
    (fun a ha ↦ ⟨⟨a.val, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

variable {S : Matrix (Fin N_h) (Fin N_s) ℝ} {D : Matrix.FullSVD N_h N_s}

/-- For `D.IsFullSVD S` and `N ≤ N_h`, `leftSingularBasis D N hN` has orthonormal columns. -/
theorem isOrthonormalCols_leftSingularBasis (hD : D.IsFullSVD S) (N : ℕ) (hN : N ≤ N_h) :
    (leftSingularBasis D N hN).IsOrthonormalCols := by
  have hU : D.Uᵀ * D.U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin N_h) ℝ).mp ((D.isFullSVD_iff S).mp hD).1
  rw [Matrix.isOrthonormalCols_iff]; ext a b
  have hab := congrFun (congrFun hU (Fin.castLE hN a)) (Fin.castLE hN b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, leftSingularBasis_apply,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hN).eq_iff] using hab

/-- **Exact Frobenius residual identity for `leftSingularBasis`**: for `D.IsFullSVD S` and
`N ≤ N_h`, `‖S - V * Vᵀ * S‖ ^ 2 = ∑_{i ≥ N} D.s i ^ 2`. -/
theorem frobenius_norm_sub_leftSingularBasis_proj_sq (hD : D.IsFullSVD S) (N : ℕ) (hN : N ≤ N_h) :
    ‖S - leftSingularBasis D N hN * (leftSingularBasis D N hN)ᵀ * S‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (min N_h N_s) ↦ N ≤ i.val), D.s i ^ 2 := by
  rcases (D.isFullSVD_iff S).mp hD with ⟨hU_orth, hV_orth, _, _, hS_eq⟩
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N_h) ℝ).mp hU_orth
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N_s) ℝ).mp hV_orth
  let P := Matrix.diagonal fun a : Fin N_h ↦ if a.val < N then (1 : ℝ) else 0
  let Q := Matrix.diagonal fun a : Fin N_h ↦ if N ≤ a.val then (1 : ℝ) else 0
  let T : Matrix (Fin N_h) (Fin N_s) ℝ := Q * D.sigmaMatrix
  have hdiff : S - leftSingularBasis D N hN * (leftSingularBasis D N hN)ᵀ * S =
      D.U * T * D.Vᵀ := by
    have h1 : (1 : Matrix (Fin N_h) (Fin N_h) ℝ) - P = Q := by
      ext a b; by_cases hab : a = b
      · subst hab; simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, P, Q]
        split_ifs <;> [omega; ring; ring; omega]
      · simp [hab, P, Q]
    rw [leftSingularBasis_mul_transpose D N hN, hS_eq, D.eval_def]
    change D.U * D.sigmaMatrix * D.Vᵀ - D.U * P * D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) =
      D.U * T * D.Vᵀ
    calc D.U * D.sigmaMatrix * D.Vᵀ - D.U * P * D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ)
        = D.U * D.sigmaMatrix * D.Vᵀ - D.U * P * (D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = D.U * ((1 - P) * D.sigmaMatrix) * D.Vᵀ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = D.U * T * D.Vᵀ := by rw [h1]
  have hnorm_T : ‖D.U * T * D.Vᵀ‖ ^ 2 = ∑ a : Fin N_h, ∑ b : Fin N_s, T a b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hmid : (D.U * T * D.Vᵀ)ᵀ * (D.U * T * D.Vᵀ) = D.V * (Tᵀ * T) * D.Vᵀ := by
      calc (D.U * T * D.Vᵀ)ᵀ * (D.U * T * D.Vᵀ)
          = D.V * Tᵀ * (D.Uᵀ * D.U) * T * D.Vᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = D.V * (Tᵀ * T) * D.Vᵀ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmid, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul,
      ← Matrix.conjTranspose_eq_transpose_of_trivial (A := T),
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ (sq (T a b)).symm
  rw [hdiff, hnorm_T]
  have hinner : ∀ a : Fin N_h, (∑ b : Fin N_s, T a b ^ 2) =
      if ha : N ≤ a.val ∧
          a.val < N_s then D.s ⟨a.val, Nat.lt_min.2 ⟨a.isLt, ha.2⟩⟩ ^ 2 else 0 := fun a ↦ by
    simp_rw [show ∀ b : Fin N_s, T a b = (if N ≤ a.val then (1 : ℝ) else 0) * D.sigmaMatrix a b from
      fun b ↦ Matrix.diagonal_mul _ _ a b]
    by_cases ha : N ≤ a.val ∧ a.val < N_s
    · rw [dite_eq_left_of_eq_true (eq_true ha), Finset.sum_eq_single ⟨a.val, ha.2⟩]
      · simp [ha.1, Matrix.FullSVD.sigmaMatrix_apply]
      · intro b _ hb
        simp [Matrix.FullSVD.sigmaMatrix_apply, show a.val ≠ b.val from fun h ↦ hb (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right_of_eq_false (eq_false ha)]; refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hNa : N ≤ a.val
      · simp [Matrix.FullSVD.sigmaMatrix_apply, show a.val ≠ b.val from fun h ↦ ha ⟨hNa, h ▸
          b.isLt⟩]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hNa]; ring
  simp_rw [hinner]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun a : Fin N_h ↦ N ≤ a.val ∧ a.val < N_s)
    (Finset.subset_univ _)]
  · exact Finset.sum_bij
      (fun a ha ↦ ⟨a.val, Nat.lt_min.2 ⟨a.isLt, (Finset.mem_filter.mp ha).2.2⟩⟩)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi ↦ ⟨⟨i.val, (Nat.lt_min.mp i.isLt).1⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, (Nat.lt_min.mp i.isLt).2⟩, Fin.ext rfl⟩)
      (fun a ha ↦ dite_eq_left_of_eq_true (eq_true (Finset.mem_filter.mp ha).2))
  · intro a _ ha; exact dite_eq_right_of_eq_false (eq_false (by simpa using ha))

/-- Rank-truncated form of the squared Frobenius residual identity (`N ≤ i < S.rank`). -/
theorem frobenius_norm_sub_leftSingularBasis_proj_sq_eq_rank_filter (hD : D.IsFullSVD S)
    (N : ℕ) (hN : N ≤ N_h) :
    ‖S - leftSingularBasis D N hN * (leftSingularBasis D N hN)ᵀ * S‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (min N_h N_s) ↦ N ≤ i.val ∧ i.val < S.rank),
        D.s i ^ 2 := by
  rw [frobenius_norm_sub_leftSingularBasis_proj_sq hD N hN]; symm
  refine Finset.sum_subset
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩)
    fun i hi hnot ↦ ?_
  have hnp : ¬ 0 < D.s i := by
    rw [← D.toThin_s, hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank i]
    exact fun hr ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, hr⟩)
  rw [le_antisymm (not_lt.mp hnp) (((D.isFullSVD_iff S).mp hD).2.2.1 i), zero_pow two_ne_zero]

/-- Unsquared Frobenius norm of the `leftSingularBasis` projection residual. -/
theorem frobenius_norm_sub_leftSingularBasis_proj (hD : D.IsFullSVD S) (N : ℕ) (hN : N ≤ N_h) :
    ‖S - leftSingularBasis D N hN * (leftSingularBasis D N hN)ᵀ * S‖ =
      Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin (min N_h N_s) ↦ N ≤ i.val), D.s i ^ 2) := by
  rw [← frobenius_norm_sub_leftSingularBasis_proj_sq hD N hN, Real.sqrt_sq (norm_nonneg _)]

/-- **Mirsky–Eckart–Young Frobenius optimality of `leftSingularBasis` over rank-`≤ N` matrices.** -/
theorem frobenius_norm_sub_leftSingularBasis_proj_sq_le_of_rank_le
    {B : Matrix (Fin N_h) (Fin N_s) ℝ} (hD : D.IsFullSVD S) {N : ℕ} (hN : N ≤ N_h)
    (hB : B.rank ≤ N) :
    ‖S - leftSingularBasis D N hN * (leftSingularBasis D N hN)ᵀ * S‖ ^ 2 ≤ ‖S - B‖ ^ 2 := by
  rw [frobenius_norm_sub_leftSingularBasis_proj_sq hD N hN]
  have hcast : min N_h N_s = min (Fintype.card (Fin N_s)) (Fintype.card (Fin N_h)) := by
    simp [Nat.min_comm]
  refine (Finset.sum_nbij (fun i ↦ Fin.cast hcast i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h))
    (fun j hj ↦ ⟨Fin.cast hcast.symm j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)
    (fun i _ ↦ by rw [hD.singularValues_eq i, Fin.val_cast])).trans_le
    (S.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hB)

/-- **Stiefel Eckart–Young squared Frobenius optimality** over all `Z` with `Z.IsOrthonormalCols`.
-/
theorem frobenius_norm_sub_leftSingularBasis_proj_sq_le (hD : D.IsFullSVD S) {N : ℕ} (hN : N ≤ N_h)
    {Z : Matrix (Fin N_h) (Fin N) ℝ} (hZ : Z.IsOrthonormalCols) :
    ‖S - leftSingularBasis D N hN * (leftSingularBasis D N hN)ᵀ * S‖ ^ 2 ≤
      ‖S - Z * Zᵀ * S‖ ^ 2 :=
  frobenius_norm_sub_leftSingularBasis_proj_sq_le_of_rank_le hD hN <| by
    rw [Matrix.mul_assoc]; exact (Matrix.rank_mul_le_left Z (Zᵀ * S)).trans_eq hZ.rank_eq

/-- **Stiefel Eckart–Young Frobenius optimality** over all `Z` with `Z.IsOrthonormalCols`. -/
theorem frobenius_norm_sub_leftSingularBasis_proj_le (hD : D.IsFullSVD S) {N : ℕ} (hN : N ≤ N_h)
    {Z : Matrix (Fin N_h) (Fin N) ℝ} (hZ : Z.IsOrthonormalCols) :
    ‖S - leftSingularBasis D N hN * (leftSingularBasis D N hN)ᵀ * S‖ ≤ ‖S - Z * Zᵀ * S‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (frobenius_norm_sub_leftSingularBasis_proj_sq_le hD hN hZ)

/-- Squared Frobenius norm of `S` equals `∑ i, D.s i ^ 2`. -/
theorem frobenius_norm_sq_eq_sum_sq_singularValues (hD : D.IsFullSVD S) :
    ‖S‖ ^ 2 = ∑ i : Fin (min N_h N_s), D.s i ^ 2 := by
  have h0 := frobenius_norm_sub_leftSingularBasis_proj_sq hD 0 (Nat.zero_le N_h)
  have hzero : leftSingularBasis D 0 (Nat.zero_le N_h) *
      (leftSingularBasis D 0 (Nat.zero_le N_h))ᵀ * S = 0 := by ext i j; simp [Matrix.mul_apply]
  simpa only [hzero, sub_zero, show Finset.univ.filter (fun i : Fin (min N_h N_s) ↦ 0 ≤ i.val) =
    Finset.univ by ext i; simp] using h0

/-- Relative tail singular-value energy equals `‖S - V * Vᵀ * S‖ ^ 2 / ‖S‖ ^ 2`. -/
theorem tail_singularValues_div_eq_frobenius_rel_sq (hD : D.IsFullSVD S) (N : ℕ) (hN : N ≤ N_h) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (min N_h N_s) ↦ N ≤ i.val), D.s i ^ 2) /
        (∑ i : Fin (min N_h N_s), D.s i ^ 2) =
      ‖S - leftSingularBasis D N hN * (leftSingularBasis D N hN)ᵀ * S‖ ^ 2 / ‖S‖ ^ 2 := by
  rw [frobenius_norm_sub_leftSingularBasis_proj_sq hD N hN,
    frobenius_norm_sq_eq_sum_sq_singularValues hD]

/-- For `S ≠ 0`, `‖S - V * Vᵀ * S‖ ^ 2 / ‖S‖ ^ 2 ≤ ε ↔ ∑_{i ≥ N} D.s i ^ 2 ≤ ε * ∑_i D.s i ^ 2`. -/
theorem frobenius_rel_sq_le_iff (hD : D.IsFullSVD S) (hS : S ≠ 0) (N : ℕ) (hN : N ≤ N_h) (ε : ℝ) :
    ‖S - leftSingularBasis D N hN * (leftSingularBasis D N hN)ᵀ * S‖ ^ 2 / ‖S‖ ^ 2 ≤ ε ↔
      (∑ i ∈ Finset.univ.filter (fun i : Fin (min N_h N_s) ↦ N ≤ i.val), D.s i ^ 2) ≤
        ε * ∑ i : Fin (min N_h N_s), D.s i ^ 2 := by
  have hS_pos : 0 < ‖S‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hS)
  rw [← tail_singularValues_div_eq_frobenius_rel_sq hD N hN,
    div_le_iff₀ (frobenius_norm_sq_eq_sum_sq_singularValues hD ▸ hS_pos)]

end StiefelEckartYoung

/-! ### 3. Autoencoders, POD-DL Schemes, and Piecewise POD-DL Schemes -/

section Schemes

/-- An `(N, n)`-autoencoder compressing `ℝ^N` to latent `ℝ^n` via `encode` and `decode`. -/
@[ext] structure Autoencoder (N n : ℕ) where
  /-- Encoder mapping `ℝ^N → ℝ^n`. -/
  encode : (Fin N → ℝ) → (Fin n → ℝ)
  /-- Decoder mapping `ℝ^n → ℝ^N`. -/
  decode : (Fin n → ℝ) → (Fin N → ℝ)

namespace Autoencoder
/-- End-to-end reconstruction map `c ↦ decode (encode c)`. -/
def reconstruct {N n : ℕ} (ae : Autoencoder N n) (c : Fin N → ℝ) : Fin N → ℝ :=
  ae.decode (ae.encode c)

theorem reconstruct_def {N n : ℕ} (ae : Autoencoder N n) (c : Fin N → ℝ) :
    ae.reconstruct c = ae.decode (ae.encode c) := by rfl

@[simp, grind =] theorem reconstruct_apply {N n : ℕ} (ae : Autoencoder N n) (c : Fin N → ℝ)
    (i : Fin N) : ae.reconstruct c i = ae.decode (ae.encode c) i := by rfl

section ANN
variable {N n : ℕ} (enc dec : NeuralNetwork.ANN) (encAct decAct : ℝ → ℝ)
  (hEncIn : enc.inDim = N) (hEncOut : enc.outDim = n)
  (hDecIn : dec.inDim = n) (hDecOut : dec.outDim = N)
/-- Construct a neural `Autoencoder N n` from encoder and decoder `NeuralNetwork.ANN`s. -/
def ofANN : Autoencoder N n := ⟨enc.realizeAt encAct hEncIn hEncOut,
  dec.realizeAt decAct hDecIn hDecOut⟩

theorem ofANN_def : ofANN enc dec encAct decAct hEncIn hEncOut hDecIn hDecOut =
    ⟨enc.realizeAt encAct hEncIn hEncOut, dec.realizeAt decAct hDecIn hDecOut⟩ := by rfl

@[simp, grind =] theorem encode_ofANN :
    (ofANN enc dec encAct decAct hEncIn hEncOut hDecIn hDecOut).encode =
      enc.realizeAt encAct hEncIn hEncOut := by rfl

@[simp, grind =] theorem decode_ofANN :
    (ofANN enc dec encAct decAct hEncIn hEncOut hDecIn hDecOut).decode =
      dec.realizeAt decAct hDecIn hDecOut := by rfl
end ANN

/-- Lift an `Autoencoder N₁ n` to ambient dimension `N₂` (`N₁ ≤ N₂`). -/
def liftAmbient {N₁ n : ℕ} (ae : Autoencoder N₁ n) (N₂ : ℕ) (hN : N₁ ≤ N₂) : Autoencoder N₂ n :=
  ⟨fun c ↦ ae.encode fun i ↦ c (Fin.castLE hN i),
   fun z j ↦ if hj : j.val < N₁ then ae.decode z ⟨j.val, hj⟩ else 0⟩

theorem liftAmbient_def {N₁ n : ℕ} (ae : Autoencoder N₁ n) (N₂ : ℕ) (hN : N₁ ≤ N₂) :
    ae.liftAmbient N₂ hN = ⟨fun c ↦ ae.encode fun i ↦ c (Fin.castLE hN i),
      fun z j ↦ if hj : j.val < N₁ then ae.decode z ⟨j.val, hj⟩ else 0⟩ := by rfl

/-- Lift an `Autoencoder N n₁` to latent dimension `n₂` (`n₁ ≤ n₂`). -/
def liftLatent {N n₁ : ℕ} (ae : Autoencoder N n₁) (n₂ : ℕ) (hn : n₁ ≤ n₂) : Autoencoder N n₂ :=
  ⟨fun c k ↦ if hk : k.val < n₁ then ae.encode c ⟨k.val, hk⟩ else 0,
   fun z ↦ ae.decode fun i ↦ z (Fin.castLE hn i)⟩

theorem liftLatent_def {N n₁ : ℕ} (ae : Autoencoder N n₁) (n₂ : ℕ) (hn : n₁ ≤ n₂) :
    ae.liftLatent n₂ hn = ⟨fun c k ↦ if hk : k.val < n₁ then ae.encode c ⟨k.val, hk⟩ else 0,
      fun z ↦ ae.decode fun i ↦ z (Fin.castLE hn i)⟩ := by rfl

@[simp, grind =] theorem reconstruct_liftLatent {N n₁ : ℕ} (ae : Autoencoder N n₁) (n₂ : ℕ)
    (hn : n₁ ≤ n₂) (c : Fin N → ℝ) :
    (ae.liftLatent n₂ hn).reconstruct c = ae.reconstruct c := by
  rw [reconstruct_def, reconstruct_def, liftLatent_def]; dsimp only; congr 1; ext i; simp [i.isLt]
end Autoencoder

/-- Linear coordinate-truncation autoencoder `ℝ^N → ℝ^n → ℝ^N` (`n ≤ N`). -/
def linearTruncAutoencoder (N n : ℕ) (hn : n ≤ N) : Autoencoder N n :=
  ⟨fun c i ↦ c (Fin.castLE hn i), fun z j ↦ if hj : j.val < n then z ⟨j.val, hj⟩ else 0⟩

theorem linearTruncAutoencoder_def (N n : ℕ) (hn : n ≤ N) :
    linearTruncAutoencoder N n hn =
      ⟨fun c i ↦ c (Fin.castLE hn i), fun z j ↦ if hj : j.val < n then z ⟨j.val, hj⟩ else 0⟩ := by
  rfl

@[simp, grind =] theorem encode_linearTruncAutoencoder (N n : ℕ) (hn : n ≤ N) (c : Fin N → ℝ)
    (i : Fin n) : (linearTruncAutoencoder N n hn).encode c i = c (Fin.castLE hn i) := by rfl

@[simp, grind =] theorem decode_linearTruncAutoencoder (N n : ℕ) (hn : n ≤ N) (z : Fin n → ℝ)
    (j : Fin N) :
    (linearTruncAutoencoder N n hn).decode z j = if hj : j.val < n then z ⟨j.val, hj⟩ else 0 := by
  rfl

/-- A POD–Deep-Learning (POD-DL) reduced-order scheme with full-order dimension `N_h`, POD dimension
`N`, latent dimension `n`, and parameter type `P`. -/
@[ext] structure PodDLScheme (N_h N n : ℕ) (P : Type*) where
  /-- Linear POD basis matrix `V ∈ ℝ^{N_h × N}`. -/
  basis : Matrix (Fin N_h) (Fin N) ℝ
  /-- Autoencoder between `ℝ^N` and `ℝ^n`. -/
  ae : Autoencoder N n
  /-- Latent time-and-parameter regression map `(t, μ) ↦ z(t, μ) ∈ ℝ^n`. -/
  regressor : ℝ → P → (Fin n → ℝ)

namespace PodDLScheme
variable {N_h N n : ℕ} {P : Type*}
/-- Linear POD spatial projection `podMatrixProj S.basis u` of `u`. -/
def podApprox (S : PodDLScheme N_h N n P) (u : Fin N_h → ℝ) : Fin N_h → ℝ := podMatrixProj S.basis u

theorem podApprox_def (S : PodDLScheme N_h N n P) (u : Fin N_h → ℝ) :
    S.podApprox u = podMatrixProj S.basis u := by rfl

/-- Target `n`-dimensional latent encoding `S.ae.encode (podMatrixEncode S.basis u)` of `u`. -/
def targetLatent (S : PodDLScheme N_h N n P) (u : Fin N_h → ℝ) : Fin n → ℝ :=
  S.ae.encode (podMatrixEncode S.basis u)

theorem targetLatent_def (S : PodDLScheme N_h N n P) (u : Fin N_h → ℝ) :
    S.targetLatent u = S.ae.encode (podMatrixEncode S.basis u) := by rfl

/-- Full-order POD–autoencoder reconstruction of `u`. -/
def aeApprox (S : PodDLScheme N_h N n P) (u : Fin N_h → ℝ) : Fin N_h → ℝ :=
  podMatrixDecode S.basis (S.ae.reconstruct (podMatrixEncode S.basis u))

theorem aeApprox_def (S : PodDLScheme N_h N n P) (u : Fin N_h → ℝ) :
    S.aeApprox u = podMatrixDecode S.basis (S.ae.reconstruct (podMatrixEncode S.basis u)) := by rfl

/-- Identification of `S.aeApprox u` with decoded `S.targetLatent u`. -/
theorem aeApprox_eq_decode_targetLatent (S : PodDLScheme N_h N n P) (u : Fin N_h → ℝ) :
    S.aeApprox u = podMatrixDecode S.basis (S.ae.decode (S.targetLatent u)) := by rfl

/-- Online POD-DL evaluation `podMatrixDecode S.basis (S.ae.decode (S.regressor t μ))`. -/
def eval (S : PodDLScheme N_h N n P) (t : ℝ) (μ : P) : Fin N_h → ℝ :=
  podMatrixDecode S.basis (S.ae.decode (S.regressor t μ))

theorem eval_def (S : PodDLScheme N_h N n P) (t : ℝ) (μ : P) :
    S.eval t μ = podMatrixDecode S.basis (S.ae.decode (S.regressor t μ)) := by rfl

section ANN
variable {p : ℕ} (basis : Matrix (Fin N_h) (Fin N) ℝ) (enc dec reg : NeuralNetwork.ANN)
  (encAct decAct regAct : ℝ → ℝ) (hEncIn : enc.inDim = N) (hEncOut : enc.outDim = n)
  (hDecIn : dec.inDim = n) (hDecOut : dec.outDim = N)
  (hRegIn : reg.inDim = p + 1) (hRegOut : reg.outDim = n)
/-- Construct a neural `PodDLScheme N_h N n (Fin p → ℝ)` from encoder, decoder, and regressor ANNs.
-/
def ofANN : PodDLScheme N_h N n (Fin p → ℝ) :=
  ⟨basis, Autoencoder.ofANN enc dec encAct decAct hEncIn hEncOut hDecIn hDecOut,
   fun t μ ↦ reg.realizeAt regAct hRegIn hRegOut (Fin.cons t μ)⟩

theorem ofANN_def :
    ofANN basis enc dec reg encAct decAct regAct hEncIn hEncOut hDecIn hDecOut hRegIn hRegOut =
      ⟨basis, Autoencoder.ofANN enc dec encAct decAct hEncIn hEncOut hDecIn hDecOut,
       fun t μ ↦ reg.realizeAt regAct hRegIn hRegOut (Fin.cons t μ)⟩ := by rfl

@[simp, grind =] theorem basis_ofANN :
    (ofANN basis enc dec reg encAct decAct regAct hEncIn hEncOut hDecIn hDecOut hRegIn
      hRegOut).basis = basis := by rfl
end ANN
end PodDLScheme

/-- A `J`-window time-partitioned (piecewise) POD-DL reduced-order scheme. -/
@[ext] structure PiecewisePodDLScheme (J N_h N n : ℕ) (P : Type*) where
  /-- Time subintervals `I_0, …, I_{J-1} ⊆ ℝ`. -/
  interval : Fin J → Set ℝ
  /-- Window selector assigning an active window index in `Fin J` to each `t ∈ ℝ`. -/
  selectInterval : ℝ → Fin J
  /-- Local POD-DL scheme trained on each time window `j : Fin J`. -/
  localScheme : Fin J → PodDLScheme N_h N n P

namespace PiecewisePodDLScheme
/-- Online evaluation of a piecewise POD-DL scheme at `(t, μ)`. -/
def eval {J N_h N n : ℕ} {P : Type*} (W : PiecewisePodDLScheme J N_h N n P) (t : ℝ) (μ : P) :
    Fin N_h → ℝ := (W.localScheme (W.selectInterval t)).eval t μ

theorem eval_def {J N_h N n : ℕ} {P : Type*} (W : PiecewisePodDLScheme J N_h N n P) (t : ℝ)
    (μ : P) : W.eval t μ = (W.localScheme (W.selectInterval t)).eval t μ := by rfl

@[simp, grind =] theorem eval_apply {J N_h N n : ℕ} {P : Type*}
    (W : PiecewisePodDLScheme J N_h N n P) (t : ℝ) (μ : P) (i : Fin N_h) :
    W.eval t μ i = (W.localScheme (W.selectInterval t)).eval t μ i := by rfl
end PiecewisePodDLScheme

end Schemes

/-! ### 4. Three-Stage Error Decomposition, Relative Compound Bound, and Lipschitz Propagation -/

section ErrorDecomposition

/-- Additive homomorphism embedding `Fin d → ℝ` into `EuclideanSpace ℝ (Fin d)`. -/
def euclidEmbed (d : ℕ) : (Fin d → ℝ) →+ EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toAddMonoidHom

theorem euclidEmbed_def (d : ℕ) :
    euclidEmbed d = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toAddMonoidHom := by rfl

@[simp, grind =] theorem euclidEmbed_apply (d : ℕ) (u : Fin d → ℝ) :
    euclidEmbed d u = WithLp.toLp 2 u := by rfl

section Seminorm
variable {N_h N n : ℕ} {P E : Type*} [SeminormedAddCommGroup E]
/-- **Three-stage POD-DL error decomposition** via an additive homomorphism `ι`. -/
theorem PodDLScheme.norm_sub_eval_le (S : PodDLScheme N_h N n P) (ι : (Fin N_h → ℝ) →+ E)
    (u : Fin N_h → ℝ) (t : ℝ) (μ : P) :
    ‖ι (u - S.eval t μ)‖ ≤ ‖ι (u - S.podApprox u)‖ + ‖ι (S.podApprox u - S.aeApprox u)‖ +
      ‖ι (S.aeApprox u - S.eval t μ)‖ := by
  rw [show u - S.eval t μ = (u - S.podApprox u) + (S.podApprox u - S.aeApprox u) +
    (S.aeApprox u - S.eval t μ) by abel, map_add, map_add]
  linarith [norm_add_le (ι (u - S.podApprox u) + ι (S.podApprox u - S.aeApprox u))
    (ι (S.aeApprox u - S.eval t μ)),
    norm_add_le (ι (u - S.podApprox u)) (ι (S.podApprox u - S.aeApprox u))]

/-- Local-to-global uniform error transfer for a `PiecewisePodDLScheme`. -/
theorem PiecewisePodDLScheme.norm_sub_eval_le {J : ℕ} (W : PiecewisePodDLScheme J N_h N n P)
    (ι : (Fin N_h → ℝ) →+ E) (u : ℝ → P → (Fin N_h → ℝ)) {ε : ℝ}
    (hsel : ∀ t ∈ ⋃ j : Fin J, W.interval j, t ∈ W.interval (W.selectInterval t))
    (hloc : ∀ (j : Fin J) (t : ℝ) (μ : P), t ∈ W.interval j →
      ‖ι (u t μ - (W.localScheme j).eval t μ)‖ ≤ ε)
    {t : ℝ} (ht : t ∈ ⋃ j : Fin J, W.interval j) (μ : P) :
    ‖ι (u t μ - W.eval t μ)‖ ≤ ε := by
  rw [PiecewisePodDLScheme.eval_def]; exact hloc (W.selectInterval t) t μ (hsel t ht)
end Seminorm

section ConcreteNorms
variable {N_h N n : ℕ} {P : Type*} (S : PodDLScheme N_h N n P) (u : Fin N_h → ℝ) (t : ℝ) (μ : P)
/-- Three-stage POD-DL error triangle inequality in the `ℓ^1` norm (`PiLp 1`). -/
theorem PodDLScheme.norm_toLp_one_sub_eval_le :
    ‖WithLp.toLp 1 (u - S.eval t μ)‖ ≤ ‖WithLp.toLp 1 (u - S.podApprox u)‖ +
      ‖WithLp.toLp 1 (S.podApprox u - S.aeApprox u)‖ +
      ‖WithLp.toLp 1 (S.aeApprox u - S.eval t μ)‖ :=
  S.norm_sub_eval_le (WithLp.linearEquiv 1 ℝ (Fin N_h → ℝ)).symm.toAddMonoidHom u t μ

/-- Three-stage POD-DL error triangle inequality in `EuclideanSpace ℝ (Fin N_h)`. -/
theorem PodDLScheme.norm_toLp_two_sub_eval_le :
    ‖WithLp.toLp 2 (u - S.eval t μ)‖ ≤ ‖WithLp.toLp 2 (u - S.podApprox u)‖ +
      ‖WithLp.toLp 2 (S.podApprox u - S.aeApprox u)‖ +
      ‖WithLp.toLp 2 (S.aeApprox u - S.eval t μ)‖ :=
  S.norm_sub_eval_le (euclidEmbed N_h) u t μ

/-- Three-stage POD-DL error triangle inequality in the `ℓ^∞` supremum norm on `Fin N_h → ℝ`. -/
theorem PodDLScheme.norm_linfty_sub_eval_le :
    ‖u - S.eval t μ‖ ≤
      ‖u - S.podApprox u‖ + ‖S.podApprox u - S.aeApprox u‖ + ‖S.aeApprox u - S.eval t μ‖ :=
  S.norm_sub_eval_le (AddMonoidHom.id (Fin N_h → ℝ)) u t μ
end ConcreteNorms

section RelError
variable {N_h N n : ℕ} {P E : Type*} [NormedAddCommGroup E]
/-- Relative approximation error functional `‖u - approx‖ / ‖u‖` in a normed additive group `E`. -/
noncomputable def relVecError (u approx : E) : ℝ := ‖u - approx‖ / ‖u‖

theorem relVecError_def (u approx : E) : relVecError u approx = ‖u - approx‖ / ‖u‖ := by rfl

private lemma relVecError_nonneg (u approx : E) : 0 ≤ relVecError u approx :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Relative spatial POD projection error `‖ι u - ι (S.podApprox u)‖ / ‖ι u‖`. -/
noncomputable def PodDLScheme.podRelError (S : PodDLScheme N_h N n P) (ι : (Fin N_h → ℝ) →+ E)
    (u : Fin N_h → ℝ) : ℝ := relVecError (ι u) (ι (S.podApprox u))

theorem PodDLScheme.podRelError_def (S : PodDLScheme N_h N n P) (ι : (Fin N_h → ℝ) →+ E)
    (u : Fin N_h → ℝ) : S.podRelError ι u = relVecError (ι u) (ι (S.podApprox u)) := by rfl

/-- Relative autoencoder error `‖ι (S.podApprox u) - ι (S.aeApprox u)‖ / ‖ι (S.podApprox u)‖`. -/
noncomputable def PodDLScheme.aeRelError (S : PodDLScheme N_h N n P) (ι : (Fin N_h → ℝ) →+ E)
    (u : Fin N_h → ℝ) : ℝ := relVecError (ι (S.podApprox u)) (ι (S.aeApprox u))

theorem PodDLScheme.aeRelError_def (S : PodDLScheme N_h N n P) (ι : (Fin N_h → ℝ) →+ E)
    (u : Fin N_h → ℝ) :
    S.aeRelError ι u = relVecError (ι (S.podApprox u)) (ι (S.aeApprox u)) := by rfl

/-- Relative neural-network error `‖ι (S.aeApprox u) - ι (S.eval t μ)‖ / ‖ι (S.aeApprox u)‖`. -/
noncomputable def PodDLScheme.nnRelError (S : PodDLScheme N_h N n P) (ι : (Fin N_h → ℝ) →+ E)
    (u : Fin N_h → ℝ) (t : ℝ) (μ : P) : ℝ := relVecError (ι (S.aeApprox u)) (ι (S.eval t μ))

theorem PodDLScheme.nnRelError_def (S : PodDLScheme N_h N n P) (ι : (Fin N_h → ℝ) →+ E)
    (u : Fin N_h → ℝ) (t : ℝ) (μ : P) :
    S.nnRelError ι u t μ = relVecError (ι (S.aeApprox u)) (ι (S.eval t μ)) := by rfl

/-- Relative end-to-end POD-DL ROM error `‖ι u - ι (S.eval t μ)‖ / ‖ι u‖`. -/
noncomputable def PodDLScheme.podDLRelError (S : PodDLScheme N_h N n P) (ι : (Fin N_h → ℝ) →+ E)
    (u : Fin N_h → ℝ) (t : ℝ) (μ : P) : ℝ := relVecError (ι u) (ι (S.eval t μ))

theorem PodDLScheme.podDLRelError_def (S : PodDLScheme N_h N n P) (ι : (Fin N_h → ℝ) →+ E)
    (u : Fin N_h → ℝ) (t : ℝ) (μ : P) :
    S.podDLRelError ι u t μ = relVecError (ι u) (ι (S.eval t μ)) := by rfl

/-- General compound relative error bound under `‖ι (podApprox u)‖ ≤ ‖ι u‖`. -/
theorem PodDLScheme.podDLRelError_le_of_norm_podApprox_le (S : PodDLScheme N_h N n P)
    (ι : (Fin N_h → ℝ) →+ E) {u : Fin N_h → ℝ} (t : ℝ) (μ : P)
    (hproj : ‖ι (S.podApprox u)‖ ≤ ‖ι u‖)
    (hpod : ι (S.podApprox u) ≠ 0) (hae : ι (S.aeApprox u) ≠ 0) :
    S.podDLRelError ι u t μ ≤
      S.podRelError ι u + S.aeRelError ι u + (1 + S.aeRelError ι u) * S.nnRelError ι u t μ := by
  have hpod_pos : 0 < ‖ι (S.podApprox u)‖ := norm_pos_iff.mpr hpod
  have hu_pos : 0 < ‖ι u‖ := hpod_pos.trans_le hproj
  have hae_pos : 0 < ‖ι (S.aeApprox u)‖ := norm_pos_iff.mpr hae
  have htri := S.norm_sub_eval_le ι u t μ; simp only [map_sub] at htri
  have hdiv : S.podDLRelError ι u t μ ≤ S.podRelError ι u +
      ‖ι (S.podApprox u) - ι (S.aeApprox u)‖ / ‖ι u‖ +
      ‖ι (S.aeApprox u) - ι (S.eval t μ)‖ / ‖ι u‖ := by
    rw [PodDLScheme.podDLRelError_def, PodDLScheme.podRelError_def, relVecError_def,
      relVecError_def, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right htri hu_pos.le
  have hmid : ‖ι (S.podApprox u) - ι (S.aeApprox u)‖ / ‖ι u‖ ≤ S.aeRelError ι u := by
    rw [PodDLScheme.aeRelError_def, relVecError_def]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hpod_pos hproj
  have hae_norm : ‖ι (S.aeApprox u)‖ ≤ (1 + S.aeRelError ι u) * ‖ι u‖ := by
    have h1 : ‖ι (S.aeApprox u)‖ ≤
        ‖ι (S.podApprox u)‖ + ‖ι (S.podApprox u) - ι (S.aeApprox u)‖ := by
      conv_lhs => rw [show ι (S.aeApprox u) =
        ι (S.podApprox u) - (ι (S.podApprox u) - ι (S.aeApprox u)) by abel]
      exact norm_sub_le _ _
    refine (h1.trans_eq ?_).trans
      (mul_le_mul_of_nonneg_left hproj (add_nonneg zero_le_one (relVecError_nonneg _ _)))
    rw [PodDLScheme.aeRelError_def, relVecError_def]; field_simp [hpod_pos.ne']
  have hlast : ‖ι (S.aeApprox u) - ι (S.eval t μ)‖ / ‖ι u‖ ≤
      (1 + S.aeRelError ι u) * S.nnRelError ι u t μ := by
    rw [show ‖ι (S.aeApprox u) - ι (S.eval t μ)‖ / ‖ι u‖ =
      (‖ι (S.aeApprox u)‖ / ‖ι u‖) * S.nnRelError ι u t μ by
        rw [PodDLScheme.nnRelError_def, relVecError_def]; field_simp [hu_pos.ne', hae_pos.ne']]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hu_pos).mpr hae_norm) (relVecError_nonneg _ _)
  linarith [hdiv, hmid, hlast]
end RelError

/-- **Euclidean `L^2` compound relative error bound for POD-DL-ROM**: under
`S.basis.IsOrthonormalCols`, `S.podApprox u ≠ 0`, and `S.aeApprox u ≠ 0`,
`podDLRelError ≤ podRelError + aeRelError + (1 + aeRelError) * nnRelError`. -/
theorem PodDLScheme.podDLRelError_l2_le {N_h N n : ℕ} {P : Type*} (S : PodDLScheme N_h N n P)
    {u : Fin N_h → ℝ} (t : ℝ) (μ : P) (hV : S.basis.IsOrthonormalCols)
    (hpod : S.podApprox u ≠ 0) (hae : S.aeApprox u ≠ 0) :
    S.podDLRelError (euclidEmbed N_h) u t μ ≤
      S.podRelError (euclidEmbed N_h) u + S.aeRelError (euclidEmbed N_h) u +
        (1 + S.aeRelError (euclidEmbed N_h) u) * S.nnRelError (euclidEmbed N_h) u t μ :=
  S.podDLRelError_le_of_norm_podApprox_le (euclidEmbed N_h) t μ
    (norm_toLp_podMatrixProj_le hV u) (fun h ↦ hpod (congrArg WithLp.ofLp h))
    (fun h ↦ hae (congrArg WithLp.ofLp h))

/-- **Lipschitz decoder error propagation** in Euclidean `L^2` under `S.basis.IsOrthonormalCols`. -/
theorem PodDLScheme.norm_toLp_aeApprox_sub_eval_le {N_h N n : ℕ} {P : Type*}
    (S : PodDLScheme N_h N n P) (hV : S.basis.IsOrthonormalCols) {L : ℝ}
    (hLip : ∀ z₁ z₂ : Fin n → ℝ,
      ‖WithLp.toLp 2 (S.ae.decode z₁ - S.ae.decode z₂)‖ ≤ L * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (u : Fin N_h → ℝ) (t : ℝ) (μ : P) :
    ‖WithLp.toLp 2 (S.aeApprox u - S.eval t μ)‖ ≤
      L * ‖WithLp.toLp 2 (S.targetLatent u - S.regressor t μ)‖ := by
  rw [S.aeApprox_eq_decode_targetLatent, S.eval_def, ← podMatrixDecode_sub,
    norm_toLp_podMatrixDecode hV]
  exact hLip (S.targetLatent u) (S.regressor t μ)

end ErrorDecomposition

/-! ### 5. Dimension Decoupling, Monotonicity in `(N, n)`, Subsumption, and Separation -/

section MonotonicityAndSeparation

/-- Spatial `podApprox` is invariant across `(n, ae, regressor)` when `basis` is fixed. -/
theorem PodDLScheme.podApprox_eq_of_basis_eq {N_h N n₁ n₂ : ℕ} {P₁ P₂ : Type*}
    {S₁ : PodDLScheme N_h N n₁ P₁} {S₂ : PodDLScheme N_h N n₂ P₂}
    (hV : S₁.basis = S₂.basis) (u : Fin N_h → ℝ) : S₁.podApprox u = S₂.podApprox u := by
  rw [PodDLScheme.podApprox_def, PodDLScheme.podApprox_def, hV]

/-- Relative spatial POD error `podRelError` is invariant when `basis` is fixed. -/
theorem PodDLScheme.podRelError_eq_of_basis_eq {N_h N n₁ n₂ : ℕ} {P₁ P₂ E : Type*}
    [NormedAddCommGroup E] {S₁ : PodDLScheme N_h N n₁ P₁} {S₂ : PodDLScheme N_h N n₂ P₂}
    (hV : S₁.basis = S₂.basis) (ι : (Fin N_h → ℝ) →+ E) (u : Fin N_h → ℝ) :
    S₁.podRelError ι u = S₂.podRelError ι u := by
  simp only [PodDLScheme.podRelError_def, PodDLScheme.podApprox_eq_of_basis_eq hV]

private lemma isOrthonormalCols_submatrix_castLE {N_h N₁ N₂ : ℕ} {V : Matrix (Fin N_h) (Fin N₂) ℝ}
    (hV : V.IsOrthonormalCols) (h : N₁ ≤ N₂) :
    (V.submatrix id (Fin.castLE h)).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext a b
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, (Fin.castLE_injective h).eq_iff] using
    congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hV) (Fin.castLE h a)) (Fin.castLE h b)

/-- Exact Euclidean `L^2` squared-residual decrease when enlarging a nested orthonormal basis. -/
theorem norm_toLp_sub_podMatrixProj_sq_sub_eq {N_h N₁ N₂ : ℕ} {V : Matrix (Fin N_h) (Fin N₂) ℝ}
    (hV : V.IsOrthonormalCols) (h : N₁ ≤ N₂) (u : Fin N_h → ℝ) :
    ‖WithLp.toLp 2 (u - podMatrixProj (V.submatrix id (Fin.castLE h)) u)‖ ^ 2 -
        ‖WithLp.toLp 2 (u - podMatrixProj V u)‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N₂ ↦ N₁ ≤ j.val), (podMatrixEncode V u j) ^ 2 := by
  let V₁ := V.submatrix id (Fin.castLE h)
  have hV₁ : V₁.IsOrthonormalCols := isOrthonormalCols_submatrix_castLE hV h
  change ‖WithLp.toLp 2 u - WithLp.toLp 2 (podMatrixProj V₁ u)‖ ^ 2 -
    ‖WithLp.toLp 2 u - WithLp.toLp 2 (podMatrixProj V u)‖ ^ 2 = _
  rw [toLp_podMatrixProj_eq_podProject, toLp_podMatrixProj_eq_podProject,
    norm_sub_podProject_sq (orthonormal_toLp_col hV₁),
    norm_sub_podProject_sq (orthonormal_toLp_col hV)]
  simp_rw [inner_toLp_col_eq_podMatrixEncode]
  have hhead : (∑ i : Fin N₁, (podMatrixEncode V₁ u i) ^ 2) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N₂ ↦ j.val < N₁), (podMatrixEncode V u j) ^ 2 :=
    Finset.sum_nbij (fun i : Fin N₁ ↦ Fin.castLE h i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ heq ↦ Fin.castLE_injective h heq)
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hpart : (∑ j : Fin N₂, (podMatrixEncode V u j) ^ 2) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin N₂ ↦ j.val < N₁), (podMatrixEncode V u j) ^ 2) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin N₂ ↦ N₁ ≤ j.val), (podMatrixEncode V u j) ^ 2) := by
    simpa [not_lt] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin N₂ ↦ j.val < N₁) (fun j ↦ (podMatrixEncode V u j) ^ 2)).symm
  rw [hhead, hpart]; ring

/-- **Monotonicity (antitonicity) of Euclidean `L^2` POD projection error in `N`.** -/
theorem norm_toLp_sub_podMatrixProj_le_submatrix {N_h N₁ N₂ : ℕ}
    {V : Matrix (Fin N_h) (Fin N₂) ℝ} (hV : V.IsOrthonormalCols) (h : N₁ ≤ N₂)
    (u : Fin N_h → ℝ) :
    ‖WithLp.toLp 2 (u - podMatrixProj V u)‖ ≤
      ‖WithLp.toLp 2 (u - podMatrixProj (V.submatrix id (Fin.castLE h)) u)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hdiff := norm_toLp_sub_podMatrixProj_sq_sub_eq hV h u
  linarith [Finset.sum_nonneg (s := Finset.univ.filter fun j : Fin N₂ ↦ N₁ ≤ j.val)
    fun j _ ↦ sq_nonneg (podMatrixEncode V u j)]

private lemma podMatrixDecode_zeroPad_eq {N_h N₁ N₂ : ℕ} (V₂ : Matrix (Fin N_h) (Fin N₂) ℝ)
    (hN : N₁ ≤ N₂) (c₁ : Fin N₁ → ℝ) :
    podMatrixDecode V₂ (fun j : Fin N₂ ↦ if hj : j.val < N₁ then c₁ ⟨j.val, hj⟩ else 0) =
      podMatrixDecode (V₂.submatrix id (Fin.castLE hN)) c₁ := by
  rw [podMatrixDecode_eq_sum_smul_col, podMatrixDecode_eq_sum_smul_col, ← Finset.sum_subset
    (s₁ := Finset.univ.filter fun j : Fin N₂ ↦ j.val < N₁) (Finset.subset_univ _)]
  · symm
    refine Finset.sum_nbij (fun i : Fin N₁ ↦ Fin.castLE hN i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ heq ↦ Fin.castLE_injective hN heq)
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun i _ ↦ ?_
    have hi : (Fin.castLE hN i).val < N₁ := i.isLt
    rw [dite_eq_left_of_eq_true (eq_true hi)]; rfl
  · intro j _ hj; simp [show ¬ j.val < N₁ by simpa using hj]

/-- **Subsumption of `n`-mode linear POD (`n ≤ N`) by `linearTruncAutoencoder`.** -/
theorem podMatrixDecode_linearTruncAutoencoder_reconstruct {N_h N n : ℕ}
    (V : Matrix (Fin N_h) (Fin N) ℝ) (hn : n ≤ N) (u : Fin N_h → ℝ) :
    podMatrixDecode V ((linearTruncAutoencoder N n hn).reconstruct (podMatrixEncode V u)) =
      podMatrixProj (V.submatrix id (Fin.castLE hn)) u := by
  rw [Autoencoder.reconstruct_def, linearTruncAutoencoder_def]; dsimp only
  rw [podMatrixDecode_zeroPad_eq V hn (fun i ↦ podMatrixEncode V u (Fin.castLE hn i)),
    ← podMatrixDecode_podMatrixEncode]
  congr 1

section InfimalErrors
variable {N_h M N_μ N_t : ℕ} {P E : Type*} [SeminormedAddCommGroup E] (ι : (Fin N_h → ℝ) →+ E)
/-- Infimal `(N, n)` POD–autoencoder ensemble squared error with respect to `ι`. -/
noncomputable def infPodAEError {N : ℕ} (u : Fin M → Fin N_h → ℝ) (V : Matrix (Fin N_h) (Fin N) ℝ)
    (n : ℕ) : ℝ :=
  sInf (Set.range fun ae : Autoencoder N n ↦
    ∑ m : Fin M, ‖ι (u m - podMatrixDecode V (ae.reconstruct (podMatrixEncode V (u m))))‖ ^ 2)

theorem infPodAEError_def {N : ℕ} (u : Fin M → Fin N_h → ℝ) (V : Matrix (Fin N_h) (Fin N) ℝ)
    (n : ℕ) : infPodAEError ι u V n = sInf (Set.range fun ae : Autoencoder N n ↦
      ∑ m : Fin M,
        ‖ι (u m - podMatrixDecode V (ae.reconstruct (podMatrixEncode V (u m))))‖ ^ 2) := by rfl

/-- Infimal `(N, n)` POD-DL ensemble squared error over all pairs `(ae, regressor)`. -/
noncomputable def infPodDLError {N : ℕ} (t : Fin N_t → ℝ) (μ : Fin N_μ → P)
    (u : Fin N_μ → Fin N_t → Fin N_h → ℝ) (V : Matrix (Fin N_h) (Fin N) ℝ) (n : ℕ) : ℝ :=
  sInf (Set.range fun p : Autoencoder N n × (ℝ → P → (Fin n → ℝ)) ↦
    ∑ k : Fin N_μ, ∑ j : Fin N_t, ‖ι (u k j - (PodDLScheme.mk V p.1 p.2).eval (t j) (μ k))‖ ^ 2)

theorem infPodDLError_def {N : ℕ} (t : Fin N_t → ℝ) (μ : Fin N_μ → P)
    (u : Fin N_μ → Fin N_t → Fin N_h → ℝ) (V : Matrix (Fin N_h) (Fin N) ℝ) (n : ℕ) :
    infPodDLError ι t μ u V n = sInf (Set.range fun p : Autoencoder N n × (ℝ → P → (Fin n → ℝ)) ↦
      ∑ k : Fin N_μ, ∑ j : Fin N_t,
        ‖ι (u k j - (PodDLScheme.mk V p.1 p.2).eval (t j) (μ k))‖ ^ 2) := by rfl

private lemma bddBelow_range_sum_sq {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    BddBelow (Set.range f) := ⟨0, by rintro _ ⟨a, rfl⟩; exact hf a⟩

/-- For `n ≤ N`, `infPodAEError` is bounded above by the `n`-mode linear POD squared error. -/
theorem infPodAEError_le_linearPod {N n : ℕ} (u : Fin M → Fin N_h → ℝ)
    (V : Matrix (Fin N_h) (Fin N) ℝ) (hn : n ≤ N) :
    infPodAEError ι u V n ≤
      ∑ m : Fin M, ‖ι (u m - podMatrixProj (V.submatrix id (Fin.castLE hn)) (u m))‖ ^ 2 := by
  rw [infPodAEError_def]
  refine (csInf_le (bddBelow_range_sum_sq fun _ ↦ by positivity)
    ⟨linearTruncAutoencoder N n hn, rfl⟩).trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [podMatrixDecode_linearTruncAutoencoder_reconstruct]

/-- **Antitonicity of `infPodAEError` in `N`** along nested bases (`N₁ ≤ N₂`). -/
theorem infPodAEError_anti_ambient {N₁ N₂ : ℕ} (u : Fin M → Fin N_h → ℝ)
    (V₂ : Matrix (Fin N_h) (Fin N₂) ℝ) (hN : N₁ ≤ N₂) (n : ℕ) :
    infPodAEError ι u V₂ n ≤ infPodAEError ι u (V₂.submatrix id (Fin.castLE hN)) n := by
  have hne : Nonempty (Autoencoder N₁ n) := ⟨⟨0, 0⟩⟩
  refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨ae₁, rfl⟩
  refine (csInf_le (bddBelow_range_sum_sq fun _ ↦ by positivity)
    ⟨ae₁.liftAmbient N₂ hN, rfl⟩).trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [Autoencoder.reconstruct_def, Autoencoder.reconstruct_def, Autoencoder.liftAmbient_def]
  dsimp only; rw [podMatrixDecode_zeroPad_eq V₂ hN]; rfl

/-- **Antitonicity of `infPodAEError` in latent dimension `n`** (`n₁ ≤ n₂`). -/
theorem infPodAEError_anti_latent {N n₁ n₂ : ℕ} (u : Fin M → Fin N_h → ℝ)
    (V : Matrix (Fin N_h) (Fin N) ℝ) (hn : n₁ ≤ n₂) :
    infPodAEError ι u V n₂ ≤ infPodAEError ι u V n₁ := by
  have hne : Nonempty (Autoencoder N n₁) := ⟨⟨0, 0⟩⟩
  refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨ae₁, rfl⟩
  refine (csInf_le (bddBelow_range_sum_sq fun _ ↦ by positivity)
    ⟨ae₁.liftLatent n₂ hn, rfl⟩).trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [Autoencoder.reconstruct_liftLatent]

/-- **Antitonicity of `infPodDLError` in `N`** along nested bases (`N₁ ≤ N₂`). -/
theorem infPodDLError_anti_ambient {N₁ N₂ : ℕ} (t : Fin N_t → ℝ) (μ : Fin N_μ → P)
    (u : Fin N_μ → Fin N_t → Fin N_h → ℝ) (V₂ : Matrix (Fin N_h) (Fin N₂) ℝ) (hN : N₁ ≤ N₂)
    (n : ℕ) :
    infPodDLError ι t μ u V₂ n ≤ infPodDLError ι t μ u (V₂.submatrix id (Fin.castLE hN)) n := by
  have hne : Nonempty (Autoencoder N₁ n × (ℝ → P → (Fin n → ℝ))) := ⟨(⟨0, 0⟩, 0)⟩
  refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨⟨ae₁, reg⟩, rfl⟩
  refine (csInf_le (bddBelow_range_sum_sq fun _ ↦ by positivity)
    ⟨(ae₁.liftAmbient N₂ hN, reg), rfl⟩).trans_eq
    (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [PodDLScheme.eval_def, PodDLScheme.eval_def, Autoencoder.liftAmbient_def]
  dsimp only; rw [podMatrixDecode_zeroPad_eq V₂ hN]

/-- **Antitonicity of `infPodDLError` in latent dimension `n`** (`n₁ ≤ n₂`). -/
theorem infPodDLError_anti_latent {N n₁ n₂ : ℕ} (t : Fin N_t → ℝ) (μ : Fin N_μ → P)
    (u : Fin N_μ → Fin N_t → Fin N_h → ℝ) (V : Matrix (Fin N_h) (Fin N) ℝ) (hn : n₁ ≤ n₂) :
    infPodDLError ι t μ u V n₂ ≤ infPodDLError ι t μ u V n₁ := by
  have hne : Nonempty (Autoencoder N n₁ × (ℝ → P → (Fin n₁ → ℝ))) := ⟨(⟨0, 0⟩, 0)⟩
  refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨⟨ae₁, reg₁⟩, rfl⟩
  let reg₂ : ℝ → P → (Fin n₂ → ℝ) := fun τ p m ↦
    if hm : m.val < n₁ then reg₁ τ p ⟨m.val, hm⟩ else 0
  refine (csInf_le (bddBelow_range_sum_sq fun _ ↦ by positivity)
    ⟨(ae₁.liftLatent n₂ hn, reg₂), rfl⟩).trans_eq
    (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [PodDLScheme.eval_def, PodDLScheme.eval_def, Autoencoder.liftLatent_def]; dsimp only [reg₂]
  have hres : (fun i : Fin n₁ ↦ if hm : (Fin.castLE hn i).val < n₁ then
      reg₁ (t j) (μ k) ⟨(Fin.castLE hn i).val, hm⟩ else 0) = reg₁ (t j) (μ k) := by
    ext i; simp [i.isLt]
  rw [hres]
end InfimalErrors

open scoped Matrix.Norms.Frobenius in
/-- **Nonlinear manifold separation (`N_h = 2, N = 2, n = 1`)**: along a smooth quadratic curve in
`ℝ^2`, a `PodDLScheme 2 2 1 ℝ` achieves exact zero error everywhere while every `1`-mode linear POD
basis `Z : Matrix (Fin 2) (Fin 1) ℝ` (`Z.IsOrthonormalCols`) incurs Frobenius error `≥ 1 > 0`. -/
theorem exists_podDLScheme_zero_error_lt_linearPod :
    ∃ (uCurve : ℝ → ℝ → Fin 2 → ℝ) (uSnap : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (scheme : PodDLScheme 2 2 1 ℝ),
      let S := snapshotEnsembleMatrix uSnap
      scheme.basis.IsOrthonormalCols ∧ (∀ j : Fin 2, uSnap 0 j = uCurve 0 (j : ℝ)) ∧
      (∀ t μ : ℝ, scheme.eval t μ = uCurve t μ) ∧
      (∀ t μ : ℝ, scheme.aeApprox (uCurve t μ) = uCurve t μ) ∧
      ∀ Z : Matrix (Fin 2) (Fin 1) ℝ, Z.IsOrthonormalCols →
        1 ≤ ‖S - Z * Zᵀ * S‖ ∧ 0 < ‖S - Z * Zᵀ * S‖ := by
  let uCurve : ℝ → ℝ → Fin 2 → ℝ := fun t μ ↦ ![1 - (t + μ) ^ 2, t + μ]
  let uSnap : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ j ↦ uCurve 0 (j : ℝ)
  let ae : Autoencoder 2 1 := ⟨fun c _ ↦ c 1, fun z ↦ ![1 - (z 0) ^ 2, z 0]⟩
  let scheme : PodDLScheme 2 2 1 ℝ := ⟨1, ae, fun t μ _ ↦ t + μ⟩
  refine ⟨uCurve, uSnap, scheme, Matrix.isOrthonormalCols_one, fun _ ↦ rfl,
    fun t μ ↦ by ext i; fin_cases i <;> simp [scheme, ae, uCurve, PodDLScheme.eval_def],
    fun t μ ↦ by ext i; fin_cases i <;>
      simp [scheme, ae, uCurve, PodDLScheme.aeApprox_def, podMatrixEncode_def], fun Z hZ ↦ ?_⟩
  have hm0 : ((snapshotIndexEquiv 1 2).symm 0).2 = 0 := by
    rw [snapshotIndexEquiv_symm_apply]; decide
  have hm1 : ((snapshotIndexEquiv 1 2).symm 1).2 = 1 := by
    rw [snapshotIndexEquiv_symm_apply]; decide
  have hS_eq : snapshotEnsembleMatrix uSnap = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i m; fin_cases m
    · fin_cases i <;>
        simp [snapshotEnsembleMatrix_apply, snapshotEnsemble_def, hm0, uSnap, uCurve]
    · fin_cases i <;>
        simp [snapshotEnsembleMatrix_apply, snapshotEnsemble_def, hm1, uSnap, uCurve]
  let D : Matrix.FullSVD 2 2 := ⟨1, fun _ ↦ 1, 1⟩
  have hD : D.IsFullSVD (snapshotEnsembleMatrix uSnap) := by
    rw [hS_eq, D.isFullSVD_iff 1]
    refine ⟨Submonoid.one_mem _, Submonoid.one_mem _, fun _ ↦ zero_le_one, fun _ _ _ ↦ le_rfl, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.FullSVD.eval_def, Matrix.FullSVD.sigmaMatrix_apply]
  have hle := frobenius_norm_sub_leftSingularBasis_proj_sq_le hD (by decide : 1 ≤ 2) hZ
  rw [frobenius_norm_sub_leftSingularBasis_proj_sq hD 1 (by decide : 1 ≤ 2),
    show Finset.univ.filter (fun idx : Fin (min 2 2) ↦ 1 ≤ idx.val) = {⟨1, by decide⟩} by
      ext idx; fin_cases idx <;> simp] at hle
  simp only [Finset.sum_singleton, D, one_pow] at hle
  have h1le :
      (1 : ℝ) ≤ ‖snapshotEnsembleMatrix uSnap - Z * Zᵀ * snapshotEnsembleMatrix uSnap‖ := by
    nlinarith [norm_nonneg (snapshotEnsembleMatrix uSnap - Z * Zᵀ * snapshotEnsembleMatrix uSnap)]
  exact ⟨h1le, zero_lt_one.trans_le h1le⟩

/-- Concrete non-degenerate two-window `PiecewisePodDLScheme` realized via `PodDLScheme.ofANN`
achieving exact zero error on a piecewise-in-time trajectory over `[0, 2]`. -/
theorem exists_piecewisePodDLScheme_zero_error :
    ∃ (u : ℝ → (Fin 1 → ℝ) → Fin 2 → ℝ) (W : PiecewisePodDLScheme 2 2 2 1 (Fin 1 → ℝ)),
      (∀ j : Fin 2, (W.localScheme j).basis.IsOrthonormalCols) ∧
      (∀ t ∈ ⋃ j : Fin 2, W.interval j, t ∈ W.interval (W.selectInterval t)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 2, ∀ μ : Fin 1 → ℝ, W.eval t μ = u t μ := by
  let eL : NeuralNetwork.AffineLayer 2 1 := ⟨Matrix.of fun _ j ↦ if j = 0 then 1 else 0, 0⟩
  let dec₀ : NeuralNetwork.AffineLayer 1 2 := ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0, 0⟩
  let dec₁ : NeuralNetwork.AffineLayer 1 2 := ⟨Matrix.of fun i _ ↦ if i = 1 then 1 else 0, 0⟩
  let rL : NeuralNetwork.AffineLayer 2 1 := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
  let S₀ : PodDLScheme 2 2 1 (Fin 1 → ℝ) :=
    PodDLScheme.ofANN 1 (.single eL) (.single dec₀) (.single rL) id id id rfl rfl rfl rfl rfl rfl
  let S₁ : PodDLScheme 2 2 1 (Fin 1 → ℝ) :=
    PodDLScheme.ofANN 1 (.single eL) (.single dec₁) (.single rL) id id id rfl rfl rfl rfl rfl rfl
  let u : ℝ → (Fin 1 → ℝ) → Fin 2 → ℝ := fun t μ ↦ if t ≤ 1 then ![t + μ 0, 0] else ![0, t + μ 0]
  let W : PiecewisePodDLScheme 2 2 2 1 (Fin 1 → ℝ) := ⟨fun j ↦ if j = 0 then Set.Icc 0 1 else
    Set.Ioc 1 2, fun t ↦ if t ≤ 1 then 0 else 1, fun j ↦ if j = 0 then S₀ else S₁⟩
  refine ⟨u, W, fun j ↦ by fin_cases j <;> exact Matrix.isOrthonormalCols_one, ?_, ?_⟩
  · intro t ht; rcases Set.mem_iUnion.mp ht with ⟨j, hj⟩; fin_cases j
    · simp only [W, Fin.zero_eta, ↓reduceIte] at hj; simp [W, hj.2, hj.1]
    · simp only [W, Fin.mk_one, one_ne_zero, ↓reduceIte] at hj
      simp [W, not_le.mpr hj.1, hj.1, hj.2]
  · intro t _ μ; by_cases hle : t ≤ 1
    · rw [show W.eval t μ = S₀.eval t μ by simp [PiecewisePodDLScheme.eval_def, W, hle]]; ext i
      change ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ dec₀.eval (rL.eval (Fin.cons t μ))) i = _
      rw [Matrix.one_mulVec]; fin_cases i <;> simp [u, dec₀, rL, hle, Matrix.mulVec, dotProduct]
    · rw [show W.eval t μ = S₁.eval t μ by simp [PiecewisePodDLScheme.eval_def, W, hle]]; ext i
      change ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ dec₁.eval (rL.eval (Fin.cons t μ))) i = _
      rw [Matrix.one_mulVec]; fin_cases i <;> simp [u, dec₁, rL, hle, Matrix.mulVec, dotProduct]

end MonotonicityAndSeparation

end PaperLib.ReducedOrder
