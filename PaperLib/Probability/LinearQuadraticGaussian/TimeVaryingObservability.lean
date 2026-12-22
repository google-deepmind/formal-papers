module

public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.Probability.LinearQuadraticGaussian.Basic

import PaperLib.LinearAlgebra.Matrix.Woodbury
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Time-Varying Observability, Kalman–Riccati Monotonicity, and Bounded Error Covariance

Discrete-time time-varying observability Gramians, Kalman–Riccati Loewner monotonicity and
information-dominance comparisons, finite-window prior-free covariance upper bounds, uniform
Euclidean operator-norm (`Matrix.Norms.L2Operator`) error-covariance boundedness, and an
unbounded-observation sharpness counterexample over arbitrary finite state and observation index
types (valid without nonsingularity assumptions on the state transition matrix $A$ and covering
empty index types cleanly):

1. **Positive-definite Loewner inversion antitonicity and operator-norm bounds**: Loewner
   antitonicity $0 \prec X \preceq Y \implies Y^{-1} \preceq X^{-1}$
   (`Matrix.PosDef.posSemidef_inv_sub_inv`), strict scalar trace-shift domination
   $(\mathrm{tr}(M) + 1) I - M \succ 0$ (`Matrix.PosSemidef.posDef_trace_add_one_smul_one_sub`),
   uniform eigenvalue lower shift (`Matrix.PosDef.exists_pos_posDef_sub_smul_one`), and Euclidean
   operator-norm Loewner monotonicity and inverse bounds
   (`Matrix.PosSemidef.l2_opNorm_le_of_posSemidef_sub`,
   `Matrix.PosDef.l2_opNorm_inv_le_of_posSemidef_sub_smul_one`).
2. **Time-varying $N$-step observability Gramian and uniform complete observability**:
   `Matrix.tvObservabilityGramian` over commutative rings and $\mathbb{R}$ (with constant-channel
   reduction to `Matrix.observabilityGramian`), and `Matrix.IsUniformlyCompletelyObservable` with
   positive-semidefinite shift equivalence and LTI embedding
   `Matrix.IsObservable.isUniformlyCompletelyObservable`.
3. **Projected completion of squares, Kalman–Riccati monotonicity, and orthogonal channels**:
   projected single-step completion of squares
   (`ProbabilityTheory.projected_kalman_completion_of_squares`) and Loewner bound
   (`ProbabilityTheory.posSemidef_projected_kalman_sub`), monotonicity of `kalmanCovarianceStep`
   in state/process covariances, observation-noise covariance, and measurement information
   $H^\top \Omega_\omega^{-1} H$, and orthogonal-channel domination for `predictorKalmanCovTV`
   (`ProbabilityTheory.posSemidef_predictorKalmanCovTV_orthogonal_channel_sub`).
4. **Finite-window $N$-step observability propagator and prior-free Loewner bound**: dual window
   gains `ProbabilityTheory.tvObservabilityGain`, backward propagator
   `ProbabilityTheory.tvObservabilityPropagator` annihilating the window-initial term at $j = 0$
   without inverting $A$, and the telescoping prior-free Loewner upper bound
   `ProbabilityTheory.posSemidef_sum_tvObservability_sub_predictorKalmanCovTV`.
5. **Uniform spectral-norm boundedness and unbounded-observation sharpness**: uniform operator-norm
   boundedness of `predictorKalmanCovTV` under uniform complete observability and bounded
   covariances/observations
   (`ProbabilityTheory.exists_norm_predictorKalmanCovTV_le_of_isUniformlyCompletelyObservable`),
   unconditional boundedness under orthogonal time-varying channels above an observable baseline
   (`ProbabilityTheory.exists_norm_predictorKalmanCovTV_le_of_orthogonal_isObservable`), and a
   $2$-state scalar-observation counterexample proving that omitting $\sup_t \|H_t\| < \infty$
   allows $\|P_t\| \to \infty$ despite uniform complete observability and bounded noise
   (`ProbabilityTheory.isUniformlyCompletelyObservable_unboundedObsCounterexample`,
   `ProbabilityTheory.exists_lt_norm_predictorKalmanCovTV_unboundedObsCounterexample`).

## Main declarations

- `Matrix.PosDef.posSemidef_inv_sub_inv`, `Matrix.PosDef.exists_pos_posDef_sub_smul_one`,
  `Matrix.PosSemidef.posDef_trace_add_one_smul_one_sub`,
  `Matrix.PosDef.posSemidef_inv_sub_inv_trace_add_one_smul_one`,
  `Matrix.PosSemidef.l2_opNorm_le_of_posSemidef_sub`,
  `Matrix.PosDef.l2_opNorm_inv_le_of_posSemidef_sub_smul_one`.
- `Matrix.tvObservabilityGramian`, `Matrix.tvObservabilityGramian_const`,
  `Matrix.IsUniformlyCompletelyObservable`, `Matrix.isUniformlyCompletelyObservable_iff_posSemidef`,
  `Matrix.IsObservable.isUniformlyCompletelyObservable`.
- `ProbabilityTheory.projected_kalman_completion_of_squares`,
  `ProbabilityTheory.posSemidef_projected_kalman_sub`,
  `ProbabilityTheory.posSemidef_kalmanCovarianceStep_sub_of_posSemidef`,
  `ProbabilityTheory.posSemidef_kalmanCovarianceStep_sub_of_obsNoise`,
  `ProbabilityTheory.posSemidef_kalmanMeasUpdateCov_sub_of_info`,
  `ProbabilityTheory.posSemidef_kalmanCovarianceStep_sub_of_info`,
  `ProbabilityTheory.posSemidef_predictorKalmanCovTV_sub_of_info`,
  `ProbabilityTheory.posSemidef_orthogonal_channel_info_sub`,
  `ProbabilityTheory.posSemidef_predictorKalmanCovTV_orthogonal_channel_sub`.
- `ProbabilityTheory.tvObservabilityGain`, `ProbabilityTheory.tvObservabilityPropagator`,
  `ProbabilityTheory.tvObservabilityPropagator_mul_pow_eq`,
  `ProbabilityTheory.tvObservabilityPropagator_zero_of_isUnit`,
  `ProbabilityTheory.posSemidef_sum_tvObservability_sub_predictorKalmanCovTV`.
- `ProbabilityTheory.exists_norm_predictorKalmanCovTV_le_of_isUniformlyCompletelyObservable`,
  `ProbabilityTheory.exists_norm_predictorKalmanCovTV_le_of_orthogonal_isObservable`,
  `ProbabilityTheory.unboundedObsCounterexampleA`,
  `ProbabilityTheory.unboundedObsCounterexampleH`,
  `ProbabilityTheory.isUniformlyCompletelyObservable_unboundedObsCounterexample`,
  `ProbabilityTheory.exists_lt_norm_predictorKalmanCovTV_unboundedObsCounterexample`.

## References

* Yahya Sattar, Sunmook Choi, Yassir Jedra, Maryam Fazel, Sarah Dean, *Sub-optimality of the
  Separation Principle for Quadratic Control from Bilinear Observations*, arXiv:2504.11555
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace

/-! ### Section 1: Loewner inversion antitonicity and Euclidean operator-norm bounds -/

namespace Matrix

section ExistsShift
variable {n : Type*} [Finite n] [DecidableEq n]

/-- Every real symmetric positive-definite matrix strictly dominates a positive scalar multiple of
the identity: $\exists \delta > 0,\; M - \delta I \succ 0$. -/
theorem PosDef.exists_pos_posDef_sub_smul_one {M : Matrix n n ℝ} (hM : M.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ (M - δ • (1 : Matrix n n ℝ)).PosDef := by
  let _ : Fintype n := Fintype.ofFinite n
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, zero_lt_one, PosDef.of_isEmpty _⟩
  · set U : Matrix n n ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
    have hU_mem := hM.isHermitian.eigenvectorUnitary.prop
    have hUUH : U * Uᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU_mem
    have hUHU : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU_mem
    have hU_unit : IsUnit Uᴴ := isUnit_iff_exists.mpr ⟨U, hUHU, hUUH⟩
    let δ : ℝ := (Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues) / 2
    have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues :=
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ hM.eigenvalues_pos i
    have hdiag_pos : ∀ i : n, 0 < hM.isHermitian.eigenvalues i - δ := fun i ↦ by
      have hi := Finset.inf'_le hM.isHermitian.eigenvalues (Finset.mem_univ i)
      dsimp only [δ]; linarith
    have hspec : M = U * diagonal hM.isHermitian.eigenvalues * Uᴴ := by
      have hs := hM.isHermitian.spectral_theorem
      simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
        RCLike.ofReal_real_eq_id, Function.id_comp, U] using hs
    have hsub : M - δ • (1 : Matrix n n ℝ) =
        (Uᴴ)ᴴ * diagonal (fun i ↦ hM.isHermitian.eigenvalues i - δ) * Uᴴ := by
      have hdiag_c : diagonal (fun _ : n ↦ δ) = δ • (1 : Matrix n n ℝ) := by
        ext i j; simp [diagonal_apply, Matrix.one_apply]
      have h1 : δ • (1 : Matrix n n ℝ) = U * diagonal (fun _ ↦ δ) * Uᴴ := by
        rw [hdiag_c, Matrix.mul_smul, Matrix.mul_one, smul_mul, hUUH]
      rw [conjTranspose_conjTranspose, h1]
      conv_lhs => lhs; rw [hspec]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← diagonal_sub]
    refine ⟨δ, half_pos hinf_pos, ?_⟩
    rw [hsub]
    exact (PosDef.diagonal hdiag_pos).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit hU_unit)

end ExistsShift

section LoewnerInverseAndNorm
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Loewner antitonicity of positive-definite matrix inversion**: for $X \succ 0$ and
$Y - X \succeq 0$ in $M_n(\mathbb{R})$, $X^{-1} - Y^{-1}$ is positive semidefinite. -/
theorem PosDef.posSemidef_inv_sub_inv {X Y : Matrix n n ℝ} (hX : X.PosDef)
    (hYX : (Y - X).PosSemidef) : (X⁻¹ - Y⁻¹).PosSemidef := by
  open scoped MatrixOrder in
  set D := Y - X
  have hDnn : 0 ≤ D := hYX.nonneg
  set U := CFC.sqrt D
  have hU_psd : U.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)
  have hUH : Uᴴ = U := hU_psd.isHermitian.eq
  have hUU : U * U = D := by simpa only [sq] using CFC.sq_sqrt D
  have hY : Y = X + Uᴴ * (1 : Matrix n n ℝ) * U := by
    rw [hUH, Matrix.mul_one, hUU]; dsimp only [D]; abel
  have hWood := hX.woodbury_inv_eq_sub (PosDef.one (n := n) (R := ℝ)) U
  have hCap := (hX.woodbury_capacitance_posDef (PosDef.one (n := n) (R := ℝ)) U).inv.posSemidef
  have hDiff : X⁻¹ - Y⁻¹ =
      (U * X⁻¹)ᴴ * ((1 : Matrix n n ℝ)⁻¹ + U * X⁻¹ * Uᴴ)⁻¹ * (U * X⁻¹) := by
    rw [hY, hWood, Matrix.conjTranspose_mul, hX.inv.isHermitian.eq]
    simp only [Matrix.mul_assoc]; abel
  rw [hDiff]
  exact hCap.conjTranspose_mul_mul_same (U * X⁻¹)

/-- For any positive-semidefinite real matrix $M \succeq 0$, $(\mathrm{tr}(M) + 1) I - M$ is
strictly positive definite. -/
theorem PosSemidef.posDef_trace_add_one_smul_one_sub {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    ((M.trace + 1) • (1 : Matrix n n ℝ) - M).PosDef := by
  set U : Matrix n n ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  have hUUH : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hM.isHermitian.eigenvectorUnitary.prop
  have htr : M.trace = ∑ j : n, hM.isHermitian.eigenvalues j := by
    simpa using hM.isHermitian.trace_eq_sum_eigenvalues
  have hle : ∀ i : n, 0 ≤ M.trace - hM.isHermitian.eigenvalues i := fun i ↦ by
    rw [htr, sub_nonneg]
    exact Finset.single_le_sum (fun j _ ↦ hM.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hspec : M = U * diagonal hM.isHermitian.eigenvalues * Uᴴ := by
    have hs := hM.isHermitian.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.id_comp, U] using hs
  have htr_psd : (M.trace • (1 : Matrix n n ℝ) - M).PosSemidef := by
    have hdiag_c : diagonal (fun _ : n ↦ M.trace) = M.trace • (1 : Matrix n n ℝ) := by
      ext i j; simp [diagonal_apply, Matrix.one_apply]
    have h1 : M.trace • (1 : Matrix n n ℝ) = U * diagonal (fun _ ↦ M.trace) * Uᴴ := by
      rw [hdiag_c, Matrix.mul_smul, Matrix.mul_one, smul_mul, hUUH]
    have heq : M.trace • (1 : Matrix n n ℝ) - M =
        U * diagonal (fun i ↦ M.trace - hM.isHermitian.eigenvalues i) * Uᴴ := by
      conv_lhs =>
        lhs; rw [h1]
      conv_lhs =>
        rhs; rw [hspec]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← diagonal_sub]
    rw [heq]
    exact (PosSemidef.diagonal hle).mul_mul_conjTranspose_same U
  rw [show (M.trace + 1) • (1 : Matrix n n ℝ) - M =
      (1 : Matrix n n ℝ) + (M.trace • (1 : Matrix n n ℝ) - M) by rw [add_smul, one_smul]; abel]
  exact (PosDef.one (n := n) (R := ℝ)).add_posSemidef htr_psd

/-- For any positive-definite real matrix $M \succ 0$, $M^{-1}$ dominates
$(\mathrm{tr}(M) + 1)^{-1} I$ in the Loewner order. -/
theorem PosDef.posSemidef_inv_sub_inv_trace_add_one_smul_one {M : Matrix n n ℝ} (hM : M.PosDef) :
    (M⁻¹ - (M.trace + 1)⁻¹ • (1 : Matrix n n ℝ)).PosSemidef := by
  have hc : 0 < M.trace + 1 := by linarith [hM.posSemidef.trace_nonneg]
  have hinv : ((M.trace + 1) • (1 : Matrix n n ℝ))⁻¹ = (M.trace + 1)⁻¹ • (1 : Matrix n n ℝ) := by
    rw [ProbabilityTheory.matrix_inv_smul_real hc.ne', inv_one]
  simpa only [hinv] using
    hM.posSemidef_inv_sub_inv hM.posSemidef.posDef_trace_add_one_smul_one_sub.posSemidef

open scoped Matrix.Norms.L2Operator in
/-- **Loewner monotonicity of the Euclidean operator norm**: if $A \succeq 0$ and $B - A \succeq 0$
in $M_n(\mathbb{R})$, then $\|A\| \le \|B\|$. -/
private theorem PosSemidef.l2_opNorm_le_of_posSemidef_sub {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hBA : (B - A).PosSemidef) : ‖A‖ ≤ ‖B‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim A 0, Subsingleton.elim B 0]
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    let i₀ : n := e ⟨0, Fintype.card_pos⟩
    let v : EuclideanSpace ℝ n := hA.isHermitian.eigenvectorBasis i₀
    have hv_norm : ‖v‖ = 1 := hA.isHermitian.eigenvectorBasis.norm_eq_one i₀
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hsq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
      rw [← hsq, hv_norm, one_pow]
    have heig_norm : hA.isHermitian.eigenvalues i₀ = ‖A‖ := by
      rw [hA.l2_opNorm_eq_eigenvalues₀_zero]; simp [IsHermitian.eigenvalues, i₀, e]
    have hAv : A *ᵥ v.ofLp = ‖A‖ • v.ofLp := by
      simpa only [heig_norm, RCLike.real_smul_eq_coe_smul (K := ℝ), RCLike.ofReal_real_eq_id,
        id_eq] using hA.isHermitian.mulVec_eigenvectorBasis i₀
    have hquadA : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = ‖A‖ := by
      rw [hAv, dotProduct_smul, hv_dot, smul_eq_mul, mul_one]
    have hquad_le : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) ≤ v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) := by
      have hsub : 0 ≤ v.ofLp ⬝ᵥ ((B - A) *ᵥ v.ofLp) := by
        simpa only [star_trivial] using hBA.dotProduct_mulVec_nonneg v.ofLp
      rwa [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hsub
    let TB : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) B
    have hquadB : v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) ≤ ‖B‖ := by
      rw [← Matrix.inner_toEuclideanCLM B v v]
      calc ⟪v, TB v⟫
          ≤ ‖v‖ * ‖TB v‖ := real_inner_le_norm v _
        _ ≤ ‖v‖ * (‖TB‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (TB.le_opNorm v) (norm_nonneg v)
        _ = ‖B‖ := by rw [hv_norm, one_mul, mul_one]; exact Matrix.l2_opNorm_toEuclideanCLM B
    linarith

open scoped Matrix.Norms.L2Operator in
/-- **Euclidean operator-norm bound for uniformly coercive matrices**: if $\delta > 0$ and
$M - \delta I \succeq 0$, then $\|M^{-1}\| \le \delta^{-1}$. -/
theorem PosDef.l2_opNorm_inv_le_of_posSemidef_sub_smul_one {M : Matrix n n ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hM : (M - δ • (1 : Matrix n n ℝ)).PosSemidef) : ‖M⁻¹‖ ≤ δ⁻¹ := by
  have hδ1 : (δ • (1 : Matrix n n ℝ)).PosDef := (PosDef.one (n := n) (R := ℝ)).smul hδ
  have hMpd : M.PosDef := by
    rw [show M = δ • (1 : Matrix n n ℝ) + (M - δ • (1 : Matrix n n ℝ)) by abel]
    exact hδ1.add_posSemidef hM
  calc ‖M⁻¹‖
      ≤ ‖(δ • (1 : Matrix n n ℝ))⁻¹‖ :=
        hMpd.inv.posSemidef.l2_opNorm_le_of_posSemidef_sub (hδ1.posSemidef_inv_sub_inv hM)
    _ = ‖δ⁻¹ • (1 : Matrix n n ℝ)‖ := by
        rw [ProbabilityTheory.matrix_inv_smul_real hδ.ne', inv_one]
    _ ≤ ‖δ⁻¹‖ * ‖(1 : Matrix n n ℝ)‖ := norm_smul_le _ _
    _ ≤ δ⁻¹ * 1 := by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
        exact mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (inv_nonneg.mpr hδ.le)
    _ = δ⁻¹ := mul_one _

end LoewnerInverseAndNorm

/-! ### Section 2: Time-varying $N$-step observability Gramian and uniform complete observability -/

section TVObservabilityGramian
variable {R n p : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype p]

/-- The time-varying $N$-step observability Gramian over window $[\ell, \ell + N)$:
$W_o(A, C, N, \ell) = \sum_{k=0}^{N-1} (C_{\ell + k} A^k)^\top (C_{\ell + k} A^k) \in M_n(R)$. -/
def tvObservabilityGramian (A : Matrix n n R) (C : ℕ → Matrix p n R) (N ℓ : ℕ) : Matrix n n R :=
  ∑ k ∈ Finset.range N, (C (ℓ + k) * A ^ k)ᵀ * (C (ℓ + k) * A ^ k)

/-- Defining sum formula for `Matrix.tvObservabilityGramian`. -/
theorem tvObservabilityGramian_def (A : Matrix n n R) (C : ℕ → Matrix p n R) (N ℓ : ℕ) :
    tvObservabilityGramian A C N ℓ =
      ∑ k ∈ Finset.range N, (C (ℓ + k) * A ^ k)ᵀ * (C (ℓ + k) * A ^ k) := rfl

/-- Expanded transpose-power representation
$W_o(A, C, N, \ell) = \sum_{k=0}^{N-1} (A^k)^\top C_{\ell+k}^\top C_{\ell+k} A^k$. -/
theorem tvObservabilityGramian_eq_sum_transpose_pow_mul (A : Matrix n n R) (C : ℕ → Matrix p n R)
    (N ℓ : ℕ) :
    tvObservabilityGramian A C N ℓ =
      ∑ k ∈ Finset.range N, (A ^ k)ᵀ * (C (ℓ + k))ᵀ * C (ℓ + k) * A ^ k :=
  Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.transpose_mul, ← Matrix.mul_assoc]

@[simp, grind =]
lemma tvObservabilityGramian_zero (A : Matrix n n R) (C : ℕ → Matrix p n R) (ℓ : ℕ) :
    tvObservabilityGramian A C 0 ℓ = 0 := by
  rw [tvObservabilityGramian_def, Finset.range_zero, Finset.sum_empty]

/-- One-step horizon recursion for `Matrix.tvObservabilityGramian`. -/
theorem tvObservabilityGramian_succ (A : Matrix n n R) (C : ℕ → Matrix p n R) (N ℓ : ℕ) :
    tvObservabilityGramian A C (N + 1) ℓ =
      tvObservabilityGramian A C N ℓ + (C (ℓ + N) * A ^ N)ᵀ * (C (ℓ + N) * A ^ N) :=
  Finset.sum_range_succ _ N

@[simp]
lemma tvObservabilityGramian_const (A : Matrix n n R) (C : Matrix p n R) (N ℓ : ℕ) :
    tvObservabilityGramian A (fun _ ↦ C) N ℓ = observabilityGramian A C N := by
  rw [tvObservabilityGramian_def, observabilityGramian_def]

@[simp]
lemma transpose_tvObservabilityGramian (A : Matrix n n R) (C : ℕ → Matrix p n R) (N ℓ : ℕ) :
    (tvObservabilityGramian A C N ℓ)ᵀ = tvObservabilityGramian A C N ℓ := by
  rw [tvObservabilityGramian_def, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Symmetry of the time-varying $N$-step observability Gramian. -/
theorem isSymm_tvObservabilityGramian (A : Matrix n n R) (C : ℕ → Matrix p n R) (N ℓ : ℕ) :
    (tvObservabilityGramian A C N ℓ).IsSymm :=
  transpose_tvObservabilityGramian A C N ℓ

/-- Quadratic-form identity for `Matrix.tvObservabilityGramian` over any commutative ring:
$x \cdot (W_o(A, C, N, \ell) x) = \sum_{k=0}^{N-1} (C_{\ell+k} A^k x) \cdot (C_{\ell+k} A^k x)$. -/
theorem dotProduct_tvObservabilityGramian_mulVec (A : Matrix n n R) (C : ℕ → Matrix p n R)
    (N ℓ : ℕ) (x : n → R) :
    x ⬝ᵥ (tvObservabilityGramian A C N ℓ *ᵥ x) =
      ∑ k ∈ Finset.range N, ((C (ℓ + k) * A ^ k) *ᵥ x) ⬝ᵥ ((C (ℓ + k) * A ^ k) *ᵥ x) := by
  rw [tvObservabilityGramian_def, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← mulVec_mulVec, dotProduct_transpose_mulVec]

end TVObservabilityGramian

section RealTVObservability
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- Over $\mathbb{R}$, the time-varying $N$-step observability Gramian is positive semidefinite. -/
theorem posSemidef_tvObservabilityGramian (A : Matrix n n ℝ) (C : ℕ → Matrix p n ℝ) (N ℓ : ℕ) :
    (tvObservabilityGramian A C N ℓ).PosSemidef := by
  rw [tvObservabilityGramian_def]
  exact posSemidef_sum (Finset.range N) fun k _ ↦ by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (C (ℓ + k) * A ^ k)

/-- Loewner monotonicity of `Matrix.tvObservabilityGramian` in the horizon $N_1 \le N_2$. -/
theorem posSemidef_sub_tvObservabilityGramian_of_le (A : Matrix n n ℝ) (C : ℕ → Matrix p n ℝ)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (ℓ : ℕ) :
    (tvObservabilityGramian A C N₂ ℓ - tvObservabilityGramian A C N₁ ℓ).PosSemidef := by
  induction hN with
  | refl => rw [sub_self]; exact PosSemidef.zero
  | @step k _ ih =>
    have hsucc : (tvObservabilityGramian A C (k + 1) ℓ -
        tvObservabilityGramian A C k ℓ).PosSemidef := by
      rw [tvObservabilityGramian_succ, add_sub_cancel_left]
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_conjTranspose_mul_self (C (ℓ + k) * A ^ k)
    rw [show tvObservabilityGramian A C (k + 1) ℓ - tvObservabilityGramian A C N₁ ℓ =
      (tvObservabilityGramian A C k ℓ - tvObservabilityGramian A C N₁ ℓ) +
        (tvObservabilityGramian A C (k + 1) ℓ - tvObservabilityGramian A C k ℓ) by abel]
    exact ih.add hsucc

/-- **Uniform complete observability** of $(A, C_t)_{t \ge 0}$ at state-dimension horizon $|n|$:
there exists $\delta > 0$ such that $W_o(A, C, |n|, \ell) - \delta I \succ 0$ for all
$\ell \in \mathbb{N}$. -/
def IsUniformlyCompletelyObservable (A : Matrix n n ℝ) (C : ℕ → Matrix p n ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ ℓ : ℕ, (tvObservabilityGramian A C (Fintype.card n) ℓ - δ • (1 : Matrix n n ℝ)).PosDef

/-- Defining proposition for `Matrix.IsUniformlyCompletelyObservable`. -/
theorem isUniformlyCompletelyObservable_def (A : Matrix n n ℝ) (C : ℕ → Matrix p n ℝ) :
    IsUniformlyCompletelyObservable A C =
      (∃ δ : ℝ, 0 < δ ∧ ∀ ℓ : ℕ,
        (tvObservabilityGramian A C (Fintype.card n) ℓ - δ • (1 : Matrix n n ℝ)).PosDef) := rfl

@[simp, grind =]
lemma isUniformlyCompletelyObservable_iff {A : Matrix n n ℝ} {C : ℕ → Matrix p n ℝ} :
    IsUniformlyCompletelyObservable A C ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ : ℕ,
        (tvObservabilityGramian A C (Fintype.card n) ℓ - δ • (1 : Matrix n n ℝ)).PosDef := Iff.rfl

/-- Equivalence between strict and non-strict scalar Loewner lower bounds in
`Matrix.IsUniformlyCompletelyObservable`. -/
theorem isUniformlyCompletelyObservable_iff_posSemidef {A : Matrix n n ℝ}
    {C : ℕ → Matrix p n ℝ} :
    IsUniformlyCompletelyObservable A C ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ : ℕ,
        (tvObservabilityGramian A C (Fintype.card n) ℓ - δ • (1 : Matrix n n ℝ)).PosSemidef := by
  rw [isUniformlyCompletelyObservable_iff]
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun ℓ ↦ (h ℓ).posSemidef⟩, fun ⟨δ, hδ, h⟩ ↦ ?_⟩
  refine ⟨δ / 2, half_pos hδ, fun ℓ ↦ ?_⟩
  have h1 : δ • (1 : Matrix n n ℝ) = (δ / 2) • (1 : Matrix n n ℝ) +
      (δ / 2) • (1 : Matrix n n ℝ) := by rw [← add_smul, add_halves]
  rw [show tvObservabilityGramian A C (Fintype.card n) ℓ - (δ / 2) • (1 : Matrix n n ℝ) =
    (δ / 2) • (1 : Matrix n n ℝ) +
      (tvObservabilityGramian A C (Fintype.card n) ℓ - δ • (1 : Matrix n n ℝ)) by rw [h1]; abel]
  exact ((PosDef.one (n := n) (R := ℝ)).smul (half_pos hδ)).add_posSemidef (h ℓ)

/-- Every LTI observable pair $(A, C)$ induces a uniformly completely observable constant pair
$(A, t \mapsto C)$. -/
theorem IsObservable.isUniformlyCompletelyObservable {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (h : IsObservable A C) : IsUniformlyCompletelyObservable A (fun _ ↦ C) := by
  obtain ⟨δ, hδ, hM⟩ :=
    (isObservable_iff_posDef_observabilityGramian_card.mp h).exists_pos_posDef_sub_smul_one
  exact ⟨δ, hδ, fun ℓ ↦ by simpa only [tvObservabilityGramian_const] using hM⟩

end RealTVObservability

end Matrix

/-! ### Section 3: Projected completion of squares, Riccati monotonicity, and orthogonal channels -/

namespace ProbabilityTheory

/-- **Orthogonal-channel Fisher-information lower bound**: if $H = H_0 + B$ with $H_0^\top B = 0$
and $\Omega_\omega \succ 0$, then for $c = \mathrm{tr}(\Omega_\omega) + 1 > 0$,
$H^\top \Omega_\omega^{-1} H - c^{-1} (H_0^\top H_0) \succeq 0$. -/
theorem posSemidef_orthogonal_channel_info_sub {nx ny : Type*} [Fintype ny]
    [DecidableEq ny] {H H₀ B : Matrix ny nx ℝ}
    {Ωω : Matrix ny ny ℝ} (hH : H = H₀ + B) (horth : H₀ᵀ * B = 0) (hΩω : Ωω.PosDef) :
    (Hᵀ * Ωω⁻¹ * H - (Ωω.trace + 1)⁻¹ • (H₀ᵀ * H₀)).PosSemidef := by
  set c : ℝ := Ωω.trace + 1
  have hc : 0 < c := by linarith [hΩω.posSemidef.trace_nonneg]
  have hinv := hΩω.posSemidef_inv_sub_inv_trace_add_one_smul_one
  have hstep1 : (Hᵀ * Ωω⁻¹ * H - c⁻¹ • (Hᵀ * H)).PosSemidef := by
    have heq : Hᵀ * Ωω⁻¹ * H - c⁻¹ • (Hᵀ * H) =
        Hᴴ * (Ωω⁻¹ - c⁻¹ • (1 : Matrix ny ny ℝ)) * H := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [heq]; exact hinv.conjTranspose_mul_mul_same H
  have horthT : Bᵀ * H₀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose horth
  have hBTB : (Bᵀ * B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  have hstep2 : (c⁻¹ • (Hᵀ * H) - c⁻¹ • (H₀ᵀ * H₀)).PosSemidef := by
    rw [← smul_sub, hH, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      horth, horthT, add_zero, zero_add, add_sub_cancel_left]
    exact hBTB.smul (inv_nonneg.mpr hc.le)
  rw [show Hᵀ * Ωω⁻¹ * H - c⁻¹ • (H₀ᵀ * H₀) =
    (Hᵀ * Ωω⁻¹ * H - c⁻¹ • (Hᵀ * H)) + (c⁻¹ • (Hᵀ * H) - c⁻¹ • (H₀ᵀ * H₀)) by abel]
  exact hstep1.add hstep2

section ProjectedCompletionAndMonotonicity
variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq ny]

/-- **Projected single-step Kalman completion-of-squares identity**: for any projection matrix
$\Psi \in \mathbb{R}^{r \times n_x}$, symmetric $P, \Omega_\omega$ with invertible innovation
covariance $S = H P H^\top + \Omega_\omega$, and candidate gain $G \in \mathbb{R}^{r \times n_y}$,
$(\Psi A - G H) P (\Psi A - G H)^\top + \Psi \Omega_\xi \Psi^\top + G \Omega_\omega G^\top =
\Psi\,\mathcal{K}(P)\,\Psi^\top +
(G - \Psi K_{\mathrm{pred}}) S (G - \Psi K_{\mathrm{pred}})^\top$. -/
theorem projected_kalman_completion_of_squares {r : Type*}
    (Ψ : Matrix r nx ℝ) (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ) (Ωξ : Matrix nx nx ℝ)
    {Ωω : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hP : P.IsSymm) (hΩω : Ωω.IsSymm) (hS : IsUnit (kalmanInnovCov H Ωω P))
    (G : Matrix r ny ℝ) :
    (Ψ * A - G * H) * P * (Ψ * A - G * H)ᵀ + Ψ * Ωξ * Ψᵀ + G * Ωω * Gᵀ =
      Ψ * kalmanCovarianceStep A H Ωξ Ωω P * Ψᵀ +
        (G - Ψ * predictorKalmanGain A H Ωω P) * kalmanInnovCov H Ωω P *
          (G - Ψ * predictorKalmanGain A H Ωω P)ᵀ := by
  set S := kalmanInnovCov H Ωω P
  set Kstar := predictorKalmanGain A H Ωω P
  have hKS : Kstar * S = A * P * Hᵀ := predictorKalmanGain_mul_kalmanInnovCov A H hS
  have hSKT : S * Kstarᵀ = H * P * Aᵀ :=
    kalmanInnovCov_mul_transpose_predictorKalmanGain A H hP hΩω hS
  have hStep : kalmanCovarianceStep A H Ωξ Ωω P = A * P * Aᵀ + Ωξ - Kstar * (S * Kstarᵀ) := by
    have hKHP : Kstar * H * P * Aᵀ = Kstar * (S * Kstarᵀ) := by
      rw [hSKT]; simp only [Matrix.mul_assoc]
    rw [kalmanCovarianceStep_eq_sub_predictorKalmanGain]; dsimp only [Kstar]; rw [hKHP]
  have hLHS : (Ψ * A - G * H) * P * (Ψ * A - G * H)ᵀ + Ψ * Ωξ * Ψᵀ + G * Ωω * Gᵀ =
      Ψ * (A * (P * (Aᵀ * Ψᵀ))) + Ψ * (Ωξ * Ψᵀ) -
        G * (S * (Kstarᵀ * Ψᵀ)) - Ψ * (Kstar * (S * Gᵀ)) + G * (S * Gᵀ) := by
    have hGSG : G * (S * Gᵀ) = G * (H * (P * (Hᵀ * Gᵀ))) + G * (Ωω * Gᵀ) := by
      dsimp only [S]; rw [kalmanInnovCov_def, Matrix.add_mul, Matrix.mul_add]
      simp only [Matrix.mul_assoc]
    have hKstarSG : Kstar * (S * Gᵀ) = A * (P * (Hᵀ * Gᵀ)) := by
      rw [← Matrix.mul_assoc Kstar S Gᵀ, hKS]; simp only [Matrix.mul_assoc]
    have hSKstarΨ : S * (Kstarᵀ * Ψᵀ) = H * (P * (Aᵀ * Ψᵀ)) := by
      rw [← Matrix.mul_assoc S Kstarᵀ Ψᵀ, hSKT]; simp only [Matrix.mul_assoc]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hSKstarΨ, hKstarSG, hGSG]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hRHS : Ψ * kalmanCovarianceStep A H Ωξ Ωω P * Ψᵀ +
      (G - Ψ * Kstar) * S * (G - Ψ * Kstar)ᵀ =
      Ψ * (A * (P * (Aᵀ * Ψᵀ))) + Ψ * (Ωξ * Ψᵀ) -
        G * (S * (Kstarᵀ * Ψᵀ)) - Ψ * (Kstar * (S * Gᵀ)) + G * (S * Gᵀ) := by
    rw [hStep, Matrix.transpose_sub, Matrix.transpose_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  exact hLHS.trans hRHS.symm

/-- **Projected single-step Kalman Loewner optimality**: for $P \succeq 0$ and $\Omega_\omega \succ
0$, $\Psi\,\mathcal{K}(P)\,\Psi^\top$ is dominated in the Loewner order by
$(\Psi A - G H) P (\Psi A - G H)^\top + \Psi \Omega_\xi \Psi^\top + G \Omega_\omega G^\top$. -/
theorem posSemidef_projected_kalman_sub {r : Type*}
    (Ψ : Matrix r nx ℝ) (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ) (Ωξ : Matrix nx nx ℝ)
    {Ωω : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hΩω : Ωω.PosDef) (G : Matrix r ny ℝ) :
    ((Ψ * A - G * H) * P * (Ψ * A - G * H)ᵀ + Ψ * Ωξ * Ψᵀ + G * Ωω * Gᵀ -
      Ψ * kalmanCovarianceStep A H Ωξ Ωω P * Ψᵀ).PosSemidef := by
  rw [projected_kalman_completion_of_squares Ψ A H Ωξ hP.isHermitian.isSymm
      hΩω.isHermitian.isSymm (isUnit_kalmanInnovCov H hP hΩω) G, add_sub_cancel_left]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_kalmanInnovCov H hP hΩω).posSemidef.mul_mul_conjTranspose_same
      (G - Ψ * predictorKalmanGain A H Ωω P)

/-- **State and process-noise covariance monotonicity** of `kalmanCovarianceStep`: if
$0 \preceq P_1 \preceq P_2$, $\Omega_{\xi,1} \preceq \Omega_{\xi,2}$, and $\Omega_\omega \succ 0$,
then $\mathcal{K}_{A, H, \Omega_{\xi,1}, \Omega_\omega}(P_1) \preceq
\mathcal{K}_{A, H, \Omega_{\xi,2}, \Omega_\omega}(P_2)$. -/
theorem posSemidef_kalmanCovarianceStep_sub_of_posSemidef (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ)
    {Ωξ₁ Ωξ₂ : Matrix nx nx ℝ} {Ωω : Matrix ny ny ℝ} {P₁ P₂ : Matrix nx nx ℝ}
    (hP₁ : P₁.PosSemidef) (hP : (P₂ - P₁).PosSemidef) (hΩξ : (Ωξ₂ - Ωξ₁).PosSemidef)
    (hΩω : Ωω.PosDef) :
    (kalmanCovarianceStep A H Ωξ₂ Ωω P₂ - kalmanCovarianceStep A H Ωξ₁ Ωω P₁).PosSemidef := by
  set K₂ := predictorKalmanGain A H Ωω P₂
  have hP₂ : P₂.PosSemidef := by simpa only [sub_add_cancel] using hP.add hP₁
  have hEq₂ : kalmanCovarianceStep A H Ωξ₂ Ωω P₂ =
      predictorKalmanCandidateStep A H Ωξ₂ Ωω P₂ K₂ := by
    rw [predictorKalmanCandidateStep_eq_kalmanCovarianceStep_add A H Ωξ₂
      hP₂.isHermitian.isSymm hΩω.isHermitian.isSymm (isUnit_kalmanInnovCov H hP₂ hΩω) K₂,
      sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hP_conj : ((A - K₂ * H) * (P₂ - P₁) * (A - K₂ * H)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.mul_mul_conjTranspose_same (A - K₂ * H)
  have hCandPSD : (predictorKalmanCandidateStep A H Ωξ₂ Ωω P₂ K₂ -
      predictorKalmanCandidateStep A H Ωξ₁ Ωω P₁ K₂).PosSemidef := by
    rw [show predictorKalmanCandidateStep A H Ωξ₂ Ωω P₂ K₂ -
        predictorKalmanCandidateStep A H Ωξ₁ Ωω P₁ K₂ =
        (A - K₂ * H) * (P₂ - P₁) * (A - K₂ * H)ᵀ + (Ωξ₂ - Ωξ₁) by
      simp only [predictorKalmanCandidateStep_def, Matrix.mul_sub, Matrix.sub_mul]; abel]
    exact hP_conj.add hΩξ
  rw [hEq₂, show predictorKalmanCandidateStep A H Ωξ₂ Ωω P₂ K₂ -
      kalmanCovarianceStep A H Ωξ₁ Ωω P₁ =
      (predictorKalmanCandidateStep A H Ωξ₂ Ωω P₂ K₂ -
        predictorKalmanCandidateStep A H Ωξ₁ Ωω P₁ K₂) +
      (predictorKalmanCandidateStep A H Ωξ₁ Ωω P₁ K₂ -
        kalmanCovarianceStep A H Ωξ₁ Ωω P₁) by abel]
  exact hCandPSD.add (posSemidef_predictorKalmanCandidateStep_sub A H Ωξ₁ hP₁ hΩω K₂)

/-- **Observation-noise monotonicity** of `kalmanCovarianceStep`: if $P \succeq 0$ and
$0 \prec \Omega_{\omega,1} \preceq \Omega_{\omega,2}$, then
$\mathcal{K}_{A, H, \Omega_\xi, \Omega_{\omega,1}}(P) \preceq
\mathcal{K}_{A, H, \Omega_\xi, \Omega_{\omega,2}}(P)$. -/
theorem posSemidef_kalmanCovarianceStep_sub_of_obsNoise (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ)
    (Ωξ : Matrix nx nx ℝ) {Ωω₁ Ωω₂ : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hΩω₁ : Ωω₁.PosDef) (hΩω : (Ωω₂ - Ωω₁).PosSemidef) :
    (kalmanCovarianceStep A H Ωξ Ωω₂ P - kalmanCovarianceStep A H Ωξ Ωω₁ P).PosSemidef := by
  set K₂ := predictorKalmanGain A H Ωω₂ P
  have hΩω₂ : Ωω₂.PosDef := by simpa only [add_sub_cancel] using hΩω₁.add_posSemidef hΩω
  have hEq₂ : kalmanCovarianceStep A H Ωξ Ωω₂ P =
      predictorKalmanCandidateStep A H Ωξ Ωω₂ P K₂ := by
    rw [predictorKalmanCandidateStep_eq_kalmanCovarianceStep_add A H Ωξ
      hP.isHermitian.isSymm hΩω₂.isHermitian.isSymm (isUnit_kalmanInnovCov H hP hΩω₂) K₂,
      sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hCandPSD : (predictorKalmanCandidateStep A H Ωξ Ωω₂ P K₂ -
      predictorKalmanCandidateStep A H Ωξ Ωω₁ P K₂).PosSemidef := by
    rw [show predictorKalmanCandidateStep A H Ωξ Ωω₂ P K₂ -
        predictorKalmanCandidateStep A H Ωξ Ωω₁ P K₂ = K₂ * (Ωω₂ - Ωω₁) * K₂ᵀ by
      simp only [predictorKalmanCandidateStep_def, Matrix.mul_sub, Matrix.sub_mul]; abel]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΩω.mul_mul_conjTranspose_same K₂
  rw [hEq₂, show predictorKalmanCandidateStep A H Ωξ Ωω₂ P K₂ -
      kalmanCovarianceStep A H Ωξ Ωω₁ P =
      (predictorKalmanCandidateStep A H Ωξ Ωω₂ P K₂ -
        predictorKalmanCandidateStep A H Ωξ Ωω₁ P K₂) +
      (predictorKalmanCandidateStep A H Ωξ Ωω₁ P K₂ -
        kalmanCovarianceStep A H Ωξ Ωω₁ P) by abel]
  exact hCandPSD.add (posSemidef_predictorKalmanCandidateStep_sub A H Ωξ hP hΩω₁ K₂)

end ProjectedCompletionAndMonotonicity

section InformationDominance
variable {nx ny₁ ny₂ : Type*} [Fintype nx] [Fintype ny₁] [Fintype ny₂]
  [DecidableEq ny₁] [DecidableEq ny₂]

open scoped MatrixOrder in
private lemma kalmanMeasUpdateCov_eq_sqrt_mul_inv {nz : Type*} [DecidableEq nx]
    [Fintype nz] [DecidableEq nz] (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    kalmanMeasUpdateCov H R P =
      CFC.sqrt P * ((1 : Matrix nx nx ℝ) + CFC.sqrt P * (Hᵀ * R⁻¹ * H) * CFC.sqrt P)⁻¹ *
        CFC.sqrt P := by
  set V := CFC.sqrt P
  have hPnn : 0 ≤ P := hP.nonneg
  have hV_psd : V.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hVT : Vᵀ = V := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hV_psd.isHermitian.eq
  have hVV : V * V = P := by simpa only [sq] using CFC.sq_sqrt P
  have h1 := kalmanMeasUpdateCov_eq_inv_precision (H * V)
    (Matrix.PosDef.one (n := nx) (R := ℝ)) hR
  rw [show (1 : Matrix nx nx ℝ)⁻¹ + (H * V)ᵀ * R⁻¹ * (H * V) =
      (1 : Matrix nx nx ℝ) + V * (Hᵀ * R⁻¹ * H) * V by
    rw [inv_one, Matrix.transpose_mul, hVT]; simp only [Matrix.mul_assoc]] at h1
  rw [← h1, kalmanMeasUpdateCov_eq_sub, kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def,
    kalmanFilterGain_def]
  have hHV : (H * V)ᵀ = V * Hᵀ := by rw [Matrix.transpose_mul, hVT]
  have hS : (H * V) * (1 : Matrix nx nx ℝ) * (H * V)ᵀ = H * P * Hᵀ := by
    rw [Matrix.mul_one, hHV]
    calc (H * V) * (V * Hᵀ) = H * (V * V) * Hᵀ := by simp only [Matrix.mul_assoc]
      _ = H * P * Hᵀ := by rw [hVV]
  rw [hS, hHV]
  calc P - P * Hᵀ * (H * P * Hᵀ + R)⁻¹ * H * P
      = V * V - (V * V) * Hᵀ * (H * P * Hᵀ + R)⁻¹ * H * (V * V) := by rw [← hVV]
    _ = V * ((1 : Matrix nx nx ℝ) - (1 : Matrix nx nx ℝ) * (V * Hᵀ) *
          (H * P * Hᵀ + R)⁻¹ * (H * V) * (1 : Matrix nx nx ℝ)) * V := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc]

/-- **Posterior measurement-update information-dominance comparison**: for $P \succeq 0$ (singular
or nonsingular), $\Omega_{\omega,1}, \Omega_{\omega,2} \succ 0$, and
$H_2^\top \Omega_{\omega,2}^{-1} H_2 \preceq H_1^\top \Omega_{\omega,1}^{-1} H_1$,
$\mathcal{U}(H_1, \Omega_{\omega,1}, P) \preceq \mathcal{U}(H_2, \Omega_{\omega,2}, P)$. -/
theorem posSemidef_kalmanMeasUpdateCov_sub_of_info [DecidableEq nx]
    (H₁ : Matrix ny₁ nx ℝ) (H₂ : Matrix ny₂ nx ℝ)
    {Ωω₁ : Matrix ny₁ ny₁ ℝ} {Ωω₂ : Matrix ny₂ ny₂ ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hΩω₁ : Ωω₁.PosDef) (hΩω₂ : Ωω₂.PosDef)
    (hInfo : (H₁ᵀ * Ωω₁⁻¹ * H₁ - H₂ᵀ * Ωω₂⁻¹ * H₂).PosSemidef) :
    (kalmanMeasUpdateCov H₂ Ωω₂ P - kalmanMeasUpdateCov H₁ Ωω₁ P).PosSemidef := by
  open scoped MatrixOrder in
  rw [kalmanMeasUpdateCov_eq_sqrt_mul_inv H₂ hP hΩω₂,
    kalmanMeasUpdateCov_eq_sqrt_mul_inv H₁ hP hΩω₁]
  set V := CFC.sqrt P
  have hVH : Vᴴ = V := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
  set M₁ := (1 : Matrix nx nx ℝ) + V * (H₁ᵀ * Ωω₁⁻¹ * H₁) * V
  set M₂ := (1 : Matrix nx nx ℝ) + V * (H₂ᵀ * Ωω₂⁻¹ * H₂) * V
  have hM₂_pd : M₂.PosDef := by
    have hpsd : (H₂ᵀ * Ωω₂⁻¹ * H₂).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hΩω₂.inv.posSemidef.conjTranspose_mul_mul_same H₂
    exact (Matrix.PosDef.one (n := nx) (R := ℝ)).add_posSemidef
      (by simpa only [hVH] using hpsd.mul_mul_conjTranspose_same V)
  have hM_diff : (M₁ - M₂).PosSemidef := by
    rw [show M₁ - M₂ = V * (H₁ᵀ * Ωω₁⁻¹ * H₁ - H₂ᵀ * Ωω₂⁻¹ * H₂) * Vᴴ by
      rw [hVH]; dsimp only [M₁, M₂]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel]
    exact hInfo.mul_mul_conjTranspose_same V
  rw [show V * M₂⁻¹ * V - V * M₁⁻¹ * V = V * (M₂⁻¹ - M₁⁻¹) * Vᴴ by
    rw [hVH, Matrix.mul_sub, Matrix.sub_mul]]
  exact (hM₂_pd.posSemidef_inv_sub_inv hM_diff).mul_mul_conjTranspose_same V

/-- **Information-dominance comparison** of `kalmanCovarianceStep`: if $0 \preceq P_1 \preceq P_2$,
$\Omega_{\xi,1} \preceq \Omega_{\xi,2}$, $\Omega_{\omega,1}, \Omega_{\omega,2} \succ 0$, and
$H_2^\top \Omega_{\omega,2}^{-1} H_2 \preceq H_1^\top \Omega_{\omega,1}^{-1} H_1$, then
$\mathcal{K}_{A, H_1, \Omega_{\xi,1}, \Omega_{\omega,1}}(P_1) \preceq
\mathcal{K}_{A, H_2, \Omega_{\xi,2}, \Omega_{\omega,2}}(P_2)$. -/
theorem posSemidef_kalmanCovarianceStep_sub_of_info
    (A : Matrix nx nx ℝ) (H₁ : Matrix ny₁ nx ℝ) (H₂ : Matrix ny₂ nx ℝ)
    {Ωξ₁ Ωξ₂ : Matrix nx nx ℝ} {Ωω₁ : Matrix ny₁ ny₁ ℝ} {Ωω₂ : Matrix ny₂ ny₂ ℝ}
    {P₁ P₂ : Matrix nx nx ℝ}
    (hP₁ : P₁.PosSemidef) (hP : (P₂ - P₁).PosSemidef) (hΩξ : (Ωξ₂ - Ωξ₁).PosSemidef)
    (hΩω₁ : Ωω₁.PosDef) (hΩω₂ : Ωω₂.PosDef)
    (hInfo : (H₁ᵀ * Ωω₁⁻¹ * H₁ - H₂ᵀ * Ωω₂⁻¹ * H₂).PosSemidef) :
    (kalmanCovarianceStep A H₂ Ωξ₂ Ωω₂ P₂ -
      kalmanCovarianceStep A H₁ Ωξ₁ Ωω₁ P₁).PosSemidef := by
  classical
  have hStep₂ := posSemidef_kalmanCovarianceStep_sub_of_posSemidef A H₂ hP₁ hP hΩξ hΩω₂
  have hStep₁ : (kalmanCovarianceStep A H₂ Ωξ₁ Ωω₂ P₁ -
      kalmanCovarianceStep A H₁ Ωξ₁ Ωω₁ P₁).PosSemidef := by
    rw [kalmanCovarianceStep_eq_mul_measUpdateCov, kalmanCovarianceStep_eq_mul_measUpdateCov,
      show (A * kalmanMeasUpdateCov H₂ Ωω₂ P₁ * Aᵀ + Ωξ₁) -
          (A * kalmanMeasUpdateCov H₁ Ωω₁ P₁ * Aᵀ + Ωξ₁) =
          A * (kalmanMeasUpdateCov H₂ Ωω₂ P₁ - kalmanMeasUpdateCov H₁ Ωω₁ P₁) * Aᴴ by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]; abel]
    exact (posSemidef_kalmanMeasUpdateCov_sub_of_info H₁ H₂ hP₁ hΩω₁ hΩω₂
      hInfo).mul_mul_conjTranspose_same A
  rw [show kalmanCovarianceStep A H₂ Ωξ₂ Ωω₂ P₂ - kalmanCovarianceStep A H₁ Ωξ₁ Ωω₁ P₁ =
    (kalmanCovarianceStep A H₂ Ωξ₂ Ωω₂ P₂ - kalmanCovarianceStep A H₂ Ωξ₁ Ωω₂ P₁) +
      (kalmanCovarianceStep A H₂ Ωξ₁ Ωω₂ P₁ - kalmanCovarianceStep A H₁ Ωξ₁ Ωω₁ P₁) by abel]
  exact hStep₂.add hStep₁

/-- **Trajectory-level information-dominance comparison** for `predictorKalmanCovTV`. -/
theorem posSemidef_predictorKalmanCovTV_sub_of_info
    (A : ℕ → Matrix nx nx ℝ) (H₁ : ℕ → Matrix ny₁ nx ℝ) (H₂ : ℕ → Matrix ny₂ nx ℝ)
    {Ωξ₁ Ωξ₂ : ℕ → Matrix nx nx ℝ} {Ωω₁ : ℕ → Matrix ny₁ ny₁ ℝ} {Ωω₂ : ℕ → Matrix ny₂ ny₂ ℝ}
    {P₀₁ P₀₂ : Matrix nx nx ℝ}
    (hP₀₁ : P₀₁.PosSemidef) (hP₀ : (P₀₂ - P₀₁).PosSemidef)
    (hΩξ₁ : ∀ t, (Ωξ₁ t).PosSemidef) (hΩξ : ∀ t, (Ωξ₂ t - Ωξ₁ t).PosSemidef)
    (hΩω₁ : ∀ t, (Ωω₁ t).PosDef) (hΩω₂ : ∀ t, (Ωω₂ t).PosDef)
    (hInfo : ∀ t, ((H₁ t)ᵀ * (Ωω₁ t)⁻¹ * (H₁ t) - (H₂ t)ᵀ * (Ωω₂ t)⁻¹ * (H₂ t)).PosSemidef)
    (t : ℕ) :
    (predictorKalmanCovTV A H₂ Ωξ₂ Ωω₂ P₀₂ t -
      predictorKalmanCovTV A H₁ Ωξ₁ Ωω₁ P₀₁ t).PosSemidef := by
  induction t with
  | zero => simpa only [predictorKalmanCovTV_zero] using hP₀
  | succ t ih =>
    rw [predictorKalmanCovTV_succ, predictorKalmanCovTV_succ]
    exact posSemidef_kalmanCovarianceStep_sub_of_info (A t) (H₁ t) (H₂ t)
      (posSemidef_predictorKalmanCovTV A H₁ hP₀₁ hΩξ₁ hΩω₁ t) ih (hΩξ t) (hΩω₁ t) (hΩω₂ t)
      (hInfo t)

end InformationDominance

section OrthogonalChannelTrajectory
variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq ny]

/-- **Orthogonal-channel Loewner domination corollary** for `predictorKalmanCovTV`: if
$H_t = H_0 + B_t$ with $H_0^\top B_t = 0$ for all $t \in \mathbb{N}$, $P_0 \succeq 0$,
$\Omega_\xi \succeq 0$, and $\Omega_\omega \succ 0$, then for $c = \mathrm{tr}(\Omega_\omega) + 1$,
every iterate of $(A, H_t, \Omega_\xi, \Omega_\omega)$ is Loewner-dominated by the LTI covariance
trajectory of $(A, H_0, \Omega_\xi, c I)$. -/
theorem posSemidef_predictorKalmanCovTV_orthogonal_channel_sub
    (A : Matrix nx nx ℝ) (H₀ : Matrix ny nx ℝ) (H B : ℕ → Matrix ny nx ℝ)
    {Ωξ : Matrix nx nx ℝ} {Ωω : Matrix ny ny ℝ} {P₀ : Matrix nx nx ℝ}
    (hH : ∀ t : ℕ, H t = H₀ + B t) (horth : ∀ t : ℕ, H₀ᵀ * B t = 0)
    (hP₀ : P₀.PosSemidef) (hΩξ : Ωξ.PosSemidef) (hΩω : Ωω.PosDef) (t : ℕ) :
    (predictorKalmanCovTV (fun _ ↦ A) (fun _ ↦ H₀) (fun _ ↦ Ωξ)
        (fun _ ↦ (Ωω.trace + 1) • (1 : Matrix ny ny ℝ)) P₀ t -
      predictorKalmanCovTV (fun _ ↦ A) H (fun _ ↦ Ωξ) (fun _ ↦ Ωω) P₀ t).PosSemidef := by
  have hc : 0 < Ωω.trace + 1 := by linarith [hΩω.posSemidef.trace_nonneg]
  have hc_pd : ((Ωω.trace + 1) • (1 : Matrix ny ny ℝ)).PosDef :=
    (Matrix.PosDef.one (n := ny) (R := ℝ)).smul hc
  refine posSemidef_predictorKalmanCovTV_sub_of_info (fun _ ↦ A) H (fun _ ↦ H₀)
    hP₀ (by rw [sub_self]; exact Matrix.PosSemidef.zero)
    (fun _ ↦ hΩξ) (fun _ ↦ by rw [sub_self]; exact Matrix.PosSemidef.zero)
    (fun _ ↦ hΩω) (fun _ ↦ hc_pd) (fun s ↦ ?_) t
  rw [matrix_inv_smul_real hc.ne', inv_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  exact posSemidef_orthogonal_channel_info_sub (hH s) (horth s) hΩω

end OrthogonalChannelTrajectory

/-! ### Section 4: Finite-window $N$-step observability propagator and prior-free Loewner bound -/

section FiniteWindowObservabilityBound
variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny]

/-- Dual window gain $G_j = A^N W_o(A, H, N, \ell)^{-1} (H_{\ell + j} A^j)^\top$ associated with
the $N$-step observability window $[\ell, \ell + N)$. -/
noncomputable def tvObservabilityGain (A : Matrix nx nx ℝ) (H : ℕ → Matrix ny nx ℝ)
    (N ℓ j : ℕ) : Matrix nx ny ℝ :=
  A ^ N * (Matrix.tvObservabilityGramian A H N ℓ)⁻¹ * (H (ℓ + j) * A ^ j)ᵀ

/-- Definitional formula for `tvObservabilityGain`. -/
lemma tvObservabilityGain_def (A : Matrix nx nx ℝ) (H : ℕ → Matrix ny nx ℝ) (N ℓ j : ℕ) :
    tvObservabilityGain A H N ℓ j =
      A ^ N * (Matrix.tvObservabilityGramian A H N ℓ)⁻¹ * (H (ℓ + j) * A ^ j)ᵀ := rfl

@[simp, grind =]
lemma tvObservabilityGain_apply (A : Matrix nx nx ℝ) (H : ℕ → Matrix ny nx ℝ) (N ℓ j : ℕ)
    (i : nx) (k : ny) :
    tvObservabilityGain A H N ℓ j i k =
      (A ^ N * (Matrix.tvObservabilityGramian A H N ℓ)⁻¹ * (H (ℓ + j) * A ^ j)ᵀ) i k := rfl

/-- Backward observability propagator $\Psi_j$ on $[\ell, \ell + N]$: equals $I$ for $j \ge N$ and
$\Psi_{j+1} A - G_j H_{\ell + j}$ for $j < N$. -/
noncomputable def tvObservabilityPropagator (A : Matrix nx nx ℝ) (H : ℕ → Matrix ny nx ℝ)
    (N ℓ j : ℕ) : Matrix nx nx ℝ :=
  if _ : j < N then
    tvObservabilityPropagator A H N ℓ (j + 1) * A - tvObservabilityGain A H N ℓ j * H (ℓ + j)
  else 1
termination_by N - j

/-- Definitional piecewise formula for `tvObservabilityPropagator`. -/
lemma tvObservabilityPropagator_def (A : Matrix nx nx ℝ) (H : ℕ → Matrix ny nx ℝ) (N ℓ j : ℕ) :
    tvObservabilityPropagator A H N ℓ j =
      if j < N then
        tvObservabilityPropagator A H N ℓ (j + 1) * A - tvObservabilityGain A H N ℓ j * H (ℓ + j)
      else 1 := by rw [tvObservabilityPropagator]; split_ifs <;> rfl

/-- Boundary evaluation `tvObservabilityPropagator A H N ℓ j = 1` for $j \ge N$. -/
theorem tvObservabilityPropagator_of_ge (A : Matrix nx nx ℝ) (H : ℕ → Matrix ny nx ℝ)
    (N ℓ : ℕ) {j : ℕ} (hj : N ≤ j) : tvObservabilityPropagator A H N ℓ j = 1 := by
  rw [tvObservabilityPropagator_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hj)

@[simp, grind =]
lemma tvObservabilityPropagator_self (A : Matrix nx nx ℝ) (H : ℕ → Matrix ny nx ℝ) (N ℓ : ℕ) :
    tvObservabilityPropagator A H N ℓ N = 1 := tvObservabilityPropagator_of_ge A H N ℓ le_rfl

/-- One-step backward recursion for `tvObservabilityPropagator` when $j < N$. -/
theorem tvObservabilityPropagator_of_lt (A : Matrix nx nx ℝ) (H : ℕ → Matrix ny nx ℝ)
    (N ℓ : ℕ) {j : ℕ} (hj : j < N) :
    tvObservabilityPropagator A H N ℓ j =
      tvObservabilityPropagator A H N ℓ (j + 1) * A -
        tvObservabilityGain A H N ℓ j * H (ℓ + j) := by
  rw [tvObservabilityPropagator_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hj h

/-- **Backward telescoping identity** for `tvObservabilityPropagator` (valid for all $A$, singular
or nonsingular): for every $j \le N$,
$\Psi_j A^j = A^N - \sum_{r = j}^{N - 1} G_r H_{\ell + r} A^r$. -/
theorem tvObservabilityPropagator_mul_pow_eq (A : Matrix nx nx ℝ) (H : ℕ → Matrix ny nx ℝ)
    (N ℓ : ℕ) {j : ℕ} (hj : j ≤ N) :
    tvObservabilityPropagator A H N ℓ j * A ^ j =
      A ^ N - ∑ r ∈ Finset.Ico j N, tvObservabilityGain A H N ℓ r * H (ℓ + r) * A ^ r := by
  have haux : ∀ m : ℕ, m ≤ N →
      tvObservabilityPropagator A H N ℓ (N - m) * A ^ (N - m) =
        A ^ N - ∑ r ∈ Finset.Ico (N - m) N, tvObservabilityGain A H N ℓ r * H (ℓ + r) * A ^ r := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.sub_zero, tvObservabilityPropagator_self, Matrix.one_mul, Finset.Ico_self,
        Finset.sum_empty, sub_zero]
    | succ m ih =>
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      have hsub_lt : N - (m + 1) < N := Nat.sub_lt (Nat.zero_lt_of_lt hm_lt) (Nat.succ_pos m)
      have hsucc_eq : N - (m + 1) + 1 = N - m := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hsub_lt, tvObservabilityPropagator_of_lt A H N ℓ hsub_lt,
        Matrix.sub_mul, Matrix.mul_assoc _ A (A ^ (N - (m + 1))), ← pow_succ' A (N - (m + 1)),
        hsucc_eq, ih hm_lt.le]
      simp only [Matrix.mul_assoc]; abel
  simpa only [Nat.sub_sub_self hj] using haux (N - j) (Nat.sub_le N j)

/-- Evaluation of `tvObservabilityPropagator` at $j = 0$:
$\Psi_0 = A^N - A^N W_o(A, H, N, \ell)^{-1} W_o(A, H, N, \ell)$. -/
theorem tvObservabilityPropagator_zero_eq (A : Matrix nx nx ℝ) (H : ℕ → Matrix ny nx ℝ)
    (N ℓ : ℕ) :
    tvObservabilityPropagator A H N ℓ 0 =
      A ^ N - A ^ N * (Matrix.tvObservabilityGramian A H N ℓ)⁻¹ *
        Matrix.tvObservabilityGramian A H N ℓ := by
  have h0 := tvObservabilityPropagator_mul_pow_eq A H N ℓ (Nat.zero_le N)
  rw [pow_zero, Matrix.mul_one, Nat.Ico_zero_eq_range] at h0
  simp only [h0, Matrix.tvObservabilityGramian_def, tvObservabilityGain_def, Matrix.mul_sum,
    Matrix.mul_assoc]

/-- Whenever the window Gramian $W_o(A, H, N, \ell)$ is invertible (in particular when it is
positive definite), $\Psi_0 = 0$, annihilating the prior at time $\ell$ without requiring $A$ to
be invertible. -/
theorem tvObservabilityPropagator_zero_of_isUnit (A : Matrix nx nx ℝ) (H : ℕ → Matrix ny nx ℝ)
    {N ℓ : ℕ} (hO : IsUnit (Matrix.tvObservabilityGramian A H N ℓ)) :
    tvObservabilityPropagator A H N ℓ 0 = 0 := by
  rw [tvObservabilityPropagator_zero_eq,
    Matrix.mul_assoc (A ^ N) (Matrix.tvObservabilityGramian A H N ℓ)⁻¹ _,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hO), Matrix.mul_one, sub_self]

/-- **Prior-free finite-window $N$-step observability Loewner upper bound** for
`predictorKalmanCovTV` (valid for all $A$, singular or nonsingular): if $P_0 \succeq 0$,
$\Omega_{\xi,t} \succeq 0$, $\Omega_{\omega,t} \succ 0$ for all $t$, and
$W_o(A, H, N, \ell) \succ 0$, then $P^{\mathrm{pred}}_{\ell + N}$ is Loewner-dominated by
$\sum_{j=0}^{N-1} \bigl(\Psi_{j+1} \Omega_{\xi, \ell+j} \Psi_{j+1}^\top
+ G_j \Omega_{\omega, \ell+j} G_j^\top\bigr)$. -/
theorem posSemidef_sum_tvObservability_sub_predictorKalmanCovTV [DecidableEq ny]
    (A : Matrix nx nx ℝ) (H : ℕ → Matrix ny nx ℝ)
    {Ωξ : ℕ → Matrix nx nx ℝ} {Ωω : ℕ → Matrix ny ny ℝ} {P₀ : Matrix nx nx ℝ}
    {N ℓ : ℕ} (hP₀ : P₀.PosSemidef) (hΩξ : ∀ t, (Ωξ t).PosSemidef)
    (hΩω : ∀ t, (Ωω t).PosDef) (hO : (Matrix.tvObservabilityGramian A H N ℓ).PosDef) :
    (∑ j ∈ Finset.range N,
      (tvObservabilityPropagator A H N ℓ (j + 1) * Ωξ (ℓ + j) *
          (tvObservabilityPropagator A H N ℓ (j + 1))ᵀ +
        tvObservabilityGain A H N ℓ j * Ωω (ℓ + j) * (tvObservabilityGain A H N ℓ j)ᵀ) -
      predictorKalmanCovTV (fun _ ↦ A) H Ωξ Ωω P₀ (ℓ + N)).PosSemidef := by
  let P := predictorKalmanCovTV (fun _ ↦ A) H Ωξ Ωω P₀
  let Ψ := tvObservabilityPropagator A H N ℓ
  let G := tvObservabilityGain A H N ℓ
  let f : ℕ → Matrix nx nx ℝ := fun j ↦ Ψ j * P (ℓ + j) * (Ψ j)ᵀ
  let W : ℕ → Matrix nx nx ℝ :=
    fun j ↦ Ψ (j + 1) * Ωξ (ℓ + j) * (Ψ (j + 1))ᵀ + G j * Ωω (ℓ + j) * (G j)ᵀ
  have hsum := Matrix.posSemidef_sum (Finset.range N) fun j hj ↦ by
    have hj_lt : j < N := Finset.mem_range.mp hj
    have hPj := posSemidef_predictorKalmanCovTV (fun _ ↦ A) H hP₀ hΩξ hΩω (ℓ + j)
    have hPsucc : P (ℓ + (j + 1)) =
        kalmanCovarianceStep A (H (ℓ + j)) (Ωξ (ℓ + j)) (Ωω (ℓ + j)) (P (ℓ + j)) := by
      dsimp only [P]; rw [← Nat.add_assoc, predictorKalmanCovTV_succ]
    have hΨj : Ψ j = Ψ (j + 1) * A - G j * H (ℓ + j) :=
      tvObservabilityPropagator_of_lt A H N ℓ hj_lt
    change (f j + W j - f (j + 1)).PosSemidef
    dsimp only [f, W]
    rw [hΨj, hPsucc, ← add_assoc]
    exact posSemidef_projected_kalman_sub (Ψ (j + 1)) A (H (ℓ + j)) (Ωξ (ℓ + j)) hPj
      (hΩω (ℓ + j)) (G j)
  have htele : ∑ j ∈ Finset.range N, (f j + W j - f (j + 1)) =
      (∑ j ∈ Finset.range N, W j) + (f 0 - f N) := by
    calc ∑ j ∈ Finset.range N, (f j + W j - f (j + 1))
        = ∑ j ∈ Finset.range N, (W j + (f j - f (j + 1))) :=
          Finset.sum_congr rfl fun j _ ↦ by abel
      _ = (∑ j ∈ Finset.range N, W j) + ∑ j ∈ Finset.range N, (f j - f (j + 1)) :=
          Finset.sum_add_distrib
      _ = (∑ j ∈ Finset.range N, W j) + (f 0 - f N) := by rw [Finset.sum_range_sub' f N]
  have hf0 : f 0 = 0 := by
    dsimp only [f, Ψ]
    rw [tvObservabilityPropagator_zero_of_isUnit A H hO.isUnit, Matrix.zero_mul, Matrix.zero_mul]
  have hfN : f N = P (ℓ + N) := by
    dsimp only [f, Ψ]
    rw [tvObservabilityPropagator_self, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [htele, hf0, hfN, zero_sub, ← sub_eq_add_neg] at hsum
  exact hsum

end FiniteWindowObservabilityBound

/-! ### Section 5: Uniform spectral-norm boundedness and unbounded-observation sharpness -/

section BoundedErrorCovariance
open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_transpose {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.l2_opNorm_conjTranspose M

private lemma l2_opNorm_pow_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using Matrix.l2_opNorm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le (A ^ k) A).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg A))

private lemma l2_opNorm_quad_le {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (U : Matrix m n ℝ) (Q : Matrix n n ℝ) {u q : ℝ}
    (hu0 : 0 ≤ u) (hq0 : 0 ≤ q) (hU : ‖U‖ ≤ u) (hQ : ‖Q‖ ≤ q) :
    ‖U * Q * Uᵀ‖ ≤ u ^ 2 * q := by
  calc ‖U * Q * Uᵀ‖
      ≤ (‖U‖ * ‖Q‖) * ‖Uᵀ‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (u * q) * u := by
        rw [l2_opNorm_transpose]
        exact mul_le_mul (mul_le_mul hU hQ (norm_nonneg _) hu0) hU (norm_nonneg _)
          (mul_nonneg hu0 hq0)
    _ = u ^ 2 * q := by ring

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- **Main Bounded Error Covariance Theorem**: if $P_0 \succeq 0$, $\Omega_{\xi,t} \succeq 0$,
$\Omega_{\omega,t} \succ 0$, $\|\Omega_{\xi,t}\| \le c_\xi$, $\|\Omega_{\omega,t}\| \le c_\omega$,
and $\|H_t\| \le c_H$ uniformly for all $t \in \mathbb{N}$, and $(A, H)$ is uniformly completely
observable (for singular or nonsingular $A$), then there exists $C \ge 0$ bounding
$\|P^{\mathrm{pred}}_t\| \le C$ for all $t \in \mathbb{N}$. -/
theorem exists_norm_predictorKalmanCovTV_le_of_isUniformlyCompletelyObservable
    (A : Matrix nx nx ℝ) (H : ℕ → Matrix ny nx ℝ)
    {Ωξ : ℕ → Matrix nx nx ℝ} {Ωω : ℕ → Matrix ny ny ℝ} {P₀ : Matrix nx nx ℝ}
    {cξ cω cH : ℝ} (hP₀ : P₀.PosSemidef) (hΩξ : ∀ t, (Ωξ t).PosSemidef)
    (hΩω : ∀ t, (Ωω t).PosDef) (hbΩξ : ∀ t, ‖Ωξ t‖ ≤ cξ) (hbΩω : ∀ t, ‖Ωω t‖ ≤ cω)
    (hbH : ∀ t, ‖H t‖ ≤ cH) (hobs : Matrix.IsUniformlyCompletelyObservable A H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, ‖predictorKalmanCovTV (fun _ ↦ A) H Ωξ Ωω P₀ t‖ ≤ C := by
  obtain ⟨δ, hδ, hOδ⟩ := Matrix.isUniformlyCompletelyObservable_iff.mp hobs
  set N : ℕ := Fintype.card nx
  set P := predictorKalmanCovTV (fun _ ↦ A) H Ωξ Ωω P₀
  set Cξ : ℝ := max cξ 0; set Cω : ℝ := max cω 0; set CH : ℝ := max cH 0; set MA : ℝ := max ‖A‖ 1
  have hCξ_nn : 0 ≤ Cξ := le_max_right _ _; have hCω_nn : 0 ≤ Cω := le_max_right _ _
  have hCH_nn : 0 ≤ CH := le_max_right _ _; have hMA_one : 1 ≤ MA := le_max_right _ _
  have hMA_nn : 0 ≤ MA := zero_le_one.trans hMA_one
  have hApow : ∀ j ≤ N, ‖A ^ j‖ ≤ MA ^ N := fun j hj ↦
    (l2_opNorm_pow_le A j).trans
      ((pow_le_pow_left₀ (norm_nonneg A) (le_max_left _ _) j).trans
        (pow_le_pow_right₀ hMA_one hj))
  set g₀ : ℝ := δ⁻¹ * CH * MA ^ (2 * N)
  have hg₀_nn : 0 ≤ g₀ := by positivity
  have hG_le : ∀ ℓ : ℕ, ∀ j < N, ‖tvObservabilityGain A H N ℓ j‖ ≤ g₀ := fun ℓ j hj ↦ by
    have hOinv := Matrix.PosDef.l2_opNorm_inv_le_of_posSemidef_sub_smul_one hδ (hOδ ℓ).posSemidef
    have h1 : ‖A ^ N * (Matrix.tvObservabilityGramian A H N ℓ)⁻¹‖ ≤ MA ^ N * δ⁻¹ :=
      (norm_mul_le _ _).trans
        (mul_le_mul (hApow N le_rfl) hOinv (norm_nonneg _) (pow_nonneg hMA_nn N))
    have h2 : ‖(H (ℓ + j) * A ^ j)ᵀ‖ ≤ CH * MA ^ N := by
      rw [l2_opNorm_transpose]
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul ((hbH (ℓ + j)).trans (le_max_left _ _)) (hApow j hj.le) (norm_nonneg _) hCH_nn)
    rw [tvObservabilityGain_def]
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul h1 h2 (norm_nonneg _)
        (mul_nonneg (pow_nonneg hMA_nn N) (inv_nonneg.mpr hδ.le))).trans_eq
        (by dsimp only [g₀]; rw [two_mul, pow_add]; ring))
  set ψ₀ : ℝ := (1 + g₀ * CH) * (MA + 1) ^ N
  have hψ₀_nn : 0 ≤ ψ₀ := by positivity
  have hΨ_le : ∀ ℓ : ℕ, ∀ j ≤ N, ‖tvObservabilityPropagator A H N ℓ j‖ ≤ ψ₀ := fun ℓ j hj ↦ by
    have haux : ∀ m : ℕ, m ≤ N →
        ‖tvObservabilityPropagator A H N ℓ (N - m)‖ ≤ (1 + g₀ * CH) * (MA + 1) ^ m := by
      intro m hm
      induction m with
      | zero =>
        rw [Nat.sub_zero, tvObservabilityPropagator_self, pow_zero, mul_one]
        exact Matrix.l2_opNorm_one_le.trans (by linarith [mul_nonneg hg₀_nn hCH_nn])
      | succ m ih =>
        have hm_lt : m < N := Nat.lt_of_succ_le hm
        have hsub_lt : N - (m + 1) < N := Nat.sub_lt (Nat.zero_lt_of_lt hm_lt) (Nat.succ_pos m)
        have hsucc_eq : N - (m + 1) + 1 = N - m := by omega
        rw [tvObservabilityPropagator_of_lt A H N ℓ hsub_lt, hsucc_eq]
        have hmul1 : ‖tvObservabilityPropagator A H N ℓ (N - m) * A‖ ≤
            ((1 + g₀ * CH) * (MA + 1) ^ m) * MA :=
          (norm_mul_le _ _).trans
            (mul_le_mul (ih hm_lt.le) (le_max_left _ _) (norm_nonneg _) (by positivity))
        have hmul2 : ‖tvObservabilityGain A H N ℓ (N - (m + 1)) * H (ℓ + (N - (m + 1)))‖ ≤
            g₀ * CH :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul (hG_le ℓ _ hsub_lt) ((hbH _).trans (le_max_left _ _))
              (norm_nonneg _) hg₀_nn)
        have hg_le : g₀ * CH ≤ (1 + g₀ * CH) * (MA + 1) ^ m :=
          (by linarith : g₀ * CH ≤ (1 + g₀ * CH) * 1).trans
            (mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity))
        calc ‖tvObservabilityPropagator A H N ℓ (N - m) * A -
              tvObservabilityGain A H N ℓ (N - (m + 1)) * H (ℓ + (N - (m + 1)))‖
            ≤ ‖tvObservabilityPropagator A H N ℓ (N - m) * A‖ +
                ‖tvObservabilityGain A H N ℓ (N - (m + 1)) * H (ℓ + (N - (m + 1)))‖ :=
              norm_sub_le _ _
          _ ≤ ((1 + g₀ * CH) * (MA + 1) ^ m) * MA + (1 + g₀ * CH) * (MA + 1) ^ m := by linarith
          _ = (1 + g₀ * CH) * (MA + 1) ^ (m + 1) := by rw [pow_succ]; ring
    simpa only [Nat.sub_sub_self hj] using (haux (N - j) (Nat.sub_le N j)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.sub_le N j)) (by positivity))
  set Cwin : ℝ := (N : ℝ) * (ψ₀ ^ 2 * Cξ + g₀ ^ 2 * Cω)
  have hwin : ∀ ℓ : ℕ, ‖P (ℓ + N)‖ ≤ Cwin := fun ℓ ↦ by
    have hOpd : (Matrix.tvObservabilityGramian A H N ℓ).PosDef := by
      rw [show Matrix.tvObservabilityGramian A H N ℓ = δ • (1 : Matrix nx nx ℝ) +
        (Matrix.tvObservabilityGramian A H N ℓ - δ • (1 : Matrix nx nx ℝ)) by abel]
      exact ((Matrix.PosDef.one (n := nx) (R := ℝ)).smul hδ).add_posSemidef (hOδ ℓ).posSemidef
    have hLoew := posSemidef_sum_tvObservability_sub_predictorKalmanCovTV A H hP₀ hΩξ hΩω hOpd
    have hPpsd := posSemidef_predictorKalmanCovTV (fun _ ↦ A) H hP₀ hΩξ hΩω (ℓ + N)
    refine (hPpsd.l2_opNorm_le_of_posSemidef_sub hLoew).trans
      ((norm_sum_le (Finset.range N) _).trans ?_)
    have hsum_le : ∑ j ∈ Finset.range N,
        ‖tvObservabilityPropagator A H N ℓ (j + 1) * Ωξ (ℓ + j) *
            (tvObservabilityPropagator A H N ℓ (j + 1))ᵀ +
          tvObservabilityGain A H N ℓ j * Ωω (ℓ + j) * (tvObservabilityGain A H N ℓ j)ᵀ‖ ≤
        ∑ _j ∈ Finset.range N, (ψ₀ ^ 2 * Cξ + g₀ ^ 2 * Cω) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt : j < N := Finset.mem_range.mp hj
      exact (norm_add_le _ _).trans (add_le_add
        (l2_opNorm_quad_le _ _ hψ₀_nn hCξ_nn (hΨ_le ℓ (j + 1) (Nat.succ_le_of_lt hj_lt))
          ((hbΩξ (ℓ + j)).trans (le_max_left _ _)))
        (l2_opNorm_quad_le _ _ hg₀_nn hCω_nn (hG_le ℓ j hj_lt)
          ((hbΩω (ℓ + j)).trans (le_max_left _ _))))
    exact hsum_le.trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  set Cinit : ℝ := ∑ s ∈ Finset.range N, ‖P s‖
  refine ⟨max Cinit Cwin,
    (Finset.sum_nonneg fun s _ ↦ norm_nonneg (P s)).trans (le_max_left _ _), fun t ↦ ?_⟩
  by_cases ht : t < N
  · exact (Finset.single_le_sum (fun s _ ↦ norm_nonneg (P s))
      (Finset.mem_range.mpr ht)).trans (le_max_left _ _)
  · rw [← Nat.sub_add_cancel (Nat.le_of_not_lt ht)]
    exact (hwin (t - N)).trans (le_max_right _ _)

/-- **Orthogonal-Channel Bounded Error Covariance Corollary**: if $H_t = H_0 + B_t$ with
$H_0^\top B_t = 0$ for all $t \in \mathbb{N}$ (with no norm bound assumed on $H_t$ or $B_t$),
$(A, H_0)$ is observable, $P_0 \succeq 0$, $\Omega_\xi \succeq 0$, and $\Omega_\omega \succ 0$,
then $\|P^{\mathrm{pred}}_t\|$ is uniformly bounded for all $t \in \mathbb{N}$. -/
theorem exists_norm_predictorKalmanCovTV_le_of_orthogonal_isObservable
    (A : Matrix nx nx ℝ) (H₀ : Matrix ny nx ℝ) (H B : ℕ → Matrix ny nx ℝ)
    {Ωξ : Matrix nx nx ℝ} {Ωω : Matrix ny ny ℝ} {P₀ : Matrix nx nx ℝ}
    (hH : ∀ t : ℕ, H t = H₀ + B t) (horth : ∀ t : ℕ, H₀ᵀ * B t = 0)
    (hobs : Matrix.IsObservable A H₀) (hP₀ : P₀.PosSemidef) (hΩξ : Ωξ.PosSemidef)
    (hΩω : Ωω.PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℕ, ‖predictorKalmanCovTV (fun _ ↦ A) H (fun _ ↦ Ωξ) (fun _ ↦ Ωω) P₀ t‖ ≤ C := by
  have hc : 0 < Ωω.trace + 1 := by linarith [hΩω.posSemidef.trace_nonneg]
  have hc_pd : ((Ωω.trace + 1) • (1 : Matrix ny ny ℝ)).PosDef :=
    (Matrix.PosDef.one (n := ny) (R := ℝ)).smul hc
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_norm_predictorKalmanCovTV_le_of_isUniformlyCompletelyObservable A (fun _ ↦ H₀)
      hP₀ (fun _ ↦ hΩξ) (fun _ ↦ hc_pd) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      hobs.isUniformlyCompletelyObservable
  refine ⟨C, hC_nn, fun t ↦ ?_⟩
  exact ((posSemidef_predictorKalmanCovTV (fun _ ↦ A) H hP₀ (fun _ ↦ hΩξ) (fun _ ↦ hΩω)
    t).l2_opNorm_le_of_posSemidef_sub
      (posSemidef_predictorKalmanCovTV_orthogonal_channel_sub A H₀ H B hH horth hP₀ hΩξ hΩω
        t)).trans (hC t)

end BoundedErrorCovariance

section SharpnessCounterexample
open scoped Matrix.Norms.L2Operator

/-- State transition matrix $A = 2 I_2$ for the unbounded-observation Kalman counterexample. -/
def unboundedObsCounterexampleA : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional formula for `unboundedObsCounterexampleA`. -/
lemma unboundedObsCounterexampleA_def :
    unboundedObsCounterexampleA = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

@[simp, grind =]
lemma unboundedObsCounterexampleA_apply (i j : Fin 2) :
    unboundedObsCounterexampleA i j = ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j := rfl

/-- Time-varying observation sequence $H_t \in \mathbb{R}^{1 \times 2}$ equal to
$[2^{\lfloor t/2 \rfloor + 2},\; 0]$ for even $t$ and $[2^{\lfloor t/2 \rfloor + 2},\; 2]$ for
odd $t$. -/
def unboundedObsCounterexampleH (t : ℕ) : Matrix (Fin 1) (Fin 2) ℝ :=
  if Even t then Matrix.of fun _ ↦ ![(2 : ℝ) ^ (t / 2 + 2), 0]
  else Matrix.of fun _ ↦ ![(2 : ℝ) ^ (t / 2 + 2), 2]

/-- Definitional piecewise formula for `unboundedObsCounterexampleH`. -/
lemma unboundedObsCounterexampleH_def (t : ℕ) :
    unboundedObsCounterexampleH t =
      if Even t then Matrix.of fun _ ↦ ![(2 : ℝ) ^ (t / 2 + 2), 0]
      else Matrix.of fun _ ↦ ![(2 : ℝ) ^ (t / 2 + 2), 2] := rfl

/-- Evaluation of `unboundedObsCounterexampleH` at even times. -/
lemma unboundedObsCounterexampleH_of_even {t : ℕ} (ht : Even t) :
    unboundedObsCounterexampleH t = Matrix.of fun _ ↦ ![(2 : ℝ) ^ (t / 2 + 2), 0] := by
  simp only [unboundedObsCounterexampleH_def, ht, ↓reduceIte]

/-- Evaluation of `unboundedObsCounterexampleH` at odd times. -/
lemma unboundedObsCounterexampleH_of_not_even {t : ℕ} (ht : ¬ Even t) :
    unboundedObsCounterexampleH t = Matrix.of fun _ ↦ ![(2 : ℝ) ^ (t / 2 + 2), 2] := by
  simp only [unboundedObsCounterexampleH_def, ht, ↓reduceIte]

/-- The pair `(unboundedObsCounterexampleA, unboundedObsCounterexampleH)` is uniformly completely
observable. -/
theorem isUniformlyCompletelyObservable_unboundedObsCounterexample :
    Matrix.IsUniformlyCompletelyObservable unboundedObsCounterexampleA
      unboundedObsCounterexampleH := by
  rw [Matrix.isUniformlyCompletelyObservable_iff, Fintype.card_fin]
  refine ⟨(1 / 4 : ℝ), by norm_num, fun ℓ ↦ ?_⟩
  set O := Matrix.tvObservabilityGramian unboundedObsCounterexampleA unboundedObsCounterexampleH 2 ℓ
  have hSymm : (O - (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr
      ((Matrix.isSymm_tvObservabilityGramian _ _ 2 ℓ).sub (Matrix.isSymm_one.smul _))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun x hx ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_pos]
  have hx_sq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra hle; push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hxdot : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two, sq]
  have hOquad : x ⬝ᵥ (O *ᵥ x) = (unboundedObsCounterexampleH ℓ *ᵥ x) 0 ^ 2 +
      4 * (unboundedObsCounterexampleH (ℓ + 1) *ᵥ x) 0 ^ 2 := by
    dsimp only [O]
    rw [Matrix.dotProduct_tvObservabilityGramian_mulVec, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [add_zero, pow_zero, Matrix.mul_one, pow_one, unboundedObsCounterexampleA_def,
      Matrix.mul_smul, Matrix.smul_mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [hxdot, hOquad]
  have hlow : ∀ (M : ℝ), 4 ≤ M →
      (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) < (M * x 0) ^ 2 + (M * x 0 + 2 * x 1) ^ 2 := fun M hM ↦ by
    have hpar : 4 * x 1 ^ 2 ≤ 2 * (M * x 0 + 2 * x 1) ^ 2 + 2 * (M * x 0) ^ 2 := by
      nlinarith [sq_nonneg ((M * x 0 + 2 * x 1) + M * x 0)]
    have hMx : x 0 ^ 2 ≤ (M * x 0) ^ 2 := by
      have h1 : 1 ≤ M ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (x 0))]
    nlinarith
  rcases Nat.even_or_odd' ℓ with ⟨k, rfl | rfl⟩
  · set M : ℝ := (2 : ℝ) ^ (k + 2)
    have hM : 4 ≤ M := (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 2).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
    have hv0 : (unboundedObsCounterexampleH (2 * k) *ᵥ x) 0 = M * x 0 := by
      rw [unboundedObsCounterexampleH_of_even ⟨k, by ring⟩, show (2 * k) / 2 = k by omega]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M]
    have hv1 : (unboundedObsCounterexampleH (2 * k + 1) *ᵥ x) 0 = M * x 0 + 2 * x 1 := by
      rw [unboundedObsCounterexampleH_of_not_even (by rw [Nat.even_iff]; omega),
        show (2 * k + 1) / 2 = k by omega]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M]
    rw [hv0, hv1]; linarith [hlow M hM, sq_nonneg (M * x 0 + 2 * x 1)]
  · set M : ℝ := (2 : ℝ) ^ (k + 2)
    have hM : 4 ≤ M := (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 2).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
    have hv0 : (unboundedObsCounterexampleH (2 * k + 1) *ᵥ x) 0 = M * x 0 + 2 * x 1 := by
      rw [unboundedObsCounterexampleH_of_not_even (by rw [Nat.even_iff]; omega),
        show (2 * k + 1) / 2 = k by omega]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M]
    have hv1 : (unboundedObsCounterexampleH (2 * k + 1 + 1) *ᵥ x) 0 = 2 * M * x 0 := by
      rw [unboundedObsCounterexampleH_of_even ⟨k + 1, by ring⟩,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M]
    rw [hv0, hv1]; nlinarith [hlow M hM, sq_nonneg (M * x 0)]

private lemma posSemidef_opNorm_smul_one_sub {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) : (‖M‖ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M).PosSemidef := by
  have hH : (‖M‖ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M).IsHermitian :=
    ((Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).isHermitian.smul
      (IsSelfAdjoint.all _)).sub hM.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 x
  have hv_sq : ‖v‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  let TM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M
  have hTM_norm : ‖TM‖ = ‖M‖ := Matrix.l2_opNorm_toEuclideanCLM M
  calc x ⬝ᵥ (M *ᵥ x)
      = ⟪v, TM v⟫ := (Matrix.inner_toEuclideanCLM M v v).symm
    _ ≤ ‖v‖ * ‖TM v‖ := real_inner_le_norm v _
    _ ≤ ‖v‖ * (‖TM‖ * ‖v‖) := mul_le_mul_of_nonneg_left (TM.le_opNorm v) (norm_nonneg v)
    _ = ‖M‖ * (x ⬝ᵥ x) := by rw [hTM_norm, ← hv_sq]; ring

private lemma quad_add_le_two_mul {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosSemidef)
    (u v : Fin 2 → ℝ) :
    (u + v) ⬝ᵥ (Q *ᵥ (u + v)) ≤ 2 * (u ⬝ᵥ (Q *ᵥ u)) + 2 * (v ⬝ᵥ (Q *ᵥ v)) := by
  have hsymm : v ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ (Q *ᵥ v) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hQ.isHermitian.isSymm.eq, dotProduct_comm]
  have hdiff : 0 ≤ (u - v) ⬝ᵥ (Q *ᵥ (u - v)) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (u - v)
  have hexp1 : (u + v) ⬝ᵥ (Q *ᵥ (u + v)) =
      u ⬝ᵥ (Q *ᵥ u) + 2 * (u ⬝ᵥ (Q *ᵥ v)) + v ⬝ᵥ (Q *ᵥ v) := by
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsymm]; ring
  have hexp2 : (u - v) ⬝ᵥ (Q *ᵥ (u - v)) =
      u ⬝ᵥ (Q *ᵥ u) - 2 * (u ⬝ᵥ (Q *ᵥ v)) + v ⬝ᵥ (Q *ᵥ v) := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsymm]; ring
  linarith

private noncomputable def ceCov (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  predictorKalmanCovTV (fun _ ↦ unboundedObsCounterexampleA) unboundedObsCounterexampleH
    (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 t

private lemma ceCov_posDef_and_inv_step (t : ℕ) :
    (ceCov t - (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧ (ceCov t).PosDef ∧
      (∀ v : Fin 2 → ℝ, v ⬝ᵥ ((ceCov t)⁻¹ *ᵥ v) ≤ v ⬝ᵥ v) ∧
      (∀ v : Fin 2 → ℝ, v ⬝ᵥ ((ceCov (t + 1))⁻¹ *ᵥ v) ≤
        (1 / 4 : ℝ) * (v ⬝ᵥ ((ceCov t)⁻¹ *ᵥ v) +
          (unboundedObsCounterexampleH t *ᵥ v) ⬝ᵥ (unboundedObsCounterexampleH t *ᵥ v))) := by
  have hP_ge_one : ∀ s : ℕ, (ceCov s - (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := fun s ↦ by
    induction s with
    | zero =>
      rw [ceCov, predictorKalmanCovTV_zero, sub_self]; exact Matrix.PosSemidef.zero
    | succ s ih =>
      have hPs_psd : (ceCov s).PosSemidef := by
        simpa only [add_sub_cancel] using (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).add ih
      have hsucc : ceCov (s + 1) = kalmanCovarianceStep unboundedObsCounterexampleA
          (unboundedObsCounterexampleH s) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (ceCov s) := rfl
      rw [hsucc, kalmanCovarianceStep_eq_mul_measUpdateCov, add_sub_cancel_right]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_kalmanMeasUpdateCov (unboundedObsCounterexampleH s) hPs_psd
          (Matrix.PosDef.one (n := Fin 1) (R := ℝ))).mul_mul_conjTranspose_same
            unboundedObsCounterexampleA
  have hP_pd : ∀ s : ℕ, (ceCov s).PosDef := fun s ↦ by
    rw [show ceCov s = (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (ceCov s - (1 : Matrix (Fin 2) (Fin 2) ℝ)) by abel]
    exact (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).add_posSemidef (hP_ge_one s)
  refine ⟨hP_ge_one t, hP_pd t, fun v ↦ ?_, fun v ↦ ?_⟩
  · have h1 := (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).posSemidef_inv_sub_inv (hP_ge_one t)
    rw [inv_one] at h1
    have hnn : 0 ≤ v ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℝ) - (ceCov t)⁻¹) *ᵥ v) := by
      simpa only [star_trivial] using h1.dotProduct_mulVec_nonneg v
    rwa [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, sub_nonneg] at hnn
  · set Ut := kalmanMeasUpdateCov (unboundedObsCounterexampleH t)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (ceCov t)
    have h4Ut_pd : ((4 : ℝ) • Ut).PosDef :=
      (posDef_kalmanMeasUpdateCov_of_posDef (unboundedObsCounterexampleH t) (hP_pd t)
        (Matrix.PosDef.one (n := Fin 1) (R := ℝ))).smul (by norm_num)
    have hP_sub : (ceCov (t + 1) - (4 : ℝ) • Ut).PosSemidef := by
      have hA_mul : unboundedObsCounterexampleA * Ut * unboundedObsCounterexampleAᵀ =
          (4 : ℝ) • Ut := by
        rw [unboundedObsCounterexampleA_def, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]; norm_num
      change (predictorKalmanCovTV _ _ _ _ 1 (t + 1) - (4 : ℝ) • Ut).PosSemidef
      rw [predictorKalmanCovTV_succ, kalmanCovarianceStep_eq_mul_measUpdateCov]
      change (unboundedObsCounterexampleA * Ut * unboundedObsCounterexampleAᵀ + 1 -
        (4 : ℝ) • Ut).PosSemidef
      rw [hA_mul, add_sub_cancel_left]
      exact Matrix.PosSemidef.one
    have hInv := h4Ut_pd.posSemidef_inv_sub_inv hP_sub
    rw [matrix_inv_smul_real (by norm_num : (4 : ℝ) ≠ 0),
      inv_kalmanMeasUpdateCov_eq_precision (unboundedObsCounterexampleH t) (hP_pd t)
        (Matrix.PosDef.one (n := Fin 1) (R := ℝ)),
      inv_one, Matrix.mul_one, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num] at hInv
    have hnn : 0 ≤ v ⬝ᵥ (((1 / 4 : ℝ) •
        ((ceCov t)⁻¹ + (unboundedObsCounterexampleH t)ᵀ * unboundedObsCounterexampleH t) -
        (ceCov (t + 1))⁻¹) *ᵥ v) := by
      simpa only [star_trivial] using hInv.dotProduct_mulVec_nonneg v
    rwa [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec, sub_nonneg] at hnn

/-- **Unbounded-observation sharpness theorem**: despite uniform complete observability and
isotropic unit noise covariances, the predictor error covariance of
`(unboundedObsCounterexampleA, unboundedObsCounterexampleH)` grows without bound in the Euclidean
operator norm. -/
theorem exists_lt_norm_predictorKalmanCovTV_unboundedObsCounterexample (c : ℝ) :
    ∃ t : ℕ, c < ‖predictorKalmanCovTV (fun _ ↦ unboundedObsCounterexampleA)
      unboundedObsCounterexampleH (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 t‖ := by
  set e₁ : Fin 2 → ℝ := ![0, 1]
  have hdecay : ∀ k : ℕ, e₁ ⬝ᵥ ((ceCov (2 * k))⁻¹ *ᵥ e₁) ≤ 2 * (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero =>
      have h0 : (ceCov 0)⁻¹ = 1 := by rw [ceCov, predictorKalmanCovTV_zero, inv_one]
      rw [Nat.mul_zero, h0, Matrix.one_mulVec, pow_zero]
      simp [e₁, dotProduct, Fin.sum_univ_two]
    | succ k ih =>
      obtain ⟨_, _, _, hQ_step_ev⟩ := ceCov_posDef_and_inv_step (2 * k)
      obtain ⟨_, hP_pd_odd, hQ_le_odd, hQ_step_odd⟩ := ceCov_posDef_and_inv_step (2 * k + 1)
      obtain ⟨_, hP_pd_ev2, hQ_le_ev2, _⟩ := ceCov_posDef_and_inv_step (2 * k + 2)
      have hHe1 : unboundedObsCounterexampleH (2 * k) *ᵥ e₁ = 0 := by
        rw [unboundedObsCounterexampleH_of_even ⟨k, by ring⟩]
        ext i; fin_cases i; simp [e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hstep_even : e₁ ⬝ᵥ ((ceCov (2 * k + 1))⁻¹ *ᵥ e₁) ≤
          (1 / 4 : ℝ) * (e₁ ⬝ᵥ ((ceCov (2 * k))⁻¹ *ᵥ e₁)) := by
        simpa only [hHe1, dotProduct_zero, add_zero] using hQ_step_ev e₁
      set M : ℝ := (2 : ℝ) ^ (k + 2)
      have hM_pos : 0 < M := by positivity
      set y : Fin 2 → ℝ := ![-2 / M, 0]
      set w : Fin 2 → ℝ := e₁ + y
      have hy_sq : y ⬝ᵥ y = 4 / M ^ 2 := by simp [y, dotProduct, Fin.sum_univ_two]; ring
      have hny_sq : (-y) ⬝ᵥ (-y) = 4 / M ^ 2 := by simp [y, dotProduct, Fin.sum_univ_two]; ring
      have hHw : unboundedObsCounterexampleH (2 * k + 1) *ᵥ w = 0 := by
        rw [unboundedObsCounterexampleH_of_not_even (by rw [Nat.even_iff]; omega),
          show (2 * k + 1) / 2 = k by omega]
        ext i; fin_cases i
        simp only [w, e₁, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.zero_apply, M]
        field_simp [hM_pos.ne']; ring
      have hstep_odd : w ⬝ᵥ ((ceCov (2 * k + 2))⁻¹ *ᵥ w) ≤
          (1 / 4 : ℝ) * (w ⬝ᵥ ((ceCov (2 * k + 1))⁻¹ *ᵥ w)) := by
        have hs := hQ_step_odd w
        rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, hHw, dotProduct_zero, add_zero] at hs
        exact hs
      have hw_2k1 : w ⬝ᵥ ((ceCov (2 * k + 1))⁻¹ *ᵥ w) ≤
          (1 / 2 : ℝ) * (e₁ ⬝ᵥ ((ceCov (2 * k))⁻¹ *ᵥ e₁)) + 8 / M ^ 2 := by
        calc w ⬝ᵥ ((ceCov (2 * k + 1))⁻¹ *ᵥ w)
            ≤ 2 * (e₁ ⬝ᵥ ((ceCov (2 * k + 1))⁻¹ *ᵥ e₁)) +
                2 * (y ⬝ᵥ ((ceCov (2 * k + 1))⁻¹ *ᵥ y)) :=
              quad_add_le_two_mul hP_pd_odd.inv.posSemidef e₁ y
          _ ≤ 2 * ((1 / 4 : ℝ) * (e₁ ⬝ᵥ ((ceCov (2 * k))⁻¹ *ᵥ e₁))) + 2 * (4 / M ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hstep_even (by norm_num))
                (mul_le_mul_of_nonneg_left ((hQ_le_odd y).trans_eq hy_sq) (by norm_num))
          _ = (1 / 2 : ℝ) * (e₁ ⬝ᵥ ((ceCov (2 * k))⁻¹ *ᵥ e₁)) + 8 / M ^ 2 := by ring
      have hq_2k2 : e₁ ⬝ᵥ ((ceCov (2 * (k + 1)))⁻¹ *ᵥ e₁) ≤
          (1 / 4 : ℝ) * (e₁ ⬝ᵥ ((ceCov (2 * k))⁻¹ *ᵥ e₁)) + (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
        have h12M : 12 / M ^ 2 = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
          have hM2 : M ^ 2 = 16 * (4 : ℝ) ^ k := by
            dsimp only [M]; rw [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
              pow_add]; norm_num; ring
          rw [hM2, one_div_pow]; field_simp; ring
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, ← h12M]
        calc e₁ ⬝ᵥ ((ceCov (2 * k + 2))⁻¹ *ᵥ e₁)
            = (w + (-y)) ⬝ᵥ ((ceCov (2 * k + 2))⁻¹ *ᵥ (w + (-y))) := by
              simp only [w, add_neg_cancel_right]
          _ ≤ 2 * (w ⬝ᵥ ((ceCov (2 * k + 2))⁻¹ *ᵥ w)) +
                2 * ((-y) ⬝ᵥ ((ceCov (2 * k + 2))⁻¹ *ᵥ (-y))) :=
              quad_add_le_two_mul hP_pd_ev2.inv.posSemidef w (-y)
          _ ≤ 2 * ((1 / 4 : ℝ) * ((1 / 2 : ℝ) * (e₁ ⬝ᵥ ((ceCov (2 * k))⁻¹ *ᵥ e₁)) + 8 / M ^ 2)) +
                2 * (4 / M ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left
                (hstep_odd.trans (mul_le_mul_of_nonneg_left hw_2k1 (by norm_num))) (by norm_num))
                (mul_le_mul_of_nonneg_left ((hQ_le_ev2 (-y)).trans_eq hny_sq) (by norm_num))
          _ = (1 / 4 : ℝ) * (e₁ ⬝ᵥ ((ceCov (2 * k))⁻¹ *ᵥ e₁)) + 12 / M ^ 2 := by ring
      rcases k with _ | k'
      · have hq0 : e₁ ⬝ᵥ ((ceCov 0)⁻¹ *ᵥ e₁) = 1 := by
          have h0 : (ceCov 0)⁻¹ = 1 := by rw [ceCov, predictorKalmanCovTV_zero, inv_one]
          rw [h0, Matrix.one_mulVec]; simp [e₁, dotProduct, Fin.sum_univ_two]
        calc e₁ ⬝ᵥ ((ceCov (2 * (0 + 1)))⁻¹ *ᵥ e₁)
            ≤ (1 / 4 : ℝ) * (e₁ ⬝ᵥ ((ceCov (2 * 0))⁻¹ *ᵥ e₁)) + (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ 0 :=
              hq_2k2
          _ = 2 * (1 / 2 : ℝ) ^ (0 + 1) := by rw [Nat.mul_zero, hq0]; norm_num
      · have h4_le : (1 / 4 : ℝ) ^ (k' + 1) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k' + 1) := by
          rw [pow_succ', pow_succ' (1 / 2 : ℝ) k']
          have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4)
            (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) k'
          nlinarith
        calc e₁ ⬝ᵥ ((ceCov (2 * (k' + 1 + 1)))⁻¹ *ᵥ e₁)
            ≤ (1 / 4 : ℝ) * (e₁ ⬝ᵥ ((ceCov (2 * (k' + 1)))⁻¹ *ᵥ e₁)) +
                (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ (k' + 1) := hq_2k2
          _ ≤ (1 / 4 : ℝ) * (2 * (1 / 2 : ℝ) ^ (k' + 1)) +
                (3 / 4 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k' + 1)) :=
              add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num))
                (mul_le_mul_of_nonneg_left h4_le (by norm_num))
          _ = (7 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k' + 1) := by ring
          _ ≤ 1 * (1 / 2 : ℝ) ^ (k' + 1) :=
              mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by norm_num) (k' + 1))
          _ = 2 * (1 / 2 : ℝ) ^ (k' + 1 + 1) := by rw [pow_succ]; ring
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * max c 0 + 1) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hP_ge, hP_pd, _, _⟩ := ceCov_posDef_and_inv_step (2 * k)
  refine ⟨2 * k, ?_⟩
  change c < ‖ceCov (2 * k)‖
  have hnorm_pos : 0 < ‖ceCov (2 * k)‖ := by
    have hd := hP_ge.diag_nonneg (i := 0)
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, sub_nonneg] at hd
    have hentry : |ceCov (2 * k) 0 0| ≤ ‖ceCov (2 * k)‖ := by
      simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm (ceCov (2 * k)) 0 0
    linarith [le_abs_self (ceCov (2 * k) 0 0)]
  have hinv_lo := hP_pd.posSemidef_inv_sub_inv (posSemidef_opNorm_smul_one_sub hP_pd.posSemidef)
  rw [matrix_inv_smul_real hnorm_pos.ne', inv_one] at hinv_lo
  have hq_lo : ‖ceCov (2 * k)‖⁻¹ ≤ e₁ ⬝ᵥ ((ceCov (2 * k))⁻¹ *ᵥ e₁) := by
    have hnn : 0 ≤ e₁ ⬝ᵥ (((ceCov (2 * k))⁻¹ -
        ‖ceCov (2 * k)‖⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ e₁) := by
      simpa only [star_trivial] using hinv_lo.dotProduct_mulVec_nonneg e₁
    rwa [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, show e₁ ⬝ᵥ e₁ = 1 by simp [e₁, dotProduct, Fin.sum_univ_two],
      mul_one, sub_nonneg] at hnn
  have hmul := mul_le_mul_of_nonneg_left (hq_lo.trans (hdecay k)) hnorm_pos.le
  rw [mul_inv_cancel₀ hnorm_pos.ne'] at hmul
  have hpow_inv : (2 : ℝ) ^ k * (2 * (1 / 2 : ℝ) ^ k) = 2 := by
    rw [one_div, inv_pow, ← mul_assoc, mul_comm ((2 : ℝ) ^ k) 2, mul_assoc,
      mul_inv_cancel₀ (by positivity), mul_one]
  have h2P : (2 : ℝ) ^ k ≤ 2 * ‖ceCov (2 * k)‖ := by
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ k * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ k * (‖ceCov (2 * k)‖ * (2 * (1 / 2 : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = ‖ceCov (2 * k)‖ * ((2 : ℝ) ^ k * (2 * (1 / 2 : ℝ) ^ k)) := by ring
      _ = 2 * ‖ceCov (2 * k)‖ := by rw [hpow_inv]; ring
  linarith [le_max_left c 0]

end SharpnessCounterexample

end ProbabilityTheory
