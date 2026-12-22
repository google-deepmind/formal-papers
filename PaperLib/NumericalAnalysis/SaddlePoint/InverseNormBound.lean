module

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Smallest Row Singular Value and Saddle-Point KKT Inverse Norm Bounds

Quantitative Euclidean operator-norm bounds and nonsingularity criteria for $2 \times 2$ block
saddle-point Karush--Kuhn--Tucker (KKT) matrices
$$K = \begin{pmatrix} H & G^\top \\ G & 0 \end{pmatrix}
  \in \mathbb{R}^{(n \oplus m) \times (n \oplus m)},$$
formulated via the smallest row singular value
$\sigma_{\min}(G) = \sqrt{\lambda_{\min}(G G^\top)}$ of the constraint Jacobian
$G \in \mathbb{R}^{m \times n}$.

Following standard treatments of equality-constrained optimization and saddle-point linear systems
(Nocedal & Wright, *Numerical Optimization*, 2nd ed., Lemma 16.1; Benzi, Golub & Liesen,
*Acta Numerica* 14, 2005; Na, Anitescu & Kolar, *Math. Oper. Res.* 49(2), 2024, Lemma 5.1), we
develop:

1. **Smallest row singular value `Matrix.minRowSingularValue`**: spectral definition via the
   smallest eigenvalue of the positive-semidefinite row Gram matrix $G G^\top$, Rayleigh and
   transpose lower bounds, variational characterization, operator-norm upper bound
   $\sigma_{\min}(G) \le \|G\|_2$, Gram norm inequality
   $\sigma_{\min}(G)^2 \|G^\top y\|_2^2 \le \|G G^\top y\|_2^2$, full row rank, invertibility of
   $G G^\top$, inverse Gram bound $\|(G G^\top)^{-1}\|_2 \le \sigma_{\min}(G)^{-2}$, and bridge
   to `Optimization.HasGramBounds`.
2. **Saddle-point KKT norm, invertibility, and explicit inverse norm bound**: symmetry when $H$ is
   symmetric, Euclidean operator-norm bounds
   $\sigma_{\min}(G) \le \|K\|_2 \le \|H\|_2 + \|G\|_2$, invertibility of $K$ under null-space
   coercivity of $H$ on $\ker G$ and injectivity of $G^\top$ (holding without requiring symmetry of
   $H$), quantitative primal-dual solution bound, and the explicit inverse operator-norm estimate
   $$\|K^{-1}\|_2 \le \frac{1}{\gamma} + \frac{2}{\sigma} + \frac{2\|H\|_2}{\sigma\gamma}
     + \frac{\|H\|_2}{\sigma^2} + \frac{\|H\|_2^2}{\sigma^2\gamma}.$$
3. **Consolidated conditioning envelope**: algebraic comparison of the five-term bound against
   $\frac{7}{20} \cdot \frac{20 \max(\|H\|_2^2, 1)}{\min(\gamma, 1)\min(\sigma^2, 1)}$.
4. **Concrete `Fin 2 × Fin 1` witnesses**: a non-degenerate indefinite symmetric saddle-point system
   ($H = \mathrm{diag}(-3/2, 2)$, $G = [1, 0]$) attaining $\|K^{-1}\|_2 = 2 \le 17/2$ while
   $\neg H.\mathrm{PosSemidef}$, and a sharpness counterexample ($H = 0$, $G = [1, 0]$) showing
   that invertibility fails without null-space coercivity.

## Main declarations

- **Smallest row singular value**:
  `Matrix.posSemidef_mul_transpose_self`,
  `Matrix.minRowSingularValue`,
  `Matrix.minRowSingularValue_def`,
  `Matrix.minRowSingularValue_nonneg`,
  `Matrix.minRowSingularValue_sq`,
  `Matrix.minRowSingularValue_sq_mul_norm_sq_le_inner_mul_transpose`,
  `Matrix.minRowSingularValue_mul_norm_le_norm_transpose_mulVec`,
  `Matrix.le_minRowSingularValue_of_forall`,
  `Matrix.minRowSingularValue_pos_of_forall`,
  `Matrix.minRowSingularValue_le_l2_opNorm`,
  `Matrix.minRowSingularValue_sq_mul_norm_sq_le_norm_mul_transpose_mulVec`,
  `Matrix.hasFullRowRank_of_minRowSingularValue_pos`,
  `Matrix.isUnit_mul_transpose_of_minRowSingularValue_pos`,
  `Matrix.l2_opNorm_inv_mul_transpose_le_inv_minRowSingularValue_sq`,
  `Matrix.hasGramBounds_of_minRowSingularValue_pos`.
- **Saddle-point KKT matrix bounds and invertibility**:
  `Matrix.isSymm_saddleKKT`,
  `Matrix.l2_opNorm_saddleKKT_le`,
  `Matrix.minRowSingularValue_le_l2_opNorm_saddleKKT`,
  `Matrix.isUnit_saddleKKT`,
  `Matrix.norm_solution_saddleKKT_le`,
  `Matrix.l2_opNorm_inv_saddleKKT_le`,
  `Matrix.saddleKKT_inv_bound_le_seven_twentieths_psi`.
- **Concrete witnesses**:
  `Matrix.exists_indefinite_saddleKKT_inverseNorm_witness_fin2_fin1`,
  `Matrix.exists_singular_saddleKKT_without_coercivity_fin2_fin1`.

## References

* Luke Bhan, Michael W. Mahoney, Sen Na, *An Adaptive, Parallel, and Inexact Newton Method for
  Large-scale Nonlinear Optimal Control*, arXiv:2609.33206 (2026) (source licensed under CC BY
  4.0).
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

/-! ### Private Euclidean Block Helpers -/

section Helpers

private lemma real_norm_sq_eq_dotProduct {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma inner_eq_dotProduct {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma inner_toEuclideanLin_eq_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    ⟪y, A.toEuclideanLin x⟫_ℝ = y.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  rw [inner_eq_dotProduct]
  rfl

private lemma inner_transpose_toEuclideanLin_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (G : Matrix m n ℝ) (v : EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ m) :
    ⟪v, Gᵀ.toEuclideanLin y⟫_ℝ = ⟪G.toEuclideanLin v, y⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct, inner_eq_dotProduct]
  change v.ofLp ⬝ᵥ (Gᵀ *ᵥ y.ofLp) = (G *ᵥ v.ofLp) ⬝ᵥ y.ofLp
  rw [dotProduct_mulVec, vecMul_transpose]

private lemma norm_transpose_toEuclideanLin_sq_eq_inner {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (G : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    ‖Gᵀ.toEuclideanLin y‖ ^ 2 = ⟪y, (G * Gᵀ).toEuclideanLin y⟫_ℝ := by
  rw [real_norm_sq_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
  change (Gᵀ *ᵥ y.ofLp) ⬝ᵥ (Gᵀ *ᵥ y.ofLp) = y.ofLp ⬝ᵥ ((G * Gᵀ) *ᵥ y.ofLp)
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_transpose,
    dotProduct_comm]

private lemma l2_opNorm_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (G : Matrix m n ℝ) : ‖Gᵀ‖ = ‖G‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose G

private lemma norm_toEuclideanLin_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ :=
  A.l2_opNorm_mulVec x

private def fstVec {n m : Type*} (w : EuclideanSpace ℝ (n ⊕ m)) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i ↦ w.ofLp (Sum.inl i))

private def sndVec {n m : Type*} (w : EuclideanSpace ℝ (n ⊕ m)) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (fun j ↦ w.ofLp (Sum.inr j))

private def sumVec {n m : Type*} (z : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ (n ⊕ m) :=
  WithLp.toLp 2 (Sum.elim z.ofLp y.ofLp)

private lemma norm_sq_eq_fst_add_snd {n m : Type*} [Fintype n] [Fintype m]
    (w : EuclideanSpace ℝ (n ⊕ m)) :
    ‖w‖ ^ 2 = ‖fstVec w‖ ^ 2 + ‖sndVec w‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, fstVec, sndVec, Fintype.sum_sum_type]

private lemma norm_fstVec_le {n m : Type*} [Fintype n] [Fintype m]
    (w : EuclideanSpace ℝ (n ⊕ m)) : ‖fstVec w‖ ≤ ‖w‖ := by
  have hsq : ‖fstVec w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sq_eq_fst_add_snd]
    linarith [sq_nonneg ‖sndVec w‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_sndVec_le {n m : Type*} [Fintype n] [Fintype m]
    (w : EuclideanSpace ℝ (n ⊕ m)) : ‖sndVec w‖ ≤ ‖w‖ := by
  have hsq : ‖sndVec w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sq_eq_fst_add_snd]
    linarith [sq_nonneg ‖fstVec w‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_le_fstVec_add_sndVec {n m : Type*} [Fintype n] [Fintype m]
    (w : EuclideanSpace ℝ (n ⊕ m)) : ‖w‖ ≤ ‖fstVec w‖ + ‖sndVec w‖ := by
  have hsq : ‖w‖ ^ 2 ≤ (‖fstVec w‖ + ‖sndVec w‖) ^ 2 := by
    rw [norm_sq_eq_fst_add_snd]
    nlinarith [norm_nonneg (fstVec w), norm_nonneg (sndVec w)]
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma ofLp_eq_sumElim_fst_snd {n m : Type*} (w : EuclideanSpace ℝ (n ⊕ m)) :
    w.ofLp = Sum.elim (fstVec w).ofLp (sndVec w).ofLp := by
  funext x
  cases x <;> rfl

private lemma fstVec_saddleKKT {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (H : Matrix n n ℝ) (G : Matrix m n ℝ) (w : EuclideanSpace ℝ (n ⊕ m)) :
    fstVec ((Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)).toEuclideanLin w) =
      H.toEuclideanLin (fstVec w) + Gᵀ.toEuclideanLin (sndVec w) := by
  apply WithLp.ofLp_injective 2
  funext i
  change (Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ) *ᵥ w.ofLp) (Sum.inl i) =
    (H *ᵥ (fstVec w).ofLp + Gᵀ *ᵥ (sndVec w).ofLp) i
  rw [ofLp_eq_sumElim_fst_snd w, Matrix.fromBlocks_mulVec, Sum.elim_inl]
  rfl

private lemma sndVec_saddleKKT {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (H : Matrix n n ℝ) (G : Matrix m n ℝ) (w : EuclideanSpace ℝ (n ⊕ m)) :
    sndVec ((Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)).toEuclideanLin w) =
      G.toEuclideanLin (fstVec w) := by
  apply WithLp.ofLp_injective 2
  funext j
  change (Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ) *ᵥ w.ofLp) (Sum.inr j) =
    (G *ᵥ (fstVec w).ofLp) j
  rw [ofLp_eq_sumElim_fst_snd w, Matrix.fromBlocks_mulVec, Sum.elim_inr, Matrix.zero_mulVec,
    add_zero]
  rfl

private lemma norm_sumVec_zero_left {n m : Type*} [Fintype n] [Fintype m]
    (y : EuclideanSpace ℝ m) : ‖sumVec (0 : EuclideanSpace ℝ n) y‖ = ‖y‖ := by
  have hsq : ‖sumVec (0 : EuclideanSpace ℝ n) y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_eq_fst_add_snd]
    have h1 : fstVec (sumVec (0 : EuclideanSpace ℝ n) y) = 0 := by
      apply WithLp.ofLp_injective 2; rfl
    have h2 : sndVec (sumVec (0 : EuclideanSpace ℝ n) y) = y := by
      apply WithLp.ofLp_injective 2; rfl
    rw [h1, h2, norm_zero, zero_pow two_ne_zero, zero_add]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end Helpers

/-! ### 1. Smallest Row Singular Value `Matrix.minRowSingularValue` -/

section MinRowSingularValue

/-- For any real rectangular matrix `G : Matrix m n ℝ`, its row Gram matrix `G * Gᵀ` is positive
semidefinite. -/
theorem posSemidef_mul_transpose_self' {m n : Type*} [Finite m] [Fintype n]
    (G : Matrix m n ℝ) : (G * Gᵀ).PosSemidef := by
  simpa only [Matrix.transpose_transpose] using Matrix.posSemidef_transpose_mul_self Gᵀ

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [Nonempty m]

/-- The smallest row singular value of a real matrix `G : Matrix m n ℝ` with nonempty row index
type `m`, defined as `√(λ_min(G * Gᵀ))`. -/
noncomputable def minRowSingularValue (G : Matrix m n ℝ) : ℝ :=
  Real.sqrt ((posSemidef_mul_transpose_self' G).isHermitian.eigenvalues₀
    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)

/-- Definitional unfolding of `Matrix.minRowSingularValue`. -/
theorem minRowSingularValue_def (G : Matrix m n ℝ) :
    G.minRowSingularValue =
      Real.sqrt ((posSemidef_mul_transpose_self' G).isHermitian.eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  rw [minRowSingularValue]

/-- The smallest row singular value is always nonnegative. -/
theorem minRowSingularValue_nonneg (G : Matrix m n ℝ) : 0 ≤ G.minRowSingularValue :=
  Real.sqrt_nonneg _

/-- The square of `G.minRowSingularValue` equals the smallest eigenvalue of `G * Gᵀ`. -/
theorem minRowSingularValue_sq (G : Matrix m n ℝ) :
    G.minRowSingularValue ^ 2 =
      (posSemidef_mul_transpose_self' G).isHermitian.eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  Real.sq_sqrt ((posSemidef_mul_transpose_self' G).eigenvalues₀_nonneg _)

/-- Rayleigh lower bound for the row Gram matrix:
`G.minRowSingularValue ^ 2 * ‖y‖ ^ 2 ≤ ⟪y, (G * Gᵀ) y⟫_ℝ`. -/
theorem minRowSingularValue_sq_mul_norm_sq_le_inner_mul_transpose (G : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) :
    G.minRowSingularValue ^ 2 * ‖y‖ ^ 2 ≤ ⟪y, (G * Gᵀ).toEuclideanLin y⟫_ℝ := by
  rw [minRowSingularValue_sq]
  have hH := (posSemidef_mul_transpose_self' G).isHermitian
  exact hH.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin y

/-- Transpose norm lower bound: `G.minRowSingularValue * ‖y‖ ≤ ‖Gᵀ y‖`. -/
theorem minRowSingularValue_mul_norm_le_norm_transpose_mulVec (G : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) :
    G.minRowSingularValue * ‖y‖ ≤ ‖Gᵀ.toEuclideanLin y‖ := by
  have hsq : (G.minRowSingularValue * ‖y‖) ^ 2 ≤ ‖Gᵀ.toEuclideanLin y‖ ^ 2 := by
    rw [mul_pow, norm_transpose_toEuclideanLin_sq_eq_inner]
    exact minRowSingularValue_sq_mul_norm_sq_le_inner_mul_transpose G y
  exact (sq_le_sq₀ (mul_nonneg (minRowSingularValue_nonneg G) (norm_nonneg y))
    (norm_nonneg _)).mp hsq

/-- Variational lower bound: if `σ ≥ 0` satisfies `σ * ‖y‖ ≤ ‖Gᵀ y‖` for all `y`, then
`σ ≤ G.minRowSingularValue`. -/
theorem le_minRowSingularValue_of_forall {G : Matrix m n ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (h : ∀ y : EuclideanSpace ℝ m, σ * ‖y‖ ≤ ‖Gᵀ.toEuclideanLin y‖) :
    σ ≤ G.minRowSingularValue := by
  have hS : (G * Gᵀ).PosSemidef := posSemidef_mul_transpose_self' G
  have hT := isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  let idx : Fin (Fintype.card m) := ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let v : EuclideanSpace ℝ m := b idx
  have hv_norm : ‖v‖ = 1 := b.orthonormal.1 idx
  have hv_eig : (G * Gᵀ).toEuclideanLin v = hS.isHermitian.eigenvalues₀ idx • v :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace idx
  have hsq : σ ^ 2 ≤ G.minRowSingularValue ^ 2 := by
    have h1 : σ ≤ ‖Gᵀ.toEuclideanLin v‖ := by
      simpa only [hv_norm, mul_one] using h v
    have h2 : σ ^ 2 ≤ ‖Gᵀ.toEuclideanLin v‖ ^ 2 :=
      (sq_le_sq₀ hσ (norm_nonneg _)).mpr h1
    rw [norm_transpose_toEuclideanLin_sq_eq_inner, hv_eig, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one] at h2
    rwa [minRowSingularValue_sq]
  exact (sq_le_sq₀ hσ (minRowSingularValue_nonneg G)).mp hsq

/-- Positivity criterion: if `σ > 0` satisfies `σ * ‖y‖ ≤ ‖Gᵀ y‖` for all `y`, then
`0 < G.minRowSingularValue`. -/
theorem minRowSingularValue_pos_of_forall {G : Matrix m n ℝ} {σ : ℝ} (hσ : 0 < σ)
    (h : ∀ y : EuclideanSpace ℝ m, σ * ‖y‖ ≤ ‖Gᵀ.toEuclideanLin y‖) :
    0 < G.minRowSingularValue :=
  hσ.trans_le (le_minRowSingularValue_of_forall hσ.le h)

/-- Gram operator lower bound on the image of `Gᵀ`:
`G.minRowSingularValue ^ 2 * ‖Gᵀ y‖ ^ 2 ≤ ‖(G * Gᵀ) y‖ ^ 2`. -/
theorem minRowSingularValue_sq_mul_norm_sq_le_norm_mul_transpose_mulVec (G : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) :
    G.minRowSingularValue ^ 2 * ‖Gᵀ.toEuclideanLin y‖ ^ 2 ≤ ‖(G * Gᵀ).toEuclideanLin y‖ ^ 2 := by
  have hS : (G * Gᵀ).PosSemidef := posSemidef_mul_transpose_self' G
  have hT := isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let idx : Fin (Fintype.card m) := ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hGty : ‖Gᵀ.toEuclideanLin y‖ ^ 2 =
      ∑ k : Fin (Fintype.card m), hS.isHermitian.eigenvalues₀ k * ‖b.repr y k‖ ^ 2 := by
    rw [norm_transpose_toEuclideanLin_sq_eq_inner, real_inner_comm]
    simpa only [RCLike.re_to_real, IsHermitian.eigenvalues₀] using
      hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace y
  have hSy : ‖(G * Gᵀ).toEuclideanLin y‖ ^ 2 =
      ∑ k : Fin (Fintype.card m), (hS.isHermitian.eigenvalues₀ k) ^ 2 * ‖b.repr y k‖ ^ 2 := by
    have h := LinearMap.sq_norm_apply_eq_sum_of_eigenbasis (G * Gᵀ).toEuclideanLin b
      (hT.apply_eigenvectorBasis finrank_euclideanSpace) y
    simpa only [RCLike.norm_ofReal, sq_abs, IsHermitian.eigenvalues₀] using h
  rw [minRowSingularValue_sq, hGty, hSy, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hmin_le : hS.isHermitian.eigenvalues₀ idx ≤ hS.isHermitian.eigenvalues₀ k :=
    hS.isHermitian.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp [idx]; have := k.isLt; omega)
  have hk_nonneg : 0 ≤ hS.isHermitian.eigenvalues₀ k := hS.eigenvalues₀_nonneg k
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [sq]
  exact mul_le_mul_of_nonneg_right hmin_le hk_nonneg

/-- Positive smallest row singular value implies full row rank. -/
theorem hasFullRowRank_of_minRowSingularValue_pos {G : Matrix m n ℝ}
    (hσ : 0 < G.minRowSingularValue) : G.HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
  intro y₁ y₂ hy
  let d : EuclideanSpace ℝ m := WithLp.toLp 2 (y₁ - y₂)
  have hGd : Gᵀ.toEuclideanLin d = 0 := by
    apply WithLp.ofLp_injective 2
    change Gᵀ *ᵥ (y₁ - y₂) = 0
    rw [Matrix.mulVec_sub, hy, sub_self]
  have hle : G.minRowSingularValue * ‖d‖ ≤ 0 := by
    have h1 := minRowSingularValue_mul_norm_le_norm_transpose_mulVec G d
    rwa [hGd, norm_zero] at h1
  have hd0 : ‖d‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hσ) (norm_nonneg d)
  have hdiff : d = 0 := norm_eq_zero.mp hd0
  exact sub_eq_zero.mp (congrArg WithLp.ofLp hdiff)

/-- Positive smallest row singular value implies invertibility of the row Gram matrix `G * Gᵀ`. -/
theorem isUnit_mul_transpose_of_minRowSingularValue_pos {G : Matrix m n ℝ}
    (hσ : 0 < G.minRowSingularValue) : IsUnit (G * Gᵀ) := by
  have hpos : 0 < (posSemidef_mul_transpose_self' G).isHermitian.eigenvalues₀
      ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    rw [← minRowSingularValue_sq]
    exact sq_pos_of_pos hσ
  exact (posSemidef_mul_transpose_self' G).isUnit_of_eigenvalues₀_last_pos hpos

/-- Inverse Gram operator-norm bound: when `0 < G.minRowSingularValue`,
`‖(G * Gᵀ)⁻¹‖ ≤ (G.minRowSingularValue ^ 2)⁻¹`. -/
theorem l2_opNorm_inv_mul_transpose_le_inv_minRowSingularValue_sq {G : Matrix m n ℝ}
    (hσ : 0 < G.minRowSingularValue) :
    ‖(G * Gᵀ)⁻¹‖ ≤ (G.minRowSingularValue ^ 2)⁻¹ := by
  have hu : IsUnit (G * Gᵀ) := isUnit_mul_transpose_of_minRowSingularValue_pos hσ
  have hσ2 : 0 < G.minRowSingularValue ^ 2 := sq_pos_of_pos hσ
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ2.le) fun r ↦ ?_
  change ‖(G * Gᵀ)⁻¹.toEuclideanLin r‖ ≤ (G.minRowSingularValue ^ 2)⁻¹ * ‖r‖
  set y : EuclideanSpace ℝ m := (G * Gᵀ)⁻¹.toEuclideanLin r
  have hSy : (G * Gᵀ).toEuclideanLin y = r := by
    apply WithLp.ofLp_injective 2
    change (G * Gᵀ) *ᵥ ((G * Gᵀ)⁻¹ *ᵥ r.ofLp) = r.ofLp
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv (G * Gᵀ) ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]
  have hlow : G.minRowSingularValue ^ 2 * ‖y‖ ≤ ‖r‖ := by
    have h1 := (posSemidef_mul_transpose_self' G).eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin
        y
    rwa [← minRowSingularValue_sq, hSy] at h1
  calc ‖y‖ = (G.minRowSingularValue ^ 2)⁻¹ * (G.minRowSingularValue ^ 2 * ‖y‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hσ2.ne', one_mul]
    _ ≤ (G.minRowSingularValue ^ 2)⁻¹ * ‖r‖ :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hσ2.le)

/-- Upper bound by the Euclidean operator norm: `G.minRowSingularValue ≤ ‖G‖`. -/
theorem minRowSingularValue_le_l2_opNorm [DecidableEq n] (G : Matrix m n ℝ) :
    G.minRowSingularValue ≤ ‖G‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  let y : EuclideanSpace ℝ m := EuclideanSpace.single i₀ (1 : ℝ)
  have hy : ‖y‖ = 1 := by simp [y]
  calc G.minRowSingularValue
      = G.minRowSingularValue * ‖y‖ := by rw [hy, mul_one]
    _ ≤ ‖Gᵀ.toEuclideanLin y‖ := minRowSingularValue_mul_norm_le_norm_transpose_mulVec G y
    _ ≤ ‖Gᵀ‖ * ‖y‖ := norm_toEuclideanLin_le_l2_opNorm Gᵀ y
    _ = ‖G‖ := by rw [hy, mul_one, l2_opNorm_transpose_eq]

/-- Bridge to `Optimization.HasGramBounds`: positive smallest row singular value yields two-sided
Gram bounds `G.minRowSingularValue ^ 2 * I ⪯ G * Gᵀ ⪯ ‖G‖ ^ 2 * I`. -/
theorem hasGramBounds_of_minRowSingularValue_pos [DecidableEq n] {G : Matrix m n ℝ}
    (hσ : 0 < G.minRowSingularValue) :
    Optimization.HasGramBounds G (G.minRowSingularValue ^ 2) (‖G‖ ^ 2) := by
  rw [Optimization.hasGramBounds_iff]
  have hGpos : 0 < ‖G‖ := hσ.trans_le (minRowSingularValue_le_l2_opNorm G)
  refine ⟨sq_pos_of_pos hσ, sq_pos_of_pos hGpos, fun u ↦ ?_⟩
  let y : EuclideanSpace ℝ m := WithLp.toLp 2 u
  have hy_dot : ‖y‖ ^ 2 = u ⬝ᵥ u := real_norm_sq_eq_dotProduct y
  have hinner : ⟪y, (G * Gᵀ).toEuclideanLin y⟫_ℝ = u ⬝ᵥ ((G * Gᵀ) *ᵥ u) :=
    inner_toEuclideanLin_eq_dotProduct (G * Gᵀ) y y
  constructor
  · rw [← hy_dot, ← hinner]
    exact minRowSingularValue_sq_mul_norm_sq_le_inner_mul_transpose G y
  · rw [← hy_dot, ← hinner, ← norm_transpose_toEuclideanLin_sq_eq_inner]
    have hup : ‖Gᵀ.toEuclideanLin y‖ ≤ ‖G‖ * ‖y‖ := by
      simpa only [l2_opNorm_transpose_eq] using norm_toEuclideanLin_le_l2_opNorm Gᵀ y
    calc ‖Gᵀ.toEuclideanLin y‖ ^ 2
        ≤ (‖G‖ * ‖y‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg G) (norm_nonneg y))).mpr hup
      _ = ‖G‖ ^ 2 * ‖y‖ ^ 2 := mul_pow ‖G‖ ‖y‖ 2

end MinRowSingularValue

/-! ### 2. Saddle-Point KKT Matrix Norm, Invertibility, and Inverse Norm Bound -/

section SaddleKKT

/-- A saddle-point KKT matrix `fromBlocks H Gᵀ G 0` is symmetric whenever `H` is symmetric. -/
theorem isSymm_saddleKKT {n m : Type*} {H : Matrix n n ℝ} (hH : H.IsSymm) (G : Matrix m n ℝ) :
    (Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, hH.eq, Matrix.transpose_transpose,
    Matrix.transpose_zero]

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Euclidean operator-norm upper bound for saddle-point KKT matrices:
`‖fromBlocks H Gᵀ G 0‖ ≤ ‖H‖ + ‖G‖`. -/
theorem l2_opNorm_saddleKKT_le (H : Matrix n n ℝ) (G : Matrix m n ℝ) :
    ‖Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)‖ ≤ ‖H‖ + ‖G‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (norm_nonneg H) (norm_nonneg G)) fun w ↦ ?_
  change ‖(Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)).toEuclideanLin w‖ ≤ (‖H‖ + ‖G‖) * ‖w‖
  have h1 : ‖fstVec ((Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)).toEuclideanLin w)‖ ≤
      ‖H‖ * ‖fstVec w‖ + ‖G‖ * ‖sndVec w‖ := by
    rw [fstVec_saddleKKT]
    refine (norm_add_le _ _).trans (add_le_add (norm_toEuclideanLin_le_l2_opNorm H (fstVec w)) ?_)
    simpa only [l2_opNorm_transpose_eq] using norm_toEuclideanLin_le_l2_opNorm Gᵀ (sndVec w)
  have h2 : ‖sndVec ((Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)).toEuclideanLin w)‖ ≤
      ‖G‖ * ‖fstVec w‖ := by
    rw [sndVec_saddleKKT]
    exact norm_toEuclideanLin_le_l2_opNorm G (fstVec w)
  have hsq : ‖(Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)).toEuclideanLin w‖ ^ 2 ≤
      ((‖H‖ + ‖G‖) * ‖w‖) ^ 2 := by
    rw [norm_sq_eq_fst_add_snd, mul_pow, norm_sq_eq_fst_add_snd w]
    have h1sq : ‖fstVec ((Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)).toEuclideanLin w)‖ ^ 2 ≤
        (‖H‖ * ‖fstVec w‖ + ‖G‖ * ‖sndVec w‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
    have h2sq : ‖sndVec ((Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)).toEuclideanLin w)‖ ^ 2 ≤
        (‖G‖ * ‖fstVec w‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h2
    have halg : (‖H‖ * ‖fstVec w‖ + ‖G‖ * ‖sndVec w‖) ^ 2 + (‖G‖ * ‖fstVec w‖) ^ 2 ≤
        (‖H‖ + ‖G‖) ^ 2 * (‖fstVec w‖ ^ 2 + ‖sndVec w‖ ^ 2) := by
      have hdiff :
          (‖H‖ + ‖G‖) ^ 2 * (‖fstVec w‖ ^ 2 + ‖sndVec w‖ ^ 2) -
            ((‖H‖ * ‖fstVec w‖ + ‖G‖ * ‖sndVec w‖) ^ 2 + (‖G‖ * ‖fstVec w‖) ^ 2) =
          ‖H‖ * ‖G‖ * (‖fstVec w‖ - ‖sndVec w‖) ^ 2 +
            ‖H‖ * ‖G‖ * (‖fstVec w‖ ^ 2 + ‖sndVec w‖ ^ 2) +
            ‖H‖ ^ 2 * ‖sndVec w‖ ^ 2 := by
        ring
      have hnn : 0 ≤ ‖H‖ * ‖G‖ * (‖fstVec w‖ - ‖sndVec w‖) ^ 2 +
          ‖H‖ * ‖G‖ * (‖fstVec w‖ ^ 2 + ‖sndVec w‖ ^ 2) + ‖H‖ ^ 2 * ‖sndVec w‖ ^ 2 := by
        positivity
      linarith
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (add_nonneg (norm_nonneg H) (norm_nonneg G))
    (norm_nonneg w))).mp hsq

/-- Lower bound on the Euclidean operator norm of a saddle-point KKT matrix by the smallest row
singular value of `G`: `G.minRowSingularValue ≤ ‖fromBlocks H Gᵀ G 0‖`. -/
theorem minRowSingularValue_le_l2_opNorm_saddleKKT [Nonempty m]
    (H : Matrix n n ℝ) (G : Matrix m n ℝ) :
    G.minRowSingularValue ≤ ‖Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)‖ := by
  obtain ⟨j₀⟩ := ‹Nonempty m›
  let y : EuclideanSpace ℝ m := EuclideanSpace.single j₀ (1 : ℝ)
  have hy : ‖y‖ = 1 := by simp [y]
  let w : EuclideanSpace ℝ (n ⊕ m) := sumVec 0 y
  have hw : ‖w‖ = 1 := by rw [norm_sumVec_zero_left, hy]
  have hfst : fstVec ((Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)).toEuclideanLin w) =
      Gᵀ.toEuclideanLin y := by
    rw [fstVec_saddleKKT]
    have h0 : fstVec w = 0 := by apply WithLp.ofLp_injective 2; rfl
    have h1 : sndVec w = y := by apply WithLp.ofLp_injective 2; rfl
    rw [h0, h1, map_zero, zero_add]
  calc G.minRowSingularValue
      = G.minRowSingularValue * ‖y‖ := by rw [hy, mul_one]
    _ ≤ ‖Gᵀ.toEuclideanLin y‖ := minRowSingularValue_mul_norm_le_norm_transpose_mulVec G y
    _ = ‖fstVec ((Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)).toEuclideanLin w)‖ := by rw [hfst]
    _ ≤ ‖(Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)).toEuclideanLin w‖ := norm_fstVec_le _
    _ ≤ ‖Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)‖ * ‖w‖ :=
        norm_toEuclideanLin_le_l2_opNorm _ w
    _ = ‖Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)‖ := by rw [hw, mul_one]

/-- **Saddle-point KKT invertibility** (Nocedal--Wright Lemma 16.1; Benzi--Golub--Liesen):
if `H` is coercive on `ker G` with constant `γ > 0` and `Gᵀ.mulVec` is injective, then the block
KKT matrix `fromBlocks H Gᵀ G 0` is invertible. Note that symmetry of `H` is not required. -/
theorem isUnit_saddleKKT {H : Matrix n n ℝ} {G : Matrix m n ℝ} {γ : ℝ}
    (hγ : 0 < γ)
    (hRH : ∀ v : EuclideanSpace ℝ n, G.toEuclideanLin v = 0 →
      γ * ‖v‖ ^ 2 ≤ ⟪v, H.toEuclideanLin v⟫_ℝ)
    (hG : Function.Injective Gᵀ.mulVec) :
    IsUnit (Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)) := by
  let K : Matrix (n ⊕ m) (n ⊕ m) ℝ := Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)
  have hinj : Function.Injective K.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro w₀ hw₀
    let w : EuclideanSpace ℝ (n ⊕ m) := WithLp.toLp 2 w₀
    have hKw : K.toEuclideanLin w = 0 := by
      apply WithLp.ofLp_injective 2
      exact hw₀
    have h1 : H.toEuclideanLin (fstVec w) + Gᵀ.toEuclideanLin (sndVec w) = 0 := by
      rw [← fstVec_saddleKKT, hKw]; apply WithLp.ofLp_injective 2; rfl
    have h2 : G.toEuclideanLin (fstVec w) = 0 := by
      rw [← sndVec_saddleKKT, hKw]; apply WithLp.ofLp_injective 2; rfl
    have hinner : ⟪fstVec w, H.toEuclideanLin (fstVec w)⟫_ℝ = 0 := by
      have h0 : ⟪fstVec w, H.toEuclideanLin (fstVec w) + Gᵀ.toEuclideanLin (sndVec w)⟫_ℝ = 0 := by
        rw [h1, inner_zero_right]
      rw [inner_add_right, inner_transpose_toEuclideanLin_eq, h2, inner_zero_left, add_zero] at h0
      exact h0
    have hle : γ * ‖fstVec w‖ ^ 2 ≤ 0 := by
      have hco := hRH (fstVec w) h2
      rwa [hinner] at hco
    have hfst0 : fstVec w = 0 := by
      have hsq0 : ‖fstVec w‖ ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hle hγ) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hsnd0 : sndVec w = 0 := by
      rw [hfst0, map_zero, zero_add] at h1
      have hGt : Gᵀ *ᵥ (sndVec w).ofLp = Gᵀ *ᵥ (0 : m → ℝ) := by
        rw [Matrix.mulVec_zero]
        exact congrArg WithLp.ofLp h1
      exact WithLp.ofLp_injective 2 (hG hGt)
    have hw0 : w = 0 := by
      apply WithLp.ofLp_injective 2
      rw [ofLp_eq_sumElim_fst_snd w, hfst0, hsnd0]
      funext x; cases x <;> rfl
    exact congrArg WithLp.ofLp hw0
  have hbij : Function.Bijective K.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_mulVecLin K]
  exact (LinearEquiv.ofBijective K.mulVecLin hbij).isUnit_det'

omit [DecidableEq n] in
private lemma injective_transpose_mulVec_of_lower_bound {G : Matrix m n ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hG : ∀ y : EuclideanSpace ℝ m, σ * ‖y‖ ≤ ‖Gᵀ.toEuclideanLin y‖) :
    Function.Injective Gᵀ.mulVec := by
  intro y₁ y₂ hy
  let d : EuclideanSpace ℝ m := WithLp.toLp 2 (y₁ - y₂)
  have hGd : Gᵀ.toEuclideanLin d = 0 := by
    apply WithLp.ofLp_injective 2
    change Gᵀ *ᵥ (y₁ - y₂) = 0
    rw [Matrix.mulVec_sub, hy, sub_self]
  have hle : σ * ‖d‖ ≤ 0 := by
    have h1 := hG d
    rwa [hGd, norm_zero] at h1
  have hd0 : d = 0 :=
    norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hσ) (norm_nonneg d))
  exact sub_eq_zero.mp (congrArg WithLp.ofLp hd0)

/-- **Quantitative saddle-point KKT solution bound**: if `H` is coercive on `ker G` with constant
`γ > 0` and `Gᵀ` is bounded below by `σ > 0`, then every solution `w` of
`(fromBlocks H Gᵀ G 0) w = r` satisfies
`‖w‖ ≤ (1 / γ + 2 / σ + 2 * ‖H‖ / (σ * γ) + ‖H‖ / σ ^ 2 + ‖H‖ ^ 2 / (σ ^ 2 * γ)) * ‖r‖`. -/
theorem norm_solution_saddleKKT_le {H : Matrix n n ℝ} {G : Matrix m n ℝ} {γ σ : ℝ}
    (hγ : 0 < γ)
    (hRH : ∀ v : EuclideanSpace ℝ n, G.toEuclideanLin v = 0 →
      γ * ‖v‖ ^ 2 ≤ ⟪v, H.toEuclideanLin v⟫_ℝ)
    (hσ : 0 < σ)
    (hG : ∀ y : EuclideanSpace ℝ m, σ * ‖y‖ ≤ ‖Gᵀ.toEuclideanLin y‖)
    {w r : EuclideanSpace ℝ (n ⊕ m)}
    (hw : (Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)).toEuclideanLin w = r) :
    ‖w‖ ≤ (1 / γ + 2 / σ + 2 * ‖H‖ / (σ * γ) + ‖H‖ / σ ^ 2 + ‖H‖ ^ 2 / (σ ^ 2 * γ)) * ‖r‖ := by
  have hinj : Function.Injective Gᵀ.mulVec := injective_transpose_mulVec_of_lower_bound hσ hG
  have hfull : G.HasFullRowRank := Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mpr hinj
  have hGramUnit : IsUnit (G * Gᵀ) := hfull.posDef_mul_transpose.isUnit
  set z : EuclideanSpace ℝ n := fstVec w
  set lam : EuclideanSpace ℝ m := sndVec w
  set r₁ : EuclideanSpace ℝ n := fstVec r
  set r₂ : EuclideanSpace ℝ m := sndVec r
  have hEq1 : H.toEuclideanLin z + Gᵀ.toEuclideanLin lam = r₁ := by
    rw [← fstVec_saddleKKT H G w, hw]
  have hEq2 : G.toEuclideanLin z = r₂ := by
    rw [← sndVec_saddleKKT H G w, hw]
  have hr₁ : ‖r₁‖ ≤ ‖r‖ := norm_fstVec_le r
  have hr₂ : ‖r₂‖ ≤ ‖r‖ := norm_sndVec_le r
  set y : EuclideanSpace ℝ m := (G * Gᵀ)⁻¹.toEuclideanLin r₂
  set u : EuclideanSpace ℝ n := Gᵀ.toEuclideanLin y
  set v : EuclideanSpace ℝ n := z - u
  have hGu : G.toEuclideanLin u = r₂ := by
    apply WithLp.ofLp_injective 2
    change G *ᵥ (Gᵀ *ᵥ ((G * Gᵀ)⁻¹ *ᵥ r₂.ofLp)) = r₂.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv (G * Gᵀ) ((Matrix.isUnit_iff_isUnit_det _).mp hGramUnit),
      Matrix.one_mulVec]
  have hGv : G.toEuclideanLin v = 0 := by
    simp only [v, map_sub, hEq2, hGu, sub_self]
  have hu_le : ‖u‖ ≤ ‖r₂‖ / σ := by
    have hSy : (G * Gᵀ).toEuclideanLin y = r₂ := by
      apply WithLp.ofLp_injective 2
      change (G * Gᵀ) *ᵥ ((G * Gᵀ)⁻¹ *ᵥ r₂.ofLp) = r₂.ofLp
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv (G * Gᵀ) ((Matrix.isUnit_iff_isUnit_det _).mp hGramUnit),
        Matrix.one_mulVec]
    have hu_sq : ‖u‖ ^ 2 ≤ ‖y‖ * ‖r₂‖ := by
      calc ‖u‖ ^ 2 = ⟪y, (G * Gᵀ).toEuclideanLin y⟫_ℝ :=
            norm_transpose_toEuclideanLin_sq_eq_inner G y
        _ = ⟪y, r₂⟫_ℝ := by rw [hSy]
        _ ≤ ‖y‖ * ‖r₂‖ := real_inner_le_norm y r₂
    have hy_le : σ * ‖y‖ ≤ ‖u‖ := hG y
    have hmul : σ * ‖u‖ ≤ ‖r₂‖ := by
      by_cases hu0 : ‖u‖ = 0
      · rw [hu0, mul_zero]; exact norm_nonneg r₂
      · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
        have hstep : ‖u‖ * (σ * ‖u‖) ≤ ‖u‖ * ‖r₂‖ := by
          calc ‖u‖ * (σ * ‖u‖) = σ * ‖u‖ ^ 2 := by ring
            _ ≤ σ * (‖y‖ * ‖r₂‖) := mul_le_mul_of_nonneg_left hu_sq hσ.le
            _ = (σ * ‖y‖) * ‖r₂‖ := by ring
            _ ≤ ‖u‖ * ‖r₂‖ := mul_le_mul_of_nonneg_right hy_le (norm_nonneg r₂)
        exact le_of_mul_le_mul_left hstep hpos
    exact (le_div_iff₀ hσ).mpr (by linarith)
  have hu_r : ‖u‖ ≤ (1 / σ) * ‖r‖ := by
    calc ‖u‖ ≤ ‖r₂‖ / σ := hu_le
      _ ≤ ‖r‖ / σ := div_le_div_of_nonneg_right hr₂ hσ.le
      _ = (1 / σ) * ‖r‖ := by ring
  have hv_le : ‖v‖ ≤ (1 / γ + ‖H‖ / (σ * γ)) * ‖r‖ := by
    have hHv : H.toEuclideanLin v = r₁ - H.toEuclideanLin u - Gᵀ.toEuclideanLin lam := by
      have hz : z = u + v := by simp [v]
      have hsum : H.toEuclideanLin u + H.toEuclideanLin v + Gᵀ.toEuclideanLin lam = r₁ := by
        rw [← map_add, ← hz]; exact hEq1
      calc H.toEuclideanLin v
          = (H.toEuclideanLin u + H.toEuclideanLin v + Gᵀ.toEuclideanLin lam) -
              H.toEuclideanLin u - Gᵀ.toEuclideanLin lam := by abel
        _ = r₁ - H.toEuclideanLin u - Gᵀ.toEuclideanLin lam := by rw [hsum]
    have hco : γ * ‖v‖ ^ 2 ≤ ‖v‖ * (‖r₁‖ + ‖H‖ * ‖u‖) := by
      calc γ * ‖v‖ ^ 2 ≤ ⟪v, H.toEuclideanLin v⟫_ℝ := hRH v hGv
        _ = ⟪v, r₁ - H.toEuclideanLin u⟫_ℝ - ⟪v, Gᵀ.toEuclideanLin lam⟫_ℝ := by
            rw [hHv, inner_sub_right]
        _ = ⟪v, r₁ - H.toEuclideanLin u⟫_ℝ := by
            rw [inner_transpose_toEuclideanLin_eq, hGv, inner_zero_left, sub_zero]
        _ ≤ ‖v‖ * ‖r₁ - H.toEuclideanLin u‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖r₁‖ + ‖H.toEuclideanLin u‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg v)
        _ ≤ ‖v‖ * (‖r₁‖ + ‖H‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (norm_toEuclideanLin_le_l2_opNorm H u))
              (norm_nonneg v)
    have hgv : γ * ‖v‖ ≤ ‖r₁‖ + ‖H‖ * ‖u‖ := by
      by_cases hv0 : ‖v‖ = 0
      · rw [hv0, mul_zero]; positivity
      · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
        exact le_of_mul_le_mul_left (by nlinarith : ‖v‖ * (γ * ‖v‖) ≤ ‖v‖ * (‖r₁‖ + ‖H‖ * ‖u‖)) hpos
    have hbound : ‖r₁‖ + ‖H‖ * ‖u‖ ≤ (1 + ‖H‖ / σ) * ‖r‖ := by
      have hHu : ‖H‖ * ‖u‖ ≤ ‖H‖ * ((1 / σ) * ‖r‖) :=
        mul_le_mul_of_nonneg_left hu_r (norm_nonneg H)
      have hEq : ‖r‖ + ‖H‖ * ((1 / σ) * ‖r‖) = (1 + ‖H‖ / σ) * ‖r‖ := by ring
      linarith
    have hdiv : ‖v‖ ≤ ((1 + ‖H‖ / σ) * ‖r‖) / γ :=
      (le_div_iff₀ hγ).mpr (by linarith)
    calc ‖v‖ ≤ ((1 + ‖H‖ / σ) * ‖r‖) / γ := hdiv
      _ = (1 / γ + ‖H‖ / (σ * γ)) * ‖r‖ := by field_simp
  have hz_le : ‖z‖ ≤ (1 / γ + 1 / σ + ‖H‖ / (σ * γ)) * ‖r‖ := by
    have hz_eq : z = u + v := by simp [v]
    calc ‖z‖ = ‖u + v‖ := by rw [hz_eq]
      _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      _ ≤ (1 / σ) * ‖r‖ + (1 / γ + ‖H‖ / (σ * γ)) * ‖r‖ := add_le_add hu_r hv_le
      _ = (1 / γ + 1 / σ + ‖H‖ / (σ * γ)) * ‖r‖ := by ring
  have hlam_le :
      ‖lam‖ ≤ (1 / σ + ‖H‖ / (σ * γ) + ‖H‖ / σ ^ 2 + ‖H‖ ^ 2 / (σ ^ 2 * γ)) * ‖r‖ := by
    have hGt_eq : Gᵀ.toEuclideanLin lam = r₁ - H.toEuclideanLin z := by
      calc Gᵀ.toEuclideanLin lam
          = (H.toEuclideanLin z + Gᵀ.toEuclideanLin lam) - H.toEuclideanLin z := by abel
        _ = r₁ - H.toEuclideanLin z := by rw [hEq1]
    have hσlam : σ * ‖lam‖ ≤
        (1 + ‖H‖ * (1 / γ + 1 / σ + ‖H‖ / (σ * γ))) * ‖r‖ := by
      calc σ * ‖lam‖ ≤ ‖Gᵀ.toEuclideanLin lam‖ := hG lam
        _ = ‖r₁ - H.toEuclideanLin z‖ := by rw [hGt_eq]
        _ ≤ ‖r₁‖ + ‖H.toEuclideanLin z‖ := norm_sub_le _ _
        _ ≤ ‖r‖ + ‖H‖ * ‖z‖ := add_le_add hr₁ (norm_toEuclideanLin_le_l2_opNorm H z)
        _ ≤ ‖r‖ + ‖H‖ * ((1 / γ + 1 / σ + ‖H‖ / (σ * γ)) * ‖r‖) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hz_le (norm_nonneg H))
        _ = (1 + ‖H‖ * (1 / γ + 1 / σ + ‖H‖ / (σ * γ))) * ‖r‖ := by ring
    have hdiv : ‖lam‖ ≤ ((1 + ‖H‖ * (1 / γ + 1 / σ + ‖H‖ / (σ * γ))) * ‖r‖) / σ :=
      (le_div_iff₀ hσ).mpr (by linarith)
    calc ‖lam‖ ≤ ((1 + ‖H‖ * (1 / γ + 1 / σ + ‖H‖ / (σ * γ))) * ‖r‖) / σ := hdiv
      _ = (1 / σ + ‖H‖ / (σ * γ) + ‖H‖ / σ ^ 2 + ‖H‖ ^ 2 / (σ ^ 2 * γ)) * ‖r‖ := by
          field_simp; ring
  calc ‖w‖ ≤ ‖z‖ + ‖lam‖ := norm_le_fstVec_add_sndVec w
    _ ≤ (1 / γ + 1 / σ + ‖H‖ / (σ * γ)) * ‖r‖ +
          (1 / σ + ‖H‖ / (σ * γ) + ‖H‖ / σ ^ 2 + ‖H‖ ^ 2 / (σ ^ 2 * γ)) * ‖r‖ :=
        add_le_add hz_le hlam_le
    _ = (1 / γ + 2 / σ + 2 * ‖H‖ / (σ * γ) + ‖H‖ / σ ^ 2 + ‖H‖ ^ 2 / (σ ^ 2 * γ)) * ‖r‖ := by
        ring

/-- **Explicit inverse operator-norm bound for saddle-point KKT matrices**:
if `H` is coercive on `ker G` with constant `γ > 0` and `Gᵀ` is bounded below by `σ > 0`, then
`‖(fromBlocks H Gᵀ G 0)⁻¹‖ ≤ 1 / γ + 2 / σ + 2 * ‖H‖ / (σ * γ) + ‖H‖ / σ ^ 2`
`+ ‖H‖ ^ 2 / (σ ^ 2 * γ)`. -/
theorem l2_opNorm_inv_saddleKKT_le {H : Matrix n n ℝ} {G : Matrix m n ℝ} {γ σ : ℝ}
    (hγ : 0 < γ)
    (hRH : ∀ v : EuclideanSpace ℝ n, G.toEuclideanLin v = 0 →
      γ * ‖v‖ ^ 2 ≤ ⟪v, H.toEuclideanLin v⟫_ℝ)
    (hσ : 0 < σ)
    (hG : ∀ y : EuclideanSpace ℝ m, σ * ‖y‖ ≤ ‖Gᵀ.toEuclideanLin y‖) :
    ‖(Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ))⁻¹‖ ≤
      1 / γ + 2 / σ + 2 * ‖H‖ / (σ * γ) + ‖H‖ / σ ^ 2 + ‖H‖ ^ 2 / (σ ^ 2 * γ) := by
  let K : Matrix (n ⊕ m) (n ⊕ m) ℝ := Matrix.fromBlocks H Gᵀ G (0 : Matrix m m ℝ)
  have hinj : Function.Injective Gᵀ.mulVec := injective_transpose_mulVec_of_lower_bound hσ hG
  have hK : IsUnit K := isUnit_saddleKKT hγ hRH hinj
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun r ↦ ?_
  change ‖K⁻¹.toEuclideanLin r‖ ≤ _
  have hKw : K.toEuclideanLin (K⁻¹.toEuclideanLin r) = r := by
    apply WithLp.ofLp_injective 2
    change K *ᵥ (K⁻¹ *ᵥ r.ofLp) = r.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K ((Matrix.isUnit_iff_isUnit_det K).mp hK),
      Matrix.one_mulVec]
  exact norm_solution_saddleKKT_le hγ hRH hσ hG hKw

end SaddleKKT

/-! ### 3. Consolidated Conditioning Envelope -/

section PsiFactorBound

/-- Algebraic envelope relating the five-term saddle-point KKT inverse norm bound to the unified
conditioning factor `20 * max (h ^ 2) 1 / (min γ 1 * min (σ ^ 2) 1)`. -/
theorem saddleKKT_inv_bound_le_seven_twentieths_psi {h γ σ : ℝ}
    (hh : 0 ≤ h) (hγ : 0 < γ) (hσ : 0 < σ) :
    1 / γ + 2 / σ + 2 * h / (σ * γ) + h / σ ^ 2 + h ^ 2 / (σ ^ 2 * γ) ≤
      (7 / 20 : ℝ) * (20 * max (h ^ 2) 1 / (min γ 1 * min (σ ^ 2) 1)) := by
  set M : ℝ := max (h ^ 2) 1
  set a : ℝ := min γ 1
  set b : ℝ := min (σ ^ 2) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMh2 : h ^ 2 ≤ M := le_max_left _ _
  have hMh : h ≤ M := by
    by_cases h1 : h ≤ 1
    · exact h1.trans hM1
    · push Not at h1
      have hsq : h ≤ h ^ 2 := by nlinarith
      exact hsq.trans hMh2
  have ha_pos : 0 < a := lt_min hγ zero_lt_one
  have hb_pos : 0 < b := lt_min (sq_pos_of_pos hσ) zero_lt_one
  have ha_le_one : a ≤ 1 := min_le_right _ _
  have hb_le_one : b ≤ 1 := min_le_right _ _
  have ha_le_γ : a ≤ γ := min_le_left _ _
  have hb_le_σ2 : b ≤ σ ^ 2 := min_le_left _ _
  have hb_le_σ : b ≤ σ := by
    by_cases h1 : 1 ≤ σ
    · exact hb_le_one.trans h1
    · push Not at h1
      have hsq : σ ^ 2 ≤ σ := by nlinarith
      exact hb_le_σ2.trans hsq
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have hab_le_γ : a * b ≤ γ :=
    (mul_le_of_le_one_right ha_pos.le hb_le_one).trans ha_le_γ
  have hab_le_σ : a * b ≤ σ :=
    (mul_le_of_le_one_left hb_pos.le ha_le_one).trans hb_le_σ
  have hab_le_σ2 : a * b ≤ σ ^ 2 :=
    (mul_le_of_le_one_left hb_pos.le ha_le_one).trans hb_le_σ2
  have hab_le_σγ : a * b ≤ σ * γ :=
    mul_le_mul ha_le_γ hb_le_σ hb_pos.le hγ.le |>.trans_eq (mul_comm γ σ)
  have hab_le_σ2γ : a * b ≤ σ ^ 2 * γ :=
    mul_le_mul ha_le_γ hb_le_σ2 hb_pos.le hγ.le |>.trans_eq (mul_comm γ (σ ^ 2))
  have ht1 : 1 / γ ≤ M / (a * b) := by
    calc 1 / γ ≤ 1 / (a * b) := one_div_le_one_div_of_le hab_pos hab_le_γ
      _ ≤ M / (a * b) := div_le_div_of_nonneg_right hM1 hab_pos.le
  have ht2 : 2 / σ ≤ 2 * M / (a * b) := by
    calc 2 / σ = 2 * (1 / σ) := by ring
      _ ≤ 2 * (1 / (a * b)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hab_pos hab_le_σ) (by norm_num)
      _ ≤ 2 * (M / (a * b)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hM1 hab_pos.le) (by norm_num)
      _ = 2 * M / (a * b) := by ring
  have ht3 : 2 * h / (σ * γ) ≤ 2 * M / (a * b) := by
    calc 2 * h / (σ * γ) ≤ 2 * h / (a * b) :=
          div_le_div_of_nonneg_left (by positivity) hab_pos hab_le_σγ
      _ ≤ 2 * M / (a * b) := div_le_div_of_nonneg_right (by linarith) hab_pos.le
  have ht4 : h / σ ^ 2 ≤ M / (a * b) := by
    calc h / σ ^ 2 ≤ h / (a * b) :=
          div_le_div_of_nonneg_left hh hab_pos hab_le_σ2
      _ ≤ M / (a * b) := div_le_div_of_nonneg_right hMh hab_pos.le
  have ht5 : h ^ 2 / (σ ^ 2 * γ) ≤ M / (a * b) := by
    calc h ^ 2 / (σ ^ 2 * γ) ≤ h ^ 2 / (a * b) :=
          div_le_div_of_nonneg_left (sq_nonneg h) hab_pos hab_le_σ2γ
      _ ≤ M / (a * b) := div_le_div_of_nonneg_right hMh2 hab_pos.le
  have hrhs : (7 / 20 : ℝ) * (20 * M / (a * b)) =
      M / (a * b) + 2 * M / (a * b) + 2 * M / (a * b) + M / (a * b) + M / (a * b) := by
    ring
  rw [hrhs]
  linarith

end PsiFactorBound

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-degenerate indefinite saddle-point witness on `Fin 2 × Fin 1`**:
with `H = diag(-3/2, 2)` (symmetric and indefinite: `¬ H.PosSemidef`) and `G = [1, 0]`, the reduced
Hessian is coercive on `ker G` with `γ = 2`, `G.minRowSingularValue = 1`, `G.HasFullRowRank`,
`Optimization.HasGramBounds G (G.minRowSingularValue ^ 2) (‖G‖ ^ 2)`, the KKT matrix `K` is
symmetric and invertible, `‖K⁻¹‖ = 2`, and `‖K⁻¹‖ ≤ 17 / 2` matching
`Matrix.l2_opNorm_inv_saddleKKT_le`. -/
theorem exists_indefinite_saddleKKT_inverseNorm_witness_fin2_fin1 :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (G : Matrix (Fin 1) (Fin 2) ℝ),
      H.IsSymm ∧
      ¬ H.PosSemidef ∧
      G.minRowSingularValue = 1 ∧
      G.HasFullRowRank ∧
      Optimization.HasGramBounds G (G.minRowSingularValue ^ 2) (‖G‖ ^ 2) ∧
      (Matrix.fromBlocks H Gᵀ G (0 : Matrix (Fin 1) (Fin 1) ℝ)).IsSymm ∧
      IsUnit (Matrix.fromBlocks H Gᵀ G (0 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      ‖(Matrix.fromBlocks H Gᵀ G (0 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹‖ = 2 ∧
      ‖(Matrix.fromBlocks H Gᵀ G (0 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹‖ ≤
        1 / (2 : ℝ) + 2 / 1 + 2 * ‖H‖ / (1 * 2) + ‖H‖ / 1 ^ 2 + ‖H‖ ^ 2 / (1 ^ 2 * 2) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-3 / 2 : ℝ), 2]
  let G : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  let K : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks H Gᵀ G (0 : Matrix (Fin 1) (Fin 1) ℝ)
  have hHsymm : H.IsSymm := Matrix.isSymm_diagonal _
  have hHnotPSD : ¬ H.PosSemidef := by
    intro hpsd
    have h0 := hpsd.dotProduct_mulVec_nonneg (![(1 : ℝ), 0])
    have hval : star ![(1 : ℝ), 0] ⬝ᵥ (H *ᵥ ![(1 : ℝ), 0]) = (-3 / 2 : ℝ) := by
      simp [H, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
    rw [hval] at h0
    norm_num at h0
  have hGt_norm : ∀ y : EuclideanSpace ℝ (Fin 1), ‖Gᵀ.toEuclideanLin y‖ = ‖y‖ := by
    intro y
    have hsq : ‖Gᵀ.toEuclideanLin y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [real_norm_sq_eq_dotProduct, real_norm_sq_eq_dotProduct]
      change (Gᵀ *ᵥ y.ofLp) ⬝ᵥ (Gᵀ *ᵥ y.ofLp) = y.ofLp ⬝ᵥ y.ofLp
      simp [G, dotProduct, Matrix.mulVec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hσ_eq : G.minRowSingularValue = 1 := by
    have hge : (1 : ℝ) ≤ G.minRowSingularValue :=
      le_minRowSingularValue_of_forall zero_le_one fun y ↦ by rw [one_mul, hGt_norm]
    have hle : G.minRowSingularValue ≤ 1 := by
      let y0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
      have hy0 : ‖y0‖ = 1 := by simp [y0]
      have h1 := minRowSingularValue_mul_norm_le_norm_transpose_mulVec G y0
      rwa [hy0, mul_one, hGt_norm, hy0] at h1
    exact le_antisymm hle hge
  have hσ_pos : 0 < G.minRowSingularValue := by rw [hσ_eq]; norm_num
  have hGfull : G.HasFullRowRank := hasFullRowRank_of_minRowSingularValue_pos hσ_pos
  have hGram : Optimization.HasGramBounds G (G.minRowSingularValue ^ 2) (‖G‖ ^ 2) :=
    hasGramBounds_of_minRowSingularValue_pos hσ_pos
  have hKsymm : K.IsSymm := isSymm_saddleKKT hHsymm G
  have hRH : ∀ v : EuclideanSpace ℝ (Fin 2), G.toEuclideanLin v = 0 →
      (2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, H.toEuclideanLin v⟫_ℝ := by
    intro v hv
    have hv0 : v.ofLp 0 = 0 := by
      have h := congrFun (congrArg WithLp.ofLp hv) 0
      simpa [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    rw [real_norm_sq_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
    simp [H, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, hv0, mul_left_comm]
  have hGlower : ∀ y : EuclideanSpace ℝ (Fin 1), (1 : ℝ) * ‖y‖ ≤ ‖Gᵀ.toEuclideanLin y‖ := by
    intro y; rw [one_mul, hGt_norm]
  have hKunit : IsUnit K :=
    isUnit_saddleKKT (by norm_num) hRH
      (injective_transpose_mulVec_of_lower_bound zero_lt_one hGlower)
  have hKbound : ‖K⁻¹‖ ≤
      1 / (2 : ℝ) + 2 / 1 + 2 * ‖H‖ / (1 * 2) + ‖H‖ / 1 ^ 2 + ‖H‖ ^ 2 / (1 ^ 2 * 2) :=
    l2_opNorm_inv_saddleKKT_le (by norm_num) hRH zero_lt_one hGlower
  let M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal ![(0 : ℝ), (1 / 2 : ℝ)]) Gᵀ G
      (Matrix.of fun _ _ ↦ (3 / 2 : ℝ))
  have hKM : K * M = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;>
        simp [K, M, H, G, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases i <;> fin_cases j <;>
        simp [K, M, H, G, Matrix.mul_apply, neg_div]
    · fin_cases i; fin_cases j <;>
        simp [K, M, H, G, Matrix.mul_apply]
    · fin_cases i; fin_cases j
      simp [K, M, H, G, Matrix.mul_apply]
  have hKinv : K⁻¹ = M := by
    have hinv := Matrix.nonsing_inv_mul K ((Matrix.isUnit_iff_isUnit_det K).mp hKunit)
    calc K⁻¹ = K⁻¹ * (K * M) := by rw [hKM, Matrix.mul_one]
      _ = (K⁻¹ * K) * M := (Matrix.mul_assoc K⁻¹ K M).symm
      _ = M := by rw [hinv, Matrix.one_mul]
  have hKinv_norm : ‖K⁻¹‖ = 2 := by
    rw [hKinv]
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
      change ‖M.toEuclideanLin w‖ ≤ 2 * ‖w‖
      have hsq : ‖M.toEuclideanLin w‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
        rw [mul_pow, real_norm_sq_eq_dotProduct, real_norm_sq_eq_dotProduct]
        change (M *ᵥ w.ofLp) ⬝ᵥ (M *ᵥ w.ofLp) ≤ 2 ^ 2 * (w.ofLp ⬝ᵥ w.ofLp)
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
          Fin.sum_univ_one, M, G, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply,
          Matrix.transpose_apply, Matrix.of_apply]
        norm_num
        nlinarith [sq_nonneg (w.ofLp (Sum.inl 0) - w.ofLp (Sum.inr 0) / 2),
          sq_nonneg (w.ofLp (Sum.inl 1))]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg w))).mp hsq
    · let v0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
        WithLp.toLp 2 (Sum.elim ![(1 : ℝ), 0] ![2])
      have hv0_norm_sq : ‖v0‖ ^ 2 = 5 := by
        rw [real_norm_sq_eq_dotProduct]
        simp [v0, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
        norm_num
      have hMv0 : M.toEuclideanLin v0 = (2 : ℝ) • v0 := by
        apply WithLp.ofLp_injective 2
        funext x
        rcases x with i | j
        · fin_cases i <;>
            simp [v0, M, G, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
        · fin_cases j
          simp [v0, M, G, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
          norm_num
      have hpos : 0 < ‖v0‖ := by
        have hne : ‖v0‖ ≠ 0 := by
          intro h0; rw [h0, zero_pow two_ne_zero] at hv0_norm_sq; norm_num at hv0_norm_sq
        exact lt_of_le_of_ne (norm_nonneg v0) (Ne.symm hne)
      have hle := norm_toEuclideanLin_le_l2_opNorm M v0
      rw [hMv0, norm_smul, Real.norm_of_nonneg (by norm_num)] at hle
      exact le_of_mul_le_mul_right hle hpos
  exact ⟨H, G, hHsymm, hHnotPSD, hσ_eq, hGfull, hGram, hKsymm, hKunit, hKinv_norm, hKbound⟩

/-- **Sharpness counterexample without null-space coercivity on `Fin 2 × Fin 1`**:
with `H = 0` and full-row-rank `G = [1, 0]` (`G.minRowSingularValue = 1`), the saddle-point KKT
matrix `fromBlocks 0 Gᵀ G 0` is singular. -/
theorem exists_singular_saddleKKT_without_coercivity_fin2_fin1 :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (G : Matrix (Fin 1) (Fin 2) ℝ),
      H.IsSymm ∧
      G.HasFullRowRank ∧
      0 < G.minRowSingularValue ∧
      ¬ IsUnit (Matrix.fromBlocks H Gᵀ G (0 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 0
  let G : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  let K : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks H Gᵀ G (0 : Matrix (Fin 1) (Fin 1) ℝ)
  have hGt_norm : ∀ y : EuclideanSpace ℝ (Fin 1), (1 : ℝ) * ‖y‖ ≤ ‖Gᵀ.toEuclideanLin y‖ := by
    intro y
    rw [one_mul]
    have hsq : ‖y‖ ^ 2 = ‖Gᵀ.toEuclideanLin y‖ ^ 2 := by
      rw [real_norm_sq_eq_dotProduct, real_norm_sq_eq_dotProduct]
      change y.ofLp ⬝ᵥ y.ofLp = (Gᵀ *ᵥ y.ofLp) ⬝ᵥ (Gᵀ *ᵥ y.ofLp)
      simp [G, dotProduct, Matrix.mulVec]
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)
  have hσ_pos : 0 < G.minRowSingularValue :=
    minRowSingularValue_pos_of_forall zero_lt_one hGt_norm
  have hGfull : G.HasFullRowRank := hasFullRowRank_of_minRowSingularValue_pos hσ_pos
  have hnotUnit : ¬ IsUnit K := by
    intro hu
    let w : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![(0 : ℝ), 1] ![0]
    have hKw : K *ᵥ w = 0 := by
      funext x
      rcases x with i | j
      · fin_cases i <;>
          simp [K, H, G, w, Matrix.mulVec, dotProduct]
      · fin_cases j
        simp [K, H, G, w, Matrix.mulVec, dotProduct]
    have hw0 : w = 0 := by
      have hinv := Matrix.nonsing_inv_mul K ((Matrix.isUnit_iff_isUnit_det K).mp hu)
      calc w = (1 : Matrix _ _ ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
        _ = (K⁻¹ * K) *ᵥ w := by rw [hinv]
        _ = K⁻¹ *ᵥ (K *ᵥ w) := (Matrix.mulVec_mulVec w K⁻¹ K).symm
        _ = 0 := by rw [hKw, Matrix.mulVec_zero]
    have h1 : w (Sum.inl 1) = 0 := congrFun hw0 (Sum.inl 1)
    simp [w] at h1
  exact ⟨H, G, Matrix.isSymm_zero, hGfull, hσ_pos, hnotUnit⟩

end Witnesses

end Matrix
