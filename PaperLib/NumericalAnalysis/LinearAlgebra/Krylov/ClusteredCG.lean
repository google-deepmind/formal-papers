module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient

import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.RestartedGMRES
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Clustered-Eigenvalue Conjugate Gradients, Matrix Energy Norm, and Low-Rank Termination

Extends `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient` and
`PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.RestartedGMRES` with the matrix energy norm
$\|E\|_A$, columnwise matrix Conjugate Gradient iterates $X_r^{\mathrm{CG}}(A, B, X_0)$,
minimal-polynomial and low-rank identity-perturbation finite termination, asymptotic convergence as
$r \to \infty$, outlier-deflated / clustered-eigenvalue CG convergence bounds (both for arbitrary
outlier sets $\sigma_0$ and ordered decreasing eigenvalues $\lambda_k(A)$), matrix-valued Chebyshev
and clustered convergence bounds, and a concrete `Fin 3` speedup witness on `diagonal ![100, 1, 1]`.

## Main declarations

- **Matrix energy norm & columnwise CG**: `Matrix.matrixEnergyNorm`, `Matrix.matrixEnergyNorm_def`,
  `Matrix.matrixEnergyNorm_sq_eq_sum`, `Matrix.matrixEnergyNorm_nonneg`,
  `Matrix.matrixEnergyNorm_zero_right`, `Matrix.matrixEnergyNorm_zero_left`,
  `Matrix.matrixEnergyNorm_neg`, `Matrix.matrixEnergyNorm_smul`,
  `Matrix.matrixEnergyNorm_add_le`, `Matrix.matrixEnergyNorm_eq_zero_iff`,
  `Matrix.matrixEnergyNorm_fin_one`, `Matrix.cgMatrixIterate`, `Matrix.cgMatrixIterate_def`,
  `Matrix.cgMatrixIterate_zero`, `Matrix.cgMatrixIterate_apply`, `Matrix.cgMatrixIterate_col`,
  `Matrix.cgMatrixIterate_eq_of_finrank_le`, `Matrix.cgMatrixIterate_eq_of_card_le`.
- **Low-rank termination & asymptotic convergence**: `Matrix.cgIterate_eq_of_natDegree_minpoly_le`,
  `Matrix.cgIterate_eq_of_rank_sub_smul_add_one_le`,
  `Matrix.cgIterate_eq_of_rank_sub_one_add_one_le`,
  `Matrix.cgIterate_one_add_mul_conjTranspose_eq_of_le`,
  `Matrix.cgMatrixIterate_eq_of_rank_sub_one_add_one_le`,
  `Matrix.tendsto_energyNorm_cgIterate_sub_atTop`, `Matrix.tendsto_cgIterate_atTop`,
  `Matrix.tendsto_cgMatrixIterate_atTop`.
- **Clustered-eigenvalue convergence & witnesses**: `Matrix.energyNorm_cgIterate_sub_le_clustered`,
  `Matrix.energyNorm_cgIterate_sub_le_clustered_ordered`,
  `Matrix.matrixEnergyNorm_cgMatrixIterate_sub_le_chebyshev`,
  `Matrix.matrixEnergyNorm_cgMatrixIterate_sub_le_clustered`,
  `Matrix.matrixEnergyNorm_cgMatrixIterate_sub_le_clustered_ordered`,
  `Matrix.exists_clustered_cg_speedup_fin_three`.

## References

* Sanghyun Lee, Zhengqi Liu, Jonathan Valyou, Ludmil Zikatanov, *A Conjugate Gradient
  Formulation of the EnKF Algorithm*, arXiv:2606.19224 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial

namespace Matrix

open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

/-! ### 1. Matrix Energy Norm and Columnwise CG Iterate -/

section MatrixEnergyNorm

variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [RCLike 𝕜]

/-- The $A$-energy norm on $I \times J$ matrices,
$\|E\|_A = \sqrt{\sum_{j \in J} \|E_{\bullet, j}\|_A^2}$. -/
noncomputable def matrixEnergyNorm (A : Matrix I I 𝕜) (E : Matrix I J 𝕜) : ℝ :=
  Real.sqrt (∑ j : J, (A.energyNorm (WithLp.toLp 2 (fun i ↦ E i j))) ^ 2)

/-- Definitional expansion of `Matrix.matrixEnergyNorm`. -/
theorem matrixEnergyNorm_def (A : Matrix I I 𝕜) (E : Matrix I J 𝕜) :
    A.matrixEnergyNorm E =
      Real.sqrt (∑ j : J, (A.energyNorm (WithLp.toLp 2 (fun i ↦ E i j))) ^ 2) := by rfl

/-- Squared matrix energy norm equals the sum of squared column energy norms. -/
theorem matrixEnergyNorm_sq_eq_sum (A : Matrix I I 𝕜) (E : Matrix I J 𝕜) :
    A.matrixEnergyNorm E ^ 2 =
      ∑ j : J, (A.energyNorm (WithLp.toLp 2 (fun i ↦ E i j))) ^ 2 := by
  rw [matrixEnergyNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- The matrix $A$-energy norm is always nonnegative. -/
theorem matrixEnergyNorm_nonneg (A : Matrix I I 𝕜) (E : Matrix I J 𝕜) :
    0 ≤ A.matrixEnergyNorm E :=
  Real.sqrt_nonneg _

/-- The matrix $A$-energy norm of the zero matrix is `0`. -/
@[simp, grind =] theorem matrixEnergyNorm_zero_right (A : Matrix I I 𝕜) :
    A.matrixEnergyNorm (0 : Matrix I J 𝕜) = 0 := by
  simp [matrixEnergyNorm_def, show (WithLp.toLp 2 fun _ : I ↦ (0 : 𝕜)) = 0 from rfl]

/-- The matrix energy norm induced by the zero matrix vanishes identically. -/
@[simp, grind =] theorem matrixEnergyNorm_zero_left (E : Matrix I J 𝕜) :
    (0 : Matrix I I 𝕜).matrixEnergyNorm E = 0 := by
  simp [matrixEnergyNorm_def]

/-- The matrix $A$-energy norm is invariant under negation. -/
@[simp, grind =] theorem matrixEnergyNorm_neg (A : Matrix I I 𝕜) (E : Matrix I J 𝕜) :
    A.matrixEnergyNorm (-E) = A.matrixEnergyNorm E := by
  rw [matrixEnergyNorm_def, matrixEnergyNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : (WithLp.toLp 2 fun i ↦ (-E) i j) = -(WithLp.toLp 2 fun i ↦ E i j) := by
    apply WithLp.ofLp_injective 2; ext i; simp
  rw [hcol, energyNorm_neg]

/-- Scalar homogeneity $\|c \cdot E\|_A = \|c\| \|E\|_A$ for positive definite $A$. -/
theorem matrixEnergyNorm_smul {A : Matrix I I 𝕜} (hA : A.PosDef) (c : 𝕜) (E : Matrix I J 𝕜) :
    A.matrixEnergyNorm (c • E) = ‖c‖ * A.matrixEnergyNorm E := by
  rw [matrixEnergyNorm_def, matrixEnergyNorm_def]
  have hsum : ∑ j : J, (A.energyNorm (WithLp.toLp 2 fun i ↦ (c • E) i j)) ^ 2 =
      ‖c‖ ^ 2 * ∑ j : J, (A.energyNorm (WithLp.toLp 2 fun i ↦ E i j)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcol : (WithLp.toLp 2 fun i ↦ (c • E) i j) = c • (WithLp.toLp 2 fun i ↦ E i j) := by
      apply WithLp.ofLp_injective 2; ext i; simp
    rw [hcol, energyNorm_smul hA, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

/-- Triangle inequality $\|E_1 + E_2\|_A \le \|E_1\|_A + \|E_2\|_A$ for positive definite $A$. -/
theorem matrixEnergyNorm_add_le {A : Matrix I I 𝕜} (hA : A.PosDef) (E₁ E₂ : Matrix I J 𝕜) :
    A.matrixEnergyNorm (E₁ + E₂) ≤ A.matrixEnergyNorm E₁ + A.matrixEnergyNorm E₂ := by
  let x : EuclideanSpace ℝ J := WithLp.toLp 2 fun j ↦
    A.energyNorm (WithLp.toLp 2 fun i ↦ E₁ i j)
  let y : EuclideanSpace ℝ J := WithLp.toLp 2 fun j ↦
    A.energyNorm (WithLp.toLp 2 fun i ↦ E₂ i j)
  let z : EuclideanSpace ℝ J := WithLp.toLp 2 fun j ↦
    A.energyNorm (WithLp.toLp 2 fun i ↦ (E₁ + E₂) i j)
  have hnorm_eq : ∀ (E : Matrix I J 𝕜), A.matrixEnergyNorm E =
      ‖(WithLp.toLp 2 fun j ↦ A.energyNorm (WithLp.toLp 2 fun i ↦ E i j) :
        EuclideanSpace ℝ J)‖ := fun E ↦ by
    rw [matrixEnergyNorm_def, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [Real.norm_of_nonneg (A.energyNorm_nonneg _)]
  have hz_le : ‖z‖ ≤ ‖x + y‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
    have hcol : (WithLp.toLp 2 fun i ↦ (E₁ + E₂) i j) =
        (WithLp.toLp 2 fun i ↦ E₁ i j) + (WithLp.toLp 2 fun i ↦ E₂ i j) := by
      apply WithLp.ofLp_injective 2; ext i; simp
    have htri : A.energyNorm (WithLp.toLp 2 fun i ↦ (E₁ + E₂) i j) ≤
        A.energyNorm (WithLp.toLp 2 fun i ↦ E₁ i j) +
          A.energyNorm (WithLp.toLp 2 fun i ↦ E₂ i j) := by
      rw [hcol]; exact energyNorm_add_le hA _ _
    have hle : ‖z j‖ ≤ ‖(x + y) j‖ := by
      simp only [z, x, y, PiLp.add_apply,
        Real.norm_of_nonneg (A.energyNorm_nonneg _),
        Real.norm_of_nonneg (add_nonneg (A.energyNorm_nonneg _) (A.energyNorm_nonneg _))]
      exact htri
    exact sq_le_sq.mpr (by rwa [abs_norm, abs_norm])
  rw [hnorm_eq (E₁ + E₂), hnorm_eq E₁, hnorm_eq E₂]
  exact hz_le.trans (norm_add_le x y)

/-- For a positive definite matrix $A$, $\|E\|_A = 0$ if and only if $E = 0$. -/
theorem matrixEnergyNorm_eq_zero_iff {A : Matrix I I 𝕜} (hA : A.PosDef) {E : Matrix I J 𝕜} :
    A.matrixEnergyNorm E = 0 ↔ E = 0 := by
  rw [matrixEnergyNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ ?_⟩
  · have hj : A.energyNorm (WithLp.toLp 2 fun i ↦ E i j) = 0 :=
      sq_eq_zero_iff.mp (h j (Finset.mem_univ j))
    have hvec := congrArg WithLp.ofLp ((energyNorm_eq_zero_iff hA).mp hj)
    simpa using congrFun hvec i
  · intro j _
    subst h
    simp [show (WithLp.toLp 2 fun _ : I ↦ (0 : 𝕜)) = 0 from rfl]

end MatrixEnergyNorm

section MatrixEnergyNormFinOne

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- For a single-column matrix $E \in M_{I \times \mathrm{Fin}\,1}(\mathbb{K})$, the matrix energy
norm coincides with the vector energy norm of its column. -/
@[simp, grind =] theorem matrixEnergyNorm_fin_one (A : Matrix I I 𝕜) (E : Matrix I (Fin 1) 𝕜) :
    A.matrixEnergyNorm E = A.energyNorm (WithLp.toLp 2 (fun i ↦ E i 0)) := by
  rw [matrixEnergyNorm_def, Fin.sum_univ_one, Real.sqrt_sq (A.energyNorm_nonneg _)]

end MatrixEnergyNormFinOne

section CGMatrixIterate

variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma toLp_mul_col (M : Matrix I I 𝕜) (B : Matrix I J 𝕜) (j : J) :
    WithLp.toLp 2 (fun i ↦ (M * B) i j) =
      M.toEuclideanLin (WithLp.toLp 2 (fun k ↦ B k j)) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply]

/-- Columnwise $r$-th Conjugate Gradient matrix iterate $X_r^{\mathrm{CG}}(A, B, X_0)$ solving
$A X = B$ from initial guess $X_0$. -/
noncomputable def cgMatrixIterate (A : Matrix I I 𝕜) (B X₀ : Matrix I J 𝕜) (r : ℕ) :
    Matrix I J 𝕜 :=
  Matrix.of fun i j ↦
    (A.cgIterate (WithLp.toLp 2 (fun k ↦ B k j)) (WithLp.toLp 2 (fun k ↦ X₀ k j)) r).ofLp i

/-- Definitional expansion of `Matrix.cgMatrixIterate`. -/
theorem cgMatrixIterate_def (A : Matrix I I 𝕜) (B X₀ : Matrix I J 𝕜) (r : ℕ) :
    A.cgMatrixIterate B X₀ r = Matrix.of fun i j ↦
      (A.cgIterate (WithLp.toLp 2 (fun k ↦ B k j))
        (WithLp.toLp 2 (fun k ↦ X₀ k j)) r).ofLp i := by rfl

/-- Step `0` of `Matrix.cgMatrixIterate` equals the initial matrix guess `X₀`. -/
@[simp, grind =] theorem cgMatrixIterate_zero (A : Matrix I I 𝕜) (B X₀ : Matrix I J 𝕜) :
    A.cgMatrixIterate B X₀ 0 = X₀ := by
  ext i j
  simp [cgMatrixIterate_def]

/-- Entrywise evaluation of `Matrix.cgMatrixIterate`. -/
@[simp, grind =] theorem cgMatrixIterate_apply (A : Matrix I I 𝕜) (B X₀ : Matrix I J 𝕜)
    (r : ℕ) (i : I) (j : J) :
    A.cgMatrixIterate B X₀ r i j =
      (A.cgIterate (WithLp.toLp 2 (fun k ↦ B k j))
        (WithLp.toLp 2 (fun k ↦ X₀ k j)) r).ofLp i := by rfl

/-- Column extraction for `Matrix.cgMatrixIterate`. -/
@[simp, grind =] theorem cgMatrixIterate_col (A : Matrix I I 𝕜) (B X₀ : Matrix I J 𝕜)
    (r : ℕ) (j : J) :
    (A.cgMatrixIterate B X₀ r).col j =
      (A.cgIterate (WithLp.toLp 2 (B.col j)) (WithLp.toLp 2 (X₀.col j)) r).ofLp := by
  ext i
  rfl

private lemma toLp_cgMatrixIterate_col (A : Matrix I I 𝕜) (B X₀ : Matrix I J 𝕜)
    (r : ℕ) (j : J) :
    WithLp.toLp 2 (fun i ↦ A.cgMatrixIterate B X₀ r i j) =
      A.cgIterate (WithLp.toLp 2 (fun k ↦ B k j)) (WithLp.toLp 2 (fun k ↦ X₀ k j)) r := by
  apply WithLp.ofLp_injective 2
  ext i
  rfl

/-- Columnwise finite termination of `Matrix.cgMatrixIterate` once `r` reaches every column's
Krylov dimension $\dim_{\mathbb{K}} K_A((B - A X_0)_{\bullet, j})$. -/
theorem cgMatrixIterate_eq_of_finrank_le {A : Matrix I I 𝕜} (hA : A.PosDef)
    (B X₀ : Matrix I J 𝕜) {r : ℕ}
    (hr : ∀ j : J, Module.finrank 𝕜
      (Module.End.krylovSubmodule A.toEuclideanLin
        (WithLp.toLp 2 (fun i ↦ (B - A * X₀) i j))) ≤ r) :
    A.cgMatrixIterate B X₀ r = A⁻¹ * B := by
  ext i j
  have hcol : WithLp.toLp 2 (fun i ↦ (B - A * X₀) i j) =
      WithLp.toLp 2 (fun k ↦ B k j) - A.toEuclideanLin (WithLp.toLp 2 (fun k ↦ X₀ k j)) := by
    rw [← toLp_mul_col A X₀ j]
    apply WithLp.ofLp_injective 2
    ext k
    simp
  have hcg := cgIterate_eq_of_finrank_le hA (WithLp.toLp 2 fun k ↦ B k j)
    (WithLp.toLp 2 fun k ↦ X₀ k j) (hcol ▸ hr j)
  have h1 := congrFun (congrArg WithLp.ofLp (toLp_cgMatrixIterate_col A B X₀ r j)) i
  have h2 := congrFun (congrArg WithLp.ofLp hcg) i
  have h3 := congrFun (congrArg WithLp.ofLp (toLp_mul_col A⁻¹ B j)) i
  exact h1.trans (h2.trans h3.symm)

/-- Finite termination of `Matrix.cgMatrixIterate` in at most $|I|$ steps ($r \ge |I|$). -/
theorem cgMatrixIterate_eq_of_card_le {A : Matrix I I 𝕜} (hA : A.PosDef)
    (B X₀ : Matrix I J 𝕜) {r : ℕ} (hr : Fintype.card I ≤ r) :
    A.cgMatrixIterate B X₀ r = A⁻¹ * B := by
  ext i j
  have hcg := cgIterate_eq_of_card_le hA (WithLp.toLp 2 fun k ↦ B k j)
    (WithLp.toLp 2 fun k ↦ X₀ k j) hr
  have h1 := congrFun (congrArg WithLp.ofLp (toLp_cgMatrixIterate_col A B X₀ r j)) i
  have h2 := congrFun (congrArg WithLp.ofLp hcg) i
  have h3 := congrFun (congrArg WithLp.ofLp (toLp_mul_col A⁻¹ B j)) i
  exact h1.trans (h2.trans h3.symm)

end CGMatrixIterate

/-! ### 2. Low-Rank Identity Termination and Asymptotic Convergence -/

section LowRankAndAsymptotics

variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Finite termination of Conjugate Gradients at the degree of the minimal polynomial of $A$:
if $A > 0$ and $\deg(\mu_A) \le k$, then $x_k = A^{-1} b$. -/
theorem cgIterate_eq_of_natDegree_minpoly_le {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : (minpoly 𝕜 A).natDegree ≤ k) :
    A.cgIterate b x₀ k = A⁻¹.toEuclideanLin b := by
  let μ : 𝕜[X] := minpoly 𝕜 A
  have hc0 : μ.eval 0 ≠ 0 := eval_zero_minpoly_ne_zero_of_isUnit hA.isUnit
  let p : 𝕜[X] := C (μ.eval 0)⁻¹ * μ
  have hp_mem : p ∈ Polynomial.residualPolySet 𝕜 k := Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans hk)),
      by simp [p, inv_mul_cancel₀ hc0]⟩
  have hle : A.energyNorm (A.cgIterate b x₀ k - A⁻¹.toEuclideanLin b) ≤
      A.energyNorm ((aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p)
        (x₀ - A⁻¹.toEuclideanLin b)) :=
    (isLeast_energyNorm_cgIterate_sub hA b x₀ k).2 ⟨p, hp_mem, rfl⟩
  rw [aeval_toEuclideanLin_eq, show aeval A p = 0 by simp [p, μ, minpoly.aeval 𝕜 A], map_zero,
    LinearMap.zero_apply, energyNorm_zero_right] at hle
  exact sub_eq_zero.mp ((energyNorm_eq_zero_iff hA).mp (le_antisymm hle (A.energyNorm_nonneg _)))

/-- Finite termination of Conjugate Gradients for low-rank perturbations of scalar multiples of
the identity: if $A > 0$ and $\mathrm{rank}(A - c I) + 1 \le k$, then $x_k = A^{-1} b$. -/
theorem cgIterate_eq_of_rank_sub_smul_add_one_le {A : Matrix I I 𝕜} (hA : A.PosDef) (c : 𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : (A - c • (1 : Matrix I I 𝕜)).rank + 1 ≤ k) :
    A.cgIterate b x₀ k = A⁻¹.toEuclideanLin b :=
  cgIterate_eq_of_natDegree_minpoly_le hA b x₀
    ((natDegree_minpoly_le_rank_sub_smul_add_one A c).trans hk)

/-- Finite termination of Conjugate Gradients for low-rank perturbations of the identity: if
$A > 0$ and $\mathrm{rank}(A - I) + 1 \le k$, then $x_k = A^{-1} b$. -/
theorem cgIterate_eq_of_rank_sub_one_add_one_le {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : (A - 1).rank + 1 ≤ k) :
    A.cgIterate b x₀ k = A⁻¹.toEuclideanLin b :=
  cgIterate_eq_of_rank_sub_smul_add_one_le hA (1 : 𝕜) b x₀ (by rwa [one_smul])

/-- For any $P \in M_{I \times J}(\mathbb{K})$ and $k \ge |J| + 1$, $I + P P^*$ is positive
definite and Conjugate Gradients terminates at step $k$:
$(I + P P^*)^{\mathrm{CG}}_k(b, x_0) = (I + P P^*)^{-1} b$. -/
theorem cgIterate_one_add_mul_conjTranspose_eq_of_le [Fintype J] (P : Matrix I J 𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : Fintype.card J + 1 ≤ k) :
    (1 + P * Pᴴ).PosDef ∧
      (1 + P * Pᴴ).cgIterate b x₀ k = (1 + P * Pᴴ)⁻¹.toEuclideanLin b := by
  have hPosDef : (1 + P * Pᴴ).PosDef :=
    Matrix.PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose P)
  refine ⟨hPosDef, cgIterate_eq_of_rank_sub_one_add_one_le hPosDef b x₀ ?_⟩
  rw [add_sub_cancel_left]
  exact (Nat.add_le_add_right
    ((rank_mul_le_left P Pᴴ).trans (rank_le_card_width P)) 1).trans hk

/-- Low-rank identity-perturbation termination for `Matrix.cgMatrixIterate`: if $A > 0$ and
$\mathrm{rank}(A - I) + 1 \le r$, then $X_r^{\mathrm{CG}}(A, B, X_0) = A^{-1} B$. -/
theorem cgMatrixIterate_eq_of_rank_sub_one_add_one_le {A : Matrix I I 𝕜} (hA : A.PosDef)
    (B X₀ : Matrix I J 𝕜) {r : ℕ} (hr : (A - 1).rank + 1 ≤ r) :
    A.cgMatrixIterate B X₀ r = A⁻¹ * B := by
  ext i j
  have hcg := cgIterate_eq_of_rank_sub_one_add_one_le hA (WithLp.toLp 2 fun k ↦ B k j)
    (WithLp.toLp 2 fun k ↦ X₀ k j) hr
  have h1 := congrFun (congrArg WithLp.ofLp (toLp_cgMatrixIterate_col A B X₀ r j)) i
  have h2 := congrFun (congrArg WithLp.ofLp hcg) i
  have h3 := congrFun (congrArg WithLp.ofLp (toLp_mul_col A⁻¹ B j)) i
  exact h1.trans (h2.trans h3.symm)

/-- Asymptotic convergence of the Conjugate Gradient energy error $\|x_r - A^{-1} b\|_A \to 0$
as $r \to \infty$ (via finite termination at $r = |I|$). -/
theorem tendsto_energyNorm_cgIterate_sub_atTop {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) :
    Tendsto (fun r ↦ A.energyNorm (A.cgIterate b x₀ r - A⁻¹.toEuclideanLin b)) atTop (nhds 0) :=
  tendsto_atTop_of_eventually_const (i₀ := Fintype.card I) fun _ hr ↦ by
    rw [cgIterate_eq_of_card_le hA b x₀ hr, sub_self, energyNorm_zero_right]

/-- Asymptotic convergence of the Conjugate Gradient iterates $x_r \to A^{-1} b$ as
$r \to \infty$. -/
theorem tendsto_cgIterate_atTop {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) :
    Tendsto (fun r ↦ A.cgIterate b x₀ r) atTop (nhds (A⁻¹.toEuclideanLin b)) :=
  tendsto_atTop_of_eventually_const (i₀ := Fintype.card I) fun _ hr ↦
    cgIterate_eq_of_card_le hA b x₀ hr

/-- Asymptotic convergence of the matrix Conjugate Gradient iterates
$X_r^{\mathrm{CG}}(A, B, X_0) \to A^{-1} B$ as $r \to \infty$. -/
theorem tendsto_cgMatrixIterate_atTop {A : Matrix I I 𝕜} (hA : A.PosDef)
    (B X₀ : Matrix I J 𝕜) :
    Tendsto (fun r ↦ A.cgMatrixIterate B X₀ r) atTop (nhds (A⁻¹ * B)) :=
  tendsto_atTop_of_eventually_const (i₀ := Fintype.card I) fun _ hr ↦
    cgMatrixIterate_eq_of_card_le hA B X₀ hr

end LowRankAndAsymptotics

/-! ### 3. Outlier-Deflated / Clustered-Eigenvalue Convergence Bounds -/

section ClusteredCG

variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma chebyshev_T_eval_half_add_inv {z : ℝ} (hz : z ≠ 0) :
    ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).eval ((z + z⁻¹) / 2) = (z ^ k + (z⁻¹) ^ k) / 2
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
    have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
        2 * X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.T ℝ k := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc] using
        Polynomial.Chebyshev.T_add_two ℝ k
    rw [hrec]; simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    rw [chebyshev_T_eval_half_add_inv hz (k + 1), chebyshev_T_eval_half_add_inv hz k]
    have h1 : z ^ (k + 2) = z * z ^ (k + 1) := by ring
    have h2 : (z⁻¹) ^ (k + 2) = z⁻¹ * (z⁻¹) ^ (k + 1) := by ring
    have h3 : z * (z⁻¹) ^ (k + 1) = (z⁻¹) ^ k := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    have h4 : z⁻¹ * z ^ (k + 1) = z ^ k := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    linear_combination -h1 / 2 - h2 / 2 + h3 / 2 + h4 / 2

private lemma exists_residualPoly_abs_eval_le_chebyshev {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (k : ℕ) : ∃ p ∈ Polynomial.residualPolySet ℝ k, ∀ t ∈ Set.Icc μ L,
      |p.eval t| ≤ 2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ k := by
  let κ : ℝ := L / μ
  have hκ_gt : 1 < κ := (one_lt_div hμ).mpr hμL
  have hsqrt_gt : 1 < Real.sqrt κ := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  let γ : ℝ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
  have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hsqrt_gt) (by positivity)
  have hsub_pos : 0 < L - μ := sub_pos.mpr hμL
  let ψ : ℝ[X] := C ((L + μ) / (L - μ)) - C (2 / (L - μ)) * X
  have hψ_natDeg : ψ.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hψ0 : ψ.eval 0 = (γ⁻¹ + (γ⁻¹)⁻¹) / 2 := by
    simp only [ψ, eval_sub, eval_C, eval_mul, eval_X, mul_zero, sub_zero, inv_inv, γ]
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (by positivity)
    have hκ_sub : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ_gt.ne'
    have hs_add : Real.sqrt κ + 1 ≠ 0 := by positivity
    have hs_sub : Real.sqrt κ - 1 ≠ 0 := sub_ne_zero.mpr hsqrt_gt.ne'
    have hdiff_sq : (Real.sqrt κ + 1) * (Real.sqrt κ - 1) = κ - 1 := by linear_combination hsq
    have hL : L = κ * μ := (div_mul_cancel₀ L hμ.ne').symm
    rw [show (L + μ) / (L - μ) = (κ + 1) / (κ - 1) by rw [hL]; field_simp [hμ.ne', hκ_sub],
      inv_div]
    field_simp [hs_add, hs_sub, hκ_sub]
    linear_combination 2 * (κ + 1) * hdiff_sq - 2 * (κ - 1) * hsq
  let Q : ℝ[X] := (Polynomial.Chebyshev.T ℝ k).comp ψ
  have hQ0_ge : (γ⁻¹) ^ k / 2 ≤ Q.eval 0 := by
    rw [show Q.eval 0 = ((γ⁻¹) ^ k + γ ^ k) / 2 by
      rw [eval_comp, hψ0, chebyshev_T_eval_half_add_inv (inv_ne_zero hγ_pos.ne') k, inv_inv]]
    linarith [pow_nonneg hγ_pos.le k]
  have hQ0_pos : 0 < Q.eval 0 := lt_of_lt_of_le (by positivity) hQ0_ge
  let p : ℝ[X] := C (Q.eval 0)⁻¹ * Q
  refine ⟨p, Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans
      (by rw [natDegree_comp, Polynomial.Chebyshev.natDegree_T ℝ k, Int.natAbs_natCast]
          exact (Nat.mul_le_mul_left k hψ_natDeg).trans (Nat.mul_one k).le))),
      by simp [p, inv_mul_cancel₀ hQ0_pos.ne']⟩, fun t ht ↦ ?_⟩
  rw [show p.eval t = (Q.eval 0)⁻¹ * (Polynomial.Chebyshev.T ℝ k).eval (ψ.eval t) by simp [p, Q],
    abs_mul, abs_of_pos (inv_pos.mpr hQ0_pos)]
  have hψt : |ψ.eval t| ≤ 1 := by
    rw [show ψ.eval t = (L + μ - 2 * t) / (L - μ) by
      simp only [ψ, eval_sub, eval_C, eval_mul, eval_X]; ring,
      abs_div, abs_of_pos hsub_pos, div_le_one hsub_pos, abs_le]
    rcases ht with ⟨ht1, ht2⟩; constructor <;> linarith
  calc
    (Q.eval 0)⁻¹ * |(Polynomial.Chebyshev.T ℝ k).eval (ψ.eval t)|
        ≤ (Q.eval 0)⁻¹ * 1 := mul_le_mul_of_nonneg_left
            (Polynomial.Chebyshev.abs_eval_T_real_le_one k hψt) (inv_nonneg.mpr hQ0_pos.le)
    _ ≤ ((γ⁻¹) ^ k / 2)⁻¹ := by rw [mul_one]; exact inv_anti₀ (by positivity) hQ0_ge
    _ = 2 * γ ^ k := by rw [inv_div, div_eq_mul_inv, inv_pow, inv_inv]

private lemma energyNorm_aeval_le {A : Matrix I I 𝕜} (hA : A.PosSemidef) (p : 𝕜[X]) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ i : I, ‖p.eval (IsHermitian.eigenvalues hA.isHermitian i : 𝕜)‖ ≤ M)
    (v : EuclideanSpace 𝕜 I) :
    A.energyNorm ((aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) v) ≤
      M * A.energyNorm v := by
  have hS_herm : (CFC.sqrt A).IsHermitian := by simpa using (CFC.sqrt_nonneg A).1
  have hinner_sqrt : ∀ x : EuclideanSpace 𝕜 I,
      A.energyNorm x = ‖(CFC.sqrt A).toEuclideanLin x‖ := fun x ↦ by
    have h1 : ⟪(CFC.sqrt A).toEuclideanLin x, (CFC.sqrt A).toEuclideanLin x⟫_𝕜 =
        ⟪x, A.toEuclideanLin x⟫_𝕜 := by
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hS_herm.eq]
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        CFC.sqrt_mul_sqrt_self A hA.nonneg]
    rw [inner_self_eq_norm_sq_to_K] at h1
    have hre : ‖(CFC.sqrt A).toEuclideanLin x‖ ^ 2 = RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
      simpa using congrArg RCLike.re h1
    rw [energyNorm_def, ← hre, Real.sqrt_sq (norm_nonneg _)]
  have hcommA : Commute (CFC.sqrt A) A := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A]
    simpa only [cfc_id' ℝ A hA.isHermitian.isSelfAdjoint] using
      cfc_commute_cfc (fun x : ℝ ↦ ↑(NNReal.sqrt x.toNNReal)) (fun x : ℝ ↦ x) A
  have hcomm_p : ∀ q : 𝕜[X], CFC.sqrt A * aeval A q = aeval A q * CFC.sqrt A := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.mul_smul, Matrix.smul_mul, (hcommA.pow_right n).eq]
  have hop : ‖aeval A p‖ ≤ M := by
    let U := hA.isHermitian.eigenvectorUnitary
    have hspec : A = ((Unitary.toUnits U : (Matrix I I 𝕜)ˣ) : Matrix I I 𝕜) *
        diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : 𝕜)) *
        (((Unitary.toUnits U)⁻¹ : (Matrix I I 𝕜)ˣ) : Matrix I I 𝕜) :=
      hA.isHermitian.spectral_theorem
    rw [hspec, aeval_conj_diagonal (Unitary.toUnits U) p,
      Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply]
    change ‖(U : Matrix I I 𝕜) * diagonal (fun i ↦ p.eval (hA.isHermitian.eigenvalues i : 𝕜)) *
      ((star U : unitaryGroup I 𝕜) : Matrix I I 𝕜)‖ ≤ M
    rw [CStarRing.norm_mul_coe_unitary _ (star U), CStarRing.norm_coe_unitary_mul U,
      l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hM0).mpr hM
  rw [aeval_toEuclideanLin_eq, hinner_sqrt, hinner_sqrt]
  have hmul : (CFC.sqrt A).toEuclideanLin ((aeval A p).toEuclideanLin v) =
      (aeval A p).toEuclideanLin ((CFC.sqrt A).toEuclideanLin v) := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hcomm_p p]
  rw [hmul]
  exact ((aeval A p).l2_opNorm_mulVec ((CFC.sqrt A).toEuclideanLin v)).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg _))

private lemma residualPolySet_mul_real {k₁ k₂ : ℕ} {p q : ℝ[X]}
    (hp : p ∈ Polynomial.residualPolySet ℝ k₁) (hq : q ∈ Polynomial.residualPolySet ℝ k₂) :
    p * q ∈ Polynomial.residualPolySet ℝ (k₁ + k₂) := by
  rw [Polynomial.mem_residualPolySet_iff] at hp hq ⊢
  refine ⟨Polynomial.mem_degreeLE.mpr ?_, ?_⟩
  · calc (p * q).degree ≤ p.degree + q.degree := degree_mul_le p q
      _ ≤ (k₁ : WithBot ℕ) + (k₂ : WithBot ℕ) :=
          add_le_add (Polynomial.mem_degreeLE.mp hp.1) (Polynomial.mem_degreeLE.mp hq.1)
      _ = ((k₁ + k₂ : ℕ) : WithBot ℕ) := by norm_cast
  · rw [eval_mul, hp.2, hq.2, mul_one]

/-- **Outlier-deflated / clustered-eigenvalue Conjugate Gradient convergence bound**:
if every eigenvalue of $A > 0$ lies either in a finite nonzero outlier set $\sigma_0$ or in
$[\alpha, \beta]$ ($0 < \alpha \le \beta$) and
$\prod_{\mu \in \sigma_0} |1 - \lambda_i / \mu| \le C$ on $[\alpha, \beta]$, then for all
$r \ge |\sigma_0|$,
$\|x_r - A^{-1} b\|_A \le 2 C
  \bigl((\sqrt{\beta / \alpha} - 1) / (\sqrt{\beta / \alpha} + 1)\bigr)^{r - |\sigma_0|}
  \|x_0 - A^{-1} b\|_A$. -/
theorem energyNorm_cgIterate_sub_le_clustered {A : Matrix I I 𝕜} (hA : A.PosDef)
    {σ₀ : Finset ℝ} (hσ₀ : ∀ μ ∈ σ₀, μ ≠ 0)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hspec : ∀ i : I, hA.isHermitian.eigenvalues i ∈ σ₀ ∨
      hA.isHermitian.eigenvalues i ∈ Set.Icc α β)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i : I, hA.isHermitian.eigenvalues i ∉ σ₀ →
      (∏ μ ∈ σ₀, |1 - hA.isHermitian.eigenvalues i / μ|) ≤ C)
    (b x₀ : EuclideanSpace 𝕜 I) {r : ℕ} (hr : σ₀.card ≤ r) :
    let x_star := A⁻¹.toEuclideanLin b
    A.energyNorm (A.cgIterate b x₀ r - x_star) ≤
      2 * C * ((Real.sqrt (β / α) - 1) / (Real.sqrt (β / α) + 1)) ^ (r - σ₀.card) *
        A.energyNorm (x₀ - x_star) := by
  intro x_star
  let e₀ := x₀ - x_star
  let q₀ : ℝ[X] := ∏ μ ∈ σ₀, (1 - Polynomial.C μ⁻¹ * X)
  have hq₀_mem : q₀ ∈ Polynomial.residualPolySet ℝ σ₀.card := by
    refine Polynomial.mem_residualPolySet_iff.mpr ⟨Polynomial.mem_degreeLE.mpr ?_, ?_⟩
    · refine (degree_prod_le σ₀ (fun μ ↦ 1 - Polynomial.C μ⁻¹ * X)).trans ?_
      refine (Finset.sum_le_sum fun μ _ ↦ (degree_sub_le _ _).trans
        (max_le (degree_one_le.trans (by norm_cast)) (Polynomial.degree_C_mul_X_le μ⁻¹))).trans ?_
      simp
    · simp only [q₀, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_zero, sub_zero,
        Finset.prod_const_one]
  have hq₀_zero : ∀ μ ∈ σ₀, q₀.eval μ = 0 := fun μ hμ ↦ by
    rw [eval_prod]
    exact Finset.prod_eq_zero hμ
      (by simp [inv_mul_cancel₀ (hσ₀ μ hμ)])
  have hq₀_eval : ∀ t : ℝ, |q₀.eval t| = ∏ μ ∈ σ₀, |1 - t / μ| := fun t ↦ by
    simp only [q₀, eval_prod, Finset.abs_prod]
    refine Finset.prod_congr rfl fun μ _ ↦ ?_
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    rw [div_eq_mul_inv, mul_comm t μ⁻¹]
  let γ : ℝ := (Real.sqrt (β / α) - 1) / (Real.sqrt (β / α) + 1)
  have hκ_ge : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  have hsqrt_ge : 1 ≤ Real.sqrt (β / α) := Real.le_sqrt_of_sq_le (by linarith)
  have hγ0 : 0 ≤ γ := div_nonneg (sub_nonneg.mpr hsqrt_ge) (by positivity)
  let M : ℝ := 2 * C * γ ^ (r - σ₀.card)
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg zero_le_two hC0) (pow_nonneg hγ0 _)
  have hlift : ∀ pR : ℝ[X], pR ∈ Polynomial.residualPolySet ℝ r →
      (∀ i : I, |pR.eval (hA.isHermitian.eigenvalues i)| ≤ M) →
      A.energyNorm (A.cgIterate b x₀ r - x_star) ≤ M * A.energyNorm e₀ := fun pR hpR hpR_bd ↦ by
    have ⟨hpR_deg, hpR0⟩ := Polynomial.mem_residualPolySet_iff.mp hpR
    let p : 𝕜[X] := pR.map (algebraMap ℝ 𝕜)
    have heval_map : ∀ t : ℝ, p.eval (t : 𝕜) = ((pR.eval t : ℝ) : 𝕜) := fun t ↦ by
      rw [show p = pR.map (algebraMap ℝ 𝕜) from rfl, eval_map, ← aeval_def, aeval_algebraMap_apply]
      rfl
    have hp_mem : p ∈ Polynomial.residualPolySet 𝕜 r :=
      Polynomial.mem_residualPolySet_iff.mpr
        ⟨Polynomial.mem_degreeLE.mpr (degree_map_le.trans (Polynomial.mem_degreeLE.mp hpR_deg)),
          by simpa only [RCLike.ofReal_zero, hpR0, RCLike.ofReal_one] using heval_map 0⟩
    have hp_eval : ∀ i : I, ‖p.eval (IsHermitian.eigenvalues hA.isHermitian i : 𝕜)‖ ≤ M :=
      fun i ↦ by rw [heval_map _, RCLike.norm_ofReal]; exact hpR_bd i
    exact ((isLeast_energyNorm_cgIterate_sub hA b x₀ r).2 ⟨p, hp_mem, rfl⟩).trans
      (energyNorm_aeval_le hA.posSemidef p hM0 hp_eval e₀)
  rcases eq_or_ne (r - σ₀.card) 0 with hk0 | hk_ne
  · have hr_eq : σ₀.card = r := by omega
    refine hlift q₀ (hr_eq ▸ hq₀_mem) fun i ↦ ?_
    simp only [M, hk0, pow_zero, mul_one]
    by_cases hi : hA.isHermitian.eigenvalues i ∈ σ₀
    · rw [hq₀_zero _ hi, abs_zero]; linarith
    · rw [hq₀_eval]; exact (hC i hi).trans (by linarith)
  · have hmul_eq : σ₀.card + (r - σ₀.card) = r := Nat.add_sub_cancel' hr
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · let p₁ : ℝ[X] := 1 - Polynomial.C α⁻¹ * X
      have hp₁_mem : p₁ ∈ Polynomial.residualPolySet ℝ (r - σ₀.card) :=
        Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr ⟨Polynomial.C α⁻¹,
          Polynomial.mem_degreeLT.mpr (degree_C_le.trans_lt
            (WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hk_ne))), by simp only [p₁, mul_comm X]⟩
      refine hlift (q₀ * p₁) (hmul_eq ▸ residualPolySet_mul_real hq₀_mem hp₁_mem) fun i ↦ ?_
      rw [eval_mul, abs_mul]
      rcases hspec i with hi | hi
      · rw [hq₀_zero _ hi, abs_zero, zero_mul]; exact hM0
      · have hval : hA.isHermitian.eigenvalues i = α := le_antisymm hi.2 hi.1
        have hp₁0 : p₁.eval (hA.isHermitian.eigenvalues i) = 0 := by
          simp [p₁, hval, inv_mul_cancel₀ hα.ne']
        rw [hp₁0, abs_zero, mul_zero]; exact hM0
    · obtain ⟨p₁, hp₁_mem, hp₁_bd⟩ :=
        exists_residualPoly_abs_eval_le_chebyshev hα hlt (r - σ₀.card)
      refine hlift (q₀ * p₁) (hmul_eq ▸ residualPolySet_mul_real hq₀_mem hp₁_mem) fun i ↦ ?_
      rw [eval_mul, abs_mul]
      by_cases hi : hA.isHermitian.eigenvalues i ∈ σ₀
      · rw [hq₀_zero _ hi, abs_zero, zero_mul]; exact hM0
      · have hIcc : hA.isHermitian.eigenvalues i ∈ Set.Icc α β :=
          (hspec i).resolve_left hi
        have hq_le : |q₀.eval (hA.isHermitian.eigenvalues i)| ≤ C := by
          rw [hq₀_eval]; exact hC i hi
        have hp_le : |p₁.eval (hA.isHermitian.eigenvalues i)| ≤ 2 * γ ^ (r - σ₀.card) :=
          hp₁_bd _ hIcc
        calc |q₀.eval (hA.isHermitian.eigenvalues i)| *
                |p₁.eval (hA.isHermitian.eigenvalues i)|
            ≤ C * (2 * γ ^ (r - σ₀.card)) :=
              mul_le_mul hq_le hp_le (abs_nonneg _) hC0
          _ = M := by simp [M]; ring

/-- Ordered-eigenvalue clustered Conjugate Gradient bound: partitioning the distinct eigenvalues
of $A > 0$ into the cluster $\sigma_1 = \sigma(A) \cap [\alpha, \beta]$ (with
$\alpha = \lambda_{\mathrm{aIdx}}(A) \le \beta = \lambda_{\mathrm{bIdx}}(A)$ for
$\mathrm{bIdx} \le \mathrm{aIdx}$) and the exterior outlier set $\sigma_0 = \sigma(A) \setminus
[\alpha, \beta]$, for all $r \ge |\sigma_0|$,
$\|x_r - A^{-1} b\|_A \le 2 C
  \bigl((\sqrt{\beta / \alpha} - 1) / (\sqrt{\beta / \alpha} + 1)\bigr)^{r - |\sigma_0|}
  \|x_0 - A^{-1} b\|_A$,
where $C = \max_{\mu_1 \in \sigma_1} \prod_{\mu_0 \in \sigma_0} |1 - \mu_1 / \mu_0|$. -/
theorem energyNorm_cgIterate_sub_le_clustered_ordered {A : Matrix I I 𝕜} (hA : A.PosDef)
    (bIdx aIdx : Fin (Fintype.card I)) (hb : bIdx ≤ aIdx)
    (b x₀ : EuclideanSpace 𝕜 I) {r : ℕ}
    (hr : ((Finset.univ.image hA.isHermitian.eigenvalues₀).filter
      (fun μ ↦ μ < hA.isHermitian.eigenvalues₀ aIdx ∨
        hA.isHermitian.eigenvalues₀ bIdx < μ)).card ≤ r) :
    let x_star := A⁻¹.toEuclideanLin b
    let α := hA.isHermitian.eigenvalues₀ aIdx
    let β := hA.isHermitian.eigenvalues₀ bIdx
    let σ₀ := (Finset.univ.image hA.isHermitian.eigenvalues₀).filter (fun μ ↦ μ < α ∨ β < μ)
    let σ₁ := (Finset.univ.image hA.isHermitian.eigenvalues₀).filter (fun μ ↦ α ≤ μ ∧ μ ≤ β)
    let hσ₁ : σ₁.Nonempty := ⟨α, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ aIdx), le_rfl,
        hA.isHermitian.eigenvalues₀_antitone hb⟩⟩
    let C := σ₁.sup' hσ₁ (fun μ₁ ↦ ∏ μ₀ ∈ σ₀, |1 - μ₁ / μ₀|)
    A.energyNorm (A.cgIterate b x₀ r - x_star) ≤
      2 * C * ((Real.sqrt (β / α) - 1) / (Real.sqrt (β / α) + 1)) ^ (r - σ₀.card) *
        A.energyNorm (x₀ - x_star) := by
  intro x_star α β σ₀ σ₁ hσ₁ C
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
  have heig_pos : ∀ j : Fin (Fintype.card I), 0 < hA.isHermitian.eigenvalues₀ j := fun j ↦ by
    have heq : hA.isHermitian.eigenvalues (e j) = hA.isHermitian.eigenvalues₀ j := by
      simp [IsHermitian.eigenvalues, e]
    exact heq ▸ hA.eigenvalues_pos (e j)
  have hσ₀ : ∀ μ ∈ σ₀, μ ≠ 0 := fun μ hμ ↦ by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hμ).1 with ⟨j, -, rfl⟩
    exact (heig_pos j).ne'
  have hα : 0 < α := heig_pos aIdx
  have hαβ : α ≤ β := hA.isHermitian.eigenvalues₀_antitone hb
  have hmem_im : ∀ i : I,
      hA.isHermitian.eigenvalues i ∈ Finset.univ.image hA.isHermitian.eigenvalues₀ := fun i ↦
    Finset.mem_image.mpr ⟨e.symm i, Finset.mem_univ _, rfl⟩
  have hspec : ∀ i : I, hA.isHermitian.eigenvalues i ∈ σ₀ ∨
      hA.isHermitian.eigenvalues i ∈ Set.Icc α β := fun i ↦ by
    by_cases hlt : hA.isHermitian.eigenvalues i < α ∨ β < hA.isHermitian.eigenvalues i
    · exact Or.inl (Finset.mem_filter.mpr ⟨hmem_im i, hlt⟩)
    · push Not at hlt
      exact Or.inr hlt
  have hC0 : 0 ≤ C := by
    have hmem_α : α ∈ σ₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ aIdx), le_rfl, hαβ⟩
    exact (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun μ₁ ↦ ∏ μ₀ ∈ σ₀, |1 - μ₁ / μ₀|) hmem_α)
  have hC : ∀ i : I, hA.isHermitian.eigenvalues i ∉ σ₀ →
      (∏ μ ∈ σ₀, |1 - hA.isHermitian.eigenvalues i / μ|) ≤ C := fun i hi ↦ by
    have hnot : ¬ (hA.isHermitian.eigenvalues i < α ∨ β < hA.isHermitian.eigenvalues i) :=
      fun hlt ↦ hi (Finset.mem_filter.mpr ⟨hmem_im i, hlt⟩)
    push Not at hnot
    have hmem_σ₁ : hA.isHermitian.eigenvalues i ∈ σ₁ :=
      Finset.mem_filter.mpr ⟨hmem_im i, hnot⟩
    exact Finset.le_sup' (fun μ₁ ↦ ∏ μ₀ ∈ σ₀, |1 - μ₁ / μ₀|) hmem_σ₁
  exact energyNorm_cgIterate_sub_le_clustered hA hσ₀ hα hαβ hspec hC0 hC b x₀ hr

section MatrixBounds

variable [Fintype J]

private lemma matrixEnergyNorm_cgMatrixIterate_sub_le_of_forall_col {A : Matrix I I 𝕜}
    (B X₀ : Matrix I J 𝕜) (r : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hcol : ∀ j : J,
      A.energyNorm (A.cgIterate (WithLp.toLp 2 fun k ↦ B k j)
        (WithLp.toLp 2 fun k ↦ X₀ k j) r -
          A⁻¹.toEuclideanLin (WithLp.toLp 2 fun k ↦ B k j)) ≤
        M * A.energyNorm (WithLp.toLp 2 fun k ↦ X₀ k j -
          (A⁻¹ * B) k j)) :
    A.matrixEnergyNorm (A.cgMatrixIterate B X₀ r - A⁻¹ * B) ≤
      M * A.matrixEnergyNorm (X₀ - A⁻¹ * B) := by
  rw [matrixEnergyNorm_def, matrixEnergyNorm_def]
  have hsq : ∑ j : J, (A.energyNorm (WithLp.toLp 2 fun i ↦
      (A.cgMatrixIterate B X₀ r - A⁻¹ * B) i j)) ^ 2 ≤
      M ^ 2 * ∑ j : J, (A.energyNorm (WithLp.toLp 2 fun i ↦ (X₀ - A⁻¹ * B) i j)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hdiff : (WithLp.toLp 2 fun i ↦ (A.cgMatrixIterate B X₀ r - A⁻¹ * B) i j) =
        A.cgIterate (WithLp.toLp 2 fun k ↦ B k j) (WithLp.toLp 2 fun k ↦ X₀ k j) r -
          A⁻¹.toEuclideanLin (WithLp.toLp 2 fun k ↦ B k j) := by
      rw [← toLp_cgMatrixIterate_col A B X₀ r j, ← toLp_mul_col A⁻¹ B j]
      apply WithLp.ofLp_injective 2; ext i; simp
    have hinit : (WithLp.toLp 2 fun i ↦ (X₀ - A⁻¹ * B) i j) =
        WithLp.toLp 2 fun k ↦ X₀ k j - (A⁻¹ * B) k j := by
      apply WithLp.ofLp_injective 2; ext i; simp
    rw [hdiff, hinit, ← mul_pow]
    exact pow_le_pow_left₀ (A.energyNorm_nonneg _) (hcol j) 2
  calc
    Real.sqrt (∑ j : J, (A.energyNorm (WithLp.toLp 2 fun i ↦
        (A.cgMatrixIterate B X₀ r - A⁻¹ * B) i j)) ^ 2)
        ≤ Real.sqrt (M ^ 2 * ∑ j : J, (A.energyNorm (WithLp.toLp 2 fun i ↦
            (X₀ - A⁻¹ * B) i j)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = M * Real.sqrt (∑ j : J, (A.energyNorm (WithLp.toLp 2 fun i ↦
          (X₀ - A⁻¹ * B) i j)) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0]

/-- **Chebyshev matrix Conjugate Gradient convergence bound** on $[\mu, L]$ ($\kappa = L / \mu$). -/
theorem matrixEnergyNorm_cgMatrixIterate_sub_le_chebyshev {A : Matrix I I 𝕜} (hA : A.PosDef)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (heig : ∀ i : I, IsHermitian.eigenvalues hA.isHermitian i ∈ Set.Icc μ L)
    (B X₀ : Matrix I J 𝕜) (r : ℕ) :
    let X_star := A⁻¹ * B
    let κ := L / μ
    A.matrixEnergyNorm (A.cgMatrixIterate B X₀ r - X_star) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ r * A.matrixEnergyNorm (X₀ - X_star) := by
  intro X_star κ
  have hκ_ge : 1 ≤ κ := (one_le_div hμ).mpr hμL
  have hsqrt_ge : 1 ≤ Real.sqrt κ := Real.le_sqrt_of_sq_le (by linarith)
  have hM0 : 0 ≤ 2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ r :=
    mul_nonneg zero_le_two (pow_nonneg (div_nonneg (sub_nonneg.mpr hsqrt_ge) (by positivity)) _)
  refine matrixEnergyNorm_cgMatrixIterate_sub_le_of_forall_col B X₀ r hM0 fun j ↦ ?_
  have hvec := energyNorm_cgIterate_sub_le_chebyshev hA hμ hμL heig
    (WithLp.toLp 2 fun k ↦ B k j) (WithLp.toLp 2 fun k ↦ X₀ k j) r
  have he₀ : WithLp.toLp 2 (fun k ↦ X₀ k j) - A⁻¹.toEuclideanLin (WithLp.toLp 2 fun k ↦ B k j) =
      WithLp.toLp 2 fun k ↦ X₀ k j - (A⁻¹ * B) k j := by
    rw [← toLp_mul_col A⁻¹ B j]; apply WithLp.ofLp_injective 2; ext i; simp
  simpa only [he₀] using hvec

/-- **Clustered-eigenvalue matrix Conjugate Gradient convergence bound** for an arbitrary nonzero
outlier set $\sigma_0$. -/
theorem matrixEnergyNorm_cgMatrixIterate_sub_le_clustered {A : Matrix I I 𝕜} (hA : A.PosDef)
    {σ₀ : Finset ℝ} (hσ₀ : ∀ μ ∈ σ₀, μ ≠ 0)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hspec : ∀ i : I, hA.isHermitian.eigenvalues i ∈ σ₀ ∨
      hA.isHermitian.eigenvalues i ∈ Set.Icc α β)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i : I, hA.isHermitian.eigenvalues i ∉ σ₀ →
      (∏ μ ∈ σ₀, |1 - hA.isHermitian.eigenvalues i / μ|) ≤ C)
    (B X₀ : Matrix I J 𝕜) {r : ℕ} (hr : σ₀.card ≤ r) :
    let X_star := A⁻¹ * B
    A.matrixEnergyNorm (A.cgMatrixIterate B X₀ r - X_star) ≤
      2 * C * ((Real.sqrt (β / α) - 1) / (Real.sqrt (β / α) + 1)) ^ (r - σ₀.card) *
        A.matrixEnergyNorm (X₀ - X_star) := by
  intro X_star
  have hκ_ge : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  have hsqrt_ge : 1 ≤ Real.sqrt (β / α) := Real.le_sqrt_of_sq_le (by linarith)
  have hM0 : 0 ≤ 2 * C * ((Real.sqrt (β / α) - 1) / (Real.sqrt (β / α) + 1)) ^ (r - σ₀.card) :=
    mul_nonneg (mul_nonneg zero_le_two hC0)
      (pow_nonneg (div_nonneg (sub_nonneg.mpr hsqrt_ge) (by positivity)) _)
  refine matrixEnergyNorm_cgMatrixIterate_sub_le_of_forall_col B X₀ r hM0 fun j ↦ ?_
  have hvec := energyNorm_cgIterate_sub_le_clustered hA hσ₀ hα hαβ hspec hC0 hC
    (WithLp.toLp 2 fun k ↦ B k j) (WithLp.toLp 2 fun k ↦ X₀ k j) hr
  have he₀ : WithLp.toLp 2 (fun k ↦ X₀ k j) - A⁻¹.toEuclideanLin (WithLp.toLp 2 fun k ↦ B k j) =
      WithLp.toLp 2 fun k ↦ X₀ k j - (A⁻¹ * B) k j := by
    rw [← toLp_mul_col A⁻¹ B j]; apply WithLp.ofLp_injective 2; ext i; simp
  simpa only [he₀] using hvec

/-- **Ordered-eigenvalue clustered matrix Conjugate Gradient convergence bound**. -/
theorem matrixEnergyNorm_cgMatrixIterate_sub_le_clustered_ordered {A : Matrix I I 𝕜}
    (hA : A.PosDef) (bIdx aIdx : Fin (Fintype.card I)) (hb : bIdx ≤ aIdx)
    (B X₀ : Matrix I J 𝕜) {r : ℕ}
    (hr : ((Finset.univ.image hA.isHermitian.eigenvalues₀).filter
      (fun μ ↦ μ < hA.isHermitian.eigenvalues₀ aIdx ∨
        hA.isHermitian.eigenvalues₀ bIdx < μ)).card ≤ r) :
    let X_star := A⁻¹ * B
    let α := hA.isHermitian.eigenvalues₀ aIdx
    let β := hA.isHermitian.eigenvalues₀ bIdx
    let σ₀ := (Finset.univ.image hA.isHermitian.eigenvalues₀).filter (fun μ ↦ μ < α ∨ β < μ)
    let σ₁ := (Finset.univ.image hA.isHermitian.eigenvalues₀).filter (fun μ ↦ α ≤ μ ∧ μ ≤ β)
    let hσ₁ : σ₁.Nonempty := ⟨α, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ aIdx), le_rfl,
        hA.isHermitian.eigenvalues₀_antitone hb⟩⟩
    let C := σ₁.sup' hσ₁ (fun μ₁ ↦ ∏ μ₀ ∈ σ₀, |1 - μ₁ / μ₀|)
    A.matrixEnergyNorm (A.cgMatrixIterate B X₀ r - X_star) ≤
      2 * C * ((Real.sqrt (β / α) - 1) / (Real.sqrt (β / α) + 1)) ^ (r - σ₀.card) *
        A.matrixEnergyNorm (X₀ - X_star) := by
  intro X_star α β σ₀ σ₁ hσ₁ C
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
  have hα : 0 < α := by
    have heq : hA.isHermitian.eigenvalues (e aIdx) = α := by simp [α, IsHermitian.eigenvalues, e]
    exact heq ▸ hA.eigenvalues_pos (e aIdx)
  have hαβ : α ≤ β := hA.isHermitian.eigenvalues₀_antitone hb
  have hκ_ge : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  have hsqrt_ge : 1 ≤ Real.sqrt (β / α) := Real.le_sqrt_of_sq_le (by linarith)
  have hC0 : 0 ≤ C := by
    have hmem_α : α ∈ σ₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ aIdx), le_rfl, hαβ⟩
    exact (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun μ₁ ↦ ∏ μ₀ ∈ σ₀, |1 - μ₁ / μ₀|) hmem_α)
  have hM0 : 0 ≤ 2 * C * ((Real.sqrt (β / α) - 1) / (Real.sqrt (β / α) + 1)) ^ (r - σ₀.card) :=
    mul_nonneg (mul_nonneg zero_le_two hC0)
      (pow_nonneg (div_nonneg (sub_nonneg.mpr hsqrt_ge) (by positivity)) _)
  refine matrixEnergyNorm_cgMatrixIterate_sub_le_of_forall_col B X₀ r hM0 fun j ↦ ?_
  have hvec := energyNorm_cgIterate_sub_le_clustered_ordered hA bIdx aIdx hb
    (WithLp.toLp 2 fun k ↦ B k j) (WithLp.toLp 2 fun k ↦ X₀ k j) hr
  have he₀ : WithLp.toLp 2 (fun k ↦ X₀ k j) - A⁻¹.toEuclideanLin (WithLp.toLp 2 fun k ↦ B k j) =
      WithLp.toLp 2 fun k ↦ X₀ k j - (A⁻¹ * B) k j := by
    rw [← toLp_mul_col A⁻¹ B j]; apply WithLp.ofLp_injective 2; ext i; simp
  simpa only [he₀] using hvec

end MatrixBounds

end ClusteredCG

/-! ### 4. Concrete `Fin 3` Clustered-CG Speedup Witness -/

section FinThreeWitness

/-- Concrete `Fin 3` witness on `A = Matrix.diagonal ![100, 1, 1]`: `A` is positive definite with
`(A - 1).rank = 1` and global condition number `A.l2CondNumber = 100` (so the unclustered
2-step Chebyshev factor exceeds `1`), yet both vector and matrix Conjugate Gradients fail to solve
at steps `0` and `1` and terminate exactly at step `2 = (A - 1).rank + 1 < 3`, matching the
clustered-eigenvalue convergence bound with outlier set `{100}` and cluster `[1, 1]`. -/
theorem exists_clustered_cg_speedup_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3))
      (B : Matrix (Fin 3) (Fin 2) ℝ),
      A = Matrix.diagonal ![100, 1, 1] ∧
      A.PosDef ∧
      (A - 1).rank = 1 ∧
      A.l2CondNumber = 100 ∧
      1 < 2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ 2 ∧
      A.cgIterate b 0 0 ≠ A⁻¹.toEuclideanLin b ∧
      A.cgIterate b 0 1 ≠ A⁻¹.toEuclideanLin b ∧
      A.cgIterate b 0 2 = A⁻¹.toEuclideanLin b ∧
      0 < A.matrixEnergyNorm (A⁻¹ * B) ∧
      A.cgMatrixIterate B 0 0 ≠ A⁻¹ * B ∧
      A.cgMatrixIterate B 0 2 = A⁻¹ * B := by
  let d : Fin 3 → ℝ := ![100, 1, 1]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  let B : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j = 0 then (1 : ℝ) else if i = 0 then 1 else 0
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> simp [d]
  have hrank : (A - 1).rank = 1 := by
    have hsub : A - 1 = Matrix.diagonal ![99, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, d]
    rw [hsub]
    have hrange : LinearMap.range (Matrix.diagonal (![99, 0, 0] : Fin 3 → ℝ)).mulVecLin =
        Submodule.span ℝ ({Pi.single (0 : Fin 3) (1 : ℝ)} : Set (Fin 3 → ℝ)) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩
        have hv : Matrix.diagonal (![99, 0, 0] : Fin 3 → ℝ) *ᵥ v =
            ((99 : ℝ) * v 0) • Pi.single (0 : Fin 3) (1 : ℝ) := by
          ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
        change Matrix.diagonal (![99, 0, 0] : Fin 3 → ℝ) *ᵥ v ∈ _
        rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨(1 / 99 : ℝ) • Pi.single (0 : Fin 3) (1 : ℝ), ?_⟩
        ext i; fin_cases i <;> simp
    have hne : (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0; simp at h0
    rw [← finrank_range_mulVecLin, hrange, finrank_span_singleton hne]
  have hA_inv : A⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num [d]
  have hnormA : ‖A‖ = 100 := by
    rw [l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num [d]
    · exact (by norm_num [d] : (100 : ℝ) ≤ ‖d 0‖).trans (norm_le_pi_norm d 0)
  have hnormA_inv : ‖A⁻¹‖ = 1 := by
    rw [hA_inv, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num [d]
    · exact (by norm_num [d] : (1 : ℝ) ≤ ‖(d 1)⁻¹‖).trans
        (norm_le_pi_norm (fun i ↦ (d i)⁻¹) 1)
  have hcond : A.l2CondNumber = 100 := by
    rw [l2CondNumber_def, hnormA, hnormA_inv, mul_one]
  have hcheb_gt :
      1 < 2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ 2 := by
    rw [hcond, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hAx_star : A.toEuclideanLin (A⁻¹.toEuclideanLin b) = b := by
    have hdet := A.isUnit_iff_isUnit_det.mp hA.isUnit
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv A hdet, toLpLin_one, LinearMap.id_apply]
  have hx0_ne : A.cgIterate b 0 0 ≠ A⁻¹.toEuclideanLin b := by
    rw [cgIterate_zero]
    intro h0
    have hb0 : b = 0 := by rw [← hAx_star, ← h0, map_zero]
    have h0' := congrFun (congrArg WithLp.ofLp hb0) 0
    simp [b] at h0'
  have hx1_ne : A.cgIterate b 0 1 ≠ A⁻¹.toEuclideanLin b := by
    intro h1
    have hmem : A.cgIterate b 0 1 - 0 ∈
        Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin 0) 1 :=
      cgIterate_sub_mem_krylovSubspace hA b 0 1
    rw [sub_zero, map_zero, sub_zero, Module.End.krylovSubspace_one, h1,
      Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hcA := congrArg A.toEuclideanLin hc
    rw [map_smul, hAx_star] at hcA
    have h0 := congrFun (congrArg WithLp.ofLp hcA) 0
    have h1' := congrFun (congrArg WithLp.ofLp hcA) 1
    simp [A, d, b, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_three] at h0 h1'
    linarith
  have hx2 : A.cgIterate b 0 2 = A⁻¹.toEuclideanLin b :=
    cgIterate_eq_of_rank_sub_one_add_one_le hA b 0 (by rw [hrank])
  have hX0_ne : A.cgMatrixIterate B 0 0 ≠ A⁻¹ * B := by
    rw [cgMatrixIterate_zero]
    intro h0
    have hB0 : B = 0 := by
      have hdet := A.isUnit_iff_isUnit_det.mp hA.isUnit
      calc B = (A * A⁻¹) * B := by rw [mul_nonsing_inv A hdet, Matrix.one_mul]
        _ = A * (A⁻¹ * B) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [← h0, Matrix.mul_zero]
    have h00 := congrFun (congrFun hB0 0) 0
    simp [B] at h00
  have hX2 : A.cgMatrixIterate B 0 2 = A⁻¹ * B :=
    cgMatrixIterate_eq_of_rank_sub_one_add_one_le hA B 0 (by rw [hrank])
  have hmat_pos : 0 < A.matrixEnergyNorm (A⁻¹ * B) := by
    refine lt_of_le_of_ne (A.matrixEnergyNorm_nonneg _) fun h0 ↦ ?_
    have hzero : A⁻¹ * B = 0 := (matrixEnergyNorm_eq_zero_iff hA).mp h0.symm
    exact hX0_ne (by rw [cgMatrixIterate_zero, hzero])
  exact ⟨A, b, B, rfl, hA, hrank, hcond, hcheb_gt, hx0_ne, hx1_ne, hx2, hmat_pos, hX0_ne, hX2⟩

end FinThreeWitness

end Matrix
