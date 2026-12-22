module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# LSQR Least-Squares Krylov Method and Golub--Kahan Equivalence

For rectangular matrices $A \in M_{m \times n}(\mathbb{K})$ over `RCLike` scalar fields
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ with full column rank ($A^* A > 0$), this module
formalizes the LSQR iterative least-squares method (`Matrix.lsqrIterate`) as Conjugate Gradients
on the normal equations $A^* A x = A^* b$, establishes its variational Euclidean residual
minimization over the affine normal-equations Krylov subspace, finite termination at the
Moore--Penrose solution $A^+ b$, and Chebyshev / $\kappa_2(A^* A)$ convergence rates, proves the
Paige--Saunders Golub--Kahan lower-bidiagonal equivalence over $\mathbb{R}$, and exhibits concrete
$3 \times 2$ positive and rank-deficient negative witnesses.

## Main declarations

- **Generic `[RCLike 𝕜]` LSQR theory**: `Matrix.posDef_conjTranspose_mul_self_iff_injective_mulVec`,
  `Matrix.lsqrIterate`, `Matrix.lsqrIterate_def`, `Matrix.lsqrIterate_zero`,
  `Matrix.lsqrIterate_eq_cgIterate`, `Matrix.lsqrIterate_zero_matrix`,
  `Matrix.lsqrIterate_sub_mem_krylovSubspace`, `Matrix.lsqrIterate_normal_orthog`,
  `Matrix.lsqrIterate_residual_orthog`,
  `Matrix.toEuclideanLin_lsqrIterate_sub_eq_starProjection`, `Matrix.isLeast_norm_sub_lsqrIterate`,
  `Matrix.existsUnique_lsqrIterate_norm_sub`, `Matrix.lsqrIterate_eq_pinv_of_finrank_le`,
  `Matrix.lsqrIterate_eq_pinv_of_card_le`, `Matrix.isLeastSquaresSol_lsqrIterate_of_card_le`,
  `Matrix.normal_eq_lsqrIterate_of_card_le`,
  `Matrix.norm_toEuclideanLin_lsqrIterate_sub_le_chebyshev`,
  `Matrix.norm_toEuclideanLin_lsqrIterate_sub_le_l2CondNumber`.
- **Paige--Saunders Golub--Kahan bidiagonal equivalence**: `Matrix.lsqrBidiagMatrix`,
  `Matrix.lsqrBidiagRHS`, `Matrix.IsGolubKahanBidiag.range_toEuclideanLin_V_eq_krylovSubspace`,
  `Matrix.IsGolubKahanBidiag.norm_sub_eq_lsqrBidiag`,
  `Matrix.IsGolubKahanBidiag.eq_lsqrIterate_iff_isLeastSquaresSol_bidiag`.
- **Tall `Fin 3 × Fin 2` witnesses**: `Matrix.exists_lsqrIterate_fin_three_two`.

## References

* Davide Bianchi, Alessandro Buccini, Marco Donatelli, Emma Randazzo, *Graph Laplacian for image
  deblurring*, arXiv:2102.10327 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial

namespace Matrix

open scoped Matrix InnerProductSpace ComplexOrder

/-! ### 1. Generic `[RCLike 𝕜]` LSQR Theory -/

section GenericLSQRPosDef

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The normal matrix $A^* A$ is positive definite if and only if $A.\mathrm{mulVec}$ is
injective. -/
theorem posDef_conjTranspose_mul_self_iff_injective_mulVec (A : Matrix m n 𝕜) :
    (Aᴴ * A).PosDef ↔ Function.Injective A.mulVec :=
  ⟨fun hA _ _ hxy ↦ hA.mulVec_injective (by rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]),
    fun hA ↦ PosDef.conjTranspose_mul_self A hA⟩

end GenericLSQRPosDef

section GenericLSQREucl

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

private lemma posDef_conjTranspose_mul_self_iff_injective (A : Matrix m n 𝕜) :
    (Aᴴ * A).PosDef ↔ Function.Injective A.toEuclideanLin := by
  rw [posDef_conjTranspose_mul_self_iff_injective_mulVec]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · apply WithLp.ofLp_injective 2
    exact h (congrArg (WithLp.ofLp (p := 2)) hxy)
  · have hlin : A.toEuclideanLin (WithLp.toLp 2 x) = A.toEuclideanLin (WithLp.toLp 2 y) :=
      WithLp.ofLp_injective 2 hxy
    exact congrArg (WithLp.ofLp (p := 2)) (h hlin)

end GenericLSQREucl

section GenericLSQR

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The $k$-th LSQR iterate for the least-squares problem $\min_x \|b - A x\|_2$, defined as the
$k$-th Conjugate Gradient iterate on the normal equations $A^* A x = A^* b$. -/
noncomputable def lsqrIterate (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x₀ : EuclideanSpace 𝕜 n) (k : ℕ) : EuclideanSpace 𝕜 n :=
  (Aᴴ * A).cgIterate (Aᴴ.toEuclideanLin b) x₀ k

/-- Definitional expansion of `Matrix.lsqrIterate`. -/
theorem lsqrIterate_def (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n)
    (k : ℕ) : A.lsqrIterate b x₀ k = (Aᴴ * A).cgIterate (Aᴴ.toEuclideanLin b) x₀ k := rfl

/-- The `0`-th LSQR iterate equals the initial guess `x₀`. -/
@[simp, grind =] theorem lsqrIterate_zero (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x₀ : EuclideanSpace 𝕜 n) : A.lsqrIterate b x₀ 0 = x₀ := by
  rw [lsqrIterate_def, cgIterate_zero]

/-- LSQR coincides with Conjugate Gradients on the normal system $A^* A x = A^* b$. -/
theorem lsqrIterate_eq_cgIterate (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    A.lsqrIterate b x₀ k = (Aᴴ * A).cgIterate (Aᴴ.toEuclideanLin b) x₀ k := rfl

/-- For the zero matrix, `Matrix.lsqrIterate` fixes `x₀` at every step `k`. -/
@[simp, grind =] theorem lsqrIterate_zero_matrix (b : EuclideanSpace 𝕜 m)
    (x₀ : EuclideanSpace 𝕜 n) (k : ℕ) : (0 : Matrix m n 𝕜).lsqrIterate b x₀ k = x₀ := by
  rw [lsqrIterate_def, conjTranspose_zero, Matrix.zero_mul, map_zero, LinearMap.zero_apply,
    cgIterate_def]
  simp only [CFC.sqrt_zero, inv_zero, map_zero, LinearMap.zero_apply, add_zero]

private lemma conjTranspose_mul_self_toEuclideanLin_sub (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) :
    Aᴴ.toEuclideanLin b - (Aᴴ * A).toEuclideanLin x₀ =
      Aᴴ.toEuclideanLin (b - A.toEuclideanLin x₀) := by
  rw [map_sub]
  congr 1
  simp [toEuclideanLin, toLpLin_mul_same]

/-- Under $(A^* A) > 0$, `A.lsqrIterate b x₀ k` belongs to the affine normal-equations Krylov
subspace $x_0 + \mathcal{K}_k(A^* A, A^*(b - A x_0))$. -/
theorem lsqrIterate_sub_mem_krylovSubspace {A : Matrix m n 𝕜} (hA : (Aᴴ * A).PosDef)
    (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    A.lsqrIterate b x₀ k - x₀ ∈
      Module.End.krylovSubspace (Aᴴ * A).toEuclideanLin
        (Aᴴ.toEuclideanLin (b - A.toEuclideanLin x₀)) k := by
  rw [lsqrIterate_def, ← conjTranspose_mul_self_toEuclideanLin_sub]
  exact cgIterate_sub_mem_krylovSubspace hA (Aᴴ.toEuclideanLin b) x₀ k

/-- Normal-equations residual orthogonality: for $A^* A > 0$ and every
$w \in \mathcal{K}_k(A^* A, A^*(b - A x_0))$,
$\langle A^*(b - A x_k), w \rangle = 0$. -/
theorem lsqrIterate_normal_orthog {A : Matrix m n 𝕜} (hA : (Aᴴ * A).PosDef)
    (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) (k : ℕ) {w : EuclideanSpace 𝕜 n}
    (hw : w ∈ Module.End.krylovSubspace (Aᴴ * A).toEuclideanLin
      (Aᴴ.toEuclideanLin (b - A.toEuclideanLin x₀)) k) :
    ⟪Aᴴ.toEuclideanLin (b - A.toEuclideanLin (A.lsqrIterate b x₀ k)), w⟫_𝕜 = 0 := by
  have hw' : w ∈ Module.End.krylovSubspace (Aᴴ * A).toEuclideanLin
      (Aᴴ.toEuclideanLin b - (Aᴴ * A).toEuclideanLin x₀) k := by
    rwa [conjTranspose_mul_self_toEuclideanLin_sub]
  have horth := cgIterate_orthog hA (Aᴴ.toEuclideanLin b) x₀ k hw'
  rwa [conjTranspose_mul_self_toEuclideanLin_sub, ← lsqrIterate_def] at horth

/-- Residual orthogonality onto $A \mathcal{K}_k(A^* A, A^*(b - A x_0))$: for $A^* A > 0$ and every
$w \in \mathcal{K}_k(A^* A, A^*(b - A x_0))$,
$\langle b - A x_k, A w \rangle = 0$. -/
theorem lsqrIterate_residual_orthog {A : Matrix m n 𝕜} (hA : (Aᴴ * A).PosDef)
    (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) (k : ℕ) {w : EuclideanSpace 𝕜 n}
    (hw : w ∈ Module.End.krylovSubspace (Aᴴ * A).toEuclideanLin
      (Aᴴ.toEuclideanLin (b - A.toEuclideanLin x₀)) k) :
    ⟪b - A.toEuclideanLin (A.lsqrIterate b x₀ k), A.toEuclideanLin w⟫_𝕜 = 0 := by
  rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint]
  exact lsqrIterate_normal_orthog hA b x₀ k hw

/-- Orthogonal projection identity: under $A^* A > 0$, $A(x_k - x_0)$ is the orthogonal projection
of $b - A x_0$ onto $A(\mathcal{K}_k(A^* A, A^*(b - A x_0)))$. -/
theorem toEuclideanLin_lsqrIterate_sub_eq_starProjection {A : Matrix m n 𝕜} (hA : (Aᴴ * A).PosDef)
    (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    A.toEuclideanLin (A.lsqrIterate b x₀ k - x₀) =
      ((Module.End.krylovSubspace (Aᴴ * A).toEuclideanLin
        (Aᴴ.toEuclideanLin (b - A.toEuclideanLin x₀)) k).map A.toEuclideanLin).starProjection
        (b - A.toEuclideanLin x₀) := by
  let K := Module.End.krylovSubspace (Aᴴ * A).toEuclideanLin
    (Aᴴ.toEuclideanLin (b - A.toEuclideanLin x₀)) k
  let W := K.map A.toEuclideanLin
  have hmem : A.toEuclideanLin (A.lsqrIterate b x₀ k - x₀) ∈ W :=
    Submodule.mem_map_of_mem (lsqrIterate_sub_mem_krylovSubspace hA b x₀ k)
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun u hu ↦ ?_
  rcases Submodule.mem_map.mp hu with ⟨w, hw, rfl⟩
  rw [show (b - A.toEuclideanLin x₀) - A.toEuclideanLin (A.lsqrIterate b x₀ k - x₀) =
      b - A.toEuclideanLin (A.lsqrIterate b x₀ k) by rw [map_sub]; abel]
  exact lsqrIterate_residual_orthog hA b x₀ k hw

private lemma norm_sub_sq_eq_add_sq_lsqrIterate {A : Matrix m n 𝕜} (hA : (Aᴴ * A).PosDef)
    (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) (k : ℕ) {x : EuclideanSpace 𝕜 n}
    (hx : x - x₀ ∈ Module.End.krylovSubspace (Aᴴ * A).toEuclideanLin
      (Aᴴ.toEuclideanLin (b - A.toEuclideanLin x₀)) k) :
    ‖b - A.toEuclideanLin x‖ ^ 2 =
      ‖b - A.toEuclideanLin (A.lsqrIterate b x₀ k)‖ ^ 2 +
        ‖A.toEuclideanLin (x - A.lsqrIterate b x₀ k)‖ ^ 2 := by
  let K := Module.End.krylovSubspace (Aᴴ * A).toEuclideanLin
    (Aᴴ.toEuclideanLin (b - A.toEuclideanLin x₀)) k
  have hdiff : A.lsqrIterate b x₀ k - x ∈ K := by
    rw [show A.lsqrIterate b x₀ k - x = (A.lsqrIterate b x₀ k - x₀) - (x - x₀) by abel]
    exact Submodule.sub_mem _ (lsqrIterate_sub_mem_krylovSubspace hA b x₀ k) hx
  have horth : ⟪b - A.toEuclideanLin (A.lsqrIterate b x₀ k),
      A.toEuclideanLin (A.lsqrIterate b x₀ k - x)⟫_𝕜 = 0 :=
    lsqrIterate_residual_orthog hA b x₀ k hdiff
  rw [show b - A.toEuclideanLin x = (b - A.toEuclideanLin (A.lsqrIterate b x₀ k)) +
      A.toEuclideanLin (A.lsqrIterate b x₀ k - x) by rw [map_sub]; abel,
    sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
    show A.lsqrIterate b x₀ k - x = -(x - A.lsqrIterate b x₀ k) by abel,
    map_neg, norm_neg, sq]

/-- Residual-norm `IsLeast` optimality: under $A^* A > 0$, `A.lsqrIterate b x₀ k` minimizes
$\|b - A x\|_2$ over the affine Krylov subspace $x_0 + \mathcal{K}_k(A^* A, A^*(b - A x_0))$. -/
theorem isLeast_norm_sub_lsqrIterate {A : Matrix m n 𝕜} (hA : (Aᴴ * A).PosDef)
    (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let K := Module.End.krylovSubspace (Aᴴ * A).toEuclideanLin
      (Aᴴ.toEuclideanLin (b - A.toEuclideanLin x₀)) k
    IsLeast {t : ℝ | ∃ x : EuclideanSpace 𝕜 n, x - x₀ ∈ K ∧ t = ‖b - A.toEuclideanLin x‖}
      ‖b - A.toEuclideanLin (A.lsqrIterate b x₀ k)‖ := by
  refine ⟨⟨A.lsqrIterate b x₀ k, lsqrIterate_sub_mem_krylovSubspace hA b x₀ k, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hpyth := norm_sub_sq_eq_add_sq_lsqrIterate hA b x₀ k hx
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hpyth]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Unique variational characterization of `Matrix.lsqrIterate`: under $A^* A > 0$,
`A.lsqrIterate b x₀ k` is the unique minimizer of $\|b - A x\|_2$ over
$x_0 + \mathcal{K}_k(A^* A, A^*(b - A x_0))$. -/
theorem existsUnique_lsqrIterate_norm_sub {A : Matrix m n 𝕜} (hA : (Aᴴ * A).PosDef)
    (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let K := Module.End.krylovSubspace (Aᴴ * A).toEuclideanLin
      (Aᴴ.toEuclideanLin (b - A.toEuclideanLin x₀)) k
    ∃! x : EuclideanSpace 𝕜 n, x - x₀ ∈ K ∧
      ∀ y : EuclideanSpace 𝕜 n, y - x₀ ∈ K →
        ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin y‖ := by
  intro K
  refine ⟨A.lsqrIterate b x₀ k, ⟨lsqrIterate_sub_mem_krylovSubspace hA b x₀ k,
    fun y hy ↦ (isLeast_norm_sub_lsqrIterate hA b x₀ k).2 ⟨y, hy, rfl⟩⟩, ?_⟩
  rintro x ⟨hx, hmin⟩
  have hle : ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin (A.lsqrIterate b x₀ k)‖ :=
    hmin _ (lsqrIterate_sub_mem_krylovSubspace hA b x₀ k)
  have hsq_le : ‖b - A.toEuclideanLin x‖ ^ 2 ≤
      ‖b - A.toEuclideanLin (A.lsqrIterate b x₀ k)‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  rw [norm_sub_sq_eq_add_sq_lsqrIterate hA b x₀ k hx] at hsq_le
  have hzero : ‖A.toEuclideanLin (x - A.lsqrIterate b x₀ k)‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hinj := (posDef_conjTranspose_mul_self_iff_injective A).mp hA
  exact sub_eq_zero.mp (hinj (by simpa only [map_zero] using norm_eq_zero.mp hzero))

private lemma inv_conjTranspose_mul_self_toEuclideanLin_eq_pinv {A : Matrix m n 𝕜}
    (hA : (Aᴴ * A).PosDef) (b : EuclideanSpace 𝕜 m) :
    (Aᴴ * A)⁻¹.toEuclideanLin (Aᴴ.toEuclideanLin b) = A.pinv.toEuclideanLin b := by
  have hinj : Function.Injective A.mulVec :=
    (posDef_conjTranspose_mul_self_iff_injective_mulVec A).mp hA
  rw [pinv_eq_of_mulVec_injective hinj]
  simp [toEuclideanLin, toLpLin_mul_same]

/-- Finite termination of LSQR for $k \ge \dim_{\mathbb{K}} K_{A^* A}(A^*(b - A x_0))$:
`A.lsqrIterate b x₀ k = A.pinv.toEuclideanLin b`. -/
theorem lsqrIterate_eq_pinv_of_finrank_le {A : Matrix m n 𝕜} (hA : (Aᴴ * A).PosDef)
    (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) {k : ℕ}
    (hk : Module.finrank 𝕜 (Module.End.krylovSubmodule (Aᴴ * A).toEuclideanLin
      (Aᴴ.toEuclideanLin (b - A.toEuclideanLin x₀))) ≤ k) :
    A.lsqrIterate b x₀ k = A.pinv.toEuclideanLin b := by
  have hk' : Module.finrank 𝕜 (Module.End.krylovSubmodule (Aᴴ * A).toEuclideanLin
      (Aᴴ.toEuclideanLin b - (Aᴴ * A).toEuclideanLin x₀)) ≤ k := by
    rwa [conjTranspose_mul_self_toEuclideanLin_sub]
  rw [lsqrIterate_def, cgIterate_eq_of_finrank_le hA (Aᴴ.toEuclideanLin b) x₀ hk',
    inv_conjTranspose_mul_self_toEuclideanLin_eq_pinv hA b]

/-- Finite termination of LSQR in at most $|n|$ steps ($k \ge |n|$):
`A.lsqrIterate b x₀ k = A.pinv.toEuclideanLin b`. -/
theorem lsqrIterate_eq_pinv_of_card_le {A : Matrix m n 𝕜} (hA : (Aᴴ * A).PosDef)
    (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) {k : ℕ} (hk : Fintype.card n ≤ k) :
    A.lsqrIterate b x₀ k = A.pinv.toEuclideanLin b := by
  rw [lsqrIterate_def, cgIterate_eq_of_card_le hA (Aᴴ.toEuclideanLin b) x₀ hk,
    inv_conjTranspose_mul_self_toEuclideanLin_eq_pinv hA b]

/-- When $k \ge |n|$ and $(A^* A) > 0$, `A.lsqrIterate b x₀ k` is a Euclidean least-squares
minimizer for $(A, b)$. -/
theorem isLeastSquaresSol_lsqrIterate_of_card_le {A : Matrix m n 𝕜} (hA : (Aᴴ * A).PosDef)
    (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) {k : ℕ} (hk : Fintype.card n ≤ k) :
    A.IsLeastSquaresSol b (A.lsqrIterate b x₀ k) := by
  rw [lsqrIterate_eq_pinv_of_card_le hA b x₀ hk]
  exact isLeastSquaresSol_pinv A b

/-- When $k \ge |n|$ and $(A^* A) > 0$, `A.lsqrIterate b x₀ k` solves the normal equations
$(A^* A) x = A^* b$. -/
theorem normal_eq_lsqrIterate_of_card_le {A : Matrix m n 𝕜} (hA : (Aᴴ * A).PosDef)
    (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) {k : ℕ} (hk : Fintype.card n ≤ k) :
    (Aᴴ * A).toEuclideanLin (A.lsqrIterate b x₀ k) = Aᴴ.toEuclideanLin b := by
  rw [lsqrIterate_eq_pinv_of_card_le hA b x₀ hk]
  rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, conjTranspose_mul_self_mul_pinv]

/-- **Chebyshev LSQR convergence bound** on $[\mu, L] \subseteq (0, \infty)$ containing the
eigenvalues of $A^* A$ ($\kappa = L / \mu$):
$\|A(x_k - x_\star)\|_2 \le 2 \bigl(\frac{\sqrt{\kappa} - 1}{\sqrt{\kappa} + 1}\bigr)^k
\|A(x_0 - x_\star)\|_2$. -/
theorem norm_toEuclideanLin_lsqrIterate_sub_le_chebyshev {A : Matrix m n 𝕜} (hA : (Aᴴ * A).PosDef)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (heig : ∀ i : n, IsHermitian.eigenvalues hA.isHermitian i ∈ Set.Icc μ L)
    (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let x_star := A.pinv.toEuclideanLin b
    let κ := L / μ
    ‖A.toEuclideanLin (A.lsqrIterate b x₀ k - x_star)‖ ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * ‖A.toEuclideanLin (x₀ - x_star)‖ := by
  intro x_star κ
  have hbound := energyNorm_cgIterate_sub_le_chebyshev hA hμ hμL heig (Aᴴ.toEuclideanLin b) x₀ k
  dsimp only at hbound
  dsimp only [x_star, κ]
  rw [← inv_conjTranspose_mul_self_toEuclideanLin_eq_pinv hA b]
  rw [lsqrIterate_def, ← energyNorm_conjTranspose_mul_self (P := A) (M := Aᴴ * A) rfl,
    ← energyNorm_conjTranspose_mul_self (P := A) (M := Aᴴ * A) rfl]
  exact hbound

/-- **Spectral condition-number LSQR convergence bound** with $\kappa = \kappa_2(A^* A)$:
$\|A(x_k - x_\star)\|_2 \le
2 \bigl(\frac{\sqrt{\kappa_2(A^* A)} - 1}{\sqrt{\kappa_2(A^* A)} + 1}\bigr)^k
\|A(x_0 - x_\star)\|_2$. -/
theorem norm_toEuclideanLin_lsqrIterate_sub_le_l2CondNumber [Nonempty n] {A : Matrix m n 𝕜}
    (hA : (Aᴴ * A).PosDef) (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let x_star := A.pinv.toEuclideanLin b
    ‖A.toEuclideanLin (A.lsqrIterate b x₀ k - x_star)‖ ≤
      2 * ((Real.sqrt (Aᴴ * A).l2CondNumber - 1) /
        (Real.sqrt (Aᴴ * A).l2CondNumber + 1)) ^ k *
        ‖A.toEuclideanLin (x₀ - x_star)‖ := by
  intro x_star
  have hbound := energyNorm_cgIterate_sub_le_l2CondNumber hA (Aᴴ.toEuclideanLin b) x₀ k
  dsimp only at hbound
  dsimp only [x_star]
  rw [← inv_conjTranspose_mul_self_toEuclideanLin_eq_pinv hA b]
  rw [lsqrIterate_def, ← energyNorm_conjTranspose_mul_self (P := A) (M := Aᴴ * A) rfl,
    ← energyNorm_conjTranspose_mul_self (P := A) (M := Aᴴ * A) rfl]
  exact hbound

end GenericLSQR

/-! ### 2. Paige--Saunders Golub--Kahan Bidiagonal Equivalence -/

section PaigeSaunders

/-- Extended $(k + 1) \times k$ lower bidiagonal matrix $B_k$ appearing in the LSQR subproblem:
matches `lowerBidiag α β` on the first `k` rows `Fin.castSucc r` and places `βNext` in row
`Fin.last k`, column `⟨k - 1, _⟩` when `0 < k` (and `0` elsewhere). -/
def lsqrBidiagMatrix {k : ℕ} (α : Fin k → ℝ) (β : Fin (k - 1) → ℝ) (βNext : ℝ) :
    Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of fun (r : Fin (k + 1)) (c : Fin k) ↦
    if hr : (r : ℕ) < k then lowerBidiag α β ⟨r, hr⟩ c
    else if (c : ℕ) + 1 = k then βNext else 0

/-- Definitional expansion of `Matrix.lsqrBidiagMatrix`. -/
theorem lsqrBidiagMatrix_def {k : ℕ} (α : Fin k → ℝ) (β : Fin (k - 1) → ℝ) (βNext : ℝ) :
    lsqrBidiagMatrix α β βNext = Matrix.of fun (r : Fin (k + 1)) (c : Fin k) ↦
      if hr : (r : ℕ) < k then lowerBidiag α β ⟨r, hr⟩ c
      else if (c : ℕ) + 1 = k then βNext else 0 := rfl

/-- Entry of `Matrix.lsqrBidiagMatrix` on the top $k \times k$ block `Fin.castSucc r`. -/
@[simp, grind =] theorem lsqrBidiagMatrix_apply_castSucc {k : ℕ} (α : Fin k → ℝ)
    (β : Fin (k - 1) → ℝ) (βNext : ℝ) (r c : Fin k) :
    lsqrBidiagMatrix α β βNext r.castSucc c = lowerBidiag α β r c := by
  simp [lsqrBidiagMatrix_def]

/-- Entry of `Matrix.lsqrBidiagMatrix` on the bottom row `Fin.last k`. -/
@[simp, grind =] theorem lsqrBidiagMatrix_apply_last {k : ℕ} (α : Fin k → ℝ)
    (β : Fin (k - 1) → ℝ) (βNext : ℝ) (c : Fin k) :
    lsqrBidiagMatrix α β βNext (Fin.last k) c = if (c : ℕ) + 1 = k then βNext else 0 := by
  simp [lsqrBidiagMatrix_def]

/-- Bottom-right entry `(Fin.last k, ⟨k - 1, _⟩)` of `Matrix.lsqrBidiagMatrix` when `0 < k`. -/
theorem lsqrBidiagMatrix_apply_last_last {k : ℕ} (hk : 0 < k) (α : Fin k → ℝ)
    (β : Fin (k - 1) → ℝ) (βNext : ℝ) :
    lsqrBidiagMatrix α β βNext (Fin.last k) ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ = βNext := by
  rw [lsqrBidiagMatrix_apply_last]
  split_ifs with h
  · rfl
  · exfalso; exact h (by dsimp; omega)

/-- Off-corner entries of the bottom row of `Matrix.lsqrBidiagMatrix` vanish. -/
theorem lsqrBidiagMatrix_apply_last_ne {k : ℕ} (α : Fin k → ℝ) (β : Fin (k - 1) → ℝ)
    (βNext : ℝ) {c : Fin k} (hc : (c : ℕ) + 1 ≠ k) :
    lsqrBidiagMatrix α β βNext (Fin.last k) c = 0 := by
  rw [lsqrBidiagMatrix_apply_last]
  split_ifs with h
  · exact absurd h hc
  · rfl

/-- Right-hand side vector $\beta_1 e_0 \in \mathbb{R}^{k + 1}$ of the LSQR bidiagonal
least-squares subproblem. -/
def lsqrBidiagRHS {k : ℕ} (β₁ : ℝ) : Fin (k + 1) → ℝ :=
  β₁ • Pi.single 0 1

/-- Definitional expansion of `Matrix.lsqrBidiagRHS`. -/
theorem lsqrBidiagRHS_def {k : ℕ} (β₁ : ℝ) :
    lsqrBidiagRHS (k := k) β₁ = β₁ • Pi.single 0 1 := rfl

/-- Coordinate `0` of `Matrix.lsqrBidiagRHS β₁` equals `β₁`. -/
@[simp, grind =] theorem lsqrBidiagRHS_apply_zero {k : ℕ} (β₁ : ℝ) :
    lsqrBidiagRHS (k := k) β₁ 0 = β₁ := by
  simp [lsqrBidiagRHS_def]

/-- Coordinates `r.succ` of `Matrix.lsqrBidiagRHS β₁` vanish. -/
@[simp, grind =] theorem lsqrBidiagRHS_apply_succ {k : ℕ} (β₁ : ℝ) (r : Fin k) :
    lsqrBidiagRHS (k := k) β₁ r.succ = 0 := by
  simp [lsqrBidiagRHS_def, Fin.succ_ne_zero]

private lemma transpose_mul_col_zero_of_gk {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {r₀ : Fin m → ℝ} {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (hGK : IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext) (hk : 0 < k) :
    Aᵀ *ᵥ U.col ⟨0, hk⟩ = α ⟨0, hk⟩ • V.col ⟨0, hk⟩ := by
  ext p
  have hcol := Matrix.ext_iff.mpr hGK.transpose_A_mul_U p ⟨0, hk⟩
  simp only [Matrix.mul_apply, transpose_apply, mulVec_apply_eq_sum, col_apply,
    Pi.smul_apply, smul_eq_mul] at hcol ⊢
  rw [hcol, Finset.sum_eq_single ⟨0, hk⟩ (fun s _ hs ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  · rw [lowerBidiag_apply_self, mul_comm]
  · have hs0 : (s : ℕ) ≠ 0 := fun h ↦ hs (Fin.ext h)
    rw [lowerBidiag_apply_ne α β ⟨by dsimp; omega, by dsimp; omega⟩, mul_zero]

private lemma transpose_mul_col_succ_of_gk {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {r₀ : Fin m → ℝ} {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (hGK : IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext) {r : ℕ} (hr : r + 1 < k) :
    Aᵀ *ᵥ U.col ⟨r + 1, hr⟩ =
      β ⟨r, by omega⟩ • V.col ⟨r, by omega⟩ + α ⟨r + 1, hr⟩ • V.col ⟨r + 1, hr⟩ := by
  ext p
  have hcol := Matrix.ext_iff.mpr hGK.transpose_A_mul_U p ⟨r + 1, hr⟩
  simp only [Matrix.mul_apply, transpose_apply, mulVec_apply_eq_sum, col_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcol ⊢
  rw [hcol]
  have hpair : (Finset.univ : Finset (Fin k)).filter
      (fun s : Fin k ↦ s = ⟨r, by omega⟩ ∨ s = ⟨r + 1, hr⟩) =
      {⟨r, by omega⟩, ⟨r + 1, hr⟩} := by
    ext s; simp
  rw [← Finset.sum_filter_of_ne
    (p := fun s : Fin k ↦ s = ⟨r, by omega⟩ ∨ s = ⟨r + 1, hr⟩) fun s _ hs ↦ by
      by_contra hmem
      push Not at hmem
      have hs1 : (s : ℕ) ≠ r := fun h ↦ hmem.1 (Fin.ext h)
      have hs2 : (s : ℕ) ≠ r + 1 := fun h ↦ hmem.2 (Fin.ext h)
      exact hs (by rw [lowerBidiag_apply_ne α β ⟨by dsimp; omega, by dsimp; omega⟩, mul_zero])]
  rw [hpair, Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
    lowerBidiag_apply_of_eq_add_one α β (show ((⟨r + 1, hr⟩ : Fin k) : ℕ) =
      ((⟨r, by omega⟩ : Fin k) : ℕ) + 1 by rfl),
    lowerBidiag_apply_self]
  dsimp only
  ring

private lemma mul_col_of_lt_of_gk {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {r₀ : Fin m → ℝ} {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (hGK : IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext) {c : ℕ} (hc : c + 1 < k) :
    A *ᵥ V.col ⟨c, by omega⟩ =
      α ⟨c, by omega⟩ • U.col ⟨c, by omega⟩ + β ⟨c, by omega⟩ • U.col ⟨c + 1, hc⟩ := by
  have hk : 0 < k := by omega
  ext q
  have hcol := Matrix.ext_iff.mpr (hGK.mul_V_eq_of_pos hk) q ⟨c, by omega⟩
  have hne : (⟨c, by omega⟩ : Fin k) ≠ ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.single_eq_of_ne hne,
    mul_zero, smul_zero, add_zero] at hcol
  simp only [mulVec_apply_eq_sum, col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← show (A * V) q ⟨c, by omega⟩ = ∑ j : Fin n, A q j * V j ⟨c, by omega⟩ from
    Matrix.mul_apply, hcol, Matrix.mul_apply]
  have hpair : (Finset.univ : Finset (Fin k)).filter
      (fun r : Fin k ↦ r = ⟨c, by omega⟩ ∨ r = ⟨c + 1, hc⟩) =
      {⟨c, by omega⟩, ⟨c + 1, hc⟩} := by
    ext r; simp
  rw [← Finset.sum_filter_of_ne
    (p := fun r : Fin k ↦ r = ⟨c, by omega⟩ ∨ r = ⟨c + 1, hc⟩) fun r _ hr ↦ by
      by_contra hmem
      push Not at hmem
      have hr1 : (r : ℕ) ≠ c := fun h ↦ hmem.1 (Fin.ext h)
      have hr2 : (r : ℕ) ≠ c + 1 := fun h ↦ hmem.2 (Fin.ext h)
      exact hr (by rw [lowerBidiag_apply_ne α β ⟨by dsimp; omega, by dsimp; omega⟩, mul_zero])]
  rw [hpair, Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
    lowerBidiag_apply_self, lowerBidiag_apply_of_eq_add_one α β rfl]
  dsimp only
  ring

private lemma normal_mul_col_of_lt_of_gk {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {r₀ : Fin m → ℝ} {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (hGK : IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext) {c : ℕ} (hc : c + 1 < k) :
    ∃ a b : ℝ, (Aᵀ * A) *ᵥ V.col ⟨c, by omega⟩ =
      (if hc0 : 0 < c then a • V.col ⟨c - 1, by omega⟩ else 0) + b • V.col ⟨c, by omega⟩ +
        (β ⟨c, by omega⟩ * α ⟨c + 1, hc⟩) • V.col ⟨c + 1, hc⟩ := by
  have h1 := mul_col_of_lt_of_gk hGK hc
  have h2 := transpose_mul_col_succ_of_gk hGK hc
  rw [← mulVec_mulVec, h1, mulVec_add, mulVec_smul, mulVec_smul, h2]
  cases c with
  | zero =>
    have h0 := transpose_mul_col_zero_of_gk hGK (by omega : 0 < k)
    refine ⟨0, α ⟨0, by omega⟩ * α ⟨0, by omega⟩ + β ⟨0, by omega⟩ * β ⟨0, by omega⟩, ?_⟩
    rw [h0]
    simp only [Nat.lt_irrefl, ↓reduceDIte, zero_add, smul_smul, smul_add, add_smul]
    abel
  | succ m =>
    have hm := transpose_mul_col_succ_of_gk hGK (by omega : m + 1 < k)
    refine ⟨α ⟨m + 1, by omega⟩ * β ⟨m, by omega⟩,
      α ⟨m + 1, by omega⟩ * α ⟨m + 1, by omega⟩ + β ⟨m + 1, by omega⟩ * β ⟨m + 1, by omega⟩, ?_⟩
    rw [hm]
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, smul_add, smul_smul, add_smul]
    abel

/-- **Krylov subspace equivalence for Golub--Kahan lower bidiagonalization**: under `0 < k`,
`β₁ ≠ 0`, `∀ i, α i ≠ 0`, and `∀ i, β i ≠ 0`, the range of `V.toEuclideanLin` equals
`Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin (b - A x₀)) k`. -/
theorem IsGolubKahanBidiag.range_toEuclideanLin_V_eq_krylovSubspace {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x₀ : Fin n → ℝ}
    {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (hGK : IsGolubKahanBidiag A (b - A *ᵥ x₀) U V α β₁ β βNext uNext)
    (hk : 0 < k) (hβ₁ : β₁ ≠ 0) (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0) :
    LinearMap.range V.toEuclideanLin =
      Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin
        (Aᵀ.toEuclideanLin (WithLp.toLp 2 b - A.toEuclideanLin (WithLp.toLp 2 x₀))) k := by
  let B : Module.End ℝ (EuclideanSpace ℝ (Fin n)) := (Aᵀ * A).toEuclideanLin
  let r₀Eu : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 b - A.toEuclideanLin (WithLp.toLp 2 x₀)
  let w₀ : EuclideanSpace ℝ (Fin n) := Aᵀ.toEuclideanLin r₀Eu
  let v : Fin k → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 (V.col j)
  have hw₀ : w₀ = (β₁ * α ⟨0, hk⟩) • v ⟨0, hk⟩ := by
    apply WithLp.ofLp_injective 2
    change Aᵀ *ᵥ (b - A *ᵥ x₀) = (β₁ * α ⟨0, hk⟩) • V.col ⟨0, hk⟩
    rw [← hGK.smul_col_zero hk, mulVec_smul, transpose_mul_col_zero_of_gk hGK hk, smul_smul]
  have hVrange : LinearMap.range V.toEuclideanLin = Submodule.span ℝ (Set.range v) := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      have hy : V.toEuclideanLin y = ∑ j : Fin k, y.ofLp j • v j := by
        apply WithLp.ofLp_injective 2
        ext p
        simp [v, toLpLin_apply, mulVec_apply_eq_sum, col_apply, mul_comm]
      rw [hy]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨EuclideanSpace.single j 1, ?_⟩
      apply WithLp.ofLp_injective 2
      simp [v, toLpLin_apply]
  have hBv_le : ∀ {c : ℕ} (hc : c + 1 < k),
      B (v ⟨c, by omega⟩) ∈
        Submodule.span ℝ ((fun j : Fin k ↦ v j) '' {j : Fin k | (j : ℕ) ≤ c + 1}) := by
    intro c hc
    obtain ⟨a, b', hcol⟩ := normal_mul_col_of_lt_of_gk hGK hc
    have hEq : B (v ⟨c, by omega⟩) =
        (if hc0 : 0 < c then a • v ⟨c - 1, by omega⟩ else 0) + b' • v ⟨c, by omega⟩ +
          (β ⟨c, by omega⟩ * α ⟨c + 1, hc⟩) • v ⟨c + 1, hc⟩ := by
      apply WithLp.ofLp_injective 2
      change (Aᵀ * A) *ᵥ V.col ⟨c, by omega⟩ = _
      rw [hcol]
      split_ifs with hc0 <;> rfl
    rw [hEq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · split_ifs with hc0
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨c - 1, by omega⟩, by dsimp; omega, rfl⟩)
      · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨c, by omega⟩, by dsimp; omega, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨c + 1, hc⟩, by dsimp; omega, rfl⟩)
  have hpow_mem : ∀ {j : ℕ}, j < k →
      (B ^ j) w₀ ∈ Submodule.span ℝ ((fun r : Fin k ↦ v r) '' {r : Fin k | (r : ℕ) ≤ j}) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [pow_zero, one_apply_eq_self, hw₀]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, hk⟩, by dsimp; omega, rfl⟩)
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      rw [pow_succ', mul_apply_eq_comp]
      have hmap : (Submodule.span ℝ ((fun r : Fin k ↦ v r) '' {r : Fin k | (r : ℕ) ≤ m})).map B ≤
          Submodule.span ℝ ((fun r : Fin k ↦ v r) '' {r : Fin k | (r : ℕ) ≤ m + 1}) := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨⟨r, hr⟩, hrm, rfl⟩, rfl⟩
        have hrc : r + 1 < k := by dsimp at hrm; omega
        exact Submodule.span_mono
          (Set.image_mono fun s hs ↦ by dsimp at hrm hs ⊢; omega) (hBv_le hrc)
      exact hmap (Submodule.mem_map_of_mem ih')
  have hv_mem : ∀ j : ℕ, ∀ hj : j < k, v ⟨j, hj⟩ ∈ Module.End.krylovSubspace B w₀ (j + 1) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      cases j with
      | zero =>
        have hne : β₁ * α ⟨0, hk⟩ ≠ 0 := mul_ne_zero hβ₁ (hα ⟨0, hk⟩)
        have hv0 : v ⟨0, hj⟩ = (β₁ * α ⟨0, hk⟩)⁻¹ • w₀ := by
          rw [hw₀, smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [hv0]
        exact Submodule.smul_mem _ _ (Module.End.mem_krylovSubspace_self (Nat.succ_pos 0))
      | succ m =>
        have hm : m < k := by omega
        have hvm : v ⟨m, hm⟩ ∈ Module.End.krylovSubspace B w₀ (m + 1) :=
          ih m (Nat.lt_succ_self m) hm
        have hBvm : B (v ⟨m, hm⟩) ∈ Module.End.krylovSubspace B w₀ (m + 2) := by
          have hmem : v ⟨m, hm⟩ ∈ (Polynomial.degreeLT ℝ (m + 1)).map (B.krylovEval w₀) := by
            rwa [← Module.End.krylovSubspace_eq_map_degreeLT]
          rcases Submodule.mem_map.mp hmem with ⟨p, hp, hpeq⟩
          rw [← hpeq, Module.End.krylovEval_apply,
            show B (aeval B p w₀) = aeval B (X * p) w₀ by
              rw [map_mul, aeval_X, mul_apply_eq_comp]]
          refine Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨X * p, ?_, rfl⟩
          rw [Polynomial.mem_degreeLT] at hp ⊢
          rcases eq_or_ne p 0 with rfl | hp0
          · rw [mul_zero, degree_zero]
            exact WithBot.bot_lt_coe _
          · obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (mt degree_eq_bot.mp hp0)
            have hdk : d < m + 1 := WithBot.coe_lt_coe.mp (hd ▸ hp)
            have hle := (degree_mul_le X p).trans
              (add_le_add degree_X_le (le_of_eq hd.symm))
            have hlt : (1 : WithBot ℕ) + (d : WithBot ℕ) < ((m + 2 : ℕ) : WithBot ℕ) := by
              exact_mod_cast (by omega : 1 + d < m + 2)
            exact hle.trans_lt hlt
        obtain ⟨a, b', hcol⟩ := normal_mul_col_of_lt_of_gk hGK hj
        have hcolEu : B (v ⟨m, hm⟩) =
            (if hm0 : 0 < m then a • v ⟨m - 1, by omega⟩ else 0) + b' • v ⟨m, hm⟩ +
              (β ⟨m, by omega⟩ * α ⟨m + 1, hj⟩) • v ⟨m + 1, hj⟩ := by
          apply WithLp.ofLp_injective 2
          change (Aᵀ * A) *ᵥ V.col ⟨m, hm⟩ = _
          rw [hcol]
          split_ifs with hm0 <;> rfl
        have hEq : (β ⟨m, by omega⟩ * α ⟨m + 1, hj⟩) • v ⟨m + 1, hj⟩ =
            B (v ⟨m, hm⟩) -
              ((if hm0 : 0 < m then a • v ⟨m - 1, by omega⟩ else 0) + b' • v ⟨m, hm⟩) := by
          rw [hcolEu]
          abel
        have hprev : (if hm0 : 0 < m then a • v ⟨m - 1, by omega⟩ else 0) + b' • v ⟨m, hm⟩ ∈
            Module.End.krylovSubspace B w₀ (m + 2) := by
          refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _
            (Module.End.krylovSubspace_mono B w₀ (Nat.le_succ _) hvm))
          split_ifs with hm0
          · exact Submodule.smul_mem _ _ (Module.End.krylovSubspace_mono B w₀ (by omega)
              (ih (m - 1) (by omega) (by omega)))
          · exact Submodule.zero_mem _
        have hsmul : (β ⟨m, by omega⟩ * α ⟨m + 1, hj⟩) • v ⟨m + 1, hj⟩ ∈
            Module.End.krylovSubspace B w₀ (m + 2) := hEq ▸ Submodule.sub_mem _ hBvm hprev
        have hne : β ⟨m, by omega⟩ * α ⟨m + 1, hj⟩ ≠ 0 :=
          mul_ne_zero (hβ ⟨m, by omega⟩) (hα ⟨m + 1, hj⟩)
        have hfin : v ⟨m + 1, hj⟩ =
            (β ⟨m, by omega⟩ * α ⟨m + 1, hj⟩)⁻¹ •
              ((β ⟨m, by omega⟩ * α ⟨m + 1, hj⟩) • v ⟨m + 1, hj⟩) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        exact hfin ▸ Submodule.smul_mem _ _ hsmul
  apply le_antisymm
  · rw [hVrange, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Module.End.krylovSubspace_mono B w₀ j.isLt (hv_mem j.val j.isLt)
  · rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [hVrange]
    exact Submodule.span_mono (Set.image_subset_range _ _) (hpow_mem hj)

/-- **Paige--Saunders residual norm identity**: in any $k$-step Golub--Kahan lower
bidiagonalization (`0 < k`, `dotProduct uNext uNext = 1`), for every `y : Fin k → ℝ`,
`‖b - A(x₀ + V y)‖₂ = ‖β₁ e₀ - B_k y‖₂`. -/
theorem IsGolubKahanBidiag.norm_sub_eq_lsqrBidiag {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x₀ : Fin n → ℝ}
    {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (hGK : IsGolubKahanBidiag A (b - A *ᵥ x₀) U V α β₁ β βNext uNext)
    (hk : 0 < k) (huNext : dotProduct uNext uNext = 1) (y : Fin k → ℝ) :
    ‖WithLp.toLp 2 b - A.toEuclideanLin (WithLp.toLp 2 x₀ + V.toEuclideanLin (WithLp.toLp 2 y))‖ =
      ‖WithLp.toLp 2 (lsqrBidiagRHS (k := k) β₁ - lsqrBidiagMatrix α β βNext *ᵥ y)‖ := by
  let Uext : Matrix (Fin m) (Fin (k + 1)) ℝ :=
    Matrix.of fun i r ↦ if hr : (r : ℕ) < k then U i ⟨r, hr⟩ else uNext i
  have hUext_orth : Uextᵀ * Uext = 1 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    cases r using Fin.lastCases with
    | last =>
      cases s using Fin.lastCases with
      | last => simpa [Uext, dotProduct] using huNext
      | cast j =>
        have hj := congrFun hGK.transpose_U_mulVec_uNext j
        simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply] at hj
        simpa [Uext, (Fin.castSucc_ne_last j).symm, mul_comm] using hj
    | cast i =>
      cases s using Fin.lastCases with
      | last =>
        have hi := congrFun hGK.transpose_U_mulVec_uNext i
        simpa [Uext, mulVec, dotProduct, Fin.castSucc_ne_last] using hi
      | cast j =>
        have hij := Matrix.ext_iff.mpr hGK.transpose_U_mul_self i j
        simpa [Uext, Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using hij
  have hUext_rhs : Uext *ᵥ lsqrBidiagRHS (k := k) β₁ = b - A *ᵥ x₀ := by
    rw [lsqrBidiagRHS_def, mulVec_smul, mulVec_single_one]
    have hcol0 : Uext.col 0 = U.col ⟨0, hk⟩ := by
      ext i; simp [Uext, col_apply, hk]
    rw [hcol0, hGK.smul_col_zero hk]
  have hUext_B : Uext * lsqrBidiagMatrix α β βNext = A * V := by
    ext i c
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.ext_iff.mpr (hGK.mul_V_eq_of_pos hk) i c,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, vecMulVec_apply, smul_eq_mul]
    simp only [Uext, Matrix.of_apply, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta,
      lsqrBidiagMatrix_apply_castSucc, Fin.val_last, lt_self_iff_false,
      lsqrBidiagMatrix_apply_last]
    refine congrArg (_ + ·) ?_
    by_cases hc : (c : ℕ) + 1 = k
    · have hceq : c = ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ := Fin.ext (by dsimp; omega)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc), hceq, Pi.single_eq_same, mul_one, mul_comm]
    · have hcne : c ≠ ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc), Pi.single_eq_of_ne hcne, mul_zero,
        mul_zero]
  have hvec : WithLp.toLp 2 b -
      A.toEuclideanLin (WithLp.toLp 2 x₀ + V.toEuclideanLin (WithLp.toLp 2 y)) =
      Uext.toEuclideanLin
        (WithLp.toLp 2 (lsqrBidiagRHS (k := k) β₁ - lsqrBidiagMatrix α β βNext *ᵥ y)) := by
    apply WithLp.ofLp_injective 2
    change b - A *ᵥ (x₀ + V *ᵥ y) =
      Uext *ᵥ (lsqrBidiagRHS (k := k) β₁ - lsqrBidiagMatrix α β βNext *ᵥ y)
    rw [mulVec_sub, hUext_rhs, mulVec_mulVec, hUext_B, ← mulVec_mulVec, mulVec_add]
    abel
  have hiso : ∀ z : EuclideanSpace ℝ (Fin (k + 1)), ‖Uext.toEuclideanLin z‖ = ‖z‖ := fun z ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      show Uextᴴ = Uextᵀ from rfl, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      hUext_orth, toLpLin_one, LinearMap.id_apply]
  rw [hvec, hiso]

/-- **Paige--Saunders LSQR equivalence**: when `0 < k`, `(Aᵀ * A).PosDef`, `β₁ ≠ 0`,
`∀ i, α i ≠ 0`, `∀ i, β i ≠ 0`, and `dotProduct uNext uNext = 1`, a coefficient vector
`y : Fin k → ℝ` solves the $(k + 1) \times k$ bidiagonal least-squares problem
`lsqrBidiagMatrix α β βNext *ᵥ y ≈ β₁ e₀` if and only if
`x₀ + V *ᵥ y` equals the $k$-th LSQR iterate `A.lsqrIterate b x₀ k`. -/
theorem IsGolubKahanBidiag.eq_lsqrIterate_iff_isLeastSquaresSol_bidiag {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x₀ : Fin n → ℝ}
    {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (hGK : IsGolubKahanBidiag A (b - A *ᵥ x₀) U V α β₁ β βNext uNext)
    (hk : 0 < k) (hβ₁ : β₁ ≠ 0) (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (huNext : dotProduct uNext uNext = 1) (hPos : (Aᵀ * A).PosDef) (y : Fin k → ℝ) :
    (lsqrBidiagMatrix α β βNext).IsLeastSquaresSol (WithLp.toLp 2 (lsqrBidiagRHS (k := k) β₁))
        (WithLp.toLp 2 y) ↔
      WithLp.toLp 2 x₀ + V.toEuclideanLin (WithLp.toLp 2 y) =
        A.lsqrIterate (WithLp.toLp 2 b) (WithLp.toLp 2 x₀) k := by
  let bEu : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 b
  let x₀Eu : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x₀
  let Bmat : Matrix (Fin (k + 1)) (Fin k) ℝ := lsqrBidiagMatrix α β βNext
  let rhs : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (lsqrBidiagRHS (k := k) β₁)
  let K := Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin
    (Aᵀ.toEuclideanLin (bEu - A.toEuclideanLin x₀Eu)) k
  have hrange : LinearMap.range V.toEuclideanLin = K :=
    hGK.range_toEuclideanLin_V_eq_krylovSubspace hk hβ₁ hα hβ
  have hnorm : ∀ z : Fin k → ℝ,
      ‖bEu - A.toEuclideanLin (x₀Eu + V.toEuclideanLin (WithLp.toLp 2 z))‖ =
        ‖Bmat.toEuclideanLin (WithLp.toLp 2 z) - rhs‖ := fun z ↦ by
    rw [hGK.norm_sub_eq_lsqrBidiag hk huNext z, norm_sub_rev]
    rfl
  have hmin_iff : Bmat.IsLeastSquaresSol rhs (WithLp.toLp 2 y) ↔
      ∀ w : EuclideanSpace ℝ (Fin n), w - x₀Eu ∈ K →
        ‖bEu - A.toEuclideanLin (x₀Eu + V.toEuclideanLin (WithLp.toLp 2 y))‖ ≤
          ‖bEu - A.toEuclideanLin w‖ := by
    rw [isLeastSquaresSol_iff]
    constructor
    · intro hy w hw
      have hw' : w - x₀Eu ∈ LinearMap.range V.toEuclideanLin := hrange.symm ▸ hw
      rcases hw' with ⟨z, hz⟩
      have hw_eq : w = x₀Eu + V.toEuclideanLin (WithLp.toLp 2 z.ofLp) := by
        change w = x₀Eu + V.toEuclideanLin z
        rw [hz, add_sub_cancel]
      rw [hw_eq, hnorm y, hnorm z.ofLp]
      exact hy (WithLp.toLp 2 z.ofLp)
    · intro hy z
      rw [← hnorm y, ← hnorm z]
      refine hy (x₀Eu + V.toEuclideanLin (WithLp.toLp 2 z)) ?_
      rw [add_sub_cancel_left, ← hrange]
      exact LinearMap.mem_range_self _ _
  rw [hmin_iff]
  have hmemy : (x₀Eu + V.toEuclideanLin (WithLp.toLp 2 y)) - x₀Eu ∈ K := by
    rw [add_sub_cancel_left, ← hrange]
    exact LinearMap.mem_range_self _ _
  have hleast := isLeast_norm_sub_lsqrIterate hPos bEu x₀Eu k
  obtain ⟨xstar, -, huniq⟩ := existsUnique_lsqrIterate_norm_sub hPos bEu x₀Eu k
  constructor
  · intro hmin
    have hx_eq := huniq (x₀Eu + V.toEuclideanLin (WithLp.toLp 2 y)) ⟨hmemy, hmin⟩
    have hl_eq := huniq (A.lsqrIterate bEu x₀Eu k)
      ⟨lsqrIterate_sub_mem_krylovSubspace hPos bEu x₀Eu k,
        fun w hw ↦ hleast.2 ⟨w, hw, rfl⟩⟩
    exact hx_eq.trans hl_eq.symm
  · intro heq w hw
    rw [heq]
    exact hleast.2 ⟨w, hw, rfl⟩

end PaigeSaunders

/-! ### 3. Concrete Tall `Fin 3 × Fin 2` Positive and Negative Witnesses -/

section Witnesses

/-- Concrete tall `Fin 3 × Fin 2` positive and negative witnesses for LSQR:
1. For the injective tall matrix `A = Matrix.of ![![2, 0], ![0, 1], ![0, 0]]` and inconsistent
   right-hand side `b = (2, 1, 1) ∉ range A`, `Aᵀ * A` is positive definite and unequal to `1`,
   the step-`2` LSQR residual is strictly smaller than the step-`0` residual, `A.lsqrIterate b 0 2`
   satisfies `A.IsLeastSquaresSol b`, and `A.lsqrIterate b 0 2 = A.pinv.toEuclideanLin b`.
2. The nonzero rank-deficient matrix `B = Matrix.of ![![1, 0], ![0, 0], ![0, 0]]` has
   `¬ (Bᵀ * B).PosDef`. -/
theorem exists_lsqrIterate_fin_three_two :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 3))
      (B : Matrix (Fin 3) (Fin 2) ℝ),
      (Aᵀ * A).PosDef ∧ Aᵀ * A ≠ 1 ∧ b ∉ LinearMap.range A.toEuclideanLin ∧
      ‖b - A.toEuclideanLin (A.lsqrIterate b 0 2)‖ <
        ‖b - A.toEuclideanLin (A.lsqrIterate b 0 0)‖ ∧
      A.IsLeastSquaresSol b (A.lsqrIterate b 0 2) ∧
      A.lsqrIterate b 0 2 = A.pinv.toEuclideanLin b ∧
      B ≠ 0 ∧ ¬ (Bᵀ * B).PosDef := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1], ![0, 0]]
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 1]
  let B : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
  have hAtA_eq : Aᵀ * A = Matrix.diagonal ![4, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hAtA_pos : (Aᵀ * A).PosDef := by
    rw [hAtA_eq]
    exact Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hAtA_ne : Aᵀ * A ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    rw [hAtA_eq] at h00
    norm_num at h00
  have hb_notin : b ∉ LinearMap.range A.toEuclideanLin := by
    rintro ⟨x, hx⟩
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hx
    simp [A, b, toLpLin_apply, dotProduct] at h2
  have hsol : A.IsLeastSquaresSol b (A.lsqrIterate b 0 2) :=
    isLeastSquaresSol_lsqrIterate_of_card_le hAtA_pos b 0 (by simp)
  have hpinv : A.lsqrIterate b 0 2 = A.pinv.toEuclideanLin b :=
    lsqrIterate_eq_pinv_of_card_le hAtA_pos b 0 (by simp)
  have hres_lt : ‖b - A.toEuclideanLin (A.lsqrIterate b 0 2)‖ <
      ‖b - A.toEuclideanLin (A.lsqrIterate b 0 0)‖ := by
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hle : ‖A.toEuclideanLin (A.lsqrIterate b 0 2) - b‖ ≤ ‖A.toEuclideanLin x₁ - b‖ :=
      hsol x₁
    have hx₁_res : ‖A.toEuclideanLin x₁ - b‖ = 1 := by
      have hvec : A.toEuclideanLin x₁ - b = WithLp.toLp 2 ![0, 0, -1] := by
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i <;> simp [A, b, x₁, toLpLin_apply]
      rw [hvec]
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      norm_num
    have hb_norm : ‖b - A.toEuclideanLin (A.lsqrIterate b 0 0)‖ = Real.sqrt 6 := by
      rw [lsqrIterate_zero, map_zero, sub_zero]
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by norm_num)]
      simp [b]
      norm_num
    rw [norm_sub_rev b (A.toEuclideanLin (A.lsqrIterate b 0 2)), hb_norm]
    calc ‖A.toEuclideanLin (A.lsqrIterate b 0 2) - b‖
        ≤ ‖A.toEuclideanLin x₁ - b‖ := hle
      _ = 1 := hx₁_res
      _ < Real.sqrt 6 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hB_ne : B ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 0 0) h
    simp [B] at h00
  have hB_not_pos : ¬ (Bᵀ * B).PosDef := fun h ↦ by
    have hpos := h.dotProduct_mulVec_pos (x := Pi.single (1 : Fin 2) (1 : ℝ)) (by simp)
    have h0 : (star (Pi.single (1 : Fin 2) (1 : ℝ)) ⬝ᵥ
        ((Bᵀ * B) *ᵥ Pi.single (1 : Fin 2) (1 : ℝ))) = 0 := by
      simp [B, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
    linarith
  exact ⟨A, b, B, hAtA_pos, hAtA_ne, hb_notin, hres_lt, hsol, hpinv, hB_ne, hB_not_pos⟩

end Witnesses

end Matrix
