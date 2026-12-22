module

public import PaperLib.NumericalAnalysis.Quadrature.RightEndpoint
public import PaperLib.NumericalAnalysis.ModelReduction.Pod
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sirovich Method of Snapshots for Proper Orthogonal Decomposition

Foundational numerical analysis infrastructure for the finite-sample (Sirovich) method of
snapshots for Proper Orthogonal Decomposition (POD) over arbitrary real inner product spaces:

1. **Snapshot indexing and empirical POD covariance operator**: `snapshotIndexEquiv`,
   `snapshotEnsemble`, `snapshotPodOperator` (`snapshotPodOperatorLM`, `snapshotPodOperatorCLM`),
   `empiricalPodOperator`, quadratic-form expansion, symmetry, positive semidefiniteness, and the
   exact projection residual trace identity.
2. **Sirovich correlation matrix and method of snapshots**: `snapshotCorrelationMatrix`,
   Hermiticity, positive semidefiniteness, `IsCorrelationEigenSystem`, unconditional spectral
   existence `exists_isCorrelationEigenSystem`, `snapshotPodMode`, `snapshotPodBasis`, mode
   orthonormality, eigenpair and reconstruction identities, trace-energy identity, exact
   tail-eigenvalue residual identities (unweighted and time-weighted), and Eckart–Young / Ky Fan
   best-rank-$d$ optimality over arbitrary orthonormal frames in `H`.
3. **POD energy functional and captured energy ratio**: `podCapturedEnergy`, `podResidualEnergy`,
   `podTotalEnergy`, `podEnergyRatio`, energy partition, monotonicity, and unit-interval bounds.
4. **Trajectory POD projection and right-endpoint quadrature bridge**: exact quadrature
   decomposition of `trajectoryL2NormSq` of a POD residual and $O(\Delta t)$ $C^1$ error bounds.
5. **Nontrivial witnesses**: positive and negative witnesses for `IsCorrelationEigenSystem` and
   explicit mode/energy evaluations on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- Snapshot indexing & covariance: `PaperLib.ReducedOrder.snapshotIndexEquiv`,
  `PaperLib.ReducedOrder.snapshotEnsemble`, `PaperLib.ReducedOrder.snapshotPodOperator`,
  `PaperLib.ReducedOrder.snapshotPodOperatorLM`, `PaperLib.ReducedOrder.snapshotPodOperatorCLM`,
  `PaperLib.ReducedOrder.empiricalPodOperator`,
  `PaperLib.ReducedOrder.inner_snapshotPodOperator_eq_sum`,
  `PaperLib.ReducedOrder.snapshotPodOperator_symm`,
  `PaperLib.ReducedOrder.inner_snapshotPodOperator_self_nonneg`,
  `PaperLib.ReducedOrder.sum_norm_sub_podProject_sq_eq_sub_sum_inner`.
- Sirovich method of snapshots: `PaperLib.ReducedOrder.snapshotCorrelationMatrix`,
  `PaperLib.ReducedOrder.isHermitian_snapshotCorrelationMatrix`,
  `PaperLib.ReducedOrder.snapshotCorrelationMatrix_posSemidef`,
  `PaperLib.ReducedOrder.IsCorrelationEigenSystem`,
  `PaperLib.ReducedOrder.exists_isCorrelationEigenSystem`,
  `PaperLib.ReducedOrder.snapshotPodMode`, `PaperLib.ReducedOrder.snapshotPodBasis`,
  `PaperLib.ReducedOrder.inner_snapshotPodMode`,
  `PaperLib.ReducedOrder.orthonormal_snapshotPodBasis`,
  `PaperLib.ReducedOrder.inner_snapshot_snapshotPodMode`,
  `PaperLib.ReducedOrder.snapshotPodOperator_snapshotPodMode`,
  `PaperLib.ReducedOrder.snapshot_eq_sum_snapshotPodMode`,
  `PaperLib.ReducedOrder.snapshotPodOperator_eq_sum_snapshotPodMode`,
  `PaperLib.ReducedOrder.sum_norm_sq_eq_mul_sum_eigenvalue`,
  `PaperLib.ReducedOrder.sum_norm_sub_podProject_snapshotPodBasis_sq`,
  `PaperLib.ReducedOrder.timeWeighted_sum_norm_sub_podProject_snapshotPodBasis_sq`,
  `PaperLib.ReducedOrder.timeWeighted_sum_norm_sub_podProject_snapshotPodBasis_sq_uniform`,
  `PaperLib.ReducedOrder.sum_norm_sub_podProject_snapshotPodBasis_sq_le`,
  `PaperLib.ReducedOrder.exists_isCorrelationEigenSystem_and_not_euclideanSpace_fin_two`.
- POD energy & ratio: `PaperLib.ReducedOrder.podCapturedEnergy`,
  `PaperLib.ReducedOrder.podResidualEnergy`, `PaperLib.ReducedOrder.podTotalEnergy`,
  `PaperLib.ReducedOrder.podEnergyRatio`,
  `PaperLib.ReducedOrder.podCapturedEnergy_add_podResidualEnergy`,
  `PaperLib.ReducedOrder.podCapturedEnergy_mono`, `PaperLib.ReducedOrder.podResidualEnergy_anti`,
  `PaperLib.ReducedOrder.podEnergyRatio_nonneg`, `PaperLib.ReducedOrder.podEnergyRatio_le_one`,
  `PaperLib.ReducedOrder.podEnergyRatio_eq_one_sub`, `PaperLib.ReducedOrder.podEnergyRatio_mono`,
  `PaperLib.ReducedOrder.podEnergyRatio_of_ge`.
- Quadrature bridge (in `PaperLib.ReducedOrder`):
  `trajectoryL2NormSq_sub_podProject_eq_rightEndpointQuadrature_add_residual`,
  `abs_trajectoryL2NormSq_sub_podProject_sub_rightEndpointQuadrature_le`,
  `orthonormal_abs_trajectoryL2NormSq_sub_podProject_sub_rightEndpointQuadrature_le_of_norm`.
-/

public section

open scoped InnerProductSpace BigOperators Matrix

namespace PaperLib.ReducedOrder

/-! ### Snapshot indexing and empirical POD covariance operator -/

section SnapshotOperator

variable {H : Type*}

/-- Canonical bijection flattening parameter-time pairs `Fin n × Fin J` into `Fin (n * J)`. -/
def snapshotIndexEquiv (n J : ℕ) : Fin n × Fin J ≃ Fin (n * J) := finProdFinEquiv

theorem snapshotIndexEquiv_def (n J : ℕ) : snapshotIndexEquiv n J = finProdFinEquiv := by rfl

theorem snapshotIndexEquiv_apply (n J : ℕ) (p : Fin n × Fin J) :
    snapshotIndexEquiv n J p = finProdFinEquiv p := by rfl

theorem snapshotIndexEquiv_symm_apply (n J : ℕ) (k : Fin (n * J)) :
    (snapshotIndexEquiv n J).symm k = finProdFinEquiv.symm k := by rfl

/-- Flattened snapshot ensemble `Fin (n * J) → H` obtained from a two-index trajectory family
`U : Fin n → Fin J → H` via `snapshotIndexEquiv n J`. -/
def snapshotEnsemble (n J : ℕ) (U : Fin n → Fin J → H) : Fin (n * J) → H :=
  fun k ↦ U ((snapshotIndexEquiv n J).symm k).1 ((snapshotIndexEquiv n J).symm k).2

theorem snapshotEnsemble_def (n J : ℕ) (U : Fin n → Fin J → H) :
    snapshotEnsemble n J U =
      fun k ↦ U ((snapshotIndexEquiv n J).symm k).1 ((snapshotIndexEquiv n J).symm k).2 := by rfl

@[simp, grind =] theorem snapshotEnsemble_apply (n J : ℕ) (U : Fin n → Fin J → H)
    (i : Fin n) (j : Fin J) :
    snapshotEnsemble n J U (snapshotIndexEquiv n J (i, j)) = U i j := by
  simp [snapshotEnsemble_def, snapshotIndexEquiv_def]

@[simp, grind =] theorem snapshotEnsemble_finProdFinEquiv (n J : ℕ) (U : Fin n → Fin J → H)
    (i : Fin n) (j : Fin J) :
    snapshotEnsemble n J U (finProdFinEquiv (i, j)) = U i j := by
  simp [snapshotEnsemble_def, snapshotIndexEquiv_def]

/-- Reindexing identity equating a sum over the flattened snapshot index `Fin (n * J)` to the
iterated double sum over `Fin n` and `Fin J`. -/
theorem sum_snapshotEnsemble {R : Type*} [AddCommMonoid R] (n J : ℕ) (U : Fin n → Fin J → H)
    (f : H → R) :
    ∑ k : Fin (n * J), f (snapshotEnsemble n J U k) =
      ∑ i : Fin n, ∑ j : Fin J, f (U i j) := by
  rw [← (snapshotIndexEquiv n J).sum_comp]
  simp only [snapshotEnsemble_apply, Fintype.sum_prod_type]

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The empirical POD covariance operator associated to a finite snapshot family `U : Fin M → H`:
$\mathbf{C}_U v = \frac{1}{M} \sum_{m=0}^{M-1} \langle U_m, v \rangle U_m$ (vanishing at $M = 0$).
-/
noncomputable def snapshotPodOperator {M : ℕ} (U : Fin M → H) (v : H) : H :=
  (M : ℝ)⁻¹ • ∑ m : Fin M, ⟪U m, v⟫_ℝ • U m

theorem snapshotPodOperator_def {M : ℕ} (U : Fin M → H) (v : H) :
    snapshotPodOperator U v = (M : ℝ)⁻¹ • ∑ m : Fin M, ⟪U m, v⟫_ℝ • U m := by rfl

@[simp, grind =] theorem snapshotPodOperator_zero_samples (U : Fin 0 → H) (v : H) :
    snapshotPodOperator U v = 0 := by simp [snapshotPodOperator_def]

@[simp, grind =] theorem snapshotPodOperator_zero {M : ℕ} (U : Fin M → H) :
    snapshotPodOperator U 0 = 0 := by simp [snapshotPodOperator_def]

@[simp, grind =] theorem snapshotPodOperator_add {M : ℕ} (U : Fin M → H) (v w : H) :
    snapshotPodOperator U (v + w) = snapshotPodOperator U v + snapshotPodOperator U w := by
  simp only [snapshotPodOperator_def, inner_add_right, add_smul, Finset.sum_add_distrib, smul_add]

@[simp, grind =] theorem snapshotPodOperator_neg {M : ℕ} (U : Fin M → H) (v : H) :
    snapshotPodOperator U (-v) = -snapshotPodOperator U v := by
  simp only [snapshotPodOperator_def, inner_neg_right, neg_smul, Finset.sum_neg_distrib, smul_neg]

@[simp, grind =] theorem snapshotPodOperator_sub {M : ℕ} (U : Fin M → H) (v w : H) :
    snapshotPodOperator U (v - w) = snapshotPodOperator U v - snapshotPodOperator U w := by
  simp only [snapshotPodOperator_def, inner_sub_right, sub_smul, Finset.sum_sub_distrib, smul_sub]

@[simp, grind =] theorem snapshotPodOperator_smul {M : ℕ} (U : Fin M → H) (c : ℝ) (v : H) :
    snapshotPodOperator U (c • v) = c • snapshotPodOperator U v := by
  simp only [snapshotPodOperator_def, real_inner_smul_right, mul_smul, ← Finset.smul_sum,
    smul_comm (M : ℝ)⁻¹ c]

/-- The empirical POD covariance operator bundled as a real linear map `H →ₗ[ℝ] H`. -/
noncomputable def snapshotPodOperatorLM {M : ℕ} (U : Fin M → H) : H →ₗ[ℝ] H where
  toFun := snapshotPodOperator U
  map_add' := snapshotPodOperator_add U
  map_smul' := snapshotPodOperator_smul U

theorem snapshotPodOperatorLM_def {M : ℕ} (U : Fin M → H) :
    (snapshotPodOperatorLM U : H → H) = snapshotPodOperator U := by rfl

@[simp, grind =] theorem snapshotPodOperatorLM_apply {M : ℕ} (U : Fin M → H) (v : H) :
    snapshotPodOperatorLM U v = snapshotPodOperator U v := by rfl

/-- The empirical POD covariance operator bundled as a bounded linear operator `H →L[ℝ] H`. -/
noncomputable def snapshotPodOperatorCLM {M : ℕ} (U : Fin M → H) : H →L[ℝ] H :=
  (M : ℝ)⁻¹ • ∑ m : Fin M, (innerSL ℝ (U m)).smulRight (U m)

theorem snapshotPodOperatorCLM_def {M : ℕ} (U : Fin M → H) :
    snapshotPodOperatorCLM U = (M : ℝ)⁻¹ • ∑ m : Fin M, (innerSL ℝ (U m)).smulRight (U m) := by rfl

@[simp, grind =] theorem snapshotPodOperatorCLM_apply {M : ℕ} (U : Fin M → H) (v : H) :
    snapshotPodOperatorCLM U v = snapshotPodOperator U v := by
  simp only [snapshotPodOperatorCLM_def, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    snapshotPodOperator_def]

/-- Empirical POD covariance operator for a two-index trajectory family `U : Fin n → Fin J → H`. -/
noncomputable def empiricalPodOperator {n J : ℕ} (U : Fin n → Fin J → H) (v : H) : H :=
  snapshotPodOperator (snapshotEnsemble n J U) v

theorem empiricalPodOperator_def {n J : ℕ} (U : Fin n → Fin J → H) (v : H) :
    empiricalPodOperator U v = snapshotPodOperator (snapshotEnsemble n J U) v := by rfl

theorem empiricalPodOperator_eq_sum {n J : ℕ} (U : Fin n → Fin J → H) (v : H) :
    empiricalPodOperator U v =
      ((n * J : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin J, ⟪U i j, v⟫_ℝ • U i j := by
  rw [empiricalPodOperator_def, snapshotPodOperator_def,
    sum_snapshotEnsemble n J U (fun u ↦ ⟪u, v⟫_ℝ • u)]

/-- Bilinear form identity for the empirical POD covariance operator. -/
theorem inner_snapshotPodOperator_eq_sum {M : ℕ} (U : Fin M → H) (v w : H) :
    ⟪snapshotPodOperator U v, w⟫_ℝ = (M : ℝ)⁻¹ * ∑ m : Fin M, ⟪U m, v⟫_ℝ * ⟪U m, w⟫_ℝ := by
  simp only [snapshotPodOperator_def, real_inner_smul_left, sum_inner]

/-- Symmetry (self-adjointness) of the empirical POD covariance operator. -/
theorem snapshotPodOperator_symm {M : ℕ} (U : Fin M → H) (v w : H) :
    ⟪snapshotPodOperator U v, w⟫_ℝ = ⟪v, snapshotPodOperator U w⟫_ℝ := by
  rw [inner_snapshotPodOperator_eq_sum, real_inner_comm (snapshotPodOperator U w) v,
    inner_snapshotPodOperator_eq_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Positive semidefiniteness of the empirical POD covariance operator. -/
theorem inner_snapshotPodOperator_self_nonneg {M : ℕ} (U : Fin M → H) (v : H) :
    0 ≤ ⟪snapshotPodOperator U v, v⟫_ℝ := by
  rw [inner_snapshotPodOperator_eq_sum]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Exact discrete POD projection residual identity in terms of the empirical covariance operator:
for any orthonormal frame `ϕ : Fin d → H` and `0 < M`,
`∑ m, ‖U m - podProject ϕ (U m)‖ ^ 2 = ∑ m, ‖U m‖ ^ 2 - M * ∑ i, ⟪C_U (ϕ i), ϕ i⟫`. -/
theorem sum_norm_sub_podProject_sq_eq_sub_sum_inner {M d : ℕ} (hM : 0 < M) (U : Fin M → H)
    {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) :
    ∑ m : Fin M, ‖U m - podProject ϕ (U m)‖ ^ 2 =
      ∑ m : Fin M, ‖U m‖ ^ 2 - (M : ℝ) * ∑ i : Fin d, ⟪snapshotPodOperator U (ϕ i), ϕ i⟫_ℝ := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp_rw [norm_sub_podProject_sq hϕ, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [inner_snapshotPodOperator_eq_sum, ← Finset.mul_sum, ← mul_assoc,
    mul_inv_cancel₀ hM_ne, one_mul, sq]

end SnapshotOperator

/-! ### Sirovich correlation matrix and method of snapshots -/

section MethodOfSnapshots

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The $M \times M$ Sirovich snapshot correlation (scaled Gram) matrix
$R_{ij} = \frac{1}{M} \langle U_i, U_j \rangle$ (vanishing at $M = 0$). -/
noncomputable def snapshotCorrelationMatrix {M : ℕ} (U : Fin M → H) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ (M : ℝ)⁻¹ * ⟪U i, U j⟫_ℝ

theorem snapshotCorrelationMatrix_def {M : ℕ} (U : Fin M → H) :
    snapshotCorrelationMatrix U = Matrix.of fun i j ↦ (M : ℝ)⁻¹ * ⟪U i, U j⟫_ℝ := by rfl

@[simp, grind =] theorem snapshotCorrelationMatrix_apply {M : ℕ} (U : Fin M → H) (i j : Fin M) :
    snapshotCorrelationMatrix U i j = (M : ℝ)⁻¹ * ⟪U i, U j⟫_ℝ := by rfl

/-- The Sirovich snapshot correlation matrix is real symmetric (Hermitian). -/
theorem isHermitian_snapshotCorrelationMatrix {M : ℕ} (U : Fin M → H) :
    (snapshotCorrelationMatrix U).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, snapshotCorrelationMatrix_apply,
    real_inner_comm]

/-- Quadratic form expansion of the Sirovich snapshot correlation matrix:
`x ⬝ᵥ (R *ᵥ x) = M⁻¹ * ‖∑ m, x m • U m‖ ^ 2`. -/
theorem dotProduct_mulVec_snapshotCorrelationMatrix {M : ℕ} (U : Fin M → H) (x : Fin M → ℝ) :
    x ⬝ᵥ (snapshotCorrelationMatrix U *ᵥ x) = (M : ℝ)⁻¹ * ‖∑ m : Fin M, x m • U m‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [dotProduct, Matrix.mulVec, snapshotCorrelationMatrix_apply, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The Sirovich snapshot correlation matrix is positive semidefinite. -/
theorem snapshotCorrelationMatrix_posSemidef {M : ℕ} (U : Fin M → H) :
    (snapshotCorrelationMatrix U).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_snapshotCorrelationMatrix U, fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct_mulVec_snapshotCorrelationMatrix]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (sq_nonneg _)

/-- Predicate asserting that `(σ, a)` is a sorted orthonormal eigensystem of the Sirovich
snapshot correlation matrix `snapshotCorrelationMatrix U`:
1. `σ` is antitone (`σ 0 ≥ σ 1 ≥ …`) and nonnegative;
2. `a` is an orthonormal family in `ℝ^M`;
3. `snapshotCorrelationMatrix U *ᵥ a j = σ j • a j` for every `j : Fin M`. -/
def IsCorrelationEigenSystem {M : ℕ} (U : Fin M → H) (σ : Fin M → ℝ)
    (a : Fin M → Fin M → ℝ) : Prop :=
  Antitone σ ∧ (∀ j : Fin M, 0 ≤ σ j) ∧
    (∀ i j : Fin M, ∑ m : Fin M, a i m * a j m = if i = j then 1 else 0) ∧
    (∀ j : Fin M, snapshotCorrelationMatrix U *ᵥ a j = σ j • a j)

theorem isCorrelationEigenSystem_def {M : ℕ} (U : Fin M → H) (σ : Fin M → ℝ)
    (a : Fin M → Fin M → ℝ) :
    IsCorrelationEigenSystem U σ a ↔
      Antitone σ ∧ (∀ j : Fin M, 0 ≤ σ j) ∧
        (∀ i j : Fin M, ∑ m : Fin M, a i m * a j m = if i = j then 1 else 0) ∧
        (∀ j : Fin M, snapshotCorrelationMatrix U *ᵥ a j = σ j • a j) := Iff.rfl

@[grind =] theorem isCorrelationEigenSystem_iff {M : ℕ} (U : Fin M → H) (σ : Fin M → ℝ)
    (a : Fin M → Fin M → ℝ) :
    IsCorrelationEigenSystem U σ a ↔
      Antitone σ ∧ (∀ j : Fin M, 0 ≤ σ j) ∧
        (∀ i j : Fin M, ∑ m : Fin M, a i m * a j m = if i = j then 1 else 0) ∧
        (∀ j : Fin M, snapshotCorrelationMatrix U *ᵥ a j = σ j • a j) := Iff.rfl

/-- Unconditional existence of a sorted orthonormal eigensystem for `snapshotCorrelationMatrix U`,
derived from the real spectral theorem and descending permutation sorting. -/
theorem exists_isCorrelationEigenSystem {M : ℕ} (U : Fin M → H) :
    ∃ (σ : Fin M → ℝ) (a : Fin M → Fin M → ℝ), IsCorrelationEigenSystem U σ a := by
  have hpsd : (snapshotCorrelationMatrix U).PosSemidef := snapshotCorrelationMatrix_posSemidef U
  have hH : (snapshotCorrelationMatrix U).IsHermitian := hpsd.isHermitian
  let p : Equiv.Perm (Fin M) := Tuple.sortDesc hH.eigenvalues
  refine ⟨hH.eigenvalues ∘ p, fun j ↦ (hH.eigenvectorBasis (p j) : Fin M → ℝ), ?_, ?_, ?_, ?_⟩
  · exact Tuple.antitone_sortDesc hH.eigenvalues
  · intro j; exact hpsd.eigenvalues_nonneg (p j)
  · intro i j
    have horth := hH.eigenvectorBasis.orthonormal
    have hinner :
        ⟪hH.eigenvectorBasis (p i), hH.eigenvectorBasis (p j)⟫_ℝ =
          ∑ m : Fin M, hH.eigenvectorBasis (p i) m * hH.eigenvectorBasis (p j) m := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [← hinner]
    by_cases hij : i = j
    · subst hij; simp [horth.1]
    · simp [hij, horth.2 (p.injective.ne hij)]
  · intro j; simpa using hH.mulVec_eigenvectorBasis (p j)

/-- The $j$-th Sirovich snapshot POD mode
$\phi_j = (M \sigma_j)^{-1/2} \sum_{m=0}^{M-1} a_j(m) U_m$.
When $M \sigma_j \le 0$, this evaluates cleanly to $0$ via Mathlib's `Real.sqrt` / `inv`
convention. -/
noncomputable def snapshotPodMode {M : ℕ} (U : Fin M → H) (σ : Fin M → ℝ)
    (a : Fin M → Fin M → ℝ) (j : Fin M) : H :=
  (Real.sqrt ((M : ℝ) * σ j))⁻¹ • ∑ m : Fin M, a j m • U m

theorem snapshotPodMode_def {M : ℕ} (U : Fin M → H) (σ : Fin M → ℝ)
    (a : Fin M → Fin M → ℝ) (j : Fin M) :
    snapshotPodMode U σ a j = (Real.sqrt ((M : ℝ) * σ j))⁻¹ • ∑ m : Fin M, a j m • U m := by rfl

/-- The $d$-mode Sirovich snapshot POD basis formed by taking the first `d` modes (`d ≤ M`). -/
noncomputable def snapshotPodBasis {M : ℕ} (U : Fin M → H) (σ : Fin M → ℝ)
    (a : Fin M → Fin M → ℝ) (d : ℕ) (hd : d ≤ M) : Fin d → H :=
  fun i ↦ snapshotPodMode U σ a (Fin.castLE hd i)

theorem snapshotPodBasis_def {M : ℕ} (U : Fin M → H) (σ : Fin M → ℝ)
    (a : Fin M → Fin M → ℝ) (d : ℕ) (hd : d ≤ M) :
    snapshotPodBasis U σ a d hd = fun i ↦ snapshotPodMode U σ a (Fin.castLE hd i) := by rfl

@[simp, grind =] theorem snapshotPodBasis_apply {M : ℕ} (U : Fin M → H) (σ : Fin M → ℝ)
    (a : Fin M → Fin M → ℝ) (d : ℕ) (hd : d ≤ M) (i : Fin d) :
    snapshotPodBasis U σ a d hd i = snapshotPodMode U σ a (Fin.castLE hd i) := by rfl

/-- When the eigenvalue `σ j` vanishes, the corresponding snapshot POD mode is `0`. -/
@[simp] theorem snapshotPodMode_eq_zero_of_eigenvalue_eq_zero {M : ℕ} (U : Fin M → H)
    (σ : Fin M → ℝ) (a : Fin M → Fin M → ℝ) {j : Fin M} (hσ : σ j = 0) :
    snapshotPodMode U σ a j = 0 := by
  simp [snapshotPodMode_def, hσ]

private lemma inner_sum_smul_snapshot {M : ℕ} {U : Fin M → H} {σ : Fin M → ℝ}
    {a : Fin M → Fin M → ℝ} (heig : IsCorrelationEigenSystem U σ a) (i j : Fin M) :
    ⟪∑ m : Fin M, a i m • U m, ∑ k : Fin M, a j k • U k⟫_ℝ =
      if i = j then (M : ℝ) * σ j else 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact Fin.elim0 i
  · have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have h1 :
        ⟪∑ m : Fin M, a i m • U m, ∑ k : Fin M, a j k • U k⟫_ℝ =
          (M : ℝ) * (a i ⬝ᵥ (snapshotCorrelationMatrix U *ᵥ a j)) := by
      rw [sum_inner]
      simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct,
        Matrix.mulVec, snapshotCorrelationMatrix_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul : (M : ℝ) * (a i m * ((M : ℝ)⁻¹ * ⟪U m, U k⟫_ℝ * a j k)) =
          ((M : ℝ) * (M : ℝ)⁻¹) * (a j k * (a i m * ⟪U m, U k⟫_ℝ)) := by ring
      rw [hmul, mul_inv_cancel₀ hM_ne, one_mul]
    rw [h1, heig.2.2.2 j, dotProduct_smul, smul_eq_mul]
    have hdot : a i ⬝ᵥ a j = if i = j then 1 else 0 := heig.2.2.1 i j
    rw [hdot]; split_ifs <;> ring

/-- If an eigenvalue `σ j = 0` in a correlation eigensystem, the unnormalized snapshot linear
combination `∑ m, a j m • U m` vanishes. -/
theorem sum_smul_eq_zero_of_eigenvalue_eq_zero {M : ℕ} {U : Fin M → H} {σ : Fin M → ℝ}
    {a : Fin M → Fin M → ℝ} (heig : IsCorrelationEigenSystem U σ a) {j : Fin M}
    (hσ : σ j = 0) : ∑ m : Fin M, a j m • U m = 0 := by
  have hnorm : ‖∑ m : Fin M, a j m • U m‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sum_smul_snapshot heig j j]
    simp [hσ]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- Inner product between two Sirovich snapshot POD modes: modes with distinct indices are always
orthogonal, and a mode with `0 < σ j` (and `0 < M`) has unit norm. -/
theorem inner_snapshotPodMode {M : ℕ} {U : Fin M → H} {σ : Fin M → ℝ}
    {a : Fin M → Fin M → ℝ} (heig : IsCorrelationEigenSystem U σ a) (i j : Fin M) :
    ⟪snapshotPodMode U σ a i, snapshotPodMode U σ a j⟫_ℝ =
      if i = j then (if 0 < (M : ℝ) * σ j then 1 else 0) else 0 := by
  rw [snapshotPodMode_def, snapshotPodMode_def, real_inner_smul_left, real_inner_smul_right,
    inner_sum_smul_snapshot heig i j]
  split_ifs with hij hpos
  · subst hij
    have hsq := Real.sq_sqrt hpos.le
    have hne : Real.sqrt ((M : ℝ) * σ i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]; exact hsq.symm
  · subst hij
    rw [le_antisymm (not_lt.mp hpos) (mul_nonneg (Nat.cast_nonneg M) (heig.2.1 i))]; simp
  · simp

/-- Orthonormality of the leading $d$ Sirovich snapshot POD modes when `0 < M` and the leading
`d` eigenvalues are strictly positive. -/
theorem orthonormal_snapshotPodBasis {M d : ℕ} {U : Fin M → H} {σ : Fin M → ℝ}
    {a : Fin M → Fin M → ℝ} (heig : IsCorrelationEigenSystem U σ a) (hM : 0 < M)
    (hd : d ≤ M) (hpos : ∀ i : Fin d, 0 < σ (Fin.castLE hd i)) :
    Orthonormal ℝ (snapshotPodBasis U σ a d hd) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [snapshotPodBasis_apply, snapshotPodBasis_apply, inner_snapshotPodMode heig]
  have hcast : Fin.castLE hd i = Fin.castLE hd j ↔ i = j := (Fin.castLE_injective hd).eq_iff
  simp [hcast, mul_pos (Nat.cast_pos.mpr hM) (hpos j)]

/-- Exact snapshot-mode inner product formula: `⟪U m, snapshotPodMode U σ a j⟫ = √(M σ j) a j m`
whenever `0 < M` and `0 ≤ σ j` (holding even when `σ j = 0`). -/
theorem inner_snapshot_snapshotPodMode {M : ℕ} {U : Fin M → H} {σ : Fin M → ℝ}
    {a : Fin M → Fin M → ℝ} (heig : IsCorrelationEigenSystem U σ a) (hM : 0 < M)
    (m j : Fin M) :
    ⟪U m, snapshotPodMode U σ a j⟫_ℝ = Real.sqrt ((M : ℝ) * σ j) * a j m := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hrow : ∑ k : Fin M, a j k * ⟪U m, U k⟫_ℝ = (M : ℝ) * σ j * a j m := by
    have hmul := congr_fun (heig.2.2.2 j) m
    simp only [Matrix.mulVec, dotProduct, snapshotCorrelationMatrix_apply, Pi.smul_apply,
      smul_eq_mul] at hmul
    calc ∑ k : Fin M, a j k * ⟪U m, U k⟫_ℝ
        = (M : ℝ) * ∑ k : Fin M, (M : ℝ)⁻¹ * ⟪U m, U k⟫_ℝ * a j k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have h1 : (M : ℝ) * ((M : ℝ)⁻¹ * ⟪U m, U k⟫_ℝ * a j k) =
              ((M : ℝ) * (M : ℝ)⁻¹) * (a j k * ⟪U m, U k⟫_ℝ) := by ring
          rw [h1, mul_inv_cancel₀ hM_ne, one_mul]
      _ = (M : ℝ) * (σ j * a j m) := by rw [hmul]
      _ = (M : ℝ) * σ j * a j m := by ring
  rcases (heig.2.1 j).eq_or_lt with hσ0 | hσpos
  · simp [← hσ0]
  · have hpos : 0 < (M : ℝ) * σ j := mul_pos hM_pos hσpos
    have hsq : Real.sqrt ((M : ℝ) * σ j) ^ 2 = (M : ℝ) * σ j := Real.sq_sqrt hpos.le
    have hsq_ne : Real.sqrt ((M : ℝ) * σ j) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [snapshotPodMode_def, real_inner_smul_right, inner_sum]
    simp_rw [real_inner_smul_right]
    rw [hrow]
    calc (Real.sqrt ((M : ℝ) * σ j))⁻¹ * ((M : ℝ) * σ j * a j m)
        = (Real.sqrt ((M : ℝ) * σ j))⁻¹ * (Real.sqrt ((M : ℝ) * σ j) ^ 2 * a j m) := by rw [hsq]
      _ = Real.sqrt ((M : ℝ) * σ j) * a j m := by field_simp [hsq_ne]

/-- Eigenpair identity: every Sirovich snapshot POD mode `φ j` is an eigenvector of the empirical
POD covariance operator `snapshotPodOperator U` with eigenvalue `σ j`. -/
theorem snapshotPodOperator_snapshotPodMode {M : ℕ} {U : Fin M → H} {σ : Fin M → ℝ}
    {a : Fin M → Fin M → ℝ} (heig : IsCorrelationEigenSystem U σ a) (j : Fin M) :
    snapshotPodOperator U (snapshotPodMode U σ a j) = σ j • snapshotPodMode U σ a j := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact Fin.elim0 j
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rcases (heig.2.1 j).eq_or_lt with hσ0 | hσpos
    · simp [← hσ0]
    · have hpos : 0 < (M : ℝ) * σ j := mul_pos hM_pos hσpos
      have hsq_ne : Real.sqrt ((M : ℝ) * σ j) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [snapshotPodOperator_def]
      simp_rw [inner_snapshot_snapshotPodMode heig hM _ j, mul_smul, ← Finset.smul_sum]
      rw [snapshotPodMode_def, smul_smul, smul_smul]; congr 1
      field_simp [hM_pos.ne', hsq_ne]; nlinarith [Real.sq_sqrt hpos.le]

private lemma sum_eigenvector_mul_eq_ite {M : ℕ} {a : Fin M → Fin M → ℝ}
    (horth : ∀ i j : Fin M, ∑ m : Fin M, a i m * a j m = if i = j then 1 else 0)
    (m k : Fin M) : ∑ j : Fin M, a j m * a j k = if m = k then 1 else 0 := by
  let Q : Matrix (Fin M) (Fin M) ℝ := Matrix.of a
  have hQQ : Q * Qᵀ = 1 := by
    ext i j
    simpa [Q, Matrix.mul_apply, Matrix.one_apply] using horth i j
  have hQ'Q : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQQ
  have hmk := congr_fun (congr_fun hQ'Q m) k
  simpa [Q, Matrix.mul_apply, Matrix.one_apply] using hmk

/-- Exact snapshot reconstruction identity in the full Sirovich POD basis:
for every snapshot `U m`, `U m = ∑ j, ⟪U m, snapshotPodMode U σ a j⟫ • snapshotPodMode U σ a j`. -/
theorem snapshot_eq_sum_snapshotPodMode {M : ℕ} {U : Fin M → H} {σ : Fin M → ℝ}
    {a : Fin M → Fin M → ℝ} (heig : IsCorrelationEigenSystem U σ a) (hM : 0 < M) (m : Fin M) :
    U m = ∑ j : Fin M, ⟪U m, snapshotPodMode U σ a j⟫_ℝ • snapshotPodMode U σ a j := by
  have hterm : ∀ j : Fin M,
      ⟪U m, snapshotPodMode U σ a j⟫_ℝ • snapshotPodMode U σ a j =
        a j m • ∑ k : Fin M, a j k • U k := fun j ↦ by
    rcases (heig.2.1 j).eq_or_lt with hσ0 | hσpos
    · rw [snapshotPodMode_eq_zero_of_eigenvalue_eq_zero U σ a hσ0.symm,
        sum_smul_eq_zero_of_eigenvalue_eq_zero heig hσ0.symm, smul_zero, smul_zero]
    · have hpos : 0 < (M : ℝ) * σ j := mul_pos (Nat.cast_pos.mpr hM) hσpos
      have hsq_ne : Real.sqrt ((M : ℝ) * σ j) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [inner_snapshot_snapshotPodMode heig hM m j, snapshotPodMode_def, smul_smul]
      congr 1; field_simp [hsq_ne]
  simp_rw [hterm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_eigenvector_mul_eq_ite heig.2.2.1 m]
  simp

/-- Spectral expansion of the empirical POD covariance operator in the Sirovich POD modes:
`snapshotPodOperator U v = ∑ j, (σ j * ⟪snapshotPodMode U σ a j, v⟫) • snapshotPodMode U σ a j`. -/
theorem snapshotPodOperator_eq_sum_snapshotPodMode {M : ℕ} {U : Fin M → H} {σ : Fin M → ℝ}
    {a : Fin M → Fin M → ℝ} (heig : IsCorrelationEigenSystem U σ a) (v : H) :
    snapshotPodOperator U v =
      ∑ j : Fin M, (σ j * ⟪snapshotPodMode U σ a j, v⟫_ℝ) • snapshotPodMode U σ a j := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hcoeff : ∀ j : Fin M,
        ∑ m : Fin M, ⟪U m, v⟫_ℝ * a j m =
          Real.sqrt ((M : ℝ) * σ j) * ⟪snapshotPodMode U σ a j, v⟫_ℝ := fun j ↦ by
      rcases (heig.2.1 j).eq_or_lt with hσ0 | hσpos
      · have h0 : ⟪∑ m : Fin M, a j m • U m, v⟫_ℝ = 0 := by
          rw [sum_smul_eq_zero_of_eigenvalue_eq_zero heig hσ0.symm, inner_zero_left]
        rw [sum_inner] at h0; simp only [real_inner_smul_left] at h0
        rw [← hσ0, mul_zero, Real.sqrt_zero, zero_mul]; simpa [mul_comm] using h0
      · have hpos : 0 < (M : ℝ) * σ j := mul_pos (Nat.cast_pos.mpr hM) hσpos
        rw [snapshotPodMode_def, real_inner_smul_left, sum_inner]
        simp_rw [real_inner_smul_left]
        rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hterm : ∀ m : Fin M, ⟪U m, v⟫_ℝ • U m =
        ∑ j : Fin M, (⟪U m, v⟫_ℝ * (Real.sqrt ((M : ℝ) * σ j) * a j m)) •
          snapshotPodMode U σ a j := fun m ↦ by
      rw [show ⟪U m, v⟫_ℝ • U m = ⟪U m, v⟫_ℝ • ∑ j : Fin M, ⟪U m, snapshotPodMode U σ a j⟫_ℝ •
            snapshotPodMode U σ a j from
          congrArg (⟪U m, v⟫_ℝ • ·) (snapshot_eq_sum_snapshotPodMode heig hM m), Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [smul_smul, inner_snapshot_snapshotPodMode heig hM m j]
    rw [snapshotPodOperator_def]
    simp_rw [hterm]; rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, smul_smul]; congr 1
    have hsum_eq : ∑ m : Fin M, ⟪U m, v⟫_ℝ * (Real.sqrt ((M : ℝ) * σ j) * a j m) =
        Real.sqrt ((M : ℝ) * σ j) * ∑ m : Fin M, ⟪U m, v⟫_ℝ * a j m := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq, hcoeff j, ← mul_assoc (Real.sqrt _),
      Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg M) (heig.2.1 j))]
    field_simp [hM_ne]

/-- Trace-energy identity: the total squared snapshot norm equals $M$ times the sum of all
correlation-matrix eigenvalues, $\sum_{m=0}^{M-1} \|U_m\|^2 = M \sum_{j=0}^{M-1} \sigma_j$. -/
theorem sum_norm_sq_eq_mul_sum_eigenvalue {M : ℕ} {U : Fin M → H} {σ : Fin M → ℝ}
    {a : Fin M → Fin M → ℝ} (heig : IsCorrelationEigenSystem U σ a) :
    ∑ m : Fin M, ‖U m‖ ^ 2 = (M : ℝ) * ∑ j : Fin M, σ j := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hnorm : ∀ m : Fin M, ‖U m‖ ^ 2 = (M : ℝ) * ∑ j : Fin M, σ j * a j m ^ 2 := fun m ↦ by
      rw [← real_inner_self_eq_norm_sq,
        show ⟪U m, U m⟫_ℝ = ⟪U m, ∑ j : Fin M, ⟪U m, snapshotPodMode U σ a j⟫_ℝ •
            snapshotPodMode U σ a j⟫_ℝ from
          congrArg (inner ℝ (U m)) (snapshot_eq_sum_snapshotPodMode heig hM m), inner_sum]
      simp_rw [real_inner_smul_right, inner_snapshot_snapshotPodMode heig hM m]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq := Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg M) (heig.2.1 j))
      nlinarith [sq_nonneg (a j m)]
    simp_rw [hnorm, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, show ∑ m : Fin M, a j m ^ 2 = 1 by simpa [sq] using heig.2.2.1 j j,
      mul_one]

private lemma sum_castLE_eq_sum_filter_lt {α : Type*} [AddCommMonoid α] {M d : ℕ} (hd : d ≤ M)
    (f : Fin M → α) :
    ∑ i : Fin d, f (Fin.castLE hd i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < d), f j :=
  Finset.sum_nbij (fun i : Fin d ↦ Fin.castLE hd i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hd h)
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
    (fun _ _ ↦ rfl)

/-- Exact snapshot POD projection residual formula (Sirovich method of snapshots):
for any `d ≤ M` (even if some of the first `d` eigenvalues vanish), projecting each snapshot onto
`snapshotPodBasis U σ a d hd` leaves exact squared residual
`∑ m, ‖U m - podProject (snapshotPodBasis U σ a d hd) (U m)‖ ^ 2 = M * ∑_{j ≥ d} σ j`. -/
theorem sum_norm_sub_podProject_snapshotPodBasis_sq {M d : ℕ} {U : Fin M → H} {σ : Fin M → ℝ}
    {a : Fin M → Fin M → ℝ} (heig : IsCorrelationEigenSystem U σ a) (hd : d ≤ M) :
    ∑ m : Fin M, ‖U m - podProject (snapshotPodBasis U σ a d hd) (U m)‖ ^ 2 =
      (M : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ d ≤ j.val), σ j := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hproj : ∀ m : Fin M, U m - podProject (snapshotPodBasis U σ a d hd) (U m) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ d ≤ j.val),
          ⟪U m, snapshotPodMode U σ a j⟫_ℝ • snapshotPodMode U σ a j := fun m ↦ by
      have hsplit : ∑ j : Fin M, ⟪U m, snapshotPodMode U σ a j⟫_ℝ • snapshotPodMode U σ a j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < d),
            ⟪U m, snapshotPodMode U σ a j⟫_ℝ • snapshotPodMode U σ a j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ d ≤ j.val),
            ⟪U m, snapshotPodMode U σ a j⟫_ℝ • snapshotPodMode U σ a j) := by
        simpa [not_lt] using
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M ↦ j.val < d)
            (fun j ↦ ⟪U m, snapshotPodMode U σ a j⟫_ℝ • snapshotPodMode U σ a j)).symm
      rw [show U m - podProject (snapshotPodBasis U σ a d hd) (U m) =
            (∑ j : Fin M, ⟪U m, snapshotPodMode U σ a j⟫_ℝ • snapshotPodMode U σ a j) -
              podProject (snapshotPodBasis U σ a d hd) (U m) from
          congrArg (· - podProject _ (U m)) (snapshot_eq_sum_snapshotPodMode heig hM m),
        hsplit, podProject_def]
      simp_rw [snapshotPodBasis_apply]
      rw [sum_castLE_eq_sum_filter_lt hd
        (fun j ↦ ⟪U m, snapshotPodMode U σ a j⟫_ℝ • snapshotPodMode U σ a j), add_sub_cancel_left]
    have hnorm : ∀ m : Fin M,
        ‖U m - podProject (snapshotPodBasis U σ a d hd) (U m)‖ ^ 2 =
          (M : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ d ≤ j.val), σ j * a j m ^ 2 :=
      fun m ↦ by
        rw [← real_inner_self_eq_norm_sq, hproj m, sum_inner]
        simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, inner_snapshotPodMode heig]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]; rw [inner_snapshot_snapshotPodMode heig hM m j]
          rcases (heig.2.1 j).eq_or_lt with hσ0 | hσpos
          · simp [← hσ0]
          · have hpos : 0 < (M : ℝ) * σ j := mul_pos (Nat.cast_pos.mpr hM) hσpos
            simp only [hpos, ite_true, mul_one]
            have hsq := Real.mul_self_sqrt hpos.le
            nlinarith [sq_nonneg (a j m)]
        · intro k _ hkj; simp [hkj.symm]
        · intro hnot; exact absurd hj hnot
    simp_rw [hnorm, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, show ∑ m : Fin M, a j m ^ 2 = 1 by simpa [sq] using heig.2.2.1 j j,
      mul_one]

/-- Time-weighted two-index snapshot ensemble POD residual formula:
`Δt * ∑ i, ∑ j, ‖U i j - podProject φ (U i j)‖ ^ 2 = (n * J) * Δt * ∑_{k ≥ d} σ k`. -/
theorem timeWeighted_sum_norm_sub_podProject_snapshotPodBasis_sq {n J d : ℕ} (Δt : ℝ)
    (U : Fin n → Fin J → H) {σ : Fin (n * J) → ℝ} {a : Fin (n * J) → Fin (n * J) → ℝ}
    (heig : IsCorrelationEigenSystem (snapshotEnsemble n J U) σ a) (hd : d ≤ n * J) :
    Δt * ∑ i : Fin n, ∑ j : Fin J,
        ‖U i j - podProject (snapshotPodBasis (snapshotEnsemble n J U) σ a d hd) (U i j)‖ ^ 2 =
      ((n : ℝ) * (J : ℝ)) * Δt *
        ∑ k ∈ Finset.univ.filter (fun k : Fin (n * J) ↦ d ≤ k.val), σ k := by
  rw [← sum_snapshotEnsemble n J U
    (fun u ↦ ‖u - podProject (snapshotPodBasis (snapshotEnsemble n J U) σ a d hd) u‖ ^ 2),
    sum_norm_sub_podProject_snapshotPodBasis_sq heig hd, Nat.cast_mul]
  ring

/-- Uniform time-step specialization ($\Delta t = T / J$, $J > 0$):
`(T / J) * ∑ i, ∑ j, ‖U i j - podProject φ (U i j)‖ ^ 2 = n * T * ∑_{k ≥ d} σ k`. -/
theorem timeWeighted_sum_norm_sub_podProject_snapshotPodBasis_sq_uniform {n J d : ℕ} (T : ℝ)
    (hJ : 0 < J) (U : Fin n → Fin J → H) {σ : Fin (n * J) → ℝ}
    {a : Fin (n * J) → Fin (n * J) → ℝ}
    (heig : IsCorrelationEigenSystem (snapshotEnsemble n J U) σ a) (hd : d ≤ n * J) :
    Quadrature.uniformTimeStep T J * ∑ i : Fin n, ∑ j : Fin J,
        ‖U i j - podProject (snapshotPodBasis (snapshotEnsemble n J U) σ a d hd) (U i j)‖ ^ 2 =
      (n : ℝ) * T *
        ∑ k ∈ Finset.univ.filter (fun k : Fin (n * J) ↦ d ≤ k.val), σ k := by
  rw [timeWeighted_sum_norm_sub_podProject_snapshotPodBasis_sq _ U heig hd, mul_assoc (n : ℝ),
    Quadrature.natCast_mul_uniformTimeStep hJ]

private lemma sum_weighted_antitone_le_head {M d : ℕ} {σ w : Fin M → ℝ} (hanti : Antitone σ)
    (hσ_nn : ∀ j, 0 ≤ σ j) (hw_nn : ∀ j, 0 ≤ w j) (hw_le : ∀ j, w j ≤ 1)
    (hw_sum : ∑ j : Fin M, w j ≤ (d : ℝ)) (hd : d ≤ M) :
    ∑ j : Fin M, w j * σ j ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < d), σ j := by
  let S₁ := Finset.univ.filter (fun j : Fin M ↦ j.val < d)
  let S₂ := Finset.univ.filter (fun j : Fin M ↦ d ≤ j.val)
  let pivot : ℝ := if hlt : d < M then σ ⟨d, hlt⟩ else 0
  have hpivot_nn : 0 ≤ pivot := by dsimp only [pivot]; split_ifs with hlt <;> [exact hσ_nn _; rfl]
  have hsplit : ∀ f : Fin M → ℝ, ∑ j : Fin M, f j = (∑ j ∈ S₁, f j) + ∑ j ∈ S₂, f j := fun f ↦ by
    simpa [S₁, S₂, not_lt] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M ↦ j.val < d) f).symm
  have hcard : (S₁.card : ℝ) = (d : ℝ) := by
    simpa [S₁] using (sum_castLE_eq_sum_filter_lt hd (fun _ ↦ (1 : ℝ))).symm
  have hhead : ∑ j ∈ S₁, (1 - w j) * pivot ≤ ∑ j ∈ S₁, (1 - w j) * σ j :=
    Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (by dsimp only [pivot]; split_ifs with hlt
          · exact hanti (show j ≤ ⟨d, hlt⟩ from le_of_lt (Finset.mem_filter.mp hj).2)
          · exact hσ_nn j)
      (sub_nonneg.mpr (hw_le j))
  have htail : ∑ j ∈ S₂, w j * σ j ≤ ∑ j ∈ S₂, w j * pivot :=
    Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (by dsimp only [pivot]; split_ifs with hlt
          · exact hanti (show (⟨d, hlt⟩ : Fin M) ≤ j from (Finset.mem_filter.mp hj).2)
          · exact absurd (lt_of_le_of_lt (Finset.mem_filter.mp hj).2 j.isLt) hlt)
      (hw_nn j)
  have hlhs : ∑ j ∈ S₁, (1 - w j) * pivot = ((d : ℝ) - ∑ j ∈ S₁, w j) * pivot := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hrhs : ∑ j ∈ S₁, (1 - w j) * σ j = (∑ j ∈ S₁, σ j) - ∑ j ∈ S₁, w j * σ j := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
  have hbudget : (∑ j ∈ S₂, w j) * pivot ≤ ((d : ℝ) - ∑ j ∈ S₁, w j) * pivot :=
    mul_le_mul_of_nonneg_right (by linarith [hsplit w]) hpivot_nn
  rw [hsplit (fun j ↦ w j * σ j)]; rw [← Finset.sum_mul] at htail
  linarith

/-- **Eckart–Young / Ky Fan best-rank-$d$ optimality of snapshot POD modes**:
for any orthonormal $d$-frame `ψ : Fin d → H` ($d \le M$), the Sirovich snapshot POD basis
`snapshotPodBasis U σ a d hd` minimizes the total squared snapshot projection residual over `H`. -/
theorem sum_norm_sub_podProject_snapshotPodBasis_sq_le {M d : ℕ} {U : Fin M → H} {σ : Fin M → ℝ}
    {a : Fin M → Fin M → ℝ} (heig : IsCorrelationEigenSystem U σ a) (hd : d ≤ M)
    {ψ : Fin d → H} (hψ : Orthonormal ℝ ψ) :
    ∑ m : Fin M, ‖U m - podProject (snapshotPodBasis U σ a d hd) (U m)‖ ^ 2 ≤
      ∑ m : Fin M, ‖U m - podProject ψ (U m)‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [sum_norm_sub_podProject_snapshotPodBasis_sq heig hd,
      sum_norm_sub_podProject_sq_eq_sub_sum_inner hM U hψ,
      sum_norm_sq_eq_mul_sum_eigenvalue heig]
    have hpart : ∑ j : Fin M, σ j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < d), σ j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ d ≤ j.val), σ j) := by
      simpa [not_lt] using
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M ↦ j.val < d) σ).symm
    let w : Fin M → ℝ := fun j ↦ ∑ i : Fin d, ⟪snapshotPodMode U σ a j, ψ i⟫_ℝ ^ 2
    have htrace : ∑ i : Fin d, ⟪snapshotPodOperator U (ψ i), ψ i⟫_ℝ = ∑ j : Fin M, w j * σ j := by
      have hterm : ∀ i : Fin d, ⟪snapshotPodOperator U (ψ i), ψ i⟫_ℝ =
          ∑ j : Fin M, σ j * ⟪snapshotPodMode U σ a j, ψ i⟫_ℝ ^ 2 := fun i ↦ by
        rw [snapshotPodOperator_eq_sum_snapshotPodMode heig (ψ i), sum_inner]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left]; ring
      simp_rw [hterm]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [w]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hw_le : ∀ j : Fin M, w j ≤ 1 := fun j ↦ (sum_sq_inner_le hψ _).trans <| by
      rw [← real_inner_self_eq_norm_sq, inner_snapshotPodMode heig j j]
      simp only [↓reduceIte]; split_ifs <;> norm_num
    have hw_sum : ∑ j : Fin M, w j ≤ (d : ℝ) := by
      dsimp only [w]; rw [Finset.sum_comm]
      have hcol : ∀ i : Fin d, ∑ j : Fin M, ⟪snapshotPodMode U σ a j, ψ i⟫_ℝ ^ 2 ≤ 1 := fun i ↦ by
        have hres : 0 ≤ ‖ψ i - ∑ j : Fin M, ⟪ψ i, snapshotPodMode U σ a j⟫_ℝ •
            snapshotPodMode U σ a j‖ ^ 2 := sq_nonneg _
        have hcross : ⟪ψ i, ∑ j : Fin M, ⟪ψ i, snapshotPodMode U σ a j⟫_ℝ •
            snapshotPodMode U σ a j⟫_ℝ = ∑ j : Fin M, ⟪snapshotPodMode U σ a j, ψ i⟫_ℝ ^ 2 := by
          rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [real_inner_smul_right, real_inner_comm (ψ i), sq]
        have hself : ‖∑ j : Fin M, ⟪ψ i, snapshotPodMode U σ a j⟫_ℝ •
            snapshotPodMode U σ a j‖ ^ 2 ≤ ∑ j : Fin M, ⟪snapshotPodMode U σ a j, ψ i⟫_ℝ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [inner_sum, Finset.sum_eq_single j]
          · rw [real_inner_smul_left, real_inner_smul_right, inner_snapshotPodMode heig j j,
              real_inner_comm (ψ i)]
            simp only [↓reduceIte]; split_ifs
            · rw [mul_one, sq]
            · rw [mul_zero, mul_zero]; exact sq_nonneg _
          · intro k _ hkj
            rw [real_inner_smul_left, real_inner_smul_right, inner_snapshotPodMode heig j k]
            simp [hkj.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [norm_sub_sq_real, hψ.1 i, one_pow, hcross] at hres; linarith
      exact (Finset.sum_le_sum fun i _ ↦ hcol i).trans_eq (by simp)
    have hmul := mul_le_mul_of_nonneg_left
      (sum_weighted_antitone_le_head heig.1 heig.2.1
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hw_le hw_sum hd) (Nat.cast_nonneg M)
    rw [htrace, hpart, mul_add]; linarith

end MethodOfSnapshots

/-! ### POD energy functional and captured energy ratio -/

section PodEnergy

/-- Captured POD energy of the leading `d` modes: $\sum_{j < d} \sigma_j$. -/
def podCapturedEnergy {M : ℕ} (σ : Fin M → ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < d), σ j

theorem podCapturedEnergy_def {M : ℕ} (σ : Fin M → ℝ) (d : ℕ) :
    podCapturedEnergy σ d = ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < d), σ j := by rfl

/-- Residual (truncated) POD energy of the trailing modes: $\sum_{j \ge d} \sigma_j$. -/
def podResidualEnergy {M : ℕ} (σ : Fin M → ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ d ≤ j.val), σ j

theorem podResidualEnergy_def {M : ℕ} (σ : Fin M → ℝ) (d : ℕ) :
    podResidualEnergy σ d = ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ d ≤ j.val), σ j := by rfl

/-- Total POD energy $\sum_{j=0}^{M-1} \sigma_j$. -/
def podTotalEnergy {M : ℕ} (σ : Fin M → ℝ) : ℝ := ∑ j : Fin M, σ j

theorem podTotalEnergy_def {M : ℕ} (σ : Fin M → ℝ) : podTotalEnergy σ = ∑ j : Fin M, σ j := by rfl

/-- Captured POD energy ratio $\nu(d) = \left(\sum_{j < d} \sigma_j\right) /
\left(\sum_{j=0}^{M-1} \sigma_j\right)$ (vanishing if the total energy is zero). -/
noncomputable def podEnergyRatio {M : ℕ} (σ : Fin M → ℝ) (d : ℕ) : ℝ :=
  podCapturedEnergy σ d / podTotalEnergy σ

theorem podEnergyRatio_def {M : ℕ} (σ : Fin M → ℝ) (d : ℕ) :
    podEnergyRatio σ d = podCapturedEnergy σ d / podTotalEnergy σ := by rfl

/-- Exact energy partition: `podCapturedEnergy σ d + podResidualEnergy σ d = podTotalEnergy σ`. -/
@[simp, grind =] theorem podCapturedEnergy_add_podResidualEnergy {M : ℕ} (σ : Fin M → ℝ) (d : ℕ) :
    podCapturedEnergy σ d + podResidualEnergy σ d = podTotalEnergy σ := by
  simpa [podCapturedEnergy_def, podResidualEnergy_def, podTotalEnergy_def, not_lt] using
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M ↦ j.val < d) σ

@[simp, grind =] theorem podCapturedEnergy_zero {M : ℕ} (σ : Fin M → ℝ) :
    podCapturedEnergy σ 0 = 0 := by simp [podCapturedEnergy_def]

@[simp, grind =] theorem podResidualEnergy_zero {M : ℕ} (σ : Fin M → ℝ) :
    podResidualEnergy σ 0 = podTotalEnergy σ := by simp [podResidualEnergy_def, podTotalEnergy_def]

@[simp] theorem podCapturedEnergy_of_ge {M d : ℕ} (σ : Fin M → ℝ) (hd : M ≤ d) :
    podCapturedEnergy σ d = podTotalEnergy σ := by
  rw [podCapturedEnergy_def, podTotalEnergy_def, Finset.filter_true_of_mem]
  exact fun j _ ↦ lt_of_lt_of_le j.isLt hd

@[simp] theorem podResidualEnergy_of_ge {M d : ℕ} (σ : Fin M → ℝ) (hd : M ≤ d) :
    podResidualEnergy σ d = 0 := by
  rw [podResidualEnergy_def, Finset.filter_false_of_mem, Finset.sum_empty]
  exact fun j _ ↦ not_le.mpr (lt_of_lt_of_le j.isLt hd)

theorem podCapturedEnergy_nonneg {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ j, 0 ≤ σ j) (d : ℕ) :
    0 ≤ podCapturedEnergy σ d := Finset.sum_nonneg fun j _ ↦ hσ j

theorem podResidualEnergy_nonneg {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ j, 0 ≤ σ j) (d : ℕ) :
    0 ≤ podResidualEnergy σ d := Finset.sum_nonneg fun j _ ↦ hσ j

theorem podTotalEnergy_nonneg {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ j, 0 ≤ σ j) :
    0 ≤ podTotalEnergy σ := Finset.sum_nonneg fun j _ ↦ hσ j

/-- Captured POD energy is monotone nondecreasing in the retained mode count `d`. -/
theorem podCapturedEnergy_mono {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ j, 0 ≤ σ j) :
    Monotone (podCapturedEnergy σ) := fun _ _ hle ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hle⟩)
    fun j _ _ ↦ hσ j

/-- Residual POD energy is antitone (nonincreasing) in the retained mode count `d`. -/
theorem podResidualEnergy_anti {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ j, 0 ≤ σ j) :
    Antitone (podResidualEnergy σ) := fun _ _ hle ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, le_trans hle (Finset.mem_filter.mp hj).2⟩)
    fun j _ _ ↦ hσ j

theorem podCapturedEnergy_le_podTotalEnergy {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ j, 0 ≤ σ j) (d : ℕ) :
    podCapturedEnergy σ d ≤ podTotalEnergy σ := by
  linarith [podCapturedEnergy_add_podResidualEnergy σ d, podResidualEnergy_nonneg hσ d]

@[simp, grind =] theorem podEnergyRatio_zero {M : ℕ} (σ : Fin M → ℝ) :
    podEnergyRatio σ 0 = 0 := by simp [podEnergyRatio_def]

/-- Nonnegativity of the captured POD energy ratio for nonnegative eigenvalues. -/
theorem podEnergyRatio_nonneg {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ j, 0 ≤ σ j) (d : ℕ) :
    0 ≤ podEnergyRatio σ d :=
  div_nonneg (podCapturedEnergy_nonneg hσ d) (podTotalEnergy_nonneg hσ)

/-- Upper bound `podEnergyRatio σ d ≤ 1` for nonnegative eigenvalues (including the zero-energy
degenerate case). -/
theorem podEnergyRatio_le_one {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ j, 0 ≤ σ j) (d : ℕ) :
    podEnergyRatio σ d ≤ 1 := by
  rw [podEnergyRatio_def]
  rcases (podTotalEnergy_nonneg hσ).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).mpr (podCapturedEnergy_le_podTotalEnergy hσ d)

/-- Complementary residual formula: when `0 < podTotalEnergy σ`,
`podEnergyRatio σ d = 1 - podResidualEnergy σ d / podTotalEnergy σ`. -/
theorem podEnergyRatio_eq_one_sub {M : ℕ} {σ : Fin M → ℝ} (hpos : 0 < podTotalEnergy σ) (d : ℕ) :
    podEnergyRatio σ d = 1 - podResidualEnergy σ d / podTotalEnergy σ := by
  rw [podEnergyRatio_def,
    show podCapturedEnergy σ d = podTotalEnergy σ - podResidualEnergy σ d by
      linarith [podCapturedEnergy_add_podResidualEnergy σ d],
    sub_div, div_self hpos.ne']

/-- Monotonicity of the captured POD energy ratio in the retained mode count `d`. -/
theorem podEnergyRatio_mono {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ j, 0 ≤ σ j) :
    Monotone (podEnergyRatio σ) := fun _ _ hle ↦
  div_le_div_of_nonneg_right (podCapturedEnergy_mono hσ hle) (podTotalEnergy_nonneg hσ)

/-- Saturation `podEnergyRatio σ d = 1` once `M ≤ d` and total energy is positive. -/
theorem podEnergyRatio_of_ge {M d : ℕ} {σ : Fin M → ℝ} (hpos : 0 < podTotalEnergy σ)
    (hd : M ≤ d) : podEnergyRatio σ d = 1 := by
  rw [podEnergyRatio_def, podCapturedEnergy_of_ge σ hd, div_self hpos.ne']

end PodEnergy

/-! ### Trajectory POD projection and right-endpoint quadrature bridge -/

section QuadratureBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact quadrature decomposition of the $\mathcal{L}^2([0, T]; H)$ POD projection residual
into the $J$-panel composite right-endpoint sum plus its quadrature residual. -/
theorem trajectoryL2NormSq_sub_podProject_eq_rightEndpointQuadrature_add_residual {d : ℕ}
    (T : ℝ) (J : ℕ) (ϕ : Fin d → H) (u : ℝ → H) :
    trajectoryL2NormSq T (fun t ↦ u t - podProject ϕ (u t)) =
      Quadrature.rightEndpointQuadrature T J (fun t ↦ ‖u t - podProject ϕ (u t)‖ ^ 2) +
        Quadrature.rightEndpointQuadratureResidual T J
          (fun t ↦ ‖u t - podProject ϕ (u t)‖ ^ 2) := by
  rw [trajectoryL2NormSq_def]
  exact Quadrature.integral_eq_rightEndpointQuadrature_add_residual T J
    (fun t ↦ ‖u t - podProject ϕ (u t)‖ ^ 2)

/-- Quantitative $C^1$ right-endpoint quadrature error bound for the $\mathcal{L}^2([0, T]; H)$
squared POD projection residual using `hasDerivAt_norm_sub_podProject_sq` and
`Quadrature.abs_rightEndpointQuadratureResidual_le_of_hasDerivAt`. -/
theorem abs_trajectoryL2NormSq_sub_podProject_sub_rightEndpointQuadrature_le {d : ℕ}
    {T C : ℝ} {J : ℕ} (hT : 0 ≤ T) (hJ : 0 < J) (ϕ : Fin d → H) {u u' : ℝ → H}
    (hcont : ContinuousOn u (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (u' t) t)
    (hbound : ∀ η ∈ Set.Ioo 0 T,
      |2 * ⟪u η - podProject ϕ (u η), u' η - podProject ϕ (u' η)⟫_ℝ| ≤ C) :
    |trajectoryL2NormSq T (fun t ↦ u t - podProject ϕ (u t)) -
      Quadrature.rightEndpointQuadrature T J (fun t ↦ ‖u t - podProject ϕ (u t)‖ ^ 2)| ≤
      C * (T * Quadrature.rightEndpointStep 0 T J / 2) := by
  have hcont_f : ContinuousOn (fun t ↦ ‖u t - podProject ϕ (u t)‖ ^ 2) (Set.Icc 0 T) :=
    ((hcont.sub ((continuous_podProject ϕ).comp_continuousOn hcont)).norm).pow 2
  have hderiv_f : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ ‖u s - podProject ϕ (u s)‖ ^ 2)
        (2 * ⟪u t - podProject ϕ (u t), u' t - podProject ϕ (u' t)⟫_ℝ) t :=
    fun t ht ↦ hasDerivAt_norm_sub_podProject_sq ϕ (hderiv t ht)
  have hres := Quadrature.abs_rightEndpointQuadratureResidual_le_of_hasDerivAt
    hT hJ hcont_f hderiv_f hbound
  simpa [Quadrature.rightEndpointQuadratureResidual_eq, trajectoryL2NormSq_def] using hres

/-- Simplified $C^1$ right-endpoint quadrature error bound for an orthonormal POD basis `ϕ` in
terms of uniform trajectory and time-derivative norm bounds `2 * ‖u η‖ * ‖u' η‖ ≤ C`. -/
theorem orthonormal_abs_trajectoryL2NormSq_sub_podProject_sub_rightEndpointQuadrature_le_of_norm
    {d : ℕ} {T C : ℝ} {J : ℕ} (hT : 0 ≤ T) (hJ : 0 < J) {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ)
    {u u' : ℝ → H} (hcont : ContinuousOn u (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (u' t) t)
    (hbound : ∀ η ∈ Set.Ioo 0 T, 2 * ‖u η‖ * ‖u' η‖ ≤ C) :
    |trajectoryL2NormSq T (fun t ↦ u t - podProject ϕ (u t)) -
      Quadrature.rightEndpointQuadrature T J (fun t ↦ ‖u t - podProject ϕ (u t)‖ ^ 2)| ≤
      C * (T * Quadrature.rightEndpointStep 0 T J / 2) :=
  abs_trajectoryL2NormSq_sub_podProject_sub_rightEndpointQuadrature_le hT hJ ϕ hcont hderiv
    fun η hη ↦
      (orthonormal_abs_two_mul_inner_sub_podProject_le_norm hϕ (u η) (u' η)).trans (hbound η hη)

end QuadratureBridge

/-! ### Nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive and negative witnesses for `IsCorrelationEigenSystem` on `EuclideanSpace ℝ (Fin 2)`
with explicit evaluation of `snapshotPodBasis`, `podCapturedEnergy`, `podResidualEnergy`, and
`podEnergyRatio`: for orthogonal snapshots `U 0 = 2 • e₀` and `U 1 = e₁`, the correlation matrix is
`diag(2, 1/2)`, giving `(σ 0, σ 1) = (2, 1/2)`, `podCapturedEnergy σ 1 = 2`,
`podResidualEnergy σ 1 = 1/2`, `podEnergyRatio σ 1 = 4/5`, and leading POD mode `e₀`, while
reversing the eigenvalue order violates `IsCorrelationEigenSystem`. -/
theorem exists_isCorrelationEigenSystem_and_not_euclideanSpace_fin_two :
    ∃ (U : Fin 2 → EuclideanSpace ℝ (Fin 2)) (σ σ_bad : Fin 2 → ℝ)
      (a : Fin 2 → Fin 2 → ℝ),
      IsCorrelationEigenSystem U σ a ∧
      ¬ IsCorrelationEigenSystem U σ_bad a ∧
      Orthonormal ℝ (snapshotPodBasis U σ a 1 (by decide)) ∧
      snapshotPodBasis U σ a 1 (by decide) 0 = EuclideanSpace.basisFun (Fin 2) ℝ 0 ∧
      podCapturedEnergy σ 1 = 2 ∧
      podResidualEnergy σ 1 = 1 / 2 ∧
      podEnergyRatio σ 1 = 4 / 5 := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  have he : Orthonormal ℝ e := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  let U : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then (2 : ℝ) • e 0 else e 1
  let σ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else (1 / 2 : ℝ)
  let σ_bad : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 2 : ℝ) else 2
  let a : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  have hnorm0 : ‖U 0‖ ^ 2 = 4 := by
    simp only [U, ite_true, norm_smul, Real.norm_ofNat, he.1 0]; norm_num
  have hnorm1 : ‖U 1‖ ^ 2 = 1 := by
    simp only [U, show (1 : Fin 2) ≠ 0 by decide, ite_false, he.1 1]; norm_num
  have hinner01 : ⟪U 0, U 1⟫_ℝ = 0 := by
    simp only [U, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, real_inner_smul_left,
      he.2 (by decide : (0 : Fin 2) ≠ 1), mul_zero]
  have hinner10 : ⟪U 1, U 0⟫_ℝ = 0 := by rw [real_inner_comm, hinner01]
  have heig : IsCorrelationEigenSystem U σ a := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [σ] at hij ⊢; norm_num
    · intro j; fin_cases j <;> simp [σ]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [a]
    · intro j
      ext i
      fin_cases j <;> fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, a, σ, hnorm0, hnorm1, hinner01, hinner10]; norm_num
  have hnot : ¬ IsCorrelationEigenSystem U σ_bad a := fun h ↦ by
    have hle := h.1 (show (0 : Fin 2) ≤ 1 by decide); simp [σ_bad] at hle; linarith
  have horth1 : Orthonormal ℝ (snapshotPodBasis U σ a 1 (by decide)) :=
    orthonormal_snapshotPodBasis heig (by decide) (by decide) fun i ↦ by fin_cases i; simp [σ]
  have hmode0 : snapshotPodBasis U σ a 1 (by decide) 0 = e 0 := by
    rw [snapshotPodBasis_apply, snapshotPodMode_def, Fin.sum_univ_two]
    have hsqrt : Real.sqrt ((2 : ℝ) * (2 : ℝ)) = 2 := by
      rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [a, σ, U, hsqrt, smul_smul]
  have hcap : podCapturedEnergy σ 1 = 2 := by
    rw [podCapturedEnergy_def, Finset.sum_filter, Fin.sum_univ_two]; simp [σ]
  have hres : podResidualEnergy σ 1 = 1 / 2 := by
    rw [podResidualEnergy_def, Finset.sum_filter, Fin.sum_univ_two]; simp [σ]
  have htot : podTotalEnergy σ = 5 / 2 := by
    rw [podTotalEnergy_def, Fin.sum_univ_two]; simp [σ]; norm_num
  have hrat : podEnergyRatio σ 1 = 4 / 5 := by rw [podEnergyRatio_def, hcap, htot]; norm_num
  exact ⟨U, σ, σ_bad, a, heig, hnot, horth1, hmode0, hcap, hres, hrat⟩

end Witnesses

end PaperLib.ReducedOrder
