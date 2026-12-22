module

public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Orthogonal Spectral Projections and Vertex Cospectrality of Real Matrices

Basis-free real orthogonal spectral projections `Matrix.realSpectralProj`, vertex eigenvalue support
`Matrix.eigenvalueSupport`, vertex spectral relations (`Matrix.AreCospectral`, `Matrix.AreParallel`,
`Matrix.AreStronglyCospectral`, `Matrix.posEigenvalueSupport`, `Matrix.negEigenvalueSupport`),
twin projection criteria, and bridges to `SimpleGraph.spectralProj`.

## Main declarations
- **Eigenspaces & projections**: `Matrix.euclideanEigenspace`, `Matrix.realSpectralProj`,
  `Matrix.finrank_euclideanEigenspace_eq_count_roots`, `Matrix.isOrtho_euclideanEigenspace`,
  `Matrix.realSpectralProj_isHermitian`, `Matrix.realSpectralProj_mul_self`,
  `Matrix.realSpectralProj_mul_realSpectralProj_of_ne`, `Matrix.sum_realSpectralProj_eq_one`,
  `Matrix.sum_pow_smul_realSpectralProj_eq_pow`, `Matrix.aeval_eq_sum_eval_smul_realSpectralProj`,
  `Matrix.trace_realSpectralProj_eq_finrank`, `Matrix.realSpectralProj_apply_of_finrank_eq_one`,
  `Matrix.sq_div_dotProduct_le_realSpectralProj_diag`, `Matrix.realSpectralProj_reindex_apply`,
  `Matrix.realSpectralProj_submatrix_equiv`.
- **Support, spectral relations & witnesses**: `Matrix.eigenvalueSupport`,
  `Matrix.eigenvalueSupport_nonempty`, `Matrix.eigenvalueSupport_submatrix_equiv`,
  `Matrix.AreCospectral`, `Matrix.AreParallel`, `Matrix.AreStronglyCospectral`,
  `Matrix.areStronglyCospectral_iff_areCospectral_and_areParallel`, `Matrix.posEigenvalueSupport`,
  `Matrix.negEigenvalueSupport`, `Matrix.areStronglyCospectral_of_sub_single_eigenvector`,
  `SimpleGraph.adjMatrix_realSpectralProj`, `SimpleGraph.adjMatrix_eigenvalueSupport`,
  `Matrix.weightedK2`, `Matrix.areStronglyCospectral_weightedK2`,
  `Matrix.not_areStronglyCospectral_adjMatrix_pathGraph_three_zero_one`,
  `Matrix.areStronglyCospectral_adjMatrix_pathGraph_three_zero_two`.

## References

* Stephen Kirkland, Hermie Monterde, Sarah Plosker, *Quantum state transfer between twins in
  weighted graphs*, arXiv:2201.02720 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Matrix

/-! ### 1. Euclidean Eigenspaces -/

section EuclideanEigenspaces
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real Euclidean `θ`-eigenspace of `M : Matrix V V ℝ`. -/
noncomputable def euclideanEigenspace (M : Matrix V V ℝ) (θ : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ V) := LinearMap.ker (Matrix.toEuclideanLin M - θ • LinearMap.id)

theorem euclideanEigenspace_def (M : Matrix V V ℝ) (θ : ℝ) :
    M.euclideanEigenspace θ = LinearMap.ker (Matrix.toEuclideanLin M - θ • LinearMap.id) := rfl

@[simp, grind =] theorem mem_euclideanEigenspace_iff (M : Matrix V V ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ V) : x ∈ M.euclideanEigenspace θ ↔ M *ᵥ ⇑x = θ • ⇑x := by
  rw [euclideanEigenspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, Matrix.toLpLin_apply]
  exact ⟨fun h ↦ by simpa using congrArg WithLp.ofLp h, fun h ↦ by ext v; simpa using congrFun h v⟩

/-- `M.euclideanEigenspace θ` equals `Module.End.eigenspace (Matrix.toEuclideanLin M) θ`. -/
theorem euclideanEigenspace_eq_eigenspace (M : Matrix V V ℝ) (θ : ℝ) :
    M.euclideanEigenspace θ = Module.End.eigenspace (Matrix.toEuclideanLin M) θ := by
  ext x; rw [euclideanEigenspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, Module.End.mem_eigenspace_iff]

private lemma euclideanEigenspace_eq_bot_iff_notMem (M : Matrix V V ℝ) (θ : ℝ) :
    M.euclideanEigenspace θ = ⊥ ↔ θ ∉ M.charpoly.roots.toFinset := by
  rw [euclideanEigenspace_eq_eigenspace, ← not_ne_iff, ← Module.End.hasEigenvalue_iff,
    Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLpLin,
    Matrix.mem_spectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots M.charpoly_monic.ne_zero,
    Multiset.mem_toFinset]

/-- For Hermitian `M`, `finrank ℝ (M.euclideanEigenspace θ) = M.charpoly.roots.count θ`. -/
theorem finrank_euclideanEigenspace_eq_count_roots {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (θ : ℝ) : Module.finrank ℝ (M.euclideanEigenspace θ) = M.charpoly.roots.count θ := by
  rw [euclideanEigenspace_eq_eigenspace,
    ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).card_filter_eigenvalues_eq
      finrank_euclideanSpace θ, hM.roots_charpoly_eq_eigenvalues₀, Multiset.count_map]
  simp only [Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, Function.id_comp,
    Finset.card_def, Finset.filter_val, id_eq]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- For Hermitian `M`, `M.euclideanEigenspace θ = ⊥` iff `θ` is not a root of `M.charpoly`. -/
theorem euclideanEigenspace_eq_bot_iff {M : Matrix V V ℝ} (hM : M.IsHermitian) (θ : ℝ) :
    M.euclideanEigenspace θ = ⊥ ↔ θ ∉ M.charpoly.roots.toFinset := by
  rw [← Submodule.finrank_eq_zero, finrank_euclideanEigenspace_eq_count_roots hM,
    Multiset.count_eq_zero, Multiset.mem_toFinset]

/-- Distinct Euclidean eigenspaces of a real symmetric matrix are orthogonal. -/
theorem isOrtho_euclideanEigenspace {M : Matrix V V ℝ} (hM : M.IsHermitian) {θ μ : ℝ}
    (hne : θ ≠ μ) : M.euclideanEigenspace θ ⟂ M.euclideanEigenspace μ := by
  rw [euclideanEigenspace_eq_eigenspace, euclideanEigenspace_eq_eigenspace]
  exact fun x hx y hy ↦ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).orthogonalFamily_eigenspaces
    hne.symm ⟨y, hy⟩ ⟨x, hx⟩
end EuclideanEigenspaces

/-! ### 2. Orthogonal Spectral Projections -/

section SpectralProjection
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real orthogonal spectral projection matrix `E_θ` onto `M.euclideanEigenspace θ`. -/
noncomputable def realSpectralProj (M : Matrix V V ℝ) (θ : ℝ) : Matrix V V ℝ :=
  Matrix.toEuclideanLin.symm (M.euclideanEigenspace θ).starProjection.toLinearMap

theorem realSpectralProj_def (M : Matrix V V ℝ) (θ : ℝ) : M.realSpectralProj θ =
    Matrix.toEuclideanLin.symm (M.euclideanEigenspace θ).starProjection.toLinearMap := rfl

@[simp] theorem toEuclideanLin_realSpectralProj (M : Matrix V V ℝ) (θ : ℝ) :
    Matrix.toEuclideanLin (M.realSpectralProj θ) =
      (M.euclideanEigenspace θ).starProjection.toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

theorem toLp_realSpectralProj_mulVec (M : Matrix V V ℝ) (θ : ℝ) (v : V → ℝ) :
    WithLp.toLp 2 (M.realSpectralProj θ *ᵥ v) =
      (M.euclideanEigenspace θ).starProjection (WithLp.toLp 2 v) := by
  simpa only [Matrix.toLpLin_apply, ContinuousLinearMap.coe_coe] using
    LinearMap.congr_fun (M.toEuclideanLin_realSpectralProj θ) (WithLp.toLp 2 v)

theorem realSpectralProj_apply (M : Matrix V V ℝ) (θ : ℝ) (u v : V) : M.realSpectralProj θ u v =
    ((M.euclideanEigenspace θ).starProjection (WithLp.toLp 2 (Pi.single v 1))) u := by
  simpa [Matrix.mulVec_single_one] using
    congrArg (fun x : EuclideanSpace ℝ V ↦ x u) (M.toLp_realSpectralProj_mulVec θ (Pi.single v 1))

/-- Every spectral projection matrix `M.realSpectralProj θ` is Hermitian over `ℝ`. -/
theorem realSpectralProj_isHermitian (M : Matrix V V ℝ) (θ : ℝ) :
    (M.realSpectralProj θ).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, M.toEuclideanLin_realSpectralProj]
  exact (M.euclideanEigenspace θ).starProjection_isSymmetric

/-- Every spectral projection matrix `M.realSpectralProj θ` is symmetric. -/
theorem realSpectralProj_isSymm (M : Matrix V V ℝ) (θ : ℝ) : (M.realSpectralProj θ).IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
    M.realSpectralProj_isHermitian θ

@[simp, grind =] theorem realSpectralProj_transpose (M : Matrix V V ℝ) (θ : ℝ) :
    (M.realSpectralProj θ)ᵀ = M.realSpectralProj θ := M.realSpectralProj_isSymm θ

theorem realSpectralProj_symm_entry (M : Matrix V V ℝ) (θ : ℝ) (u v : V) :
    M.realSpectralProj θ u v = M.realSpectralProj θ v u := by
  simpa using congrArg (fun N : Matrix V V ℝ ↦ N v u) (M.realSpectralProj_transpose θ)

private lemma realSpectralProj_mulVec_dotProduct (M : Matrix V V ℝ) (θ : ℝ) (x y : V → ℝ) :
    (M.realSpectralProj θ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M.realSpectralProj θ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, M.realSpectralProj_transpose,
    dotProduct_comm]

@[simp, grind =] theorem realSpectralProj_mul_self (M : Matrix V V ℝ) (θ : ℝ) :
    M.realSpectralProj θ * M.realSpectralProj θ = M.realSpectralProj θ := by
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  rw [show Matrix.toEuclideanLin (M.realSpectralProj θ * M.realSpectralProj θ) x =
      Matrix.toEuclideanLin (M.realSpectralProj θ)
        (Matrix.toEuclideanLin (M.realSpectralProj θ) x) by
    simp, M.toEuclideanLin_realSpectralProj]
  exact (M.euclideanEigenspace θ).starProjection_eq_self_iff.mpr
    ((M.euclideanEigenspace θ).starProjection_apply_mem x)

/-- Spectral projections of a Hermitian matrix for distinct scalars are mutually orthogonal. -/
theorem realSpectralProj_mul_realSpectralProj_of_ne {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {θ μ : ℝ} (hne : θ ≠ μ) : M.realSpectralProj θ * M.realSpectralProj μ = 0 := by
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  rw [show Matrix.toEuclideanLin (M.realSpectralProj θ * M.realSpectralProj μ) x =
      Matrix.toEuclideanLin (M.realSpectralProj θ)
        (Matrix.toEuclideanLin (M.realSpectralProj μ) x) by
    simp, M.toEuclideanLin_realSpectralProj, M.toEuclideanLin_realSpectralProj, map_zero,
    LinearMap.zero_apply]
  simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun
    (isOrtho_euclideanEigenspace hM hne).starProjection_comp_starProjection x

/-- Product formula for two spectral projections of a Hermitian matrix. -/
theorem realSpectralProj_mul_realSpectralProj {M : Matrix V V ℝ} (hM : M.IsHermitian) (θ μ : ℝ) :
    M.realSpectralProj θ * M.realSpectralProj μ = if θ = μ then M.realSpectralProj θ else 0 := by
  by_cases h : θ = μ <;> simp [h, realSpectralProj_mul_realSpectralProj_of_ne hM]

/-- The image of any vector under `M.realSpectralProj θ` is a `θ`-eigenvector of `M`. -/
theorem realSpectralProj_mulVec_eq_smul (M : Matrix V V ℝ) (θ : ℝ) (v : V → ℝ) :
    M *ᵥ (M.realSpectralProj θ *ᵥ v) = θ • (M.realSpectralProj θ *ᵥ v) := by
  have hmem : WithLp.toLp 2 (M.realSpectralProj θ *ᵥ v) ∈ M.euclideanEigenspace θ := by
    rw [M.toLp_realSpectralProj_mulVec]; exact (M.euclideanEigenspace θ).starProjection_apply_mem _
  simpa using (M.mem_euclideanEigenspace_iff θ _).mp hmem

@[simp, grind =] theorem mul_realSpectralProj (M : Matrix V V ℝ) (θ : ℝ) :
    M * M.realSpectralProj θ = θ • M.realSpectralProj θ := by
  apply Matrix.ext_col; intro v
  rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, M.realSpectralProj_mulVec_eq_smul,
    ← Matrix.smul_mulVec, Matrix.mulVec_single_one]

/-- Right multiplication of `M.realSpectralProj θ` by Hermitian `M` scales it by `θ`. -/
theorem realSpectralProj_mul {M : Matrix V V ℝ} (hM : M.IsHermitian) (θ : ℝ) :
    M.realSpectralProj θ * M = θ • M.realSpectralProj θ := by
  have hMt : Mᵀ = M := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  simpa only [Matrix.transpose_mul, hMt, realSpectralProj_transpose, Matrix.transpose_smul] using
    congrArg Matrix.transpose (M.mul_realSpectralProj θ)

/-- Multiplying `M.realSpectralProj θ` on the left by `M ^ k` scales it by `θ ^ k`. -/
theorem pow_mul_realSpectralProj (M : Matrix V V ℝ) (θ : ℝ) (k : ℕ) :
    M ^ k * M.realSpectralProj θ = θ ^ k • M.realSpectralProj θ := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, M.mul_realSpectralProj, smul_smul,
      mul_comm, pow_succ']

/-- Every `θ`-eigenvector of `M` is fixed by `M.realSpectralProj θ`. -/
theorem realSpectralProj_mulVec_eq_self (M : Matrix V V ℝ) {θ : ℝ} {v : V → ℝ}
    (hv : M *ᵥ v = θ • v) : M.realSpectralProj θ *ᵥ v = v := by
  have h := (M.euclideanEigenspace θ).starProjection_eq_self_iff.mpr
    ((M.mem_euclideanEigenspace_iff θ _).mpr hv)
  rw [← M.toLp_realSpectralProj_mulVec] at h; simpa using congrArg WithLp.ofLp h

theorem realSpectralProj_mulVec_eq_self_iff (M : Matrix V V ℝ) (θ : ℝ) (v : V → ℝ) :
    M.realSpectralProj θ *ᵥ v = v ↔ M *ᵥ v = θ • v :=
  ⟨fun h ↦ by rw [← h, M.realSpectralProj_mulVec_eq_smul], M.realSpectralProj_mulVec_eq_self⟩

/-- The residual `v - M.realSpectralProj θ *ᵥ v` is orthogonal to every `θ`-eigenvector of `M`. -/
theorem dotProduct_sub_realSpectralProj_mulVec (M : Matrix V V ℝ) {θ : ℝ} (v : V → ℝ) {z : V → ℝ}
    (hz : M *ᵥ z = θ • z) : (v - M.realSpectralProj θ *ᵥ v) ⬝ᵥ z = 0 := by
  have h := (M.euclideanEigenspace θ).starProjection_inner_eq_zero (WithLp.toLp 2 v)
    (WithLp.toLp 2 z) ((M.mem_euclideanEigenspace_iff θ _).mpr hz)
  rw [← M.toLp_realSpectralProj_mulVec, ← WithLp.toLp_sub, PiLp.inner_apply] at h
  simpa [dotProduct, mul_comm] using h

/-- Uniqueness of the orthogonal spectral projection onto `M.euclideanEigenspace θ`. -/
theorem realSpectralProj_mulVec_eq_of_eigenvector (M : Matrix V V ℝ) {θ : ℝ} {v w : V → ℝ}
    (hw : M *ᵥ w = θ • w) (horth : ∀ z : V → ℝ, M *ᵥ z = θ • z → (v - w) ⬝ᵥ z = 0) :
    M.realSpectralProj θ *ᵥ v = w := by
  have h := (M.euclideanEigenspace θ).eq_starProjection_of_mem_of_inner_eq_zero
    ((M.mem_euclideanEigenspace_iff θ _).mpr hw) fun z hz ↦ by
      have horth' := horth (⇑z) ((M.mem_euclideanEigenspace_iff θ z).mp hz)
      rw [← WithLp.toLp_sub, PiLp.inner_apply]; simpa [dotProduct, mul_comm] using horth'
  rw [← M.toLp_realSpectralProj_mulVec] at h; simpa using congrArg WithLp.ofLp h

theorem realSpectralProj_eq_zero_iff (M : Matrix V V ℝ) (θ : ℝ) :
    M.realSpectralProj θ = 0 ↔ θ ∉ M.charpoly.roots.toFinset := by
  rw [← M.euclideanEigenspace_eq_bot_iff_notMem θ]
  refine ⟨fun h ↦ ?_, fun h ↦ Matrix.toEuclideanLin.injective
    (by rw [M.toEuclideanLin_realSpectralProj, map_zero, h]; ext x; simp)⟩
  rw [Submodule.eq_bot_iff]; intro x hx
  have hfix := M.realSpectralProj_mulVec_eq_self ((M.mem_euclideanEigenspace_iff θ x).mp hx)
  rw [h, Matrix.zero_mulVec] at hfix; ext u; simpa using congrFun hfix.symm u

/-- Outside `M.charpoly.roots.toFinset`, the spectral projection vanishes identically. -/
theorem realSpectralProj_eq_zero_of_notMem (M : Matrix V V ℝ) {θ : ℝ}
    (hθ : θ ∉ M.charpoly.roots.toFinset) : M.realSpectralProj θ = 0 :=
  (M.realSpectralProj_eq_zero_iff θ).mpr hθ

/-- **Resolution of the identity**: for Hermitian `M`, `∑ θ, M.realSpectralProj θ = 1`. -/
theorem sum_realSpectralProj_eq_one {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    ∑ θ ∈ M.charpoly.roots.toFinset, M.realSpectralProj θ = 1 := by
  apply Matrix.toEuclideanLin.injective; apply hM.eigenvectorBasis.toBasis.ext; intro i
  have hmem : hM.eigenvalues i ∈ M.charpoly.roots.toFinset := by
    rw [Multiset.mem_toFinset, hM.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  have heig := hM.mulVec_eigenvectorBasis i
  have hsum : (∑ θ ∈ M.charpoly.roots.toFinset, M.realSpectralProj θ) *ᵥ ⇑(hM.eigenvectorBasis i) =
      ⇑(hM.eigenvectorBasis i) := by
    rw [Matrix.sum_mulVec, Finset.sum_eq_single (hM.eigenvalues i)
      (fun θ _ hne ↦ by rw [← M.realSpectralProj_mulVec_eq_self heig, Matrix.mulVec_mulVec,
        realSpectralProj_mul_realSpectralProj_of_ne hM hne, Matrix.zero_mulVec])
      (fun hnot ↦ absurd hmem hnot), M.realSpectralProj_mulVec_eq_self heig]
  simpa only [Matrix.toLpLin_apply, Matrix.one_mulVec, OrthonormalBasis.coe_toBasis]
    using congrArg (WithLp.toLp 2) hsum

/-- **Spectral decomposition of powers** for Hermitian `M`. -/
theorem sum_pow_smul_realSpectralProj_eq_pow {M : Matrix V V ℝ} (hM : M.IsHermitian) (k : ℕ) :
    ∑ θ ∈ M.charpoly.roots.toFinset, θ ^ k • M.realSpectralProj θ = M ^ k := by
  calc ∑ θ ∈ M.charpoly.roots.toFinset, θ ^ k • M.realSpectralProj θ
      = ∑ θ ∈ M.charpoly.roots.toFinset, M ^ k * M.realSpectralProj θ :=
        Finset.sum_congr rfl fun θ _ ↦ (M.pow_mul_realSpectralProj θ k).symm
    _ = M ^ k * ∑ θ ∈ M.charpoly.roots.toFinset, M.realSpectralProj θ := (Matrix.mul_sum _ _ _).symm
    _ = M ^ k := by rw [sum_realSpectralProj_eq_one hM, Matrix.mul_one]

/-- **Spectral decomposition** for Hermitian `M`: `∑ θ, θ • M.realSpectralProj θ = M`. -/
theorem sum_smul_realSpectralProj_eq {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    ∑ θ ∈ M.charpoly.roots.toFinset, θ • M.realSpectralProj θ = M := by
  simpa using sum_pow_smul_realSpectralProj_eq_pow hM 1

/-- **Polynomial functional calculus** for Hermitian `M`. -/
theorem aeval_eq_sum_eval_smul_realSpectralProj {M : Matrix V V ℝ} (hM : M.IsHermitian) (p : ℝ[X]) :
    Polynomial.aeval M p = ∑ θ ∈ M.charpoly.roots.toFinset, p.eval θ • M.realSpectralProj θ := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, add_smul, Finset.sum_add_distrib, ihp, ihq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mul_smul, ← Finset.smul_sum, sum_pow_smul_realSpectralProj_eq_pow hM]

/-- Each diagonal entry `(E_θ)_{u, u}` equals `∑ w, (E_θ)_{w, u}^2`. -/
theorem realSpectralProj_diag_eq_sum_sq (M : Matrix V V ℝ) (θ : ℝ) (u : V) :
    M.realSpectralProj θ u u = ∑ w : V, (M.realSpectralProj θ w u) ^ 2 := by
  have hsq := congrArg (fun N : Matrix V V ℝ ↦ N u u) (M.realSpectralProj_mul_self θ)
  rw [Matrix.mul_apply] at hsq; rw [← hsq]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [M.realSpectralProj_symm_entry θ u w, sq]

/-- Each diagonal entry `(E_θ)_{u, u}` equals `(E_θ e_u) ⬝ᵥ (E_θ e_u)`. -/
theorem realSpectralProj_diag_eq_dotProduct (M : Matrix V V ℝ) (θ : ℝ) (u : V) :
    M.realSpectralProj θ u u =
      (M.realSpectralProj θ *ᵥ Pi.single u 1) ⬝ᵥ (M.realSpectralProj θ *ᵥ Pi.single u 1) := by
  rw [M.realSpectralProj_diag_eq_sum_sq, dotProduct]
  exact Finset.sum_congr rfl fun w _ ↦ by simp [sq]

/-- Every diagonal entry of `M.realSpectralProj θ` is nonnegative. -/
theorem realSpectralProj_diag_nonneg (M : Matrix V V ℝ) (θ : ℝ) (u : V) :
    0 ≤ M.realSpectralProj θ u u := by
  rw [M.realSpectralProj_diag_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Every diagonal entry of `M.realSpectralProj θ` is at most `1`. -/
theorem realSpectralProj_diag_le_one (M : Matrix V V ℝ) (θ : ℝ) (u : V) :
    M.realSpectralProj θ u u ≤ 1 := by
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single u 1)
  have hnorm : ‖(M.euclideanEigenspace θ).starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((M.euclideanEigenspace θ).norm_starProjection_apply_le x) 2
  have hproj : ‖(M.euclideanEigenspace θ).starProjection x‖ ^ 2 = M.realSpectralProj θ u u := by
    rw [M.realSpectralProj_diag_eq_dotProduct, ← M.toLp_realSpectralProj_mulVec,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]; rfl
  have hx : ‖x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp only [RCLike.inner_apply,
      conj_trivial, x]
    rw [Finset.sum_eq_single u (fun _ _ hw ↦ by simp [Pi.single_eq_of_ne hw]) (by simp)]; simp
  linarith

theorem realSpectralProj_mulVec_single_eq_zero_iff (M : Matrix V V ℝ) (θ : ℝ) (u : V) :
    M.realSpectralProj θ *ᵥ Pi.single u 1 = 0 ↔ M.realSpectralProj θ u u = 0 := by
  rw [M.realSpectralProj_diag_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h w _ ↦ by have hw := congrFun h w; simp at hw; simp [hw],
    fun h ↦ funext fun w ↦ by simpa using sq_eq_zero_iff.mp (h w (Finset.mem_univ w))⟩

/-- Cauchy–Schwarz inequality for entries of `M.realSpectralProj θ`. -/
theorem realSpectralProj_apply_sq_le (M : Matrix V V ℝ) (θ : ℝ) (u v : V) :
    (M.realSpectralProj θ u v) ^ 2 ≤ M.realSpectralProj θ u u * M.realSpectralProj θ v v := by
  have hmul := congrArg (fun N : Matrix V V ℝ ↦ N u v) (M.realSpectralProj_mul_self θ)
  rw [Matrix.mul_apply] at hmul
  rw [← hmul, M.realSpectralProj_diag_eq_sum_sq θ u, M.realSpectralProj_diag_eq_sum_sq θ v]
  simp_rw [M.realSpectralProj_symm_entry θ u]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun w ↦ M.realSpectralProj θ w u) (fun w ↦ M.realSpectralProj θ w v)

/-- The trace of `M.realSpectralProj θ` equals `Module.finrank ℝ (M.euclideanEigenspace θ)`. -/
theorem trace_realSpectralProj_eq_finrank (M : Matrix V V ℝ) (θ : ℝ) :
    (M.realSpectralProj θ).trace = (Module.finrank ℝ (M.euclideanEigenspace θ) : ℝ) := by
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ V)
      (M.euclideanEigenspace θ).starProjection.toLinearMap =
      (Module.finrank ℝ (M.euclideanEigenspace θ) : ℝ) :=
    LinearMap.IsProj.trace ⟨fun x ↦ (M.euclideanEigenspace θ).starProjection_apply_mem x,
      fun _ hx ↦ (M.euclideanEigenspace θ).starProjection_eq_self_iff.mpr hx⟩
  rwa [← M.toEuclideanLin_realSpectralProj θ, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun V ℝ).toBasis,
    LinearMap.toMatrix_toLin] at htr

/-- For Hermitian `M`, `(M.realSpectralProj θ).trace = M.charpoly.roots.count θ`. -/
theorem trace_realSpectralProj_eq_count_roots {M : Matrix V V ℝ} (hM : M.IsHermitian) (θ : ℝ) :
    (M.realSpectralProj θ).trace = (M.charpoly.roots.count θ : ℝ) := by
  rw [M.trace_realSpectralProj_eq_finrank, finrank_euclideanEigenspace_eq_count_roots hM θ]

/-- Rank-one formula for `M.realSpectralProj θ` when `finrank ℝ (M.euclideanEigenspace θ) = 1`. -/
theorem realSpectralProj_apply_of_finrank_eq_one (M : Matrix V V ℝ) {θ : ℝ} {v : V → ℝ}
    (hfin : Module.finrank ℝ (M.euclideanEigenspace θ) = 1) (hv : v ≠ 0) (heig : M *ᵥ v = θ • v)
    (u w : V) : M.realSpectralProj θ u w = v u * v w / (v ⬝ᵥ v) := by
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h ↦ hv <| funext fun i ↦ by
    simpa [x] using congrArg (fun y : EuclideanSpace ℝ V ↦ y i) h
  have hspan : M.euclideanEigenspace θ = Submodule.span ℝ {x} := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ((M.mem_euclideanEigenspace_iff θ x).mpr heig))
    (by rw [finrank_span_singleton hx_ne, hfin])).symm
  rw [M.realSpectralProj_apply, hspan, Submodule.starProjection_singleton]
  have hinner : inner ℝ x (WithLp.toLp 2 (Pi.single w 1)) = v w := by simp [x, PiLp.inner_apply]
  have hnorm_sq : ‖x‖ ^ 2 = v ⬝ᵥ v := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]; rfl
  simp only [PiLp.smul_apply, smul_eq_mul, hinner, hnorm_sq]
  change v w / (v ⬝ᵥ v) * v u = v u * v w / (v ⬝ᵥ v); ring

/-- Rank-one formula for `M.realSpectralProj θ` at a simple root `θ` of Hermitian `M`. -/
theorem realSpectralProj_apply_of_count_roots_eq_one {M : Matrix V V ℝ} (hM : M.IsHermitian) {θ : ℝ}
    {v : V → ℝ} (hmult : M.charpoly.roots.count θ = 1) (hv : v ≠ 0) (heig : M *ᵥ v = θ • v)
    (u w : V) : M.realSpectralProj θ u w = v u * v w / (v ⬝ᵥ v) := by
  rw [← finrank_euclideanEigenspace_eq_count_roots hM] at hmult
  exact M.realSpectralProj_apply_of_finrank_eq_one hmult hv heig u w

/-- For Hermitian `M`, `M.realSpectralProj μ` annihilates every `θ`-eigenvector when `μ ≠ θ`. -/
theorem realSpectralProj_mulVec_eq_zero_of_ne {M : Matrix V V ℝ} (hM : M.IsHermitian) {θ μ : ℝ}
    {v : V → ℝ} (hv : M *ᵥ v = θ • v) (hne : μ ≠ θ) : M.realSpectralProj μ *ᵥ v = 0 := by
  rw [← M.realSpectralProj_mulVec_eq_self hv, Matrix.mulVec_mulVec,
    realSpectralProj_mul_realSpectralProj_of_ne hM hne, Matrix.zero_mulVec]

/-- Bessel lower bound: for nonzero `θ`-eigenvector `v`, `v u ^ 2 / (v ⬝ᵥ v) ≤ (E_θ)_{u, u}`. -/
theorem sq_div_dotProduct_le_realSpectralProj_diag (M : Matrix V V ℝ) {θ : ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (heig : M *ᵥ v = θ • v) (u : V) :
    v u ^ 2 / (v ⬝ᵥ v) ≤ M.realSpectralProj θ u u := by
  let w := M.realSpectralProj θ *ᵥ Pi.single u 1
  have hdot : v ⬝ᵥ w = v u := by
    rw [dotProduct_comm, M.realSpectralProj_mulVec_dotProduct,
      M.realSpectralProj_mulVec_eq_self heig]
    simp
  have hcs : (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  have hv_pos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
    (fun h ↦ hv (dotProduct_self_eq_zero.mp h.symm))
  rw [hdot, ← M.realSpectralProj_diag_eq_dotProduct] at hcs; exact (div_le_iff₀' hv_pos).mpr hcs
end SpectralProjection

/-! ### 3. Reindexing Conjugation -/

section Reindex
private lemma reindex_mulVec_comp {V W : Type*} [Fintype V] [Fintype W] (M : Matrix V V ℝ)
    (e : V ≃ W) (z : W → ℝ) (x : V) :
    ((M.reindex e e) *ᵥ z) (e x) = (M *ᵥ (fun u ↦ z (e u))) x := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Fintype.sum_equiv e]; intro u; simp

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem mem_euclideanEigenspace_reindex_iff (M : Matrix V V ℝ) (e : V ≃ W) (θ : ℝ)
    (y : EuclideanSpace ℝ W) : y ∈ (M.reindex e e).euclideanEigenspace θ ↔
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm y ∈ M.euclideanEigenspace θ := by
  rw [mem_euclideanEigenspace_iff, mem_euclideanEigenspace_iff]
  refine ⟨fun hy ↦ funext fun x ↦ ?_, fun hx ↦ funext fun w ↦ ?_⟩
  · have h1 := congrFun hy (e x); rw [reindex_mulVec_comp] at h1
    simpa [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'] using h1
  · have h1 := congrFun hx (e.symm w); have h2 := reindex_mulVec_comp M e (⇑y) (e.symm w)
    rw [e.apply_symm_apply] at h2; rw [h2]
    simpa [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'] using h1

/-- Reindexing `M` conjugates `M.euclideanEigenspace θ` by `LinearIsometryEquiv.piLpCongrLeft`. -/
theorem euclideanEigenspace_reindex (M : Matrix V V ℝ) (e : V ≃ W) (θ : ℝ) :
    (M.reindex e e).euclideanEigenspace θ = (M.euclideanEigenspace θ).map
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e :
        EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ W) := by
  let eL := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  ext y; rw [mem_euclideanEigenspace_reindex_iff, Submodule.mem_map]
  refine ⟨fun hy ↦ ⟨eL.symm y, hy, eL.apply_symm_apply y⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩; change eL.symm (eL x) ∈ M.euclideanEigenspace θ; rwa [eL.symm_apply_apply]

theorem realSpectralProj_reindex_apply (M : Matrix V V ℝ) (e : V ≃ W) (θ : ℝ)
    (u v : V) : (M.reindex e e).realSpectralProj θ (e u) (e v) = M.realSpectralProj θ u v := by
  let w : W → ℝ := fun y ↦ M.realSpectralProj θ (e.symm y) v
  have hw_eig : (M.reindex e e) *ᵥ w = θ • w := by
    funext y
    have hcomp : (fun x ↦ w (e x)) = M.realSpectralProj θ *ᵥ Pi.single v 1 :=
      funext fun x ↦ by simp [w]
    have h := reindex_mulVec_comp M e w (e.symm y)
    rw [e.apply_symm_apply, hcomp, M.realSpectralProj_mulVec_eq_smul] at h; simpa [w] using h
  have hw_orth : ∀ z : W → ℝ, (M.reindex e e) *ᵥ z = θ • z →
      (Pi.single (e v) 1 - w) ⬝ᵥ z = 0 := fun z hz ↦ by
    have hz' : M *ᵥ (fun x ↦ z (e x)) = θ • (fun x ↦ z (e x)) :=
      funext fun x ↦ by rw [← reindex_mulVec_comp M e z x, hz]; rfl
    have hdot := M.dotProduct_sub_realSpectralProj_mulVec (Pi.single v 1) hz'
    rw [dotProduct] at hdot ⊢
    rw [← Fintype.sum_equiv e (fun x ↦ ((Pi.single v (1 : ℝ) : V → ℝ) -
        M.realSpectralProj θ *ᵥ Pi.single v 1) x * z (e x))
      (fun y ↦ ((Pi.single (e v) (1 : ℝ) : W → ℝ) - w) y * z y)]
    exacts [hdot, fun x ↦ by simp [w, Pi.single_apply]]
  simpa [w] using
    congrFun ((M.reindex e e).realSpectralProj_mulVec_eq_of_eigenvector hw_eig hw_orth) (e u)

/-- Reindexing `M.realSpectralProj θ` via `submatrix` shifts indices directly. -/
@[simp, grind =] theorem realSpectralProj_submatrix_equiv (M : Matrix V V ℝ) (f : W ≃ V) (θ : ℝ)
    (x y : W) : (M.submatrix f f).realSpectralProj θ x y = M.realSpectralProj θ (f x) (f y) := by
  have h := M.realSpectralProj_reindex_apply f.symm θ (f x) (f y)
  simpa [Matrix.reindex_apply] using h

/-- Reindexing `M.realSpectralProj θ` yields `(M.reindex e e).realSpectralProj θ`. -/
theorem reindex_realSpectralProj (M : Matrix V V ℝ) (e : V ≃ W) (θ : ℝ) :
    (M.realSpectralProj θ).reindex e e = (M.reindex e e).realSpectralProj θ := by
  ext y₁ y₂; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
end Reindex

/-! ### 4. Vertex Eigenvalue Support -/

section EigenvalueSupport
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **vertex eigenvalue support** `σ_u(M)`: roots `θ` of `M.charpoly` with `E_θ e_u ≠ 0`. -/
noncomputable def eigenvalueSupport (M : Matrix V V ℝ) (u : V) : Finset ℝ :=
  (M.charpoly.roots.toFinset).filter (fun θ ↦ M.realSpectralProj θ *ᵥ Pi.single u 1 ≠ 0)

theorem eigenvalueSupport_def (M : Matrix V V ℝ) (u : V) : M.eigenvalueSupport u =
    (M.charpoly.roots.toFinset).filter (fun θ ↦ M.realSpectralProj θ *ᵥ Pi.single u 1 ≠ 0) := rfl

@[simp, grind =] theorem mem_eigenvalueSupport_iff (M : Matrix V V ℝ) (u : V) (θ : ℝ) :
    θ ∈ M.eigenvalueSupport u ↔ M.realSpectralProj θ *ᵥ Pi.single u 1 ≠ 0 := by
  rw [eigenvalueSupport_def, Finset.mem_filter]; refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hnot; exact h (by rw [M.realSpectralProj_eq_zero_of_notMem hnot, Matrix.zero_mulVec])

theorem mem_eigenvalueSupport_iff_realSpectralProj_diag_ne_zero (M : Matrix V V ℝ) (u : V) (θ : ℝ) :
    θ ∈ M.eigenvalueSupport u ↔ M.realSpectralProj θ u u ≠ 0 := by
  rw [M.mem_eigenvalueSupport_iff, not_iff_not, M.realSpectralProj_mulVec_single_eq_zero_iff]

theorem mem_eigenvalueSupport_iff_realSpectralProj_diag_pos (M : Matrix V V ℝ) (u : V) (θ : ℝ) :
    θ ∈ M.eigenvalueSupport u ↔ 0 < M.realSpectralProj θ u u := by
  rw [M.mem_eigenvalueSupport_iff_realSpectralProj_diag_ne_zero]
  exact ⟨fun h ↦ lt_of_le_of_ne (M.realSpectralProj_diag_nonneg θ u) h.symm, ne_of_gt⟩

theorem eigenvalueSupport_subset_roots (M : Matrix V V ℝ) (u : V) :
    M.eigenvalueSupport u ⊆ M.charpoly.roots.toFinset := fun _ hθ ↦ (Finset.mem_filter.mp hθ).1

/-- If `v` is a `θ`-eigenvector of `M` with `v u ≠ 0`, then `θ ∈ M.eigenvalueSupport u`. -/
theorem mem_eigenvalueSupport_of_mulVec (M : Matrix V V ℝ) {θ : ℝ} {v : V → ℝ}
    (hv : M *ᵥ v = θ • v) {u : V} (hvu : v u ≠ 0) : θ ∈ M.eigenvalueSupport u := by
  rw [M.mem_eigenvalueSupport_iff]; intro h0
  have hdot : (M.realSpectralProj θ *ᵥ Pi.single u 1) ⬝ᵥ v = v u := by
    rw [M.realSpectralProj_mulVec_dotProduct, M.realSpectralProj_mulVec_eq_self hv]; simp
  rw [h0, zero_dotProduct] at hdot; exact hvu hdot.symm

/-- For Hermitian `M`, `∑ θ ∈ M.eigenvalueSupport u, M.realSpectralProj θ u u = 1`. -/
theorem sum_realSpectralProj_eigenvalueSupport_diag {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (u : V) : ∑ θ ∈ M.eigenvalueSupport u, M.realSpectralProj θ u u = 1 := by
  have hsum := congrArg (fun N : Matrix V V ℝ ↦ N u u) (sum_realSpectralProj_eq_one hM)
  simp only [Matrix.sum_apply, Matrix.one_apply_eq] at hsum; rw [← hsum]
  exact Finset.sum_subset (M.eigenvalueSupport_subset_roots u) fun θ _ hnot ↦
    not_ne_iff.mp ((M.mem_eigenvalueSupport_iff_realSpectralProj_diag_ne_zero u θ).not.mp hnot)

/-- Every index `u` has nonempty eigenvalue support for a real Hermitian matrix `M`. -/
theorem eigenvalueSupport_nonempty {M : Matrix V V ℝ} (hM : M.IsHermitian) (u : V) :
    (M.eigenvalueSupport u).Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := sum_realSpectralProj_eigenvalueSupport_diag hM u
  rw [h, Finset.sum_empty] at hsum; exact zero_ne_one hsum

/-- Row `u` of `M.realSpectralProj θ` vanishes when `θ ∉ M.eigenvalueSupport u`. -/
theorem realSpectralProj_apply_eq_zero_of_notMem_eigenvalueSupport_left (M : Matrix V V ℝ) {θ : ℝ}
    {u : V} (hθ : θ ∉ M.eigenvalueSupport u) (v : V) : M.realSpectralProj θ u v = 0 := by
  have hdiag : M.realSpectralProj θ u u = 0 :=
    not_ne_iff.mp ((M.mem_eigenvalueSupport_iff_realSpectralProj_diag_ne_zero u θ).not.mp hθ)
  have hle := M.realSpectralProj_apply_sq_le θ u v
  rw [hdiag, zero_mul] at hle; exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))

/-- Column `v` of `M.realSpectralProj θ` vanishes when `θ ∉ M.eigenvalueSupport v`. -/
theorem realSpectralProj_apply_eq_zero_of_notMem_eigenvalueSupport_right (M : Matrix V V ℝ) {θ : ℝ}
    {v : V} (hθ : θ ∉ M.eigenvalueSupport v) (u : V) : M.realSpectralProj θ u v = 0 := by
  rw [M.realSpectralProj_symm_entry θ u v]
  exact M.realSpectralProj_apply_eq_zero_of_notMem_eigenvalueSupport_left hθ u

/-- Summing `E_θ e_u` over `θ ∈ M.eigenvalueSupport u` recovers `e_u` for Hermitian `M`. -/
theorem sum_realSpectralProj_eigenvalueSupport_mulVec_single {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (u : V) :
    ∑ θ ∈ M.eigenvalueSupport u, M.realSpectralProj θ *ᵥ Pi.single u 1 = Pi.single u 1 := by
  trans ∑ θ ∈ M.charpoly.roots.toFinset, M.realSpectralProj θ *ᵥ Pi.single u 1
  · exact Finset.sum_subset (M.eigenvalueSupport_subset_roots u) fun θ _ hnot ↦
      not_ne_iff.mp ((M.mem_eigenvalueSupport_iff u θ).not.mp hnot)
  · rw [← Matrix.sum_mulVec, sum_realSpectralProj_eq_one hM, Matrix.one_mulVec]

/-- Spectral power diagonal formula at `u` for Hermitian `M`. -/
theorem sum_pow_mul_realSpectralProj_eigenvalueSupport_diag {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (u : V) (k : ℕ) :
    ∑ θ ∈ M.eigenvalueSupport u, θ ^ k * M.realSpectralProj θ u u = (M ^ k) u u := by
  have hsum := congrArg (fun N : Matrix V V ℝ ↦ N u u) (sum_pow_smul_realSpectralProj_eq_pow hM k)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hsum; rw [← hsum]
  exact Finset.sum_subset (M.eigenvalueSupport_subset_roots u) fun θ _ hnot ↦ by
    rw [not_ne_iff.mp ((M.mem_eigenvalueSupport_iff_realSpectralProj_diag_ne_zero u θ).not.mp hnot),
      mul_zero]

theorem eigenvalueSupport_reindex_apply {W : Type*} [Fintype W] [DecidableEq W]
    (M : Matrix V V ℝ) (e : V ≃ W) (u : V) :
    (M.reindex e e).eigenvalueSupport (e u) = M.eigenvalueSupport u := by
  ext θ; rw [mem_eigenvalueSupport_iff_realSpectralProj_diag_ne_zero,
    mem_eigenvalueSupport_iff_realSpectralProj_diag_ne_zero, M.realSpectralProj_reindex_apply]

/-- Reindexing `eigenvalueSupport` via `submatrix` shifts the vertex directly. -/
@[simp, grind =] theorem eigenvalueSupport_submatrix_equiv {W : Type*} [Fintype W] [DecidableEq W]
    (M : Matrix V V ℝ) (f : W ≃ V) (x : W) :
    (M.submatrix f f).eigenvalueSupport x = M.eigenvalueSupport (f x) := by
  ext θ; rw [mem_eigenvalueSupport_iff_realSpectralProj_diag_ne_zero,
    mem_eigenvalueSupport_iff_realSpectralProj_diag_ne_zero, M.realSpectralProj_submatrix_equiv]
end EigenvalueSupport

/-! ### 5. Cospectral, Parallel, and Strongly Cospectral Vertices -/

section SpectralRelations
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Indices `u` and `v` are **cospectral** for `M` if `(E_θ)_{u, u} = (E_θ)_{v, v}` for all
`θ`. -/
def AreCospectral (M : Matrix V V ℝ) (u v : V) : Prop :=
  ∀ θ : ℝ, M.realSpectralProj θ u u = M.realSpectralProj θ v v

theorem areCospectral_def (M : Matrix V V ℝ) (u v : V) :
    M.AreCospectral u v ↔ ∀ θ : ℝ, M.realSpectralProj θ u u = M.realSpectralProj θ v v := Iff.rfl

theorem AreCospectral.refl (M : Matrix V V ℝ) (u : V) : M.AreCospectral u u := fun _ ↦ rfl

theorem AreCospectral.symm {M : Matrix V V ℝ} {u v : V} (h : M.AreCospectral u v) :
    M.AreCospectral v u := fun θ ↦ (h θ).symm

theorem AreCospectral.trans {M : Matrix V V ℝ} {u v w : V} (h₁ : M.AreCospectral u v)
    (h₂ : M.AreCospectral v w) : M.AreCospectral u w := fun θ ↦ (h₁ θ).trans (h₂ θ)

theorem AreCospectral.eigenvalueSupport_eq {M : Matrix V V ℝ} {u v : V}
    (h : M.AreCospectral u v) : M.eigenvalueSupport u = M.eigenvalueSupport v := by
  ext θ; rw [M.mem_eigenvalueSupport_iff_realSpectralProj_diag_ne_zero,
    M.mem_eigenvalueSupport_iff_realSpectralProj_diag_ne_zero, h θ]

/-- For Hermitian `M`, cospectral vertices satisfy `(M ^ k) u u = (M ^ k) v v`. -/
theorem AreCospectral.pow_diag_eq {M : Matrix V V ℝ} {u v : V} (h : M.AreCospectral u v)
    (hM : M.IsHermitian) (k : ℕ) : (M ^ k) u u = (M ^ k) v v := by
  rw [← sum_pow_mul_realSpectralProj_eigenvalueSupport_diag hM u k,
    ← sum_pow_mul_realSpectralProj_eigenvalueSupport_diag hM v k, h.eigenvalueSupport_eq]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [h θ]

/-- Indices `u` and `v` are **parallel** for `M` if `E_θ e_u` and `E_θ e_v` are parallel. -/
def AreParallel (M : Matrix V V ℝ) (u v : V) : Prop := ∀ θ : ℝ,
  (∃ c : ℝ, M.realSpectralProj θ *ᵥ Pi.single u 1 = c • (M.realSpectralProj θ *ᵥ Pi.single v 1)) ∧
    (∃ c : ℝ, M.realSpectralProj θ *ᵥ Pi.single v 1 = c • (M.realSpectralProj θ *ᵥ Pi.single u 1))

theorem areParallel_def (M : Matrix V V ℝ) (u v : V) : M.AreParallel u v ↔ ∀ θ : ℝ,
    (∃ c : ℝ, M.realSpectralProj θ *ᵥ Pi.single u 1 = c • (M.realSpectralProj θ *ᵥ Pi.single v 1)) ∧
      (∃ c : ℝ, M.realSpectralProj θ *ᵥ Pi.single v 1 =
        c • (M.realSpectralProj θ *ᵥ Pi.single u 1)) := Iff.rfl

theorem AreParallel.refl (M : Matrix V V ℝ) (u : V) : M.AreParallel u u :=
  fun _ ↦ ⟨⟨1, (one_smul _ _).symm⟩, ⟨1, (one_smul _ _).symm⟩⟩

theorem AreParallel.symm {M : Matrix V V ℝ} {u v : V} (h : M.AreParallel u v) :
    M.AreParallel v u := fun θ ↦ (h θ).symm

theorem AreParallel.trans {M : Matrix V V ℝ} {u v w : V} (h₁ : M.AreParallel u v)
    (h₂ : M.AreParallel v w) : M.AreParallel u w := fun θ ↦ by
  rcases h₁ θ with ⟨⟨c₁, hc₁⟩, ⟨d₁, hd₁⟩⟩; rcases h₂ θ with ⟨⟨c₂, hc₂⟩, ⟨d₂, hd₂⟩⟩
  exact ⟨⟨c₁ * c₂, by rw [hc₁, hc₂, smul_smul]⟩, ⟨d₂ * d₁, by rw [hd₂, hd₁, smul_smul]⟩⟩

theorem AreParallel.eigenvalueSupport_eq {M : Matrix V V ℝ} {u v : V} (h : M.AreParallel u v) :
    M.eigenvalueSupport u = M.eigenvalueSupport v := by
  ext θ; rw [M.mem_eigenvalueSupport_iff, M.mem_eigenvalueSupport_iff]
  rcases h θ with ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
  exact ⟨fun hu hv ↦ hu (by rw [hc₁, hv, smul_zero]), fun hv hu ↦ hv (by rw [hc₂, hu, smul_zero])⟩

theorem areParallel_iff_forall_mem_roots (M : Matrix V V ℝ) (u v : V) :
    M.AreParallel u v ↔ ∀ θ ∈ M.charpoly.roots.toFinset,
      (∃ c : ℝ,
          M.realSpectralProj θ *ᵥ Pi.single u 1 = c • (M.realSpectralProj θ *ᵥ Pi.single v 1)) ∧
        (∃ c : ℝ, M.realSpectralProj θ *ᵥ Pi.single v 1 =
          c • (M.realSpectralProj θ *ᵥ Pi.single u 1)) := by
  refine ⟨fun h θ _ ↦ h θ, fun h θ ↦ ?_⟩
  by_cases hθ : θ ∈ M.charpoly.roots.toFinset
  · exact h θ hθ
  · rw [M.realSpectralProj_eq_zero_of_notMem hθ, Matrix.zero_mulVec, Matrix.zero_mulVec]
    exact ⟨⟨0, (smul_zero _).symm⟩, ⟨0, (smul_zero _).symm⟩⟩

/-- Indices `u` and `v` are **strongly cospectral** for `M` if `E_θ e_u = ± E_θ e_v` for all
`θ`. -/
def AreStronglyCospectral (M : Matrix V V ℝ) (u v : V) : Prop := ∀ θ : ℝ,
  M.realSpectralProj θ *ᵥ Pi.single u 1 = M.realSpectralProj θ *ᵥ Pi.single v 1 ∨
    M.realSpectralProj θ *ᵥ Pi.single u 1 = -(M.realSpectralProj θ *ᵥ Pi.single v 1)

theorem areStronglyCospectral_def (M : Matrix V V ℝ) (u v : V) : M.AreStronglyCospectral u v ↔
    ∀ θ : ℝ, M.realSpectralProj θ *ᵥ Pi.single u 1 = M.realSpectralProj θ *ᵥ Pi.single v 1 ∨
      M.realSpectralProj θ *ᵥ Pi.single u 1 = -(M.realSpectralProj θ *ᵥ Pi.single v 1) := Iff.rfl

theorem AreStronglyCospectral.refl (M : Matrix V V ℝ) (u : V) :
    M.AreStronglyCospectral u u := fun _ ↦ Or.inl rfl

theorem AreStronglyCospectral.symm {M : Matrix V V ℝ} {u v : V}
    (h : M.AreStronglyCospectral u v) : M.AreStronglyCospectral v u :=
  fun θ ↦ (h θ).imp Eq.symm fun h2 ↦ neg_eq_iff_eq_neg.mp h2.symm

theorem AreStronglyCospectral.trans {M : Matrix V V ℝ} {u v w : V}
    (h₁ : M.AreStronglyCospectral u v) (h₂ : M.AreStronglyCospectral v w) :
    M.AreStronglyCospectral u w := fun θ ↦ by
  rcases h₁ θ with hu | hu <;> rcases h₂ θ with hv | hv <;>
    [exact Or.inl (hu.trans hv); exact Or.inr (hu.trans hv);
     exact Or.inr (hu.trans (congrArg Neg.neg hv)); exact Or.inl (hu.trans (by rw [hv, neg_neg]))]

/-- Strongly cospectral vertices are cospectral. -/
theorem AreStronglyCospectral.areCospectral {M : Matrix V V ℝ} {u v : V}
    (h : M.AreStronglyCospectral u v) : M.AreCospectral u v := fun θ ↦ by
  rw [M.realSpectralProj_diag_eq_dotProduct θ u, M.realSpectralProj_diag_eq_dotProduct θ v]
  rcases h θ with h1 | h2
  · rw [h1]
  · rw [h2, neg_dotProduct, dotProduct_neg, neg_neg]

/-- Strongly cospectral vertices are parallel. -/
theorem AreStronglyCospectral.areParallel {M : Matrix V V ℝ} {u v : V}
    (h : M.AreStronglyCospectral u v) : M.AreParallel u v := fun θ ↦ by
  rcases h θ with h1 | h2
  · exact ⟨⟨1, by rw [one_smul, h1]⟩, ⟨1, by rw [one_smul, h1]⟩⟩
  · exact ⟨⟨-1, by rw [neg_one_smul, h2]⟩, ⟨-1, by rw [neg_one_smul, h2, neg_neg]⟩⟩

/-- Strong cospectrality is equivalent to being both cospectral and parallel. -/
theorem areStronglyCospectral_iff_areCospectral_and_areParallel (M : Matrix V V ℝ) (u v : V) :
    M.AreStronglyCospectral u v ↔ M.AreCospectral u v ∧ M.AreParallel u v := by
  refine ⟨fun h ↦ ⟨h.areCospectral, h.areParallel⟩, fun ⟨hcos, hpar⟩ θ ↦ ?_⟩
  rcases hpar θ with ⟨⟨c, hc⟩, _⟩
  have hnorm : (M.realSpectralProj θ *ᵥ Pi.single u 1) ⬝ᵥ (M.realSpectralProj θ *ᵥ Pi.single u 1) =
      (M.realSpectralProj θ *ᵥ Pi.single v 1) ⬝ᵥ (M.realSpectralProj θ *ᵥ Pi.single v 1) := by
    rw [← M.realSpectralProj_diag_eq_dotProduct, ← M.realSpectralProj_diag_eq_dotProduct, hcos θ]
  by_cases hv : M.realSpectralProj θ *ᵥ Pi.single v 1 = 0
  · left; rw [hc, hv, smul_zero]
  · have hdot_ne : (M.realSpectralProj θ *ᵥ Pi.single v 1) ⬝ᵥ
        (M.realSpectralProj θ *ᵥ Pi.single v 1) ≠ 0 := by
      rwa [ne_eq, ← M.realSpectralProj_diag_eq_dotProduct,
        ← M.realSpectralProj_mulVec_single_eq_zero_iff]
    rw [hc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at hnorm
    rcases sq_eq_one_iff.mp (mul_right_cancel₀ hdot_ne (by simpa using hnorm)) with rfl | rfl <;>
      [left; right] <;> simpa using hc

theorem areStronglyCospectral_iff_forall_mem_roots (M : Matrix V V ℝ) (u v : V) :
    M.AreStronglyCospectral u v ↔ ∀ θ ∈ M.charpoly.roots.toFinset,
      M.realSpectralProj θ *ᵥ Pi.single u 1 = M.realSpectralProj θ *ᵥ Pi.single v 1 ∨
        M.realSpectralProj θ *ᵥ Pi.single u 1 = -(M.realSpectralProj θ *ᵥ Pi.single v 1) := by
  refine ⟨fun h θ _ ↦ h θ, fun h θ ↦ ?_⟩
  by_cases hθ : θ ∈ M.charpoly.roots.toFinset
  · exact h θ hθ
  · left; rw [M.realSpectralProj_eq_zero_of_notMem hθ, Matrix.zero_mulVec, Matrix.zero_mulVec]

theorem AreStronglyCospectral.realSpectralProj_diag_eq {M : Matrix V V ℝ} {u v : V}
    (h : M.AreStronglyCospectral u v) (θ : ℝ) :
    M.realSpectralProj θ u u = M.realSpectralProj θ v v := h.areCospectral θ

theorem AreStronglyCospectral.eigenvalueSupport_eq {M : Matrix V V ℝ} {u v : V}
    (h : M.AreStronglyCospectral u v) : M.eigenvalueSupport u = M.eigenvalueSupport v :=
  h.areCospectral.eigenvalueSupport_eq

theorem AreStronglyCospectral.pow_diag_eq {M : Matrix V V ℝ} {u v : V}
    (h : M.AreStronglyCospectral u v) (hM : M.IsHermitian) (k : ℕ) :
    (M ^ k) u u = (M ^ k) v v := h.areCospectral.pow_diag_eq hM k

/-- Positive eigenvalue support `σ_{u,v}^+(M)`: `θ ∈ σ_u(M)` with `E_θ e_u = E_θ e_v`. -/
noncomputable def posEigenvalueSupport (M : Matrix V V ℝ) (u v : V) : Finset ℝ :=
  (M.eigenvalueSupport u).filter
    (fun θ ↦ M.realSpectralProj θ *ᵥ Pi.single u 1 = M.realSpectralProj θ *ᵥ Pi.single v 1)

theorem posEigenvalueSupport_def (M : Matrix V V ℝ) (u v : V) :
    M.posEigenvalueSupport u v = (M.eigenvalueSupport u).filter
      (fun θ ↦ M.realSpectralProj θ *ᵥ Pi.single u 1 = M.realSpectralProj θ *ᵥ Pi.single v 1) := rfl

theorem mem_posEigenvalueSupport_iff (M : Matrix V V ℝ) (u v : V) (θ : ℝ) :
    θ ∈ M.posEigenvalueSupport u v ↔ θ ∈ M.eigenvalueSupport u ∧
      M.realSpectralProj θ *ᵥ Pi.single u 1 = M.realSpectralProj θ *ᵥ Pi.single v 1 := by
  rw [posEigenvalueSupport_def, Finset.mem_filter]

/-- Negative eigenvalue support `σ_{u,v}^-(M)`: `θ ∈ σ_u(M)` with `E_θ e_u = - E_θ e_v`. -/
noncomputable def negEigenvalueSupport (M : Matrix V V ℝ) (u v : V) : Finset ℝ :=
  (M.eigenvalueSupport u).filter
    (fun θ ↦ M.realSpectralProj θ *ᵥ Pi.single u 1 = -(M.realSpectralProj θ *ᵥ Pi.single v 1))

theorem negEigenvalueSupport_def (M : Matrix V V ℝ) (u v : V) :
    M.negEigenvalueSupport u v = (M.eigenvalueSupport u).filter (fun θ ↦
      M.realSpectralProj θ *ᵥ Pi.single u 1 = -(M.realSpectralProj θ *ᵥ Pi.single v 1)) := rfl

theorem mem_negEigenvalueSupport_iff (M : Matrix V V ℝ) (u v : V) (θ : ℝ) :
    θ ∈ M.negEigenvalueSupport u v ↔ θ ∈ M.eigenvalueSupport u ∧
      M.realSpectralProj θ *ᵥ Pi.single u 1 = -(M.realSpectralProj θ *ᵥ Pi.single v 1) := by
  rw [negEigenvalueSupport_def, Finset.mem_filter]

/-- `M.posEigenvalueSupport u v` and `M.negEigenvalueSupport u v` are disjoint. -/
theorem disjoint_posEigenvalueSupport_negEigenvalueSupport (M : Matrix V V ℝ) (u v : V) :
    Disjoint (M.posEigenvalueSupport u v) (M.negEigenvalueSupport u v) := by
  rw [Finset.disjoint_left]; intro θ hp hn
  rw [mem_posEigenvalueSupport_iff] at hp; rw [mem_negEigenvalueSupport_iff] at hn
  have h2 : (2 : ℝ) • (M.realSpectralProj θ *ᵥ Pi.single v 1) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hp.2.symm.trans hn.2)
  exact (M.mem_eigenvalueSupport_iff u θ).mp hp.1
    (hp.2.trans ((smul_eq_zero.mp h2).resolve_left two_ne_zero))

/-- For strongly cospectral `u` and `v`, `σ_{u,v}^+ ∪ σ_{u,v}^- = σ_u`. -/
theorem posEigenvalueSupport_union_negEigenvalueSupport {M : Matrix V V ℝ} {u v : V}
    (h : M.AreStronglyCospectral u v) :
    M.posEigenvalueSupport u v ∪ M.negEigenvalueSupport u v = M.eigenvalueSupport u := by
  ext θ; rw [Finset.mem_union, mem_posEigenvalueSupport_iff, mem_negEigenvalueSupport_iff]
  refine ⟨fun hθ ↦ hθ.elim And.left And.left, fun hθ ↦ ?_⟩
  rcases h θ with hp | hn <;> [exact Or.inl ⟨hθ, hp⟩; exact Or.inr ⟨hθ, hn⟩]

/-- For strongly cospectral `u` and `v`, `σ_{u,v}^+ = σ_u \ σ_{u,v}^-`. -/
theorem AreStronglyCospectral.posEigenvalueSupport_eq_sdiff {M : Matrix V V ℝ} {u v : V}
    (h : M.AreStronglyCospectral u v) :
    M.posEigenvalueSupport u v = M.eigenvalueSupport u \ M.negEigenvalueSupport u v := by
  rw [← posEigenvalueSupport_union_negEigenvalueSupport h]
  exact (Finset.union_sdiff_cancel_right
    (M.disjoint_posEigenvalueSupport_negEigenvalueSupport u v)).symm

/-- Symmetry of `posEigenvalueSupport` under strong cospectrality. -/
theorem posEigenvalueSupport_comm {M : Matrix V V ℝ} {u v : V} (h : M.AreStronglyCospectral u v) :
    M.posEigenvalueSupport u v = M.posEigenvalueSupport v u := by
  ext θ; rw [mem_posEigenvalueSupport_iff, mem_posEigenvalueSupport_iff, h.eigenvalueSupport_eq,
    eq_comm]

/-- Symmetry of `negEigenvalueSupport` under strong cospectrality. -/
theorem negEigenvalueSupport_comm {M : Matrix V V ℝ} {u v : V} (h : M.AreStronglyCospectral u v) :
    M.negEigenvalueSupport u v = M.negEigenvalueSupport v u := by
  ext θ; rw [mem_negEigenvalueSupport_iff, mem_negEigenvalueSupport_iff, h.eigenvalueSupport_eq,
    eq_comm, neg_eq_iff_eq_neg]

private lemma realSpectralProj_single_dotProduct (M : Matrix V V ℝ) (θ : ℝ) (u v : V) :
    (M.realSpectralProj θ *ᵥ Pi.single u 1) ⬝ᵥ (M.realSpectralProj θ *ᵥ Pi.single v 1) =
      M.realSpectralProj θ u v := by
  rw [M.realSpectralProj_mulVec_dotProduct, Matrix.mulVec_mulVec, M.realSpectralProj_mul_self,
    Matrix.mulVec_single_one]; simp

theorem realSpectralProj_mulVec_single_eq_iff_apply_eq {M : Matrix V V ℝ} {u v : V}
    (h : M.AreCospectral u v) (θ : ℝ) :
    M.realSpectralProj θ *ᵥ Pi.single u 1 = M.realSpectralProj θ *ᵥ Pi.single v 1 ↔
      M.realSpectralProj θ u v = M.realSpectralProj θ u u := by
  refine ⟨fun heq ↦ by simpa [M.realSpectralProj_symm_entry θ u v] using (congrFun heq u).symm,
    fun heq ↦ ?_⟩
  rw [← sub_eq_zero]; refine dotProduct_self_eq_zero.mp ?_
  simp only [sub_dotProduct, dotProduct_sub, ← M.realSpectralProj_diag_eq_dotProduct,
    M.realSpectralProj_single_dotProduct, M.realSpectralProj_symm_entry θ v u, heq, h θ]; ring

theorem realSpectralProj_mulVec_single_eq_neg_iff_apply_eq_neg {M : Matrix V V ℝ} {u v : V}
    (h : M.AreCospectral u v) (θ : ℝ) :
    M.realSpectralProj θ *ᵥ Pi.single u 1 = -(M.realSpectralProj θ *ᵥ Pi.single v 1) ↔
      M.realSpectralProj θ u v = -M.realSpectralProj θ u u := by
  constructor
  · intro heq; have hval := congrFun heq u
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.neg_apply] at hval
    linarith [M.realSpectralProj_symm_entry θ u v]
  · intro heq; rw [← add_eq_zero_iff_eq_neg]; refine dotProduct_self_eq_zero.mp ?_
    simp only [add_dotProduct, dotProduct_add, ← M.realSpectralProj_diag_eq_dotProduct,
      M.realSpectralProj_single_dotProduct, M.realSpectralProj_symm_entry θ v u, heq, h θ]; ring

theorem mem_posEigenvalueSupport_iff_realSpectralProj_apply_eq {M : Matrix V V ℝ} {u v : V}
    (h : M.AreStronglyCospectral u v) (θ : ℝ) : θ ∈ M.posEigenvalueSupport u v ↔
      θ ∈ M.eigenvalueSupport u ∧ M.realSpectralProj θ u v = M.realSpectralProj θ u u := by
  rw [mem_posEigenvalueSupport_iff,
    M.realSpectralProj_mulVec_single_eq_iff_apply_eq h.areCospectral θ]

theorem mem_negEigenvalueSupport_iff_realSpectralProj_apply_eq_neg {M : Matrix V V ℝ} {u v : V}
    (h : M.AreStronglyCospectral u v) (θ : ℝ) : θ ∈ M.negEigenvalueSupport u v ↔
      θ ∈ M.eigenvalueSupport u ∧ M.realSpectralProj θ u v = -M.realSpectralProj θ u u := by
  rw [mem_negEigenvalueSupport_iff,
    M.realSpectralProj_mulVec_single_eq_neg_iff_apply_eq_neg h.areCospectral θ]

/-- Twin projection lemma (other eigenvalues): for Hermitian `M`, if `e_u - e_v` is a
`θ`-eigenvector and `μ ≠ θ`, then `E_μ e_u = E_μ e_v`. -/
theorem realSpectralProj_mulVec_single_eq_of_sub_single_eigenvector {M : Matrix V V ℝ}
    (hM : M.IsHermitian) {u v : V} {θ μ : ℝ}
    (heig : M *ᵥ (Pi.single u 1 - Pi.single v 1) = θ • (Pi.single u 1 - Pi.single v 1))
    (hne : μ ≠ θ) :
    M.realSpectralProj μ *ᵥ Pi.single u 1 = M.realSpectralProj μ *ᵥ Pi.single v 1 := by
  have h0 := realSpectralProj_mulVec_eq_zero_of_ne hM heig hne
  rwa [Matrix.mulVec_sub, sub_eq_zero] at h0

/-- Twin projection lemma (positive support): for Hermitian `M`, if `e_u - e_v` is a
`θ`-eigenvector and `μ ∈ M.eigenvalueSupport u` with `μ ≠ θ`, then
`μ ∈ M.posEigenvalueSupport u v`. -/
theorem mem_posEigenvalueSupport_of_sub_single_eigenvector {M : Matrix V V ℝ}
    (hM : M.IsHermitian) {u v : V} {θ μ : ℝ}
    (heig : M *ᵥ (Pi.single u 1 - Pi.single v 1) = θ • (Pi.single u 1 - Pi.single v 1))
    (hne : μ ≠ θ) (hμ : μ ∈ M.eigenvalueSupport u) : μ ∈ M.posEigenvalueSupport u v :=
  (M.mem_posEigenvalueSupport_iff u v μ).mpr
    ⟨hμ, realSpectralProj_mulVec_single_eq_of_sub_single_eigenvector hM heig hne⟩

/-- Twin projection lemma (at `θ`): if `e_u - e_v` is a `θ`-eigenvector and every `w` in the
`θ`-eigenspace with `w u = w v` satisfies `w u = 0`, then `E_θ e_u = - E_θ e_v`. -/
theorem realSpectralProj_mulVec_single_eq_neg_of_sub_single_eigenvector (M : Matrix V V ℝ) {u v : V}
    {θ : ℝ} (heig : M *ᵥ (Pi.single u 1 - Pi.single v 1) = θ • (Pi.single u 1 - Pi.single v 1))
    (huniq : ∀ w : EuclideanSpace ℝ V, w ∈ M.euclideanEigenspace θ → w u = w v → w u = 0) :
    M.realSpectralProj θ *ᵥ Pi.single u 1 = -(M.realSpectralProj θ *ᵥ Pi.single v 1) := by
  let s : V → ℝ := Pi.single u 1 + Pi.single v 1
  let d : V → ℝ := Pi.single u 1 - Pi.single v 1
  let z : V → ℝ := M.realSpectralProj θ *ᵥ s
  have hz_mem : WithLp.toLp 2 z ∈ M.euclideanEigenspace θ := by
    rw [M.toLp_realSpectralProj_mulVec]; exact (M.euclideanEigenspace θ).starProjection_apply_mem _
  have hz_dot : z ⬝ᵥ d = 0 := by
    rw [M.realSpectralProj_mulVec_dotProduct, M.realSpectralProj_mulVec_eq_self heig]
    by_cases huv : u = v <;> simp [s, dotProduct_sub, huv]
  have hzu_eq : z u = z v := by linarith [show z ⬝ᵥ d = z u - z v by simp [d, dotProduct_sub]]
  have hzu0 : z u = 0 := huniq (WithLp.toLp 2 z) hz_mem hzu_eq
  have hz_norm : z ⬝ᵥ z = 0 := calc
    z ⬝ᵥ z = s ⬝ᵥ (M.realSpectralProj θ *ᵥ (M.realSpectralProj θ *ᵥ s)) :=
        M.realSpectralProj_mulVec_dotProduct θ s z
    _ = s ⬝ᵥ z := by rw [Matrix.mulVec_mulVec, M.realSpectralProj_mul_self]
    _ = z u + z v := by simp [s, add_dotProduct]
    _ = 0 := by rw [← hzu_eq, hzu0, add_zero]
  exact eq_neg_of_add_eq_zero_left
    (by simpa [z, s, Matrix.mulVec_add] using dotProduct_self_eq_zero.mp hz_norm)

/-- Twin criterion for strong cospectrality. -/
theorem areStronglyCospectral_of_sub_single_eigenvector {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u v : V} {θ : ℝ}
    (heig : M *ᵥ (Pi.single u 1 - Pi.single v 1) = θ • (Pi.single u 1 - Pi.single v 1))
    (huniq : ∀ w : EuclideanSpace ℝ V, w ∈ M.euclideanEigenspace θ → w u = w v → w u = 0) :
    M.AreStronglyCospectral u v := fun μ ↦ by
  by_cases hμ : μ = θ
  · subst hμ
    exact Or.inr (M.realSpectralProj_mulVec_single_eq_neg_of_sub_single_eigenvector heig huniq)
  · exact Or.inl (realSpectralProj_mulVec_single_eq_of_sub_single_eigenvector hM heig hμ)

private lemma realSpectralProj_mulVec_single_eq_neg_of_stronglyCospectral {M : Matrix V V ℝ}
    {u v : V} (h : M.AreStronglyCospectral u v) (hne : u ≠ v) {θ : ℝ}
    (heig : M *ᵥ (Pi.single u 1 - Pi.single v 1) = θ • (Pi.single u 1 - Pi.single v 1)) :
    M.realSpectralProj θ *ᵥ Pi.single u 1 = -(M.realSpectralProj θ *ᵥ Pi.single v 1) := by
  have hfix := M.realSpectralProj_mulVec_eq_self heig; rw [Matrix.mulVec_sub] at hfix
  rcases h θ with hp | hn
  · rw [hp, sub_self] at hfix; have h0 := congrFun hfix u; simp [hne] at h0
  · exact hn

/-- Converse of the twin projection lemma (eigenvector vanishing). -/
theorem AreStronglyCospectral.eq_zero_of_mem_euclideanEigenspace_of_sub_single
    {M : Matrix V V ℝ} {u v : V} (h : M.AreStronglyCospectral u v) (hne : u ≠ v) {θ : ℝ}
    (heig : M *ᵥ (Pi.single u 1 - Pi.single v 1) = θ • (Pi.single u 1 - Pi.single v 1))
    {w : EuclideanSpace ℝ V} (hw : w ∈ M.euclideanEigenspace θ) (huv : w u = w v) :
    w u = 0 ∧ w v = 0 := by
  have hneg := realSpectralProj_mulVec_single_eq_neg_of_stronglyCospectral h hne heig
  have hw_eig : M *ᵥ ⇑w = θ • ⇑w := (M.mem_euclideanEigenspace_iff θ w).mp hw
  have hwu : w u = (M.realSpectralProj θ *ᵥ Pi.single u 1) ⬝ᵥ ⇑w := by
    rw [M.realSpectralProj_mulVec_dotProduct, M.realSpectralProj_mulVec_eq_self hw_eig]; simp
  have hwv : w v = (M.realSpectralProj θ *ᵥ Pi.single v 1) ⬝ᵥ ⇑w := by
    rw [M.realSpectralProj_mulVec_dotProduct, M.realSpectralProj_mulVec_eq_self hw_eig]; simp
  have hwu0 : w u = 0 := by linarith [show w u = -w v by rw [hwu, hwv, hneg, neg_dotProduct]]
  exact ⟨hwu0, huv.symm.trans hwu0⟩

/-- Converse of the twin projection lemma (spectral projection entry). -/
theorem AreStronglyCospectral.realSpectralProj_apply_eq_neg_of_sub_single {M : Matrix V V ℝ}
    {u v : V} (h : M.AreStronglyCospectral u v) (hne : u ≠ v) {θ : ℝ}
    (heig : M *ᵥ (Pi.single u 1 - Pi.single v 1) = θ • (Pi.single u 1 - Pi.single v 1)) :
    M.realSpectralProj θ u v = -M.realSpectralProj θ u u :=
  (M.realSpectralProj_mulVec_single_eq_neg_iff_apply_eq_neg h.areCospectral θ).mp
    (realSpectralProj_mulVec_single_eq_neg_of_stronglyCospectral h hne heig)

/-- Converse of the twin projection lemma (negative eigenvalue support). -/
theorem AreStronglyCospectral.negEigenvalueSupport_eq_of_sub_single {M : Matrix V V ℝ}
    (hM : M.IsHermitian) {u v : V} (h : M.AreStronglyCospectral u v) (hne : u ≠ v) {θ : ℝ}
    (heig : M *ᵥ (Pi.single u 1 - Pi.single v 1) = θ • (Pi.single u 1 - Pi.single v 1)) :
    M.negEigenvalueSupport u v = {θ} := by
  have hθ_neg := realSpectralProj_mulVec_single_eq_neg_of_stronglyCospectral h hne heig
  have hθ_mem : θ ∈ M.eigenvalueSupport u := by
    rw [M.mem_eigenvalueSupport_iff]; intro hu0
    have hv0 : M.realSpectralProj θ *ᵥ Pi.single v 1 = 0 := neg_eq_zero.mp (hu0 ▸ hθ_neg).symm
    have hfix := M.realSpectralProj_mulVec_eq_self heig
    rw [Matrix.mulVec_sub, hu0, hv0, sub_self] at hfix; have h0 := congrFun hfix u; simp [hne] at h0
  ext μ; rw [mem_negEigenvalueSupport_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hμ_supp, hμ_neg⟩ ↦ ?_, fun hμ ↦ hμ ▸ ⟨hθ_mem, hθ_neg⟩⟩
  by_contra hμ_ne
  have hμ_pos := realSpectralProj_mulVec_single_eq_of_sub_single_eigenvector hM heig hμ_ne
  have h2 : (2 : ℝ) • (M.realSpectralProj μ *ᵥ Pi.single v 1) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hμ_pos.symm.trans hμ_neg)
  exact (M.mem_eigenvalueSupport_iff u μ).mp hμ_supp
    (hμ_pos.trans ((smul_eq_zero.mp h2).resolve_left two_ne_zero))
end SpectralRelations

/-! ### 6. Concrete `[Nontrivial]` Witnesses on `Fin 2` and `Fin 3` -/

section ConcreteWitnesses
private lemma eigenvalueSupport_eq_of_one_le_sum {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {u : V} {S : Finset ℝ}
    (hsub : S ⊆ M.eigenvalueSupport u) (hsum : 1 ≤ ∑ θ ∈ S, M.realSpectralProj θ u u) :
    M.eigenvalueSupport u = S := by
  refine Finset.Subset.antisymm (fun μ hμ ↦ ?_) hsub; by_contra hnot
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hμ hsub)
    fun θ _ _ ↦ M.realSpectralProj_diag_nonneg θ u
  rw [Finset.sum_insert hnot] at hle
  linarith [(M.mem_eigenvalueSupport_iff_realSpectralProj_diag_pos u μ).mp hμ,
    sum_realSpectralProj_eigenvalueSupport_diag hM u]

/-- Symmetric weighted adjacency matrix on `Fin 2` with loop weight `ω` and edge weight `η`. -/
def weightedK2 (ω η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then ω else η

/-- `weightedK2 ω η` is Hermitian (symmetric over `ℝ`). -/
theorem weightedK2_isHermitian (ω η : ℝ) : (weightedK2 ω η).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [weightedK2]

private lemma weightedK2_mulVec_ones (ω η : ℝ) :
    weightedK2 ω η *ᵥ (fun _ : Fin 2 ↦ 1) = (ω + η) • (fun _ : Fin 2 ↦ 1) := by
  funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, weightedK2, add_comm]

private lemma weightedK2_mulVec_sub_single (ω η : ℝ) :
    weightedK2 ω η *ᵥ (Pi.single 0 1 - Pi.single 1 1) =
      (ω - η) • (Pi.single 0 1 - Pi.single 1 1) := by
  funext i; fin_cases i <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, weightedK2, Matrix.of_apply,
        Pi.sub_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]; norm_num; ring

/-- Positive witness on `Fin 2`: `0` and `1` are strongly cospectral in `weightedK2 ω η`
(`η ≠ 0`). -/
theorem areStronglyCospectral_weightedK2 (ω : ℝ) {η : ℝ} (hη : η ≠ 0) :
    (weightedK2 ω η).AreStronglyCospectral 0 1 := by
  refine areStronglyCospectral_of_sub_single_eigenvector (weightedK2_isHermitian ω η)
    (weightedK2_mulVec_sub_single ω η) fun w hw h01 ↦ ?_
  have heq := congrFun ((mem_euclideanEigenspace_iff _ _ _).mp hw) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, weightedK2, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul] at heq; norm_num at heq; rw [← h01] at heq
  exact (mul_eq_zero.mp (by linarith : 2 * η * w 0 = 0)).resolve_left (mul_ne_zero two_ne_zero hη)

/-- Negative eigenvalue support of `weightedK2 ω η` (`η ≠ 0`) between `0` and `1` is `{ω - η}`. -/
theorem negEigenvalueSupport_weightedK2 (ω : ℝ) {η : ℝ} (hη : η ≠ 0) :
    (weightedK2 ω η).negEigenvalueSupport 0 1 = {ω - η} :=
  (areStronglyCospectral_weightedK2 ω hη).negEigenvalueSupport_eq_of_sub_single
    (weightedK2_isHermitian ω η) (by decide) (weightedK2_mulVec_sub_single ω η)

/-- Positive eigenvalue support of `weightedK2 ω η` (`η ≠ 0`) between `0` and `1` is `{ω + η}`. -/
theorem posEigenvalueSupport_weightedK2 (ω : ℝ) {η : ℝ} (hη : η ≠ 0) :
    (weightedK2 ω η).posEigenvalueSupport 0 1 = {ω + η} := by
  have hne : ω + η ≠ ω - η := fun h ↦ hη (by linarith)
  have hsupp : (weightedK2 ω η).eigenvalueSupport 0 = {ω + η, ω - η} := by
    refine eigenvalueSupport_eq_of_one_le_sum (weightedK2_isHermitian ω η) ?_ ?_
    · intro θ hθ; simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl
      · exact (weightedK2 ω η).mem_eigenvalueSupport_of_mulVec (weightedK2_mulVec_ones ω η)
          one_ne_zero
      · exact (weightedK2 ω η).mem_eigenvalueSupport_of_mulVec (weightedK2_mulVec_sub_single ω η)
          (by simp)
    · have h1 := (weightedK2 ω η).sq_div_dotProduct_le_realSpectralProj_diag
        (fun h ↦ one_ne_zero (congrFun h 0)) (weightedK2_mulVec_ones ω η) 0
      have h2 := (weightedK2 ω η).sq_div_dotProduct_le_realSpectralProj_diag
        (fun h ↦ by simpa using congrFun h 0) (weightedK2_mulVec_sub_single ω η) 0
      norm_num [dotProduct, Fin.sum_univ_two] at h1 h2; rw [Finset.sum_pair hne]; linarith
  rw [(areStronglyCospectral_weightedK2 ω hη).posEigenvalueSupport_eq_sdiff, hsupp,
    negEigenvalueSupport_weightedK2 ω hη]
  ext θ; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, fun h ↦ ⟨Or.inl h, h ▸ hne⟩⟩

private lemma pathGraph_three_isHermitian : ((SimpleGraph.pathGraph 3).adjMatrix ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (SimpleGraph.pathGraph 3).isSymm_adjMatrix

private lemma pathGraph_three_adjMatrix_mulVec_sub_single :
    (SimpleGraph.pathGraph 3).adjMatrix ℝ *ᵥ (Pi.single 0 1 - Pi.single 2 1) =
      (0 : ℝ) • (Pi.single 0 1 - Pi.single 2 1) := by
  funext i; fin_cases i <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply,
        SimpleGraph.pathGraph_adj, Pi.sub_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
        Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num

/-- Negative witness on `Fin 3`: `0` and `1` of `(pathGraph 3).adjMatrix ℝ` are not cospectral. -/
theorem not_areCospectral_adjMatrix_pathGraph_three_zero_one :
    ¬ ((SimpleGraph.pathGraph 3).adjMatrix ℝ).AreCospectral 0 1 := by
  intro h; have h0 := h 0
  rw [show ((SimpleGraph.pathGraph 3).adjMatrix ℝ).realSpectralProj 0 =
      (SimpleGraph.pathGraph 3).spectralProj 0 by
    rw [Matrix.realSpectralProj_def, SimpleGraph.spectralProj_def, Matrix.euclideanEigenspace_def,
      SimpleGraph.adjEuclideanEigenspace_def],
    SimpleGraph.spectralProj_pathGraph_three_zero,
    SimpleGraph.spectralProj_pathGraph_three_zero] at h0; norm_num at h0

/-- Negative witness on `Fin 3`: `0` and `1` of `(pathGraph 3).adjMatrix ℝ` are not strongly
cospectral. -/
theorem not_areStronglyCospectral_adjMatrix_pathGraph_three_zero_one :
    ¬ ((SimpleGraph.pathGraph 3).adjMatrix ℝ).AreStronglyCospectral 0 1 :=
  fun h ↦ not_areCospectral_adjMatrix_pathGraph_three_zero_one h.areCospectral

/-- Positive witness on `Fin 3`: `0` and `2` of `(pathGraph 3).adjMatrix ℝ` are strongly
cospectral. -/
theorem areStronglyCospectral_adjMatrix_pathGraph_three_zero_two :
    ((SimpleGraph.pathGraph 3).adjMatrix ℝ).AreStronglyCospectral 0 2 := by
  refine areStronglyCospectral_of_sub_single_eigenvector pathGraph_three_isHermitian
    pathGraph_three_adjMatrix_mulVec_sub_single fun w hw h02 ↦ ?_
  have heq := congrFun ((mem_euclideanEigenspace_iff _ _ _).mp hw) 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply,
    SimpleGraph.pathGraph_adj, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one,
    Fin.val_two] at heq; norm_num at heq; linarith

/-- On `(pathGraph 3).adjMatrix ℝ`, `negEigenvalueSupport 0 2 = {0}`. -/
theorem negEigenvalueSupport_adjMatrix_pathGraph_three_zero_two :
    ((SimpleGraph.pathGraph 3).adjMatrix ℝ).negEigenvalueSupport 0 2 = {0} :=
  areStronglyCospectral_adjMatrix_pathGraph_three_zero_two.negEigenvalueSupport_eq_of_sub_single
    pathGraph_three_isHermitian (by decide) pathGraph_three_adjMatrix_mulVec_sub_single

private lemma pathGraph_three_mulVec_pm_sqrt (s : ℝ) (hs : s ^ 2 = 2) :
    (SimpleGraph.pathGraph 3).adjMatrix ℝ *ᵥ (fun i : Fin 3 ↦ if i = 1 then s else (1 : ℝ)) =
      s • (fun i : Fin 3 ↦ if i = 1 then s else (1 : ℝ)) := by
  funext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply,
      SimpleGraph.pathGraph_adj]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply,
      SimpleGraph.pathGraph_adj]; nlinarith [hs]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply,
      SimpleGraph.pathGraph_adj]

/-- On `(pathGraph 3).adjMatrix ℝ`, `posEigenvalueSupport 0 2 = {-Real.sqrt 2, Real.sqrt 2}`. -/
theorem posEigenvalueSupport_adjMatrix_pathGraph_three_zero_two :
    ((SimpleGraph.pathGraph 3).adjMatrix ℝ).posEigenvalueSupport 0 2 =
      {-Real.sqrt 2, Real.sqrt 2} := by
  let A := (SimpleGraph.pathGraph 3).adjMatrix ℝ
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have heig_pos := pathGraph_three_mulVec_pm_sqrt (Real.sqrt 2) (Real.sq_sqrt (by norm_num))
  have heig_neg := pathGraph_three_mulVec_pm_sqrt (-Real.sqrt 2)
    (by rw [neg_sq, Real.sq_sqrt (by norm_num)])
  have hsupp : A.eigenvalueSupport 0 = {0, -Real.sqrt 2, Real.sqrt 2} := by
    refine eigenvalueSupport_eq_of_one_le_sum pathGraph_three_isHermitian ?_ ?_
    · intro θ hθ; simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl | rfl
      · exact A.mem_eigenvalueSupport_of_mulVec pathGraph_three_adjMatrix_mulVec_sub_single
          (by simp)
      · exact A.mem_eigenvalueSupport_of_mulVec heig_neg (by norm_num)
      · exact A.mem_eigenvalueSupport_of_mulVec heig_pos (by norm_num)
    · have h0 := A.sq_div_dotProduct_le_realSpectralProj_diag (fun h ↦ by simpa using congrFun h 0)
        pathGraph_three_adjMatrix_mulVec_sub_single 0
      have hp := A.sq_div_dotProduct_le_realSpectralProj_diag (fun h ↦ by simpa using congrFun h 0)
        heig_pos 0
      have hm := A.sq_div_dotProduct_le_realSpectralProj_diag (fun h ↦ by simpa using congrFun h 0)
        heig_neg 0
      norm_num [dotProduct, Fin.sum_univ_three] at h0 hp hm
      rw [Finset.sum_insert (by simp [hsqrt_ne.symm]), Finset.sum_pair (by linarith)]; linarith
  rw [areStronglyCospectral_adjMatrix_pathGraph_three_zero_two.posEigenvalueSupport_eq_sdiff,
    hsupp, negEigenvalueSupport_adjMatrix_pathGraph_three_zero_two]
  ext θ; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun h ↦ ⟨Or.inr h,
    h.elim (fun h' ↦ h' ▸ neg_ne_zero.mpr hsqrt_ne) (fun h' ↦ h' ▸ hsqrt_ne)⟩⟩
end ConcreteWitnesses

end Matrix

/-! ### 7. Bridges to `SimpleGraph` Spectral Projections -/

namespace SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

@[simp] theorem adjMatrix_euclideanEigenspace (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    (G.adjMatrix ℝ).euclideanEigenspace θ = G.adjEuclideanEigenspace θ := by
  rw [Matrix.euclideanEigenspace_def, G.adjEuclideanEigenspace_def]

@[simp] theorem adjMatrix_realSpectralProj (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    (G.adjMatrix ℝ).realSpectralProj θ = G.spectralProj θ := by
  rw [Matrix.realSpectralProj_def, G.spectralProj_def, G.adjMatrix_euclideanEigenspace]

@[simp] theorem adjMatrix_eigenvalueSupport (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (G.adjMatrix ℝ).eigenvalueSupport u = G.eigenvalueSupport u := by
  ext θ
  rw [Matrix.mem_eigenvalueSupport_iff, G.mem_eigenvalueSupport_iff, G.adjMatrix_realSpectralProj]

end SimpleGraph
