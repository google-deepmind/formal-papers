module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Graph Laplacian Spectral Projections, Continuous-Time Heat Kernel, and Normalized Diffusion

This module develops the real Euclidean eigenspaces and orthogonal spectral projections of the
combinatorial Laplacian `SimpleGraph.lapMatrix`, the continuous-time heat kernel
`H_t = exp(-t L)`, and the normalized heat diffusion ratio `r_t(u, v) = H_t(u, v) / H_t(u, u)`
on finite simple graphs under standard Lean axioms.

For a finite simple graph `G` on `V`, `G.lapMatrix ℝ` is real symmetric and positive semidefinite
(`SimpleGraph.isHermitian_lapMatrix`, `SimpleGraph.posSemidef_lapMatrix`). Decomposing
`EuclideanSpace ℝ V` into orthogonal Laplacian eigenspaces yields the spectral resolution of
`G.heatKernel t`, the differential heat equation `d/dt H_t = -L H_t`, strict diagonal positivity,
row-sum mass conservation, and ergodic convergence to `(Fintype.card V)⁻¹` on connected graphs,
together with explicit formulas for monotonic normalized heat diffusion (MNHD) on complete graphs
(Chung 1997; Grigor'yan 2018; Regev–Shinkar 2016; Nica 2020).

## Main declarations

- **Laplacian eigenspaces & spectrum**: `SimpleGraph.lapEuclideanEigenspace`,
  `SimpleGraph.mem_lapEuclideanEigenspace_iff`, `SimpleGraph.lapEuclideanEigenspace_eq_eigenspace`,
  `SimpleGraph.finrank_lapEuclideanEigenspace_eq_count_roots`,
  `SimpleGraph.isOrtho_lapEuclideanEigenspace`, `SimpleGraph.lapSpectrumFinset`,
  `SimpleGraph.mem_lapSpectrumFinset_iff`, `SimpleGraph.lapSpectrumFinset_nonneg`,
  `SimpleGraph.zero_mem_lapSpectrumFinset`.
- **Laplacian spectral projections**: `SimpleGraph.lapSpectralProj`,
  `SimpleGraph.lapSpectralProj_isHermitian`, `SimpleGraph.lapSpectralProj_isSymm`,
  `SimpleGraph.lapSpectralProj_transpose`, `SimpleGraph.lapSpectralProj_mul_self`,
  `SimpleGraph.lapSpectralProj_mul_lapSpectralProj_of_ne`,
  `SimpleGraph.lapMatrix_mul_lapSpectralProj`, `SimpleGraph.lapSpectralProj_mul_lapMatrix`,
  `SimpleGraph.lapSpectralProj_eq_zero_of_notMem`, `SimpleGraph.lapSpectralProj_ne_zero_iff`,
  `SimpleGraph.lapSpectralProj_diag_nonneg`, `SimpleGraph.sum_lapSpectralProj_eq_one`,
  `SimpleGraph.sum_smul_lapSpectralProj_eq_lapMatrix`,
  `SimpleGraph.sum_pow_smul_lapSpectralProj_eq_lapMatrix_pow`,
  `SimpleGraph.aeval_lapMatrix_eq_sum_smul_lapSpectralProj`,
  `SimpleGraph.Connected.lapEuclideanEigenspace_zero`,
  `SimpleGraph.Connected.lapSpectralProj_zero`,
  `SimpleGraph.Connected.lapSpectralProj_zero_apply`,
  `SimpleGraph.IsRegularOfDegree.lapEuclideanEigenspace_eq`,
  `SimpleGraph.IsRegularOfDegree.lapSpectralProj_eq_spectralProj`,
  `SimpleGraph.IsRegularOfDegree.mem_lapSpectrumFinset_iff`.
- **Continuous-time heat kernel**: `SimpleGraph.heatKernel`, `SimpleGraph.heatKernel_zero`,
  `SimpleGraph.heatKernel_add`, `SimpleGraph.heatKernel_transpose`,
  `SimpleGraph.heatKernel_eq_sum_lapSpectralProj`,
  `SimpleGraph.heatKernel_apply_eq_sum_lapSpectralProj`, `SimpleGraph.hasDerivAt_heatKernel_apply`,
  `SimpleGraph.hasDerivAt_heatKernel_apply_neg_lapMatrix_mul`,
  `SimpleGraph.deriv_heatKernel_apply`, `SimpleGraph.heatKernel_diag_pos`,
  `SimpleGraph.sum_heatKernel_row_eq_one`, `SimpleGraph.Connected.tendsto_heatKernel_atTop`,
  `SimpleGraph.Iso.heatKernel_apply`.
- **Normalized heat diffusion & examples**: `SimpleGraph.normalizedHeatKernel`,
  `SimpleGraph.Connected.tendsto_normalizedHeatKernel_atTop`,
  `SimpleGraph.HasMonotonicNormalizedHeatDiffusion`,
  `SimpleGraph.Iso.hasMonotonicNormalizedHeatDiffusion_iff`,
  `SimpleGraph.hasMonotonicNormalizedHeatDiffusion_top`,
  `SimpleGraph.hasMonotonicNormalizedHeatDiffusion_top_fin_three`,
  `SimpleGraph.not_tendsto_normalizedHeatKernel_atTop_bot_fin_two`.

## References

* Shiping Liu, Heng Zhang, *Monotonic normalized heat diffusion for distance-regular graphs with
  classical parameters of diameter $3$*, arXiv:2505.04314 (2025) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix Polynomial Topology

namespace SimpleGraph

/-! ### 1. Laplacian Euclidean Eigenspaces and Orthogonal Spectral Projections -/

section LaplacianSpectralProj

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The real Euclidean `μ`-eigenspace of the Laplacian matrix `G.lapMatrix ℝ`. -/
noncomputable def lapEuclideanEigenspace (μ : ℝ) : Submodule ℝ (EuclideanSpace ℝ V) :=
  LinearMap.ker (Matrix.toEuclideanLin (G.lapMatrix ℝ) - μ • LinearMap.id)

/-- Definitional expansion of `SimpleGraph.lapEuclideanEigenspace`. -/
theorem lapEuclideanEigenspace_def (μ : ℝ) :
    G.lapEuclideanEigenspace μ =
      LinearMap.ker (Matrix.toEuclideanLin (G.lapMatrix ℝ) - μ • LinearMap.id) := by rfl

/-- Membership in `G.lapEuclideanEigenspace μ` is equivalent to `G.lapMatrix ℝ *ᵥ ⇑x = μ • ⇑x`. -/
@[simp, grind =]
theorem mem_lapEuclideanEigenspace_iff (μ : ℝ) (x : EuclideanSpace ℝ V) :
    x ∈ G.lapEuclideanEigenspace μ ↔ G.lapMatrix ℝ *ᵥ ⇑x = μ • ⇑x := by
  rw [lapEuclideanEigenspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, Matrix.toLpLin_apply]
  exact ⟨fun h ↦ by simpa using congrArg WithLp.ofLp h,
    fun h ↦ by ext v; simpa using congrFun h v⟩

/-- `G.lapEuclideanEigenspace μ` coincides with `Module.End.eigenspace` of `toEuclideanLin L`. -/
theorem lapEuclideanEigenspace_eq_eigenspace (μ : ℝ) :
    G.lapEuclideanEigenspace μ =
      Module.End.eigenspace (Matrix.toEuclideanLin (G.lapMatrix ℝ)) μ := by
  ext x
  rw [lapEuclideanEigenspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, Module.End.mem_eigenspace_iff]

/-- `Module.finrank ℝ (G.lapEuclideanEigenspace μ)` equals the root multiplicity of `μ` in
`(G.lapMatrix ℝ).charpoly`. -/
theorem finrank_lapEuclideanEigenspace_eq_count_roots (μ : ℝ) :
    Module.finrank ℝ (G.lapEuclideanEigenspace μ) =
      ((G.lapMatrix ℝ).charpoly).roots.count μ := by
  have hL := G.isHermitian_lapMatrix ℝ
  rw [lapEuclideanEigenspace_eq_eigenspace,
    ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hL).card_filter_eigenvalues_eq
      finrank_euclideanSpace μ,
    hL.roots_charpoly_eq_eigenvalues₀, Multiset.count_map]
  simp only [Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, Function.id_comp,
    Finset.card_def, Finset.filter_val, id_eq]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- Distinct Euclidean Laplacian eigenspaces of `G` are orthogonal. -/
theorem isOrtho_lapEuclideanEigenspace {μ ν : ℝ} (hne : μ ≠ ν) :
    G.lapEuclideanEigenspace μ ⟂ G.lapEuclideanEigenspace ν := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  rw [lapEuclideanEigenspace_eq_eigenspace, lapEuclideanEigenspace_eq_eigenspace]
  exact fun x hx y hy ↦ hsym.orthogonalFamily_eigenspaces hne.symm ⟨y, hy⟩ ⟨x, hx⟩

/-- The finite set of distinct real Laplacian eigenvalues of `G`. -/
noncomputable def lapSpectrumFinset : Finset ℝ :=
  ((G.lapMatrix ℝ).charpoly).roots.toFinset

/-- Definitional expansion of `SimpleGraph.lapSpectrumFinset`. -/
theorem lapSpectrumFinset_def :
    G.lapSpectrumFinset = ((G.lapMatrix ℝ).charpoly).roots.toFinset := by rfl

/-- `μ ∈ G.lapSpectrumFinset` iff `μ` is a root of `(G.lapMatrix ℝ).charpoly`. -/
theorem mem_lapSpectrumFinset_iff_roots (μ : ℝ) :
    μ ∈ G.lapSpectrumFinset ↔ μ ∈ ((G.lapMatrix ℝ).charpoly).roots := by
  rw [lapSpectrumFinset_def, Multiset.mem_toFinset]

/-- `μ ∈ G.lapSpectrumFinset` if and only if `G.lapEuclideanEigenspace μ ≠ ⊥`. -/
@[simp]
theorem mem_lapSpectrumFinset_iff (μ : ℝ) :
    μ ∈ G.lapSpectrumFinset ↔ G.lapEuclideanEigenspace μ ≠ ⊥ := by
  rw [G.mem_lapSpectrumFinset_iff_roots, ← Multiset.count_pos,
    ← G.finrank_lapEuclideanEigenspace_eq_count_roots, Nat.pos_iff_ne_zero, ne_eq,
    Submodule.finrank_eq_zero]

/-- Every Laplacian eigenvalue of `G` is nonnegative. -/
theorem lapSpectrumFinset_nonneg {μ : ℝ} (hμ : μ ∈ G.lapSpectrumFinset) : 0 ≤ μ := by
  rw [G.mem_lapSpectrumFinset_iff, Submodule.ne_bot_iff] at hμ
  obtain ⟨x, hx_mem, hx_ne⟩ := hμ
  have heig : G.lapMatrix ℝ *ᵥ ⇑x = μ • ⇑x := (G.mem_lapEuclideanEigenspace_iff μ x).mp hx_mem
  have hpsd := (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg ⇑x
  rw [star_trivial, heig, dotProduct_smul, smul_eq_mul] at hpsd
  have hnorm_pos : 0 < ⇑x ⬝ᵥ ⇑x := by
    have hsq : ⇑x ⬝ᵥ ⇑x = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
    exact hsq ▸ sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  exact nonneg_of_mul_nonneg_left hpsd hnorm_pos

/-- For every nonempty finite simple graph `G`, `0 ∈ G.lapSpectrumFinset`. -/
theorem zero_mem_lapSpectrumFinset [Nonempty V] : (0 : ℝ) ∈ G.lapSpectrumFinset := by
  rw [G.mem_lapSpectrumFinset_iff, Submodule.ne_bot_iff]
  refine ⟨WithLp.toLp 2 (1 : V → ℝ), ?_, fun h0 ↦ ?_⟩
  · rw [G.mem_lapEuclideanEigenspace_iff, zero_smul]; exact G.lapMatrix_mulVec_one_eq_zero ℝ
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have hv := congrArg (fun y : EuclideanSpace ℝ V ↦ y v₀) h0; simp at hv

/-- The real orthogonal spectral projection matrix `P_μ` onto `G.lapEuclideanEigenspace μ`. -/
noncomputable def lapSpectralProj (μ : ℝ) : Matrix V V ℝ :=
  Matrix.toEuclideanLin.symm (G.lapEuclideanEigenspace μ).starProjection.toLinearMap

/-- Definitional expansion of `SimpleGraph.lapSpectralProj`. -/
theorem lapSpectralProj_def (μ : ℝ) :
    G.lapSpectralProj μ =
      Matrix.toEuclideanLin.symm (G.lapEuclideanEigenspace μ).starProjection.toLinearMap := by rfl

/-- `Matrix.toEuclideanLin (G.lapSpectralProj μ)` is the orthogonal projection onto `V_μ`. -/
@[simp]
theorem toEuclideanLin_lapSpectralProj (μ : ℝ) :
    Matrix.toEuclideanLin (G.lapSpectralProj μ) =
      (G.lapEuclideanEigenspace μ).starProjection.toLinearMap := by
  rw [lapSpectralProj_def]; exact Matrix.toEuclideanLin.apply_symm_apply _

/-- Action of `G.lapSpectralProj μ` on `v : V → ℝ` lifted into `EuclideanSpace ℝ V`. -/
theorem toLp_lapSpectralProj_mulVec (μ : ℝ) (v : V → ℝ) :
    WithLp.toLp 2 (G.lapSpectralProj μ *ᵥ v) =
      (G.lapEuclideanEigenspace μ).starProjection (WithLp.toLp 2 v) := by
  simpa only [Matrix.toLpLin_apply, ContinuousLinearMap.coe_coe] using
    LinearMap.congr_fun (G.toEuclideanLin_lapSpectralProj μ) (WithLp.toLp 2 v)

/-- Entrywise formula for `G.lapSpectralProj μ` via `Submodule.starProjection`. -/
theorem lapSpectralProj_apply (μ : ℝ) (u v : V) :
    G.lapSpectralProj μ u v =
      ((G.lapEuclideanEigenspace μ).starProjection (WithLp.toLp 2 (Pi.single v 1))) u := by
  simpa [Matrix.mulVec_single_one] using congrArg (fun x : EuclideanSpace ℝ V ↦ x u)
    (G.toLp_lapSpectralProj_mulVec μ (Pi.single v 1))

/-- Every Laplacian spectral projection matrix `G.lapSpectralProj μ` is Hermitian over `ℝ`. -/
theorem lapSpectralProj_isHermitian (μ : ℝ) : (G.lapSpectralProj μ).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, G.toEuclideanLin_lapSpectralProj]
  exact (G.lapEuclideanEigenspace μ).starProjection_isSymmetric

/-- Every Laplacian spectral projection matrix `G.lapSpectralProj μ` is symmetric. -/
theorem lapSpectralProj_isSymm (μ : ℝ) : (G.lapSpectralProj μ).IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
    G.lapSpectralProj_isHermitian μ

/-- The transpose of `G.lapSpectralProj μ` equals `G.lapSpectralProj μ`. -/
@[simp, grind =]
theorem lapSpectralProj_transpose (μ : ℝ) : (G.lapSpectralProj μ)ᵀ = G.lapSpectralProj μ :=
  G.lapSpectralProj_isSymm μ

/-- Entrywise symmetry of `G.lapSpectralProj μ`. -/
theorem lapSpectralProj_apply_comm (μ : ℝ) (u v : V) :
    G.lapSpectralProj μ u v = G.lapSpectralProj μ v u := by
  simpa using congrArg (fun M : Matrix V V ℝ ↦ M v u) (G.lapSpectralProj_transpose μ)

/-- Every Laplacian spectral projection matrix is idempotent: `P_μ * P_μ = P_μ`. -/
@[simp, grind =]
theorem lapSpectralProj_mul_self (μ : ℝ) :
    G.lapSpectralProj μ * G.lapSpectralProj μ = G.lapSpectralProj μ := by
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  have hmul : Matrix.toEuclideanLin (G.lapSpectralProj μ * G.lapSpectralProj μ) x =
      Matrix.toEuclideanLin (G.lapSpectralProj μ)
        (Matrix.toEuclideanLin (G.lapSpectralProj μ) x) := by simp
  rw [hmul, G.toEuclideanLin_lapSpectralProj]; simp only [ContinuousLinearMap.coe_coe]
  exact (G.lapEuclideanEigenspace μ).starProjection_eq_self_iff.mpr
    ((G.lapEuclideanEigenspace μ).starProjection_apply_mem x)

/-- Laplacian spectral projections for distinct scalars are mutually orthogonal. -/
theorem lapSpectralProj_mul_lapSpectralProj_of_ne {μ ν : ℝ} (hne : μ ≠ ν) :
    G.lapSpectralProj μ * G.lapSpectralProj ν = 0 := by
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  have hmul : Matrix.toEuclideanLin (G.lapSpectralProj μ * G.lapSpectralProj ν) x =
      Matrix.toEuclideanLin (G.lapSpectralProj μ)
        (Matrix.toEuclideanLin (G.lapSpectralProj ν) x) := by simp
  rw [hmul, G.toEuclideanLin_lapSpectralProj, G.toEuclideanLin_lapSpectralProj, map_zero,
    LinearMap.zero_apply]
  simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun
    (G.isOrtho_lapEuclideanEigenspace hne).starProjection_comp_starProjection x

private lemma lapSpectralProj_mulVec_eq_smul (μ : ℝ) (v : V → ℝ) :
    G.lapMatrix ℝ *ᵥ (G.lapSpectralProj μ *ᵥ v) = μ • (G.lapSpectralProj μ *ᵥ v) := by
  have hmem : WithLp.toLp 2 (G.lapSpectralProj μ *ᵥ v) ∈ G.lapEuclideanEigenspace μ := by
    rw [G.toLp_lapSpectralProj_mulVec]
    exact (G.lapEuclideanEigenspace μ).starProjection_apply_mem _
  simpa using (G.mem_lapEuclideanEigenspace_iff μ _).mp hmem

private lemma lapSpectralProj_mulVec_eq_self {μ : ℝ} {v : V → ℝ}
    (hv : G.lapMatrix ℝ *ᵥ v = μ • v) : G.lapSpectralProj μ *ᵥ v = v := by
  have h := (G.lapEuclideanEigenspace μ).starProjection_eq_self_iff.mpr
    ((G.mem_lapEuclideanEigenspace_iff μ _).mpr hv)
  rw [← G.toLp_lapSpectralProj_mulVec] at h
  simpa using congrArg WithLp.ofLp h

/-- Left multiplication of `G.lapSpectralProj μ` by `G.lapMatrix ℝ` scales it by `μ`. -/
@[simp, grind =]
theorem lapMatrix_mul_lapSpectralProj (μ : ℝ) :
    G.lapMatrix ℝ * G.lapSpectralProj μ = μ • G.lapSpectralProj μ := by
  refine Matrix.ext_col fun v ↦ ?_
  rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, G.lapSpectralProj_mulVec_eq_smul,
    ← Matrix.smul_mulVec, Matrix.mulVec_single_one]

/-- Right multiplication of `G.lapSpectralProj μ` by `G.lapMatrix ℝ` scales it by `μ`. -/
@[simp, grind =]
theorem lapSpectralProj_mul_lapMatrix (μ : ℝ) :
    G.lapSpectralProj μ * G.lapMatrix ℝ = μ • G.lapSpectralProj μ := by
  simpa only [Matrix.transpose_mul, (G.isSymm_lapMatrix ℝ).eq, lapSpectralProj_transpose,
    Matrix.transpose_smul] using congrArg Matrix.transpose (G.lapMatrix_mul_lapSpectralProj μ)

private lemma lapMatrix_pow_mul_lapSpectralProj (μ : ℝ) (k : ℕ) :
    (G.lapMatrix ℝ) ^ k * G.lapSpectralProj μ = (μ ^ k) • G.lapSpectralProj μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, G.lapMatrix_mul_lapSpectralProj,
      smul_smul, mul_comm, pow_succ']

/-- Outside `G.lapSpectrumFinset`, `G.lapSpectralProj μ` vanishes identically. -/
theorem lapSpectralProj_eq_zero_of_notMem {μ : ℝ} (hμ : μ ∉ G.lapSpectrumFinset) :
    G.lapSpectralProj μ = 0 := by
  rw [G.mem_lapSpectrumFinset_iff, Classical.not_not] at hμ
  apply Matrix.toEuclideanLin.injective
  rw [G.toEuclideanLin_lapSpectralProj, map_zero, hμ]; ext x; simp

/-- `G.lapSpectralProj μ ≠ 0` if and only if `μ ∈ G.lapSpectrumFinset`. -/
theorem lapSpectralProj_ne_zero_iff (μ : ℝ) :
    G.lapSpectralProj μ ≠ 0 ↔ μ ∈ G.lapSpectrumFinset := by
  refine ⟨fun hne ↦ by_contra fun hnot ↦ hne (G.lapSpectralProj_eq_zero_of_notMem hnot),
    fun hmem hzero ↦ (G.mem_lapSpectrumFinset_iff μ).mp hmem ?_⟩
  rw [Submodule.eq_bot_iff]; intro x hx
  have hfix := G.lapSpectralProj_mulVec_eq_self ((G.mem_lapEuclideanEigenspace_iff μ x).mp hx)
  rw [hzero, Matrix.zero_mulVec] at hfix
  ext u; simpa using congrFun hfix.symm u

/-- Every diagonal entry of `G.lapSpectralProj μ` is nonnegative. -/
theorem lapSpectralProj_diag_nonneg (μ : ℝ) (u : V) : 0 ≤ G.lapSpectralProj μ u u := by
  have hsq := congrArg (fun M : Matrix V V ℝ ↦ M u u) (G.lapSpectralProj_mul_self μ)
  rw [Matrix.mul_apply] at hsq; rw [← hsq]
  refine Finset.sum_nonneg fun w _ ↦ ?_
  rw [G.lapSpectralProj_apply_comm μ u w, ← sq]; exact sq_nonneg _

/-- **Resolution of the identity**: `∑ μ ∈ G.lapSpectrumFinset, G.lapSpectralProj μ = 1`. -/
theorem sum_lapSpectralProj_eq_one : ∑ μ ∈ G.lapSpectrumFinset, G.lapSpectralProj μ = 1 := by
  let hL := G.isHermitian_lapMatrix ℝ
  apply Matrix.toEuclideanLin.injective; apply hL.eigenvectorBasis.toBasis.ext; intro i
  have hmem : hL.eigenvalues i ∈ G.lapSpectrumFinset := by
    rw [G.mem_lapSpectrumFinset_iff_roots, hL.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  have heig := hL.mulVec_eigenvectorBasis i
  have hsum : (∑ μ ∈ G.lapSpectrumFinset, G.lapSpectralProj μ) *ᵥ ⇑(hL.eigenvectorBasis i) =
      ⇑(hL.eigenvectorBasis i) := by
    rw [Matrix.sum_mulVec, Finset.sum_eq_single (hL.eigenvalues i)]
    · exact G.lapSpectralProj_mulVec_eq_self heig
    · intro μ _ hne
      rw [← G.lapSpectralProj_mulVec_eq_self heig, Matrix.mulVec_mulVec,
        G.lapSpectralProj_mul_lapSpectralProj_of_ne hne, Matrix.zero_mulVec]
    · intro hnot; exact absurd hmem hnot
  simpa only [Matrix.toLpLin_apply, Matrix.one_mulVec, OrthonormalBasis.coe_toBasis]
    using congrArg (WithLp.toLp 2) hsum

/-- **Spectral decomposition of Laplacian powers**:
`∑ μ ∈ G.lapSpectrumFinset, (μ ^ k) • P_μ = (G.lapMatrix ℝ) ^ k`. -/
theorem sum_pow_smul_lapSpectralProj_eq_lapMatrix_pow (k : ℕ) :
    ∑ μ ∈ G.lapSpectrumFinset, (μ ^ k) • G.lapSpectralProj μ = (G.lapMatrix ℝ) ^ k := by
  calc
    ∑ μ ∈ G.lapSpectrumFinset, (μ ^ k) • G.lapSpectralProj μ
        = ∑ μ ∈ G.lapSpectrumFinset, (G.lapMatrix ℝ) ^ k * G.lapSpectralProj μ :=
          Finset.sum_congr rfl fun μ _ ↦ (G.lapMatrix_pow_mul_lapSpectralProj μ k).symm
    _ = (G.lapMatrix ℝ) ^ k * ∑ μ ∈ G.lapSpectrumFinset, G.lapSpectralProj μ :=
          (Matrix.mul_sum _ _ _).symm
    _ = (G.lapMatrix ℝ) ^ k := by rw [G.sum_lapSpectralProj_eq_one, Matrix.mul_one]

/-- **Spectral decomposition of the Laplacian matrix**:
`∑ μ ∈ G.lapSpectrumFinset, μ • P_μ = G.lapMatrix ℝ`. -/
theorem sum_smul_lapSpectralProj_eq_lapMatrix :
    ∑ μ ∈ G.lapSpectrumFinset, μ • G.lapSpectralProj μ = G.lapMatrix ℝ := by
  simpa using G.sum_pow_smul_lapSpectralProj_eq_lapMatrix_pow 1

/-- **Polynomial functional calculus** for `G.lapMatrix ℝ`. -/
theorem aeval_lapMatrix_eq_sum_smul_lapSpectralProj (p : ℝ[X]) :
    Polynomial.aeval (G.lapMatrix ℝ) p =
      ∑ μ ∈ G.lapSpectrumFinset, (p.eval μ) • G.lapSpectralProj μ := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, add_smul, Finset.sum_add_distrib, ihp, ihq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mul_smul, ← Finset.smul_sum,
      G.sum_pow_smul_lapSpectralProj_eq_lapMatrix_pow]

end LaplacianSpectralProj

section ConnectedAndRegular

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a connected graph `G`, `G.lapEuclideanEigenspace 0` is spanned by the all-ones vector. -/
theorem Connected.lapEuclideanEigenspace_zero (hG : G.Connected) :
    G.lapEuclideanEigenspace 0 = Submodule.span ℝ {WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))} := by
  obtain ⟨v₀⟩ := hG.nonempty
  ext x
  rw [G.mem_lapEuclideanEigenspace_iff, zero_smul, G.lapMatrix_mulVec_eq_zero_iff_forall_reachable,
    Submodule.mem_span_singleton]
  refine ⟨fun hconst ↦ ⟨x v₀, by ext u; simpa using (hconst u v₀ (hG.preconnected u v₀)).symm⟩,
    fun ⟨c, hx⟩ ↦ by subst hx; intro _ _ _; rfl⟩

/-- Entrywise formula for `G.lapSpectralProj 0` on a connected graph: `(Fintype.card V)⁻¹`. -/
@[simp]
theorem Connected.lapSpectralProj_zero_apply (hG : G.Connected) (u v : V) :
    G.lapSpectralProj 0 u v = (Fintype.card V : ℝ)⁻¹ := by
  let oneLp : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  rw [G.lapSpectralProj_apply, hG.lapEuclideanEigenspace_zero, Submodule.starProjection_singleton]
  have hinner : inner ℝ oneLp (WithLp.toLp 2 (Pi.single v 1)) = 1 := by
    simp [oneLp, PiLp.inner_apply]
  have hnorm_sq : ‖oneLp‖ ^ 2 = (Fintype.card V : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [oneLp]
  rw [hinner, hnorm_sq]
  simp

/-- On a connected finite simple graph `G`, `G.lapSpectralProj 0 = |V|⁻¹ • J`. -/
theorem Connected.lapSpectralProj_zero (hG : G.Connected) :
    G.lapSpectralProj 0 = (Fintype.card V : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  ext u v; simp [hG.lapSpectralProj_zero_apply]

/-- For a `d`-regular graph `G`, `G.lapEuclideanEigenspace μ = G.adjEuclideanEigenspace (d - μ)`. -/
theorem IsRegularOfDegree.lapEuclideanEigenspace_eq {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (μ : ℝ) :
    G.lapEuclideanEigenspace μ = G.adjEuclideanEigenspace ((d : ℝ) - μ) := by
  ext x
  rw [G.mem_lapEuclideanEigenspace_iff, G.mem_adjEuclideanEigenspace_iff, hreg.lapMatrix_eq ℝ,
    Matrix.sub_mulVec, Matrix.natCast_mulVec]
  constructor <;> intro h <;> funext u <;>
    { have hu := congrFun h u; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hu ⊢
      linarith }

/-- For a `d`-regular graph `G`, `G.lapSpectralProj μ = G.spectralProj (d - μ)`. -/
theorem IsRegularOfDegree.lapSpectralProj_eq_spectralProj {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (μ : ℝ) : G.lapSpectralProj μ = G.spectralProj ((d : ℝ) - μ) := by
  rw [lapSpectralProj_def, spectralProj_def, hreg.lapEuclideanEigenspace_eq]

/-- For a `d`-regular graph `G`, `μ ∈ G.lapSpectrumFinset` iff `d - μ` is an adjacency root. -/
theorem IsRegularOfDegree.mem_lapSpectrumFinset_iff {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (μ : ℝ) :
    μ ∈ G.lapSpectrumFinset ↔ (d : ℝ) - μ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset := by
  rw [G.mem_lapSpectrumFinset_iff, hreg.lapEuclideanEigenspace_eq, ne_eq,
    G.adjEuclideanEigenspace_eq_bot_iff, Classical.not_not]

end ConnectedAndRegular

/-! ### 2. Continuous-Time Graph Heat Kernel -/

section HeatKernel

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The continuous-time heat kernel matrix `H_t = exp(-t L)` of `G` at time `t : ℝ`. -/
noncomputable def heatKernel (t : ℝ) : Matrix V V ℝ :=
  NormedSpace.exp ((-t) • G.lapMatrix ℝ)

/-- Definitional expansion of `SimpleGraph.heatKernel`. -/
theorem heatKernel_def (t : ℝ) : G.heatKernel t = NormedSpace.exp ((-t) • G.lapMatrix ℝ) := by rfl

/-- At time `0`, `G.heatKernel 0 = 1`. -/
@[simp, grind =]
theorem heatKernel_zero : G.heatKernel 0 = 1 := by simp [heatKernel_def, NormedSpace.exp_zero]

/-- One-parameter group law for the heat kernel: `H_{s + t} = H_s * H_t`. -/
theorem heatKernel_add (s t : ℝ) : G.heatKernel (s + t) = G.heatKernel s * G.heatKernel t := by
  rw [heatKernel_def, heatKernel_def, heatKernel_def, ← Matrix.exp_add_of_commute]
  · congr 1; rw [neg_add, add_smul]
  · exact ((Commute.refl (G.lapMatrix ℝ)).smul_left _).smul_right _

/-- Symmetry of the heat kernel matrix: `(G.heatKernel t)ᵀ = G.heatKernel t`. -/
@[simp, grind =]
theorem heatKernel_transpose (t : ℝ) : (G.heatKernel t)ᵀ = G.heatKernel t := by
  rw [heatKernel_def, ← Matrix.exp_transpose, Matrix.transpose_smul, (G.isSymm_lapMatrix ℝ).eq]

/-- Entrywise symmetry of the heat kernel: `H_t(u, v) = H_t(v, u)`. -/
theorem heatKernel_apply_comm (t : ℝ) (u v : V) : G.heatKernel t u v = G.heatKernel t v u := by
  simpa using congrArg (fun M : Matrix V V ℝ ↦ M v u) (G.heatKernel_transpose t)

/-- **Spectral decomposition of the graph heat kernel**:
`G.heatKernel t = ∑ μ ∈ G.lapSpectrumFinset, exp (-t * μ) • G.lapSpectralProj μ`. -/
theorem heatKernel_eq_sum_lapSpectralProj (t : ℝ) :
    G.heatKernel t =
      ∑ μ ∈ G.lapSpectrumFinset, Real.exp (-t * μ) • G.lapSpectralProj μ := by
  rw [heatKernel_def, NormedSpace.exp_eq_tsum_rat]
  have hterm (k : ℕ) :
      (k.factorial : ℚ)⁻¹ • ((-t) • G.lapMatrix ℝ) ^ k =
        ∑ μ ∈ G.lapSpectrumFinset,
          ((k.factorial : ℚ)⁻¹ • (-t * μ) ^ k) • G.lapSpectralProj μ := by
    rw [smul_pow, ← G.sum_pow_smul_lapSpectralProj_eq_lapMatrix_pow k]
    ext u v
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum,
      Rat.smul_def, mul_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]
  refine (hasSum_sum fun μ _ ↦ ?_).tsum_eq
  have hexp : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (-t * μ) ^ k) (Real.exp (-t * μ)) := by
    simpa [Real.exp_eq_exp_ℝ, Rat.smul_def, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp (-t * μ)
  exact hexp.smul_const (G.lapSpectralProj μ)

/-- Entrywise spectral decomposition of `G.heatKernel t` over `G.lapSpectrumFinset`. -/
theorem heatKernel_apply_eq_sum_lapSpectralProj (t : ℝ) (u v : V) :
    G.heatKernel t u v =
      ∑ μ ∈ G.lapSpectrumFinset, Real.exp (-t * μ) * G.lapSpectralProj μ u v := by
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
    congrArg (fun M : Matrix V V ℝ ↦ M u v) (G.heatKernel_eq_sum_lapSpectralProj t)

/-- Spectral time-derivative formula for `s ↦ G.heatKernel s u v`. -/
theorem hasDerivAt_heatKernel_apply (t : ℝ) (u v : V) :
    HasDerivAt (fun s ↦ G.heatKernel s u v)
      (∑ μ ∈ G.lapSpectrumFinset, (-μ * Real.exp (-t * μ)) * G.lapSpectralProj μ u v) t := by
  have hfun : (fun s ↦ G.heatKernel s u v) =
      fun s ↦ ∑ μ ∈ G.lapSpectrumFinset, Real.exp (-s * μ) * G.lapSpectralProj μ u v :=
    funext fun s ↦ G.heatKernel_apply_eq_sum_lapSpectralProj s u v
  rw [hfun]
  refine HasDerivAt.fun_sum fun μ _ ↦ ?_
  have h_id : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have hlin : HasDerivAt (fun s : ℝ ↦ -s * μ) (-μ) t := by
    simpa using (h_id.neg).mul_const μ
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * μ)) (-μ * Real.exp (-t * μ)) t := by
    simpa [mul_comm] using hlin.exp
  exact hexp.mul_const (G.lapSpectralProj μ u v)

/-- **Heat equation** in `HasDerivAt` form: `d/ds (H_s(u, v))|_{s = t} = -(L * H_t)(u, v)`. -/
theorem hasDerivAt_heatKernel_apply_neg_lapMatrix_mul (t : ℝ) (u v : V) :
    HasDerivAt (fun s ↦ G.heatKernel s u v) (-(G.lapMatrix ℝ * G.heatKernel t) u v) t := by
  have hrhs : -(G.lapMatrix ℝ * G.heatKernel t) u v =
      ∑ μ ∈ G.lapSpectrumFinset, (-μ * Real.exp (-t * μ)) * G.lapSpectralProj μ u v := by
    have hmul : G.lapMatrix ℝ * G.heatKernel t =
        ∑ μ ∈ G.lapSpectrumFinset, (μ * Real.exp (-t * μ)) • G.lapSpectralProj μ := by
      rw [G.heatKernel_eq_sum_lapSpectralProj, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Matrix.mul_smul, G.lapMatrix_mul_lapSpectralProj, smul_smul, mul_comm]
    rw [hmul]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs]
  exact G.hasDerivAt_heatKernel_apply t u v

/-- **Heat equation** in `deriv` form: `deriv (fun s ↦ G.heatKernel s u v) t = -(L * H_t)(u, v)`. -/
theorem deriv_heatKernel_apply (t : ℝ) (u v : V) :
    deriv (fun s ↦ G.heatKernel s u v) t = -(G.lapMatrix ℝ * G.heatKernel t) u v :=
  (G.hasDerivAt_heatKernel_apply_neg_lapMatrix_mul t u v).deriv

/-- Every diagonal entry of `G.heatKernel t` is strictly positive for all `t : ℝ`. -/
theorem heatKernel_diag_pos (t : ℝ) (u : V) : 0 < G.heatKernel t u u := by
  have hhalf : G.heatKernel t u u =
      ∑ w : V, G.heatKernel (t / 2) u w * G.heatKernel (t / 2) w u := by
    have h := congrArg (fun M : Matrix V V ℝ ↦ M u u) (G.heatKernel_add (t / 2) (t / 2))
    simpa [add_halves, Matrix.mul_apply] using h
  have hsq : G.heatKernel t u u = ∑ w : V, (G.heatKernel (t / 2) u w) ^ 2 := by
    rw [hhalf]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [G.heatKernel_apply_comm (t / 2) w u, sq]
  have hnonneg : 0 ≤ G.heatKernel t u u := hsq ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hall : ∀ w : V, G.heatKernel (t / 2) u w = 0 := fun w ↦ sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      (hsq.symm.trans hzero.symm) w (Finset.mem_univ w)
  have hinv : (G.heatKernel (t / 2) * G.heatKernel (-(t / 2))) u u = 1 := by
    rw [← G.heatKernel_add, add_neg_cancel, G.heatKernel_zero, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hinv
  have hsum_zero : ∑ w : V, G.heatKernel (t / 2) u w * G.heatKernel (-(t / 2)) w u = 0 :=
    Finset.sum_eq_zero fun w _ ↦ by rw [hall w, zero_mul]
  exact zero_ne_one (hsum_zero.symm.trans hinv)

/-- **Mass conservation**: every row of `G.heatKernel t` sums to `1`. -/
theorem sum_heatKernel_row_eq_one (t : ℝ) (u : V) : ∑ v : V, G.heatKernel t u v = 1 := by
  have : Nonempty V := ⟨u⟩
  have h0 : (0 : ℝ) ∈ G.lapSpectrumFinset := G.zero_mem_lapSpectrumFinset
  have hrow : ∑ v : V, G.heatKernel t u v = (G.heatKernel t *ᵥ (1 : V → ℝ)) u := by
    simp [Matrix.mulVec, dotProduct]
  have hproj0 : G.lapSpectralProj 0 *ᵥ (1 : V → ℝ) = 1 := G.lapSpectralProj_mulVec_eq_self
    (by rw [zero_smul]; exact G.lapMatrix_mulVec_one_eq_zero ℝ)
  rw [hrow, G.heatKernel_eq_sum_lapSpectralProj, Matrix.sum_mulVec, Finset.sum_eq_single 0]
  · simp [hproj0]
  · intro μ _ hne
    rw [Matrix.smul_mulVec, ← hproj0, Matrix.mulVec_mulVec,
      G.lapSpectralProj_mul_lapSpectralProj_of_ne hne, Matrix.zero_mulVec, smul_zero]
  · intro hnot; exact absurd h0 hnot

end HeatKernel

section HeatKernelErgodicAndIso

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Ergodic convergence of the heat kernel**: on a connected graph `G`, `H_t(u, v) → |V|⁻¹`. -/
theorem Connected.tendsto_heatKernel_atTop {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (u v : V) :
    Filter.Tendsto (fun t : ℝ ↦ G.heatKernel t u v) Filter.atTop
      (𝓝 (Fintype.card V : ℝ)⁻¹) := by
  have : Nonempty V := hG.nonempty
  have h0 : (0 : ℝ) ∈ G.lapSpectrumFinset := G.zero_mem_lapSpectrumFinset
  have hsplit (t : ℝ) : G.heatKernel t u v =
      (Fintype.card V : ℝ)⁻¹ +
        ∑ μ ∈ G.lapSpectrumFinset.erase 0, Real.exp (-t * μ) * G.lapSpectralProj μ u v := by
    rw [G.heatKernel_apply_eq_sum_lapSpectralProj, ← Finset.add_sum_erase _ _ h0, mul_zero,
      Real.exp_zero, one_mul, hG.lapSpectralProj_zero_apply]
  have hsum_zero : ∀ S : Finset ℝ, (∀ μ ∈ S, 0 < μ) →
      Filter.Tendsto (fun t : ℝ ↦ ∑ μ ∈ S, Real.exp (-t * μ) * G.lapSpectralProj μ u v)
        Filter.atTop (𝓝 0) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert μ S hnot ih =>
      intro hpos
      have hμ := hpos μ (Finset.mem_insert_self μ S)
      have hbot : Filter.Tendsto (fun t : ℝ ↦ -t * μ) Filter.atTop Filter.atBot := by
        simpa only [Function.comp_def, id_eq, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.atTop_mul_const hμ Filter.tendsto_id)
      have hterm : Filter.Tendsto
          (fun t : ℝ ↦ Real.exp (-t * μ) * G.lapSpectralProj μ u v) Filter.atTop (𝓝 0) := by
        simpa only [Function.comp_def, zero_mul] using
          (Real.tendsto_exp_atBot.comp hbot).mul_const (G.lapSpectralProj μ u v)
      simp_rw [Finset.sum_insert hnot]
      simpa using hterm.add (ih fun ν hν ↦ hpos ν (Finset.mem_insert_of_mem hν))
  simp_rw [hsplit]
  simpa only [add_zero] using (tendsto_const_nhds (x := (Fintype.card V : ℝ)⁻¹)).add
    (hsum_zero _ fun μ hμ ↦ lt_of_le_of_ne
      (G.lapSpectrumFinset_nonneg (Finset.mem_of_mem_erase hμ)) (Finset.mem_erase.mp hμ).1.symm)

/-- Graph isomorphisms preserve entries of `heatKernel`. -/
@[simp, grind =]
theorem Iso.heatKernel_apply {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (t : ℝ) (u v : V) :
    H.heatKernel t (e u) (e v) = G.heatKernel t u v := by
  let φ : Matrix V V ℝ ≃ₐ[ℚ] Matrix W W ℝ := Matrix.reindexAlgEquiv ℚ ℝ e.toEquiv
  have hφ_cont : Continuous φ := by
    change Continuous fun M : Matrix V V ℝ ↦ Matrix.of fun y₁ y₂ ↦ M (e.symm y₁) (e.symm y₂)
    fun_prop
  have hφs_cont : Continuous φ.symm := by
    change Continuous fun M : Matrix W W ℝ ↦ Matrix.of fun x₁ x₂ ↦ M (e x₁) (e x₂)
    fun_prop
  have hφ_lap : φ ((-t) • G.lapMatrix ℝ) = (-t) • H.lapMatrix ℝ := by
    rw [← e.reindex_lapMatrix (R := ℝ)]
    ext y₁ y₂
    simp only [φ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.smul_apply]
    rfl
  have htsum : φ (∑' k : ℕ, (k.factorial : ℚ)⁻¹ • ((-t) • G.lapMatrix ℝ) ^ k) =
      ∑' k : ℕ, φ ((k.factorial : ℚ)⁻¹ • ((-t) • G.lapMatrix ℝ) ^ k) :=
    Function.LeftInverse.map_tsum
      (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • ((-t) • G.lapMatrix ℝ) ^ k)
      hφ_cont hφs_cont φ.left_inv
  have hmat : φ (G.heatKernel t) = H.heatKernel t := by
    rw [heatKernel_def, heatKernel_def, NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
    refine htsum.trans (tsum_congr fun k ↦ ?_)
    rw [map_smul, map_pow, hφ_lap]
  have hentry := congrArg (fun M : Matrix W W ℝ ↦ M (e u) (e v)) hmat.symm
  simp only [φ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply] at hentry
  change H.heatKernel t (e u) (e v) = G.heatKernel t (e.symm (e u)) (e.symm (e v)) at hentry
  rwa [e.symm_apply_apply, e.symm_apply_apply] at hentry

end HeatKernelErgodicAndIso

/-! ### 3. Normalized Heat Diffusion and the MNHD Property -/

section NormalizedHeatDiffusion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **normalized heat kernel** `r_t(u, v) = H_t(u, v) / H_t(u, u)`. -/
noncomputable def normalizedHeatKernel (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ)
    (u v : V) : ℝ :=
  G.heatKernel t u v / G.heatKernel t u u

/-- Unapplied definitional expansion of `SimpleGraph.normalizedHeatKernel`. -/
theorem normalizedHeatKernel_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.normalizedHeatKernel = fun t u v ↦ G.heatKernel t u v / G.heatKernel t u u := by rfl

/-- Applied formula for `SimpleGraph.normalizedHeatKernel`. -/
theorem normalizedHeatKernel_apply (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (u v : V) :
    G.normalizedHeatKernel t u v = G.heatKernel t u v / G.heatKernel t u u := by rfl

/-- At `v = u`, `G.normalizedHeatKernel t u u = 1` for all `t : ℝ`. -/
@[simp, grind =]
theorem normalizedHeatKernel_self (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (u : V) :
    G.normalizedHeatKernel t u u = 1 :=
  div_self (ne_of_gt (G.heatKernel_diag_pos t u))

/-- At time `0`, `G.normalizedHeatKernel 0 u v = 0` for all `u ≠ v`. -/
@[simp]
theorem normalizedHeatKernel_zero_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : u ≠ v) : G.normalizedHeatKernel 0 u v = 0 := by
  rw [normalizedHeatKernel_apply, G.heatKernel_zero, Matrix.one_apply_ne huv, Matrix.one_apply_eq,
    zero_div]

/-- On a connected graph `G`, `G.normalizedHeatKernel t u v → 1` as `t → ∞`. -/
theorem Connected.tendsto_normalizedHeatKernel_atTop {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (u v : V) :
    Filter.Tendsto (fun t : ℝ ↦ G.normalizedHeatKernel t u v) Filter.atTop (𝓝 1) := by
  have : Nonempty V := hG.nonempty
  have hinv_ne : (Fintype.card V : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [← div_self hinv_ne]
  exact ((hG.tendsto_heatKernel_atTop u v).div (hG.tendsto_heatKernel_atTop u u) hinv_ne).congr
    fun t ↦ (G.normalizedHeatKernel_apply t u v).symm

/-- Graph isomorphisms preserve `normalizedHeatKernel`. -/
@[simp, grind =]
theorem Iso.normalizedHeatKernel_apply {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (t : ℝ) (u v : V) :
    H.normalizedHeatKernel t (e u) (e v) = G.normalizedHeatKernel t u v := by
  rw [SimpleGraph.normalizedHeatKernel_apply, SimpleGraph.normalizedHeatKernel_apply,
    e.heatKernel_apply, e.heatKernel_apply]

/-- `G` satisfies **monotonic normalized heat diffusion (MNHD)** if for all `u ≠ v`,
`t ↦ G.normalizedHeatKernel t u v` is monotone nondecreasing on `[0, ∞)`. -/
def HasMonotonicNormalizedHeatDiffusion (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0)

/-- Definitional expansion of `SimpleGraph.HasMonotonicNormalizedHeatDiffusion`. -/
theorem hasMonotonicNormalizedHeatDiffusion_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.HasMonotonicNormalizedHeatDiffusion =
      (∀ ⦃u v : V⦄, u ≠ v → MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0)) :=
  by rfl

/-- Logical equivalence unfolding `SimpleGraph.HasMonotonicNormalizedHeatDiffusion`. -/
theorem hasMonotonicNormalizedHeatDiffusion_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.HasMonotonicNormalizedHeatDiffusion ↔
      ∀ ⦃u v : V⦄, u ≠ v → MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0) :=
  by rfl

/-- Graph isomorphisms preserve `HasMonotonicNormalizedHeatDiffusion`. -/
theorem Iso.hasMonotonicNormalizedHeatDiffusion_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    H.HasMonotonicNormalizedHeatDiffusion ↔ G.HasMonotonicNormalizedHeatDiffusion := by
  simp only [SimpleGraph.hasMonotonicNormalizedHeatDiffusion_iff]
  refine ⟨fun hH u v huv s hs t ht hst ↦ ?_, fun hG y₁ y₂ hy s hs t ht hst ↦ ?_⟩
  · simpa only [e.normalizedHeatKernel_apply] using hH (e.injective.ne huv) hs ht hst
  · dsimp only
    rw [← e.apply_symm_apply y₁, ← e.apply_symm_apply y₂, e.normalizedHeatKernel_apply,
      e.normalizedHeatKernel_apply]
    exact hG (e.symm.injective.ne hy) hs ht hst

end NormalizedHeatDiffusion

/-! ### 4. Explicit Heat Kernel Formulas and Examples -/

section ExplicitExamples

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On the empty graph `⊥`, the heat kernel equals `1` at all times `t : ℝ`. -/
@[simp]
theorem heatKernel_bot (t : ℝ) : (⊥ : SimpleGraph V).heatKernel t = 1 := by
  simp [heatKernel_def, NormedSpace.exp_zero]

/-- Explicit closed-form heat kernel on the complete graph `⊤ : SimpleGraph V`. -/
theorem heatKernel_top_apply [Nonempty V] (t : ℝ) (u v : V) :
    (⊤ : SimpleGraph V).heatKernel t u v =
      if u = v then
        (1 + ((Fintype.card V : ℝ) - 1) * Real.exp (-t * (Fintype.card V : ℝ))) /
          (Fintype.card V : ℝ)
      else
        (1 - Real.exp (-t * (Fintype.card V : ℝ))) / (Fintype.card V : ℝ) := by
  let n : ℝ := Fintype.card V
  have hn_ne : n ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  let J : Matrix V V ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  let P₀ : Matrix V V ℝ := n⁻¹ • J
  let P₁ : Matrix V V ℝ := 1 - P₀
  have hJJ : J * J = n • J := by ext a b; simp [J, Matrix.mul_apply, n]
  have hP₁_idem : P₁ * P₁ = P₁ := by
    have hP₀_idem : P₀ * P₀ = P₀ := by
      rw [smul_mul_smul_comm, hJJ, smul_smul, mul_assoc, inv_mul_cancel₀ hn_ne, mul_one]
    calc
      P₁ * P₁ = 1 - P₀ - P₀ + P₀ * P₀ := by dsimp [P₁]; noncomm_ring
      _ = P₁ := by rw [hP₀_idem, sub_add_cancel]
  have hP₁_pow (m : ℕ) : P₁ ^ (m + 1) = P₁ := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, hP₁_idem]
  have hlap : (⊤ : SimpleGraph V).lapMatrix ℝ = n • P₁ := by
    rw [SimpleGraph.lapMatrix_top ℝ]; ext a b
    by_cases hab : a = b
    · subst hab; simp [P₁, P₀, J, n, Matrix.natCast_apply, mul_sub]
    · simp [P₁, P₀, J, n, hab, Matrix.natCast_apply]
  have hterm (k : ℕ) :
      (k.factorial : ℚ)⁻¹ • ((-t) • (⊤ : SimpleGraph V).lapMatrix ℝ) ^ k =
        ((k.factorial : ℚ)⁻¹ • (-t * 0) ^ k) • P₀ +
          ((k.factorial : ℚ)⁻¹ • (-t * n) ^ k) • P₁ := by
    have hpow : ((-t) • (⊤ : SimpleGraph V).lapMatrix ℝ) ^ k =
        (-t * 0) ^ k • P₀ + (-t * n) ^ k • P₁ := by
      cases k with
      | zero => simp [P₁]
      | succ m =>
        rw [hlap, smul_smul, smul_pow, hP₁_pow, mul_zero, zero_pow (Nat.succ_ne_zero m),
          zero_smul, zero_add]
    rw [hpow]; ext a b; simp [Matrix.smul_apply, smul_eq_mul, Rat.smul_def]; ring
  have hexp_mat : (⊤ : SimpleGraph V).heatKernel t =
      Real.exp (-t * 0) • P₀ + Real.exp (-t * n) • P₁ := by
    rw [heatKernel_def, NormedSpace.exp_eq_tsum_rat]; simp_rw [hterm]
    have h₀ : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (-t * 0) ^ k) (Real.exp (-t * 0)) := by
      simpa [Real.exp_eq_exp_ℝ, Rat.smul_def, div_eq_inv_mul] using
        NormedSpace.expSeries_div_hasSum_exp (-t * 0)
    have h₁ : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (-t * n) ^ k) (Real.exp (-t * n)) := by
      simpa [Real.exp_eq_exp_ℝ, Rat.smul_def, div_eq_inv_mul] using
        NormedSpace.expSeries_div_hasSum_exp (-t * n)
    exact ((h₀.smul_const P₀).add (h₁.smul_const P₁)).tsum_eq
  have hentry := congrArg (fun M : Matrix V V ℝ ↦ M u v) hexp_mat
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, mul_zero, Real.exp_zero,
    one_smul, smul_eq_mul, P₁, P₀, J, Matrix.of_apply] at hentry
  rw [hentry]
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte, Matrix.one_apply_eq, n]; field_simp [hn_ne]
  · simp only [huv, ↓reduceIte, Matrix.one_apply_ne huv, zero_sub, mul_neg, n]
    field_simp [hn_ne]; ring

/-- Every complete graph `(⊤ : SimpleGraph V)` satisfies monotonic normalized heat diffusion. -/
theorem hasMonotonicNormalizedHeatDiffusion_top :
    (⊤ : SimpleGraph V).HasMonotonicNormalizedHeatDiffusion := by
  intro u v huv s hs t ht hst
  have : Nonempty V := ⟨u⟩
  have : Nontrivial V := ⟨⟨u, v, huv⟩⟩
  let n : ℝ := Fintype.card V
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hn_two : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hcard
  have hn_pos : 0 < n := by linarith
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  have hformula (r : ℝ) :
      (⊤ : SimpleGraph V).normalizedHeatKernel r u v =
        1 - n / (Real.exp (r * n) + n - 1) := by
    rw [normalizedHeatKernel_apply, heatKernel_top_apply, heatKernel_top_apply]
    simp only [huv, ↓reduceIte]
    let e := Real.exp (-r * n)
    let E := Real.exp (r * n)
    have hE_pos : 0 < E := Real.exp_pos _
    have heE : e * E = 1 := by
      dsimp [e, E]; rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hdenE : 0 < E + n - 1 := by linarith
    have hden_e_pos : 0 < 1 + (n - 1) * e := by
      have hprod : (1 + (n - 1) * e) * E = E + n - 1 := by
        calc (1 + (n - 1) * e) * E = E + (n - 1) * (e * E) := by ring
          _ = E + n - 1 := by rw [heE]; ring
      nlinarith
    change ((1 - e) / n) / ((1 + (n - 1) * e) / n) = 1 - n / (E + n - 1)
    rw [div_div_div_cancel_right₀ hn_ne, one_sub_div (ne_of_gt hdenE),
      div_eq_div_iff (ne_of_gt hden_e_pos) (ne_of_gt hdenE)]
    calc (1 - e) * (E + n - 1)
        = (E + n - 1 - n) * (1 + (n - 1) * e) + n * (1 - e * E) := by ring
      _ = (E + n - 1 - n) * (1 + (n - 1) * e) := by rw [heE]; ring
  dsimp only
  rw [hformula s, hformula t]
  have hexp_le : Real.exp (s * n) ≤ Real.exp (t * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst hn_pos.le)
  have hs_den : 0 < Real.exp (s * n) + n - 1 := by linarith [Real.exp_pos (s * n)]
  have hdiv : n / (Real.exp (t * n) + n - 1) ≤ n / (Real.exp (s * n) + n - 1) :=
    div_le_div_of_nonneg_left hn_pos.le hs_den (by linarith)
  linarith

/-- The complete graph `K_3 = (⊤ : SimpleGraph (Fin 3))` satisfies MNHD. -/
theorem hasMonotonicNormalizedHeatDiffusion_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).HasMonotonicNormalizedHeatDiffusion :=
  hasMonotonicNormalizedHeatDiffusion_top

/-- On the disconnected graph `(⊥ : SimpleGraph (Fin 2))`, `r_t(0, 1)` does not tend to `1`. -/
theorem not_tendsto_normalizedHeatKernel_atTop_bot_fin_two :
    ¬ Filter.Tendsto (fun t : ℝ ↦ (⊥ : SimpleGraph (Fin 2)).normalizedHeatKernel t 0 1)
      Filter.atTop (𝓝 1) := by
  have hzero : (fun t : ℝ ↦ (⊥ : SimpleGraph (Fin 2)).normalizedHeatKernel t 0 1) =
      fun _ ↦ (0 : ℝ) := funext fun t ↦ by simp [normalizedHeatKernel_apply]
  rw [hzero]
  exact fun htend ↦ zero_ne_one (tendsto_nhds_unique tendsto_const_nhds htend)

end ExplicitExamples

end SimpleGraph
