module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Orthogonal Spectral Projections and Vertex Eigenvalue Support of Simple Graphs

This module develops the real orthogonal spectral projections `SimpleGraph.spectralProj` and
vertex eigenvalue support `SimpleGraph.eigenvalueSupport` of finite simple graphs on top of
Mathlib's `SimpleGraph.adjMatrix`, `Matrix.IsHermitian.eigenvectorBasis`, `EuclideanSpace ℝ V`,
and `Submodule.starProjection`.

For each finite simple graph `G` on `V` and each real scalar `θ : ℝ`, we define the canonical
basis-free Euclidean eigenspace `G.adjEuclideanEigenspace θ` as the kernel of
`Matrix.toEuclideanLin (G.adjMatrix ℝ) - θ • LinearMap.id`, and define `G.spectralProj θ` as
the real matrix of its orthogonal projection `Submodule.starProjection`.

## Main declarations

- **Euclidean eigenspaces**: `SimpleGraph.adjEuclideanEigenspace`,
  `SimpleGraph.mem_adjEuclideanEigenspace_iff`, `SimpleGraph.adjEuclideanEigenspace_eq_eigenspace`,
  `SimpleGraph.finrank_adjEuclideanEigenspace_eq_count_roots`,
  `SimpleGraph.isOrtho_adjEuclideanEigenspace`.
- **Orthogonal spectral projections**: `SimpleGraph.spectralProj`,
  `SimpleGraph.spectralProj_isSymm`, `SimpleGraph.spectralProj_transpose`,
  `SimpleGraph.spectralProj_mul_self`, `SimpleGraph.spectralProj_mul_spectralProj_of_ne`,
  `SimpleGraph.adjMatrix_mul_spectralProj`, `SimpleGraph.spectralProj_mul_adjMatrix`,
  `SimpleGraph.spectralProj_mulVec_eq_smul`, `SimpleGraph.spectralProj_mulVec_eq_self`,
  `SimpleGraph.spectralProj_mulVec_eq_of_eigenvector`,
  `SimpleGraph.spectralProj_eq_zero_of_notMem`, `SimpleGraph.sum_spectralProj_eq_one`,
  `SimpleGraph.sum_smul_spectralProj_eq_adjMatrix`,
  `SimpleGraph.sum_pow_smul_spectralProj_eq_adjMatrix_pow`,
  `SimpleGraph.aeval_eq_sum_eval_smul_spectralProj`, `SimpleGraph.spectralProj_diag_nonneg`,
  `SimpleGraph.spectralProj_mulVec_single_eq_zero_iff`, `SimpleGraph.spectralProj_apply_sq_le`,
  `SimpleGraph.trace_spectralProj_eq_count_roots`,
  `SimpleGraph.spectralProj_apply_of_finrank_eq_one`,
  `SimpleGraph.spectralProj_apply_of_count_roots_eq_one`.
- **Symmetries & bipartite reflection**: `SimpleGraph.Iso.spectralProj_apply`,
  `SimpleGraph.Coloring.spectralProj_neg_apply`, `SimpleGraph.Coloring.spectralProj_neg_diag`,
  `SimpleGraph.Colorable.spectralProj_neg_diag`.
- **Vertex eigenvalue support**: `SimpleGraph.eigenvalueSupport`,
  `SimpleGraph.mem_eigenvalueSupport_iff`,
  `SimpleGraph.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero`,
  `SimpleGraph.mem_eigenvalueSupport_iff_spectralProj_diag_pos`,
  `SimpleGraph.eigenvalueSupport_subset_roots`, `SimpleGraph.eigenvalueSupport_nonempty`,
  `SimpleGraph.sum_spectralProj_eigenvalueSupport_diag`,
  `SimpleGraph.Iso.eigenvalueSupport_apply`, `SimpleGraph.Colorable.neg_mem_eigenvalueSupport_iff`.
- **Concrete witnesses**: `SimpleGraph.spectralProj_pathGraph_two_one`,
  `SimpleGraph.spectralProj_pathGraph_two_neg_one`,
  `SimpleGraph.eigenvalueSupport_pathGraph_two_zero`,
  `SimpleGraph.spectralProj_pathGraph_three_zero`,
  `SimpleGraph.zero_notMem_eigenvalueSupport_pathGraph_three_one`,
  `SimpleGraph.zero_mem_eigenvalueSupport_pathGraph_three_zero`.

## References

* Alessio Franci, Anastasia Bizyaeva, Shinkyu Park, Naomi Ehrich Leonard, *Analysis and control
  of agreement and disagreement opinion cascades*, arXiv:2103.12223 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

private lemma adjMatrix_real_isHermitian {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_adjMatrix]

private def colorSign {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool) (u : V) : ℝ :=
  if c u then 1 else -1

private lemma colorSign_mul_self {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool) (u : V) :
    colorSign c u * colorSign c u = 1 := by
  unfold colorSign; cases c u <;> norm_num

private lemma colorSign_mul_eq_ite {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    (u v : V) :
    colorSign c u * colorSign c v = if c u = c v then 1 else -1 := by
  unfold colorSign; cases c u <;> cases c v <;> norm_num

private lemma colorSign_adj {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool) {u v : V}
    (h : G.Adj u v) :
    colorSign c v = -colorSign c u := by
  have hne : c u ≠ c v := c.valid h
  unfold colorSign
  cases hcu : c u <;> cases hcv : c v <;> simp [hcu, hcv] at hne ⊢

private lemma adjMatrix_mulVec_comp_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (z : W → ℝ) (x : V) :
    (G.adjMatrix ℝ *ᵥ (z ∘ e)) x = (H.adjMatrix ℝ *ᵥ z) (e x) := by
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Function.comp_apply]
  rw [← Fintype.sum_equiv e.toEquiv _ (fun y ↦ (if H.Adj (e x) y then (1 : ℝ) else 0) * z y)]
  intro u; simp [e.map_rel_iff]

private lemma adjMatrix_mulVec_colorSign {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : G.Coloring Bool) (x : V → ℝ) (u : V) :
    (G.adjMatrix ℝ *ᵥ (fun w ↦ colorSign c w * x w)) u =
      -colorSign c u * (G.adjMatrix ℝ *ᵥ x) u := by
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hadj : G.Adj u w
  · simp only [hadj, ↓reduceIte, one_mul, colorSign_adj c hadj]
  · simp [hadj]

section SpectralProjection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 1. Euclidean Adjacency Eigenspaces -/

/-- The real Euclidean `θ`-eigenspace of the adjacency matrix of a finite simple graph `G`,
defined canonically as the kernel of `Matrix.toEuclideanLin (G.adjMatrix ℝ) - θ • LinearMap.id`. -/
noncomputable def adjEuclideanEigenspace (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ V) :=
  LinearMap.ker (Matrix.toEuclideanLin (G.adjMatrix ℝ) - θ • LinearMap.id)

/-- Definitional expansion of `SimpleGraph.adjEuclideanEigenspace`. -/
theorem adjEuclideanEigenspace_def (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    G.adjEuclideanEigenspace θ =
      LinearMap.ker (Matrix.toEuclideanLin (G.adjMatrix ℝ) - θ • LinearMap.id) := by
  rfl

/-- Membership in `G.adjEuclideanEigenspace θ` is equivalent to the real adjacency eigenvector
equation `G.adjMatrix ℝ *ᵥ ⇑x = θ • ⇑x`. -/
@[simp, grind =]
theorem mem_adjEuclideanEigenspace_iff (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ)
    (x : EuclideanSpace ℝ V) :
    x ∈ G.adjEuclideanEigenspace θ ↔ G.adjMatrix ℝ *ᵥ ⇑x = θ • ⇑x := by
  rw [adjEuclideanEigenspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, Matrix.toLpLin_apply]
  exact ⟨fun h ↦ by simpa using congrArg WithLp.ofLp h,
    fun h ↦ by ext v; simpa using congrFun h v⟩

/-- `G.adjEuclideanEigenspace θ` coincides with Mathlib's `Module.End.eigenspace` of
`Matrix.toEuclideanLin (G.adjMatrix ℝ)`. -/
theorem adjEuclideanEigenspace_eq_eigenspace (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    G.adjEuclideanEigenspace θ =
      Module.End.eigenspace (Matrix.toEuclideanLin (G.adjMatrix ℝ)) θ := by
  ext x
  rw [adjEuclideanEigenspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, Module.End.mem_eigenspace_iff]

/-- The geometric multiplicity `Module.finrank ℝ (G.adjEuclideanEigenspace θ)` equals the algebraic
multiplicity `((G.adjMatrix ℝ).charpoly).roots.count θ`. -/
theorem finrank_adjEuclideanEigenspace_eq_count_roots (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℝ) :
    Module.finrank ℝ (G.adjEuclideanEigenspace θ) =
      ((G.adjMatrix ℝ).charpoly).roots.count θ := by
  have hA := adjMatrix_real_isHermitian G
  rw [adjEuclideanEigenspace_eq_eigenspace,
    ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).card_filter_eigenvalues_eq
      finrank_euclideanSpace θ,
    hA.roots_charpoly_eq_eigenvalues₀, Multiset.count_map]
  simp only [Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, Function.id_comp,
    Finset.card_def, Finset.filter_val, id_eq]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- `G.adjEuclideanEigenspace θ` is trivial if and only if `θ` is not a root of
`(G.adjMatrix ℝ).charpoly`. -/
theorem adjEuclideanEigenspace_eq_bot_iff (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    G.adjEuclideanEigenspace θ = ⊥ ↔ θ ∉ ((G.adjMatrix ℝ).charpoly).roots.toFinset := by
  rw [← Submodule.finrank_eq_zero, G.finrank_adjEuclideanEigenspace_eq_count_roots,
    Multiset.count_eq_zero, Multiset.mem_toFinset]

/-- Distinct Euclidean adjacency eigenspaces of a finite simple graph are orthogonal. -/
theorem isOrtho_adjEuclideanEigenspace (G : SimpleGraph V) [DecidableRel G.Adj] {θ μ : ℝ}
    (hne : θ ≠ μ) :
    G.adjEuclideanEigenspace θ ⟂ G.adjEuclideanEigenspace μ := by
  have hsym : (Matrix.toEuclideanLin (G.adjMatrix ℝ)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (adjMatrix_real_isHermitian G)
  rw [adjEuclideanEigenspace_eq_eigenspace, adjEuclideanEigenspace_eq_eigenspace]
  intro x hx y hy
  exact hsym.orthogonalFamily_eigenspaces hne.symm ⟨y, hy⟩ ⟨x, hx⟩

/-! ### 2. Real Orthogonal Spectral Projections -/

/-- The real orthogonal spectral projection matrix `E_θ` of a finite simple graph `G` for a scalar
`θ : ℝ`, defined as the matrix of `Submodule.starProjection` onto `G.adjEuclideanEigenspace θ`. -/
noncomputable def spectralProj (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    Matrix V V ℝ :=
  Matrix.toEuclideanLin.symm (G.adjEuclideanEigenspace θ).starProjection.toLinearMap

/-- Definitional expansion of `SimpleGraph.spectralProj`. -/
theorem spectralProj_def (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    G.spectralProj θ =
      Matrix.toEuclideanLin.symm (G.adjEuclideanEigenspace θ).starProjection.toLinearMap := by
  rfl

/-- Applying `Matrix.toEuclideanLin` to `G.spectralProj θ` recovers the orthogonal projection onto
`G.adjEuclideanEigenspace θ`. -/
@[simp]
theorem toEuclideanLin_spectralProj (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    Matrix.toEuclideanLin (G.spectralProj θ) =
      (G.adjEuclideanEigenspace θ).starProjection.toLinearMap := by
  rw [spectralProj_def]
  exact Matrix.toEuclideanLin.apply_symm_apply _

/-- Action of `G.spectralProj θ` on a vector `v : V → ℝ` lifted into `EuclideanSpace ℝ V`. -/
theorem toLp_spectralProj_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (v : V → ℝ) :
    WithLp.toLp 2 (G.spectralProj θ *ᵥ v) =
      (G.adjEuclideanEigenspace θ).starProjection (WithLp.toLp 2 v) := by
  have h := LinearMap.congr_fun (G.toEuclideanLin_spectralProj θ) (WithLp.toLp 2 v)
  simpa only [Matrix.toLpLin_apply, ContinuousLinearMap.coe_coe] using h

/-- Entrywise formula for `G.spectralProj θ` via `Submodule.starProjection` on standard basis
vectors. -/
theorem spectralProj_apply (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u v : V) :
    G.spectralProj θ u v =
      ((G.adjEuclideanEigenspace θ).starProjection (WithLp.toLp 2 (Pi.single v 1))) u := by
  have h := congrArg (fun x : EuclideanSpace ℝ V ↦ x u)
    (G.toLp_spectralProj_mulVec θ (Pi.single v 1))
  simpa [Matrix.mulVec_single_one] using h

/-- Every spectral projection matrix `G.spectralProj θ` is Hermitian over `ℝ`. -/
theorem spectralProj_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    (G.spectralProj θ).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, G.toEuclideanLin_spectralProj]
  exact (G.adjEuclideanEigenspace θ).starProjection_isSymmetric

/-- Every spectral projection matrix `G.spectralProj θ` is symmetric. -/
theorem spectralProj_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    (G.spectralProj θ).IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
    G.spectralProj_isHermitian θ

/-- The transpose of `G.spectralProj θ` equals `G.spectralProj θ`. -/
@[simp, grind =]
theorem spectralProj_transpose (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    (G.spectralProj θ)ᵀ = G.spectralProj θ :=
  G.spectralProj_isSymm θ

private lemma spectralProj_symm_entry (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u v : V) :
    G.spectralProj θ u v = G.spectralProj θ v u := by
  have ht := congrArg (fun M : Matrix V V ℝ ↦ M v u) (G.spectralProj_transpose θ)
  simpa using ht

/-- Every spectral projection matrix is idempotent: `E_θ * E_θ = E_θ`. -/
@[simp, grind =]
theorem spectralProj_mul_self (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    G.spectralProj θ * G.spectralProj θ = G.spectralProj θ := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun x ↦ ?_
  have hmul : Matrix.toEuclideanLin (G.spectralProj θ * G.spectralProj θ) x =
      Matrix.toEuclideanLin (G.spectralProj θ) (Matrix.toEuclideanLin (G.spectralProj θ) x) := by
    simp
  rw [hmul, G.toEuclideanLin_spectralProj]
  simp only [ContinuousLinearMap.coe_coe]
  exact (G.adjEuclideanEigenspace θ).starProjection_eq_self_iff.mpr
    ((G.adjEuclideanEigenspace θ).starProjection_apply_mem x)

/-- Spectral projections for distinct scalars are mutually orthogonal: `E_θ * E_μ = 0` for
`θ ≠ μ`. -/
theorem spectralProj_mul_spectralProj_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] {θ μ : ℝ}
    (hne : θ ≠ μ) :
    G.spectralProj θ * G.spectralProj μ = 0 := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun x ↦ ?_
  have hmul : Matrix.toEuclideanLin (G.spectralProj θ * G.spectralProj μ) x =
      Matrix.toEuclideanLin (G.spectralProj θ) (Matrix.toEuclideanLin (G.spectralProj μ) x) := by
    simp
  rw [hmul, G.toEuclideanLin_spectralProj, G.toEuclideanLin_spectralProj, map_zero,
    LinearMap.zero_apply]
  have hcomp := (G.isOrtho_adjEuclideanEigenspace hne).starProjection_comp_starProjection
  simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hcomp x

/-- Product formula for two spectral projections: `E_θ * E_μ = if θ = μ then E_θ else 0`. -/
theorem spectralProj_mul_spectralProj (G : SimpleGraph V) [DecidableRel G.Adj] (θ μ : ℝ) :
    G.spectralProj θ * G.spectralProj μ = if θ = μ then G.spectralProj θ else 0 := by
  by_cases h : θ = μ
  · subst h; simp
  · simp [h, G.spectralProj_mul_spectralProj_of_ne h]

/-- The image of any vector under `G.spectralProj θ` is a `θ`-eigenvector of `G.adjMatrix ℝ`. -/
theorem spectralProj_mulVec_eq_smul (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (v : V → ℝ) :
    G.adjMatrix ℝ *ᵥ (G.spectralProj θ *ᵥ v) = θ • (G.spectralProj θ *ᵥ v) := by
  have hmem : WithLp.toLp 2 (G.spectralProj θ *ᵥ v) ∈ G.adjEuclideanEigenspace θ := by
    rw [G.toLp_spectralProj_mulVec]
    exact (G.adjEuclideanEigenspace θ).starProjection_apply_mem _
  simpa using (G.mem_adjEuclideanEigenspace_iff θ _).mp hmem

/-- Left multiplication of `G.spectralProj θ` by `G.adjMatrix ℝ` scales it by `θ`. -/
@[simp, grind =]
theorem adjMatrix_mul_spectralProj (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    G.adjMatrix ℝ * G.spectralProj θ = θ • G.spectralProj θ := by
  apply Matrix.ext_col
  intro v
  rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, G.spectralProj_mulVec_eq_smul,
    ← Matrix.smul_mulVec, Matrix.mulVec_single_one]

/-- Right multiplication of `G.spectralProj θ` by `G.adjMatrix ℝ` scales it by `θ`. -/
@[simp, grind =]
theorem spectralProj_mul_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    G.spectralProj θ * G.adjMatrix ℝ = θ • G.spectralProj θ := by
  have h := congrArg Matrix.transpose (G.adjMatrix_mul_spectralProj θ)
  simpa only [Matrix.transpose_mul, transpose_adjMatrix, spectralProj_transpose,
    Matrix.transpose_smul] using h

/-- Multiplying `G.spectralProj θ` on the left by `(G.adjMatrix ℝ) ^ k` scales it by `θ ^ k`. -/
theorem adjMatrix_pow_mul_spectralProj (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (k : ℕ) :
    (G.adjMatrix ℝ) ^ k * G.spectralProj θ = θ ^ k • G.spectralProj θ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, G.adjMatrix_mul_spectralProj,
      smul_smul, mul_comm, pow_succ']

/-- Every `θ`-eigenvector of `G.adjMatrix ℝ` is fixed by `G.spectralProj θ`. -/
theorem spectralProj_mulVec_eq_self (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} {v : V → ℝ}
    (hv : G.adjMatrix ℝ *ᵥ v = θ • v) :
    G.spectralProj θ *ᵥ v = v := by
  have hmem : WithLp.toLp 2 v ∈ G.adjEuclideanEigenspace θ :=
    (G.mem_adjEuclideanEigenspace_iff θ _).mpr hv
  have h := (G.adjEuclideanEigenspace θ).starProjection_eq_self_iff.mpr hmem
  rw [← G.toLp_spectralProj_mulVec] at h
  simpa using congrArg WithLp.ofLp h

/-- A vector `v` is fixed by `G.spectralProj θ` if and only if it is a `θ`-eigenvector of
`G.adjMatrix ℝ`. -/
theorem spectralProj_mulVec_eq_self_iff (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ)
    (v : V → ℝ) :
    G.spectralProj θ *ᵥ v = v ↔ G.adjMatrix ℝ *ᵥ v = θ • v :=
  ⟨fun h ↦ by rw [← h, G.spectralProj_mulVec_eq_smul], G.spectralProj_mulVec_eq_self⟩

/-- The residual `v - G.spectralProj θ *ᵥ v` is orthogonal to every `θ`-eigenvector of
`G.adjMatrix ℝ`. -/
theorem dotProduct_sub_spectralProj_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ}
    (v : V → ℝ) {z : V → ℝ} (hz : G.adjMatrix ℝ *ᵥ z = θ • z) :
    (v - G.spectralProj θ *ᵥ v) ⬝ᵥ z = 0 := by
  have hzmem : WithLp.toLp 2 z ∈ G.adjEuclideanEigenspace θ :=
    (G.mem_adjEuclideanEigenspace_iff θ _).mpr hz
  have h := (G.adjEuclideanEigenspace θ).starProjection_inner_eq_zero
    (WithLp.toLp 2 v) (WithLp.toLp 2 z) hzmem
  rw [← G.toLp_spectralProj_mulVec, ← WithLp.toLp_sub, PiLp.inner_apply] at h
  simpa [dotProduct, mul_comm] using h

/-- Uniqueness of the orthogonal spectral projection: if `w` is a `θ`-eigenvector of
`G.adjMatrix ℝ` such that `v - w` is orthogonal to every `θ`-eigenvector, then
`G.spectralProj θ *ᵥ v = w`. -/
theorem spectralProj_mulVec_eq_of_eigenvector (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ}
    {v w : V → ℝ} (hw : G.adjMatrix ℝ *ᵥ w = θ • w)
    (horth : ∀ z : V → ℝ, G.adjMatrix ℝ *ᵥ z = θ • z → (v - w) ⬝ᵥ z = 0) :
    G.spectralProj θ *ᵥ v = w := by
  have hwmem : WithLp.toLp 2 w ∈ G.adjEuclideanEigenspace θ :=
    (G.mem_adjEuclideanEigenspace_iff θ _).mpr hw
  have h := (G.adjEuclideanEigenspace θ).eq_starProjection_of_mem_of_inner_eq_zero hwmem
    fun z hz ↦ by
      have hz' : G.adjMatrix ℝ *ᵥ ⇑z = θ • ⇑z := (G.mem_adjEuclideanEigenspace_iff θ z).mp hz
      have horth' := horth (⇑z) hz'
      rw [← WithLp.toLp_sub, PiLp.inner_apply]
      simpa [dotProduct, mul_comm] using horth'
  rw [← G.toLp_spectralProj_mulVec] at h
  simpa using congrArg WithLp.ofLp h

/-- `G.spectralProj θ = 0` if and only if `θ` is not a root of `(G.adjMatrix ℝ).charpoly`. -/
theorem spectralProj_eq_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    G.spectralProj θ = 0 ↔ θ ∉ ((G.adjMatrix ℝ).charpoly).roots.toFinset := by
  rw [← G.adjEuclideanEigenspace_eq_bot_iff]
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hfix := G.spectralProj_mulVec_eq_self ((G.mem_adjEuclideanEigenspace_iff θ x).mp hx)
    rw [h, Matrix.zero_mulVec] at hfix
    ext u
    simpa using congrFun hfix.symm u
  · intro h
    apply Matrix.toEuclideanLin.injective
    rw [G.toEuclideanLin_spectralProj, map_zero, h]
    ext x
    simp

/-- Outside the spectrum `((G.adjMatrix ℝ).charpoly).roots.toFinset`, the spectral projection
vanishes identically. -/
theorem spectralProj_eq_zero_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ}
    (hθ : θ ∉ ((G.adjMatrix ℝ).charpoly).roots.toFinset) :
    G.spectralProj θ = 0 :=
  (G.spectralProj_eq_zero_iff θ).mpr hθ

/-! ### 3. Spectral Resolution, Diagonal Bounds, Trace, and Simple Eigenvalues -/

/-- **Resolution of the identity**: the orthogonal spectral projections over the distinct real
adjacency eigenvalues of `G` sum to `1`. -/
theorem sum_spectralProj_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, G.spectralProj θ = 1 := by
  let hA := adjMatrix_real_isHermitian G
  let S := ((G.adjMatrix ℝ).charpoly).roots.toFinset
  apply Matrix.toEuclideanLin.injective
  apply hA.eigenvectorBasis.toBasis.ext
  intro i
  have hmem : hA.eigenvalues i ∈ S := by
    rw [Multiset.mem_toFinset, hA.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  have heig := hA.mulVec_eigenvectorBasis i
  have hsum : (∑ θ ∈ S, G.spectralProj θ) *ᵥ ⇑(hA.eigenvectorBasis i) =
      ⇑(hA.eigenvectorBasis i) := by
    rw [Matrix.sum_mulVec, Finset.sum_eq_single (hA.eigenvalues i)]
    · exact G.spectralProj_mulVec_eq_self heig
    · intro θ _ hne
      rw [← G.spectralProj_mulVec_eq_self heig, Matrix.mulVec_mulVec,
        G.spectralProj_mul_spectralProj_of_ne hne, Matrix.zero_mulVec]
    · intro hnot; exact absurd hmem hnot
  simpa only [Matrix.toLpLin_apply, Matrix.one_mulVec, OrthonormalBasis.coe_toBasis]
    using congrArg (WithLp.toLp 2) hsum

/-- **Spectral decomposition of adjacency powers**:
`∑ θ ∈ roots.toFinset, θ ^ k • E_θ = (G.adjMatrix ℝ) ^ k`. -/
theorem sum_pow_smul_spectralProj_eq_adjMatrix_pow (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    ∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, θ ^ k • G.spectralProj θ =
      (G.adjMatrix ℝ) ^ k := by
  calc
    ∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, θ ^ k • G.spectralProj θ
        = ∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset,
            (G.adjMatrix ℝ) ^ k * G.spectralProj θ :=
          Finset.sum_congr rfl fun θ _ ↦ (G.adjMatrix_pow_mul_spectralProj θ k).symm
    _ = (G.adjMatrix ℝ) ^ k * ∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, G.spectralProj θ :=
          (Matrix.mul_sum _ _ _).symm
    _ = (G.adjMatrix ℝ) ^ k := by rw [G.sum_spectralProj_eq_one, Matrix.mul_one]

/-- **Spectral decomposition of the adjacency matrix**:
`∑ θ ∈ roots.toFinset, θ • E_θ = G.adjMatrix ℝ`. -/
theorem sum_smul_spectralProj_eq_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, θ • G.spectralProj θ = G.adjMatrix ℝ := by
  simpa using G.sum_pow_smul_spectralProj_eq_adjMatrix_pow 1

/-- **Polynomial functional calculus** for `G.adjMatrix ℝ`: for every real polynomial `p : ℝ[X]`,
`Polynomial.aeval (G.adjMatrix ℝ) p = ∑ θ ∈ roots.toFinset, p.eval θ • E_θ`. -/
theorem aeval_eq_sum_eval_smul_spectralProj (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    Polynomial.aeval (G.adjMatrix ℝ) p =
      ∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, p.eval θ • G.spectralProj θ := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, add_smul, Finset.sum_add_distrib, ihp, ihq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mul_smul, ← Finset.smul_sum,
      G.sum_pow_smul_spectralProj_eq_adjMatrix_pow]

/-- Each diagonal entry `(E_θ)_{u, u}` equals the sum of squares of the `u`-th column of `E_θ`. -/
theorem spectralProj_diag_eq_sum_sq (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u : V) :
    G.spectralProj θ u u = ∑ w : V, (G.spectralProj θ w u) ^ 2 := by
  have hsq := congrArg (fun M : Matrix V V ℝ ↦ M u u) (G.spectralProj_mul_self θ)
  rw [Matrix.mul_apply] at hsq
  rw [← hsq]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [G.spectralProj_symm_entry θ u w, sq]

/-- Each diagonal entry `(E_θ)_{u, u}` equals the squared Euclidean norm
`(E_θ e_u) ⬝ᵥ (E_θ e_u)`. -/
theorem spectralProj_diag_eq_dotProduct (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u : V) :
    G.spectralProj θ u u =
      (G.spectralProj θ *ᵥ Pi.single u 1) ⬝ᵥ (G.spectralProj θ *ᵥ Pi.single u 1) := by
  rw [G.spectralProj_diag_eq_sum_sq, dotProduct]
  exact Finset.sum_congr rfl fun w _ ↦ by simp [sq]

/-- Every diagonal entry of a spectral projection matrix is nonnegative. -/
theorem spectralProj_diag_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u : V) :
    0 ≤ G.spectralProj θ u u := by
  rw [G.spectralProj_diag_eq_sum_sq]
  exact Finset.sum_nonneg fun w _ ↦ sq_nonneg _

/-- Every diagonal entry of a spectral projection matrix is at most `1`. -/
theorem spectralProj_diag_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u : V) :
    G.spectralProj θ u u ≤ 1 := by
  by_cases hθ : θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset
  · have hsum := congrArg (fun M : Matrix V V ℝ ↦ M u u) G.sum_spectralProj_eq_one
    simp only [Matrix.sum_apply, Matrix.one_apply_eq] at hsum
    rw [← hsum]
    exact Finset.single_le_sum (fun μ _ ↦ G.spectralProj_diag_nonneg μ u) hθ
  · rw [G.spectralProj_eq_zero_of_notMem hθ, Matrix.zero_apply]
    exact zero_le_one

/-- `E_θ e_u = 0` if and only if the diagonal entry `(E_θ)_{u, u}` vanishes. -/
theorem spectralProj_mulVec_single_eq_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ)
    (u : V) :
    G.spectralProj θ *ᵥ Pi.single u 1 = 0 ↔ G.spectralProj θ u u = 0 := by
  rw [G.spectralProj_diag_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ sq_nonneg _)]
  refine ⟨fun h w _ ↦ ?_, fun h ↦ funext fun w ↦ ?_⟩
  · have hw := congrFun h w; simp at hw; simp [hw]
  · simpa using sq_eq_zero_iff.mp (h w (Finset.mem_univ w))

/-- Cauchy–Schwarz inequality for entries of a spectral projection matrix:
`(E_θ)_{u, v} ^ 2 ≤ (E_θ)_{u, u} * (E_θ)_{v, v}`. -/
theorem spectralProj_apply_sq_le (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u v : V) :
    (G.spectralProj θ u v) ^ 2 ≤ G.spectralProj θ u u * G.spectralProj θ v v := by
  have hmul := congrArg (fun M : Matrix V V ℝ ↦ M u v) (G.spectralProj_mul_self θ)
  rw [Matrix.mul_apply] at hmul
  rw [← hmul, G.spectralProj_diag_eq_sum_sq θ u, G.spectralProj_diag_eq_sum_sq θ v]
  simp_rw [G.spectralProj_symm_entry θ u]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun w ↦ G.spectralProj θ w u) (fun w ↦ G.spectralProj θ w v)

/-- The trace of `G.spectralProj θ` equals the algebraic multiplicity of `θ` as a root of
`(G.adjMatrix ℝ).charpoly`. -/
theorem trace_spectralProj_eq_count_roots (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    (G.spectralProj θ).trace = (((G.adjMatrix ℝ).charpoly).roots.count θ : ℝ) := by
  let hA := adjMatrix_real_isHermitian G
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hUinv : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have htr : (G.spectralProj θ).trace = (Uᵀ * G.spectralProj θ * U).trace := by
    rw [Matrix.trace_mul_cycle, hUinv, Matrix.one_mul]
  rw [htr, Matrix.trace]
  have hdiag : ∀ i : V, (Uᵀ * G.spectralProj θ * U) i i =
      if hA.eigenvalues i = θ then 1 else 0 := by
    intro i
    have hcol : ∀ w : V, (G.spectralProj θ * U) w i =
        (G.spectralProj θ *ᵥ ⇑(hA.eigenvectorBasis i)) w := fun w ↦ by
      have hmul : (G.spectralProj θ * U) *ᵥ Pi.single i 1 =
          G.spectralProj θ *ᵥ ⇑(hA.eigenvectorBasis i) := by
        rw [← Matrix.mulVec_mulVec, hA.eigenvectorUnitary_mulVec]
      simpa using congrFun hmul w
    have hEntry : (Uᵀ * G.spectralProj θ * U) i i =
        ⇑(hA.eigenvectorBasis i) ⬝ᵥ (G.spectralProj θ *ᵥ ⇑(hA.eigenvectorBasis i)) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [hcol w]; simp [U]
    rw [hEntry]
    have heig := hA.mulVec_eigenvectorBasis i
    by_cases hEq : hA.eigenvalues i = θ
    · simp only [hEq, ↓reduceIte]
      rw [G.spectralProj_mulVec_eq_self (hEq ▸ heig)]
      have hinner : inner ℝ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = 1 := by
        rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct] using hinner
    · simp only [hEq, ↓reduceIte]
      rw [← G.spectralProj_mulVec_eq_self heig, Matrix.mulVec_mulVec,
        G.spectralProj_mul_spectralProj_of_ne (Ne.symm hEq), Matrix.zero_mulVec, dotProduct_zero]
  simp only [Matrix.diag_apply, hdiag, Finset.sum_boole]
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.count_map]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Finset.card_def]
  exact congrArg (fun m ↦ (Multiset.card m : ℝ)) (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- The trace of `G.spectralProj θ` equals the dimension of `G.adjEuclideanEigenspace θ`. -/
theorem trace_spectralProj_eq_finrank (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    (G.spectralProj θ).trace = (Module.finrank ℝ (G.adjEuclideanEigenspace θ) : ℝ) := by
  rw [G.trace_spectralProj_eq_count_roots, G.finrank_adjEuclideanEigenspace_eq_count_roots]

/-- Explicit rank-one formula for `G.spectralProj θ` when `G.adjEuclideanEigenspace θ` is
one-dimensional: for any nonzero `θ`-eigenvector `v`,
`(E_θ)_{u, w} = v u * v w / (v ⬝ᵥ v)`. -/
theorem spectralProj_apply_of_finrank_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ}
    {v : V → ℝ} (hfin : Module.finrank ℝ (G.adjEuclideanEigenspace θ) = 1)
    (hv : v ≠ 0) (heig : G.adjMatrix ℝ *ᵥ v = θ • v) (u w : V) :
    G.spectralProj θ u w = v u * v w / (v ⬝ᵥ v) := by
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h ↦ hv <| funext fun i ↦ by
    simpa [x] using congrArg (fun y : EuclideanSpace ℝ V ↦ y i) h
  have hle : Submodule.span ℝ {x} ≤ G.adjEuclideanEigenspace θ :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ((G.mem_adjEuclideanEigenspace_iff θ x).mpr heig)
  have hspan : G.adjEuclideanEigenspace θ = Submodule.span ℝ {x} :=
    (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hx_ne, hfin])).symm
  rw [G.spectralProj_apply, hspan, Submodule.starProjection_singleton]
  have hinner : inner ℝ x (WithLp.toLp 2 (Pi.single w 1)) = v w := by
    simp [x, PiLp.inner_apply]
  have hnorm_sq : ‖x‖ ^ 2 = v ⬝ᵥ v := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]; rfl
  simp only [PiLp.smul_apply, smul_eq_mul, hinner, hnorm_sq]
  change v w / (v ⬝ᵥ v) * v u = v u * v w / (v ⬝ᵥ v)
  ring

/-- Explicit rank-one formula for `G.spectralProj θ` at a simple root `θ` of
`(G.adjMatrix ℝ).charpoly`: for any nonzero `θ`-eigenvector `v`,
`(E_θ)_{u, w} = v u * v w / (v ⬝ᵥ v)`. -/
theorem spectralProj_apply_of_count_roots_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ}
    {v : V → ℝ} (hmult : ((G.adjMatrix ℝ).charpoly).roots.count θ = 1)
    (hv : v ≠ 0) (heig : G.adjMatrix ℝ *ᵥ v = θ • v) (u w : V) :
    G.spectralProj θ u w = v u * v w / (v ⬝ᵥ v) := by
  rw [← G.finrank_adjEuclideanEigenspace_eq_count_roots] at hmult
  exact G.spectralProj_apply_of_finrank_eq_one hmult hv heig u w

/-! ### 4. Graph Isomorphisms and Bipartite Sign-Reflection Symmetry -/

/-- Graph isomorphisms preserve spectral projection entries:
`H.spectralProj θ (e u) (e v) = G.spectralProj θ u v`. -/
@[simp, grind =]
theorem Iso.spectralProj_apply {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (θ : ℝ) (u v : V) :
    H.spectralProj θ (e u) (e v) = G.spectralProj θ u v := by
  let w : W → ℝ := fun y ↦ G.spectralProj θ (e.symm y) v
  have hw_eig : H.adjMatrix ℝ *ᵥ w = θ • w := by
    funext y
    have hcomp : w ∘ e = G.spectralProj θ *ᵥ Pi.single v 1 := funext fun x ↦ by simp [w]
    have h := adjMatrix_mulVec_comp_iso e w (e.symm y)
    rw [e.apply_symm_apply, hcomp, G.spectralProj_mulVec_eq_smul] at h
    simpa [w] using h.symm
  have hw_orth : ∀ z : W → ℝ, H.adjMatrix ℝ *ᵥ z = θ • z →
      (Pi.single (e v) 1 - w) ⬝ᵥ z = 0 := by
    intro z hz
    have hz' : G.adjMatrix ℝ *ᵥ (z ∘ e) = θ • (z ∘ e) :=
      funext fun x ↦ by rw [adjMatrix_mulVec_comp_iso, hz]; rfl
    have hdot := G.dotProduct_sub_spectralProj_mulVec (Pi.single v 1) hz'
    rw [dotProduct] at hdot ⊢
    rw [← Fintype.sum_equiv e.toEquiv
      (fun x ↦ ((Pi.single v (1 : ℝ) : V → ℝ) - G.spectralProj θ *ᵥ Pi.single v 1) x * (z ∘ e) x)
      (fun y ↦ ((Pi.single (e v) (1 : ℝ) : W → ℝ) - w) y * z y)]
    · exact hdot
    · intro x
      simp [w, Pi.single_apply]
  have hproj := H.spectralProj_mulVec_eq_of_eigenvector hw_eig hw_orth
  simpa [w] using congrFun hproj (e u)

/-- Reindexing `G.spectralProj θ` along a graph isomorphism `e : G ≃g H` yields
`H.spectralProj θ`. -/
theorem Iso.reindex_spectralProj {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (θ : ℝ) :
    Matrix.reindex e.toEquiv e.toEquiv (G.spectralProj θ) = H.spectralProj θ := by
  ext y₁ y₂
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  have h := e.spectralProj_apply θ (e.symm y₁) (e.symm y₂)
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  exact h.symm

/-- **Bipartite spectral projection sign-reflection**: for any canonical 2-coloring
`c : G.Coloring Bool`, negating the eigenvalue multiplies the `(u, v)` entry of the spectral
projection by `+1` if `c u = c v` and `-1` if `c u ≠ c v`. -/
theorem Coloring.spectralProj_neg_apply {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring Bool) (θ : ℝ) (u v : V) :
    G.spectralProj (-θ) u v = (if c u = c v then 1 else -1) * G.spectralProj θ u v := by
  let s := colorSign c
  let w : V → ℝ := fun x ↦ s x * (s v * G.spectralProj θ x v)
  have hw_eig : G.adjMatrix ℝ *ᵥ w = (-θ) • w := by
    funext x
    have hmul := adjMatrix_mulVec_colorSign c (fun y ↦ s v * G.spectralProj θ y v) x
    have heig : G.adjMatrix ℝ *ᵥ (fun y ↦ s v * G.spectralProj θ y v) =
        θ • (fun y ↦ s v * G.spectralProj θ y v) := by
      have h0 : (fun y ↦ s v * G.spectralProj θ y v) =
          s v • (G.spectralProj θ *ᵥ Pi.single v 1) := funext fun y ↦ by simp
      rw [h0, Matrix.mulVec_smul, G.spectralProj_mulVec_eq_smul, smul_comm]
    rw [hmul, heig]
    simp only [Pi.smul_apply, smul_eq_mul, w]; ring
  have hw_orth : ∀ z : V → ℝ, G.adjMatrix ℝ *ᵥ z = (-θ) • z →
      (Pi.single v 1 - w) ⬝ᵥ z = 0 := by
    intro z hz
    let z' : V → ℝ := fun x ↦ s x * z x
    have hz'_eig : G.adjMatrix ℝ *ᵥ z' = θ • z' := funext fun x ↦ by
      rw [adjMatrix_mulVec_colorSign c z x, hz]
      simp only [Pi.smul_apply, smul_eq_mul, z']; ring
    have hdot := G.dotProduct_sub_spectralProj_mulVec (Pi.single v 1) hz'_eig
    have heq : (Pi.single v 1 - w) ⬝ᵥ z =
        s v * ((Pi.single v 1 - G.spectralProj θ *ᵥ Pi.single v 1) ⬝ᵥ z') := by
      simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x = v
      · subst hx
        have hsv : s x * s x = 1 := colorSign_mul_self c x
        simp only [Pi.single_eq_same, Matrix.mulVec_single_one, Matrix.col_apply, w, z']
        calc
          (1 - s x * (s x * G.spectralProj θ x x)) * z x
              = (1 - (s x * s x) * G.spectralProj θ x x) * z x := by ring
          _ = (1 - G.spectralProj θ x x) * ((s x * s x) * z x) := by rw [hsv, one_mul, one_mul]
          _ = s x * ((1 - G.spectralProj θ x x) * (s x * z x)) := by ring
      · simp only [Pi.single_eq_of_ne hx, Matrix.mulVec_single_one, Matrix.col_apply,
          zero_sub, w, z']
        ring
    rw [heq, hdot, mul_zero]
  have hproj := G.spectralProj_mulVec_eq_of_eigenvector hw_eig hw_orth
  have hval := congrFun hproj u
  simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hval
  rw [hval, ← colorSign_mul_eq_ite c u v]
  simp only [w, s]; ring

/-- For any canonical 2-coloring `c : G.Coloring Bool`, diagonal entries of `G.spectralProj` are
even functions of the eigenvalue. -/
theorem Coloring.spectralProj_neg_diag {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring Bool) (θ : ℝ) (u : V) :
    G.spectralProj (-θ) u u = G.spectralProj θ u u := by
  simpa using c.spectralProj_neg_apply θ u u

/-- In any 2-colorable (bipartite) finite simple graph, diagonal entries of `G.spectralProj` are
invariant under eigenvalue negation. -/
theorem Colorable.spectralProj_neg_diag {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Colorable 2) (θ : ℝ) (u : V) :
    G.spectralProj (-θ) u u = G.spectralProj θ u u := by
  obtain ⟨c⟩ := hG
  let cBool : G.Coloring Bool :=
    G.recolorOfEquiv (Fintype.equivOfCardEq (by simp : Fintype.card (Fin 2) = Fintype.card Bool)) c
  exact cBool.spectralProj_neg_diag θ u

/-! ### 5. Vertex Eigenvalue Support -/

/-- The **vertex eigenvalue support** `σ_u(G)` of a vertex `u` in a finite simple graph `G`: the
finite set of real adjacency eigenvalues `θ` such that `E_θ e_u ≠ 0`. -/
noncomputable def eigenvalueSupport (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset ℝ :=
  ((G.adjMatrix ℝ).charpoly.roots.toFinset).filter
    (fun θ ↦ G.spectralProj θ *ᵥ Pi.single u 1 ≠ 0)

/-- Definitional expansion of `SimpleGraph.eigenvalueSupport`. -/
theorem eigenvalueSupport_def (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.eigenvalueSupport u =
      ((G.adjMatrix ℝ).charpoly.roots.toFinset).filter
        (fun θ ↦ G.spectralProj θ *ᵥ Pi.single u 1 ≠ 0) := by
  rfl

/-- Membership characterization of `G.eigenvalueSupport u`: `θ ∈ G.eigenvalueSupport u` if and only
if `G.spectralProj θ *ᵥ Pi.single u 1 ≠ 0`. -/
@[simp, grind =]
theorem mem_eigenvalueSupport_iff (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (θ : ℝ) :
    θ ∈ G.eigenvalueSupport u ↔ G.spectralProj θ *ᵥ Pi.single u 1 ≠ 0 := by
  rw [eigenvalueSupport_def, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hnot
  exact h (by rw [G.spectralProj_eq_zero_of_notMem hnot, Matrix.zero_mulVec])

/-- Membership in `G.eigenvalueSupport u` is equivalent to nonvanishing of the diagonal entry
`(E_θ)_{u, u}`. -/
theorem mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (θ : ℝ) :
    θ ∈ G.eigenvalueSupport u ↔ G.spectralProj θ u u ≠ 0 := by
  rw [G.mem_eigenvalueSupport_iff, not_iff_not, G.spectralProj_mulVec_single_eq_zero_iff]

/-- Membership in `G.eigenvalueSupport u` is equivalent to strict positivity `0 < (E_θ)_{u, u}`. -/
theorem mem_eigenvalueSupport_iff_spectralProj_diag_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (θ : ℝ) :
    θ ∈ G.eigenvalueSupport u ↔ 0 < G.spectralProj θ u u := by
  rw [G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero]
  exact ⟨fun h ↦ lt_of_le_of_ne (G.spectralProj_diag_nonneg θ u) h.symm, ne_of_gt⟩

/-- The eigenvalue support of every vertex is contained in the spectrum
`((G.adjMatrix ℝ).charpoly).roots.toFinset`. -/
theorem eigenvalueSupport_subset_roots (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.eigenvalueSupport u ⊆ ((G.adjMatrix ℝ).charpoly).roots.toFinset := by
  intro θ hθ
  rw [eigenvalueSupport_def, Finset.mem_filter] at hθ
  exact hθ.1

/-- The diagonal spectral projection weights over `G.eigenvalueSupport u` sum to `1`. -/
theorem sum_spectralProj_eigenvalueSupport_diag (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∑ θ ∈ G.eigenvalueSupport u, G.spectralProj θ u u = 1 := by
  have hsum := congrArg (fun M : Matrix V V ℝ ↦ M u u) G.sum_spectralProj_eq_one
  simp only [Matrix.sum_apply, Matrix.one_apply_eq] at hsum
  rw [← hsum]
  refine Finset.sum_subset (G.eigenvalueSupport_subset_roots u) fun θ _ hnot ↦ ?_
  exact not_ne_iff.mp ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u θ).not.mp hnot)

/-- Every vertex of a finite simple graph has nonempty eigenvalue support. -/
theorem eigenvalueSupport_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (G.eigenvalueSupport u).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := G.sum_spectralProj_eigenvalueSupport_diag u
  rw [h, Finset.sum_empty] at hsum
  exact zero_ne_one hsum

/-- If `θ ∉ G.eigenvalueSupport u`, then every entry in row `u` of `G.spectralProj θ` vanishes. -/
theorem spectralProj_apply_eq_zero_of_notMem_eigenvalueSupport_left (G : SimpleGraph V)
    [DecidableRel G.Adj] {θ : ℝ} {u : V} (hθ : θ ∉ G.eigenvalueSupport u) (v : V) :
    G.spectralProj θ u v = 0 := by
  have hdiag : G.spectralProj θ u u = 0 :=
    not_ne_iff.mp ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u θ).not.mp hθ)
  have hle := G.spectralProj_apply_sq_le θ u v
  rw [hdiag, zero_mul] at hle
  exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))

/-- If `θ ∉ G.eigenvalueSupport v`, then every entry in column `v` of `G.spectralProj θ` vanishes.
-/
theorem spectralProj_apply_eq_zero_of_notMem_eigenvalueSupport_right (G : SimpleGraph V)
    [DecidableRel G.Adj] {θ : ℝ} {v : V} (hθ : θ ∉ G.eigenvalueSupport v) (u : V) :
    G.spectralProj θ u v = 0 := by
  rw [G.spectralProj_symm_entry θ u v]
  exact G.spectralProj_apply_eq_zero_of_notMem_eigenvalueSupport_left hθ u

/-- Summing `E_θ e_u` over `θ ∈ G.eigenvalueSupport u` recovers the standard basis vector `e_u`. -/
theorem sum_spectralProj_eigenvalueSupport_mulVec_single (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) :
    ∑ θ ∈ G.eigenvalueSupport u, G.spectralProj θ *ᵥ Pi.single u 1 = Pi.single u 1 := by
  trans ∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, G.spectralProj θ *ᵥ Pi.single u 1
  · refine Finset.sum_subset (G.eigenvalueSupport_subset_roots u) fun θ _ hnot ↦ ?_
    exact not_ne_iff.mp ((G.mem_eigenvalueSupport_iff u θ).not.mp hnot)
  · rw [← Matrix.sum_mulVec, G.sum_spectralProj_eq_one, Matrix.one_mulVec]

/-- Spectral closed-walk formula at vertex `u`: for every `k : ℕ`,
`∑ θ ∈ G.eigenvalueSupport u, θ ^ k * (E_θ)_{u, u} = ((G.adjMatrix ℝ) ^ k) u u`. -/
theorem sum_pow_mul_spectralProj_eigenvalueSupport_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (k : ℕ) :
    ∑ θ ∈ G.eigenvalueSupport u, θ ^ k * G.spectralProj θ u u =
      ((G.adjMatrix ℝ) ^ k) u u := by
  have hsum := congrArg (fun M : Matrix V V ℝ ↦ M u u)
    (G.sum_pow_smul_spectralProj_eq_adjMatrix_pow k)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hsum
  rw [← hsum]
  refine Finset.sum_subset (G.eigenvalueSupport_subset_roots u) fun θ _ hnot ↦ ?_
  have hdiag : G.spectralProj θ u u = 0 :=
    not_ne_iff.mp ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u θ).not.mp hnot)
  rw [hdiag, mul_zero]

/-- Graph isomorphisms preserve vertex eigenvalue supports:
`H.eigenvalueSupport (e u) = G.eigenvalueSupport u`. -/
@[simp, grind =]
theorem Iso.eigenvalueSupport_apply {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (u : V) :
    H.eigenvalueSupport (e u) = G.eigenvalueSupport u := by
  ext θ
  rw [H.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero,
    G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero, e.spectralProj_apply]

/-- In any 2-colorable (bipartite) finite simple graph, every vertex's eigenvalue support is
symmetric about `0`. -/
theorem Colorable.neg_mem_eigenvalueSupport_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Colorable 2) (u : V) (θ : ℝ) :
    -θ ∈ G.eigenvalueSupport u ↔ θ ∈ G.eigenvalueSupport u := by
  rw [G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero,
    G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero, hG.spectralProj_neg_diag]

end SpectralProjection

/-! ### 6. Concrete `[Nontrivial]` Witnesses on `pathGraph 2` and `pathGraph 3` -/

section ConcreteWitnesses

private lemma charpoly_pathGraph_two_real :
    ((pathGraph 2).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    adjMatrix_apply, pathGraph_adj, Fin.val_zero, Fin.val_one]
  norm_num; ring

private lemma roots_charpoly_pathGraph_two_real :
    ((pathGraph 2).adjMatrix ℝ).charpoly.roots = {(1 : ℝ), (-1 : ℝ)} := by
  rw [charpoly_pathGraph_two_real, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero (-1))),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

private def pathGraphTwoColoring : (pathGraph 2).Coloring Bool :=
  Coloring.mk (fun i ↦ decide (i.val = 0)) fun {u v} h ↦ by
    fin_cases u <;> fin_cases v <;> simp [pathGraph_adj] at h ⊢

/-- On `pathGraph 2`, every entry of the spectral projection for eigenvalue `1` equals `1 / 2`. -/
theorem spectralProj_pathGraph_two_one (u v : Fin 2) :
    (pathGraph 2).spectralProj 1 u v = 1 / 2 := by
  have hmult : ((pathGraph 2).adjMatrix ℝ).charpoly.roots.count 1 = 1 := by
    rw [roots_charpoly_pathGraph_two_real]
    norm_num [Multiset.count_cons, Multiset.count_singleton]
  let ones : Fin 2 → ℝ := fun _ ↦ 1
  have hv : ones ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have heig : (pathGraph 2).adjMatrix ℝ *ᵥ ones = (1 : ℝ) • ones := by
    funext i
    fin_cases i <;>
      · simp only [ones, Matrix.mulVec, dotProduct, Fin.sum_univ_two, adjMatrix_apply,
          pathGraph_adj, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one]
        norm_num
  have h := (pathGraph 2).spectralProj_apply_of_count_roots_eq_one hmult hv heig u v
  have hdot : ones ⬝ᵥ ones = 2 := by simp [ones, dotProduct]
  simpa [ones, hdot] using h

/-- On `pathGraph 2`, the spectral projection for eigenvalue `-1` has diagonal entries `1 / 2` and
off-diagonal entries `-(1 / 2)`. -/
theorem spectralProj_pathGraph_two_neg_one (u v : Fin 2) :
    (pathGraph 2).spectralProj (-1) u v = if u = v then 1 / 2 else -(1 / 2) := by
  have h := pathGraphTwoColoring.spectralProj_neg_apply 1 u v
  rw [spectralProj_pathGraph_two_one] at h
  rw [h]
  fin_cases u <;> fin_cases v <;> simp [pathGraphTwoColoring, Coloring.mk]

/-- On `pathGraph 2`, the eigenvalue support of vertex `0` is `{-1, 1}`. -/
theorem eigenvalueSupport_pathGraph_two_zero :
    (pathGraph 2).eigenvalueSupport 0 = {-1, 1} := by
  ext θ
  constructor
  · intro hθ
    have hmem := (pathGraph 2).eigenvalueSupport_subset_roots 0 hθ
    rw [roots_charpoly_pathGraph_two_real] at hmem
    simpa [or_comm] using hmem
  · intro hθ
    rw [Finset.mem_insert, Finset.mem_singleton] at hθ
    rw [(pathGraph 2).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero]
    rcases hθ with rfl | rfl
    · rw [spectralProj_pathGraph_two_neg_one]; norm_num
    · rw [spectralProj_pathGraph_two_one]; norm_num

private lemma charpoly_pathGraph_three_real :
    ((pathGraph 3).adjMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    adjMatrix_apply, pathGraph_adj, Fin.val_zero, Fin.val_one, Fin.val_two, map_ofNat]
  norm_num; ring

private lemma count_zero_roots_charpoly_pathGraph_three_real :
    ((pathGraph 3).adjMatrix ℝ).charpoly.roots.count (0 : ℝ) = 1 := by
  have hne : Polynomial.X ^ 2 - Polynomial.C (2 : ℝ) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval (0 : ℝ)) h0; norm_num at this
  rw [charpoly_pathGraph_three_real, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hne)]
  have hnot : (0 : ℝ) ∉ (Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)).roots := by
    rw [Polynomial.mem_roots hne]; norm_num
  rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnot, add_zero, Polynomial.roots_X,
    Multiset.count_singleton_self]

/-- On `pathGraph 3`, the spectral projection for eigenvalue `0` is the rank-one projection onto
`![1, 0, -1]`. -/
theorem spectralProj_pathGraph_three_zero (u v : Fin 3) :
    (pathGraph 3).spectralProj 0 u v =
      (if u = 0 then 1 else if u = 2 then -1 else 0) *
        (if v = 0 then 1 else if v = 2 then -1 else 0) / 2 := by
  let w : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 2 then -1 else 0
  have hw : w ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [w] at this
  have heig : (pathGraph 3).adjMatrix ℝ *ᵥ w = (0 : ℝ) • w := by
    funext i
    fin_cases i <;>
      · simp only [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply,
          pathGraph_adj, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num
  have h := (pathGraph 3).spectralProj_apply_of_count_roots_eq_one
    count_zero_roots_charpoly_pathGraph_three_real hw heig u v
  have hdot : w ⬝ᵥ w = 2 := by simp [w, dotProduct, Fin.sum_univ_three]; norm_num
  simpa [w, hdot] using h

/-- Concrete negative witness on `pathGraph 3`: `0` does not lie in the eigenvalue support of the
center vertex `1`. -/
theorem zero_notMem_eigenvalueSupport_pathGraph_three_one :
    (0 : ℝ) ∉ (pathGraph 3).eigenvalueSupport 1 := by
  rw [(pathGraph 3).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero, not_not,
    spectralProj_pathGraph_three_zero]
  norm_num

/-- Concrete positive witness on `pathGraph 3`: `0` lies in the eigenvalue support of the leaf
vertex `0`. -/
theorem zero_mem_eigenvalueSupport_pathGraph_three_zero :
    (0 : ℝ) ∈ (pathGraph 3).eigenvalueSupport 0 := by
  rw [(pathGraph 3).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero,
    spectralProj_pathGraph_three_zero]
  norm_num

end ConcreteWitnesses

end SimpleGraph
