module

public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Analysis.Matrix.StiefelTangent
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The Real Oblique Manifold, Tangent Geometry, Retraction, and Simplex Parametrization

Differential, Euclidean (Frobenius), and variational geometry of the real oblique matrix manifold
`Matrix.unitColNormSet r n` ($\mathcal{OB}(r, n)$), together with its Hadamard-square
parametrization of the columnwise probability simplex `PaperLib.Matrix.unitSimplexColSet r n` and
the entrywise $\ell_{1/2}^{1/2}$ functional `PaperLib.Matrix.lHalfQuasiNorm`, inside
`namespace PaperLib.Matrix`.

## Main declarations

* Diagonal projection (`PaperLib.Matrix.diagProj`): `PaperLib.Matrix.diagProj_def`,
  `PaperLib.Matrix.diagProj_apply`, `PaperLib.Matrix.diagProj_transpose`,
  `PaperLib.Matrix.transpose_diagProj`, `PaperLib.Matrix.diagProj_mul_diagonal`,
  `PaperLib.Matrix.diagonal_mul_diagProj`, `PaperLib.Matrix.diagProj_eq_zero_iff`,
  `PaperLib.Matrix.diagProj_eq_one_iff`, `PaperLib.Matrix.mem_unitColNormSet_iff_diagProj`.
* Sphere-product homeomorphism and embedded submanifold structure:
  `PaperLib.Matrix.obliqueSphereHomeomorph`, `PaperLib.Matrix.obliqueFrobeniusTopologicalSpace`,
  `PaperLib.Matrix.isEmbeddedSubmanifold_unitColNormSet`,
  `PaperLib.Matrix.submanifoldTangentSubspace_unitColNormSet_eq`,
  `PaperLib.Matrix.mem_submanifoldTangentSubspace_unitColNormSet_iff`.
* Tangent/normal subspaces and Frobenius orthogonal projections:
  `PaperLib.Matrix.obliqueTangentSubspace`, `PaperLib.Matrix.obliqueNormalSubspace`,
  `PaperLib.Matrix.inner_eq_zero_of_mem_obliqueTangentSubspace_of_mem_obliqueNormalSubspace`,
  `PaperLib.Matrix.obliqueNormalProj`, `PaperLib.Matrix.obliqueTangentProj`,
  `PaperLib.Matrix.obliqueNormalProj_add_obliqueTangentProj`,
  `PaperLib.Matrix.obliqueNormalProj_mem_obliqueNormalSubspace`,
  `PaperLib.Matrix.obliqueTangentProj_mem_obliqueTangentSubspace`,
  `PaperLib.Matrix.orthogonal_obliqueTangentSubspace_eq_obliqueNormalSubspace`,
  `PaperLib.Matrix.starProjection_obliqueTangentSubspace_apply`,
  `PaperLib.Matrix.obliqueTangentProj_eq_self_of_mem`,
  `PaperLib.Matrix.obliqueTangentProj_idempotent`,
  `PaperLib.Matrix.obliqueTangentProj_eq_zero_iff_mem_obliqueNormalSubspace`,
  `PaperLib.Matrix.norm_obliqueTangentProj_sq`.
* Metric retraction: `PaperLib.Matrix.obliqueMetricRetraction`,
  `PaperLib.Matrix.obliqueMetricRetraction_eq_mul_diagonal_norm_inv`,
  `PaperLib.Matrix.obliqueMetricRetraction_mem_metricProjSet`,
  `PaperLib.Matrix.obliqueMetricRetraction_mem_unitColNormSet`,
  `PaperLib.Matrix.obliqueMetricRetraction_mem_unitColNormSet_of_mem_tangent`,
  `PaperLib.Matrix.obliqueMetricRetraction_nonneg`,
  `PaperLib.Matrix.obliqueMetricRetraction_zero_eq_self`.
* Simplex matrix set, Hadamard-square equivalence, and $\ell_{1/2}$ functional:
  `PaperLib.Matrix.unitSimplexColSet`,
  `PaperLib.Matrix.mem_unitSimplexColSet_iff_col_mem_stdSimplex`,
  `PaperLib.Matrix.convex_unitSimplexColSet`, `PaperLib.Matrix.isClosed_unitSimplexColSet`,
  `PaperLib.Matrix.isCompact_unitSimplexColSet`,
  `PaperLib.Matrix.exists_nonneg_mem_unitColNormSet_hadamard_of_mem_unitSimplexColSet`,
  `PaperLib.Matrix.mem_unitSimplexColSet_iff_exists_mem_unitColNormSet_hadamard`,
  `PaperLib.Matrix.lHalfQuasiNorm`, `PaperLib.Matrix.lHalfQuasiNorm_hadamard_self`,
  `PaperLib.Matrix.lHalfQuasiNorm_smul_nonneg`, `PaperLib.Matrix.exists_lHalfQuasiNorm_smul_ne`,
  `PaperLib.Matrix.not_convexOn_lHalfQuasiNorm_unitSimplexColSet`,
  `PaperLib.Matrix.exists_lHalfQuasiNorm_sq_add_gt`.
* Concrete witnesses: `PaperLib.Matrix.stiefelMatrixSet_ssubset_unitColNormSet_fin2`,
  `PaperLib.Matrix.infinite_unitColNormSet_fin2_fin1`,
  `PaperLib.Matrix.natCard_sphere_euclideanSpace_fin1_fun_fin2`,
  `PaperLib.Matrix.natCard_unitColNormSet_fin1_fin2`,
  `PaperLib.Matrix.oblique_witness_fin2_fin1`,
  `PaperLib.Matrix.oblique_witness_fin2_fin2`.

## References

* Flavia Esposito, Andersen Ang, *Optimization on the Oblique Manifold for Sparse Simplex
  Constraints via Multiplicative Updates*, arXiv:2503.24075 (2025) (source licensed under CC BY
  4.0).
-/

public section

open scoped ContDiff Manifold Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Diagonal projection `PaperLib.Matrix.diagProj` -/

section DiagProj

/-- Diagonal projection of a square matrix `M`, zeroing all off-diagonal entries:
`diagProj M = Matrix.diagonal M.diag`. -/
@[expose] def diagProj {n R : Type*} [DecidableEq n] [Zero R] (M : Matrix n n R) : Matrix n n R :=
  Matrix.diagonal M.diag

theorem diagProj_def {n R : Type*} [DecidableEq n] [Zero R] (M : Matrix n n R) :
    diagProj M = Matrix.diagonal M.diag := rfl

@[simp, grind =]
theorem diagProj_apply {n R : Type*} [DecidableEq n] [Zero R] (M : Matrix n n R) (i j : n) :
    diagProj M i j = if i = j then M i i else 0 := Matrix.diagonal_apply M.diag i j

/-- Diagonal projection is invariant under matrix transposition of its input. -/
@[simp] theorem diagProj_transpose {n R : Type*} [DecidableEq n] [Zero R] (M : Matrix n n R) :
    diagProj Mᵀ = diagProj M := rfl

/-- Every diagonal projection is symmetric under transposition. -/
@[simp] theorem transpose_diagProj {n R : Type*} [DecidableEq n] [Zero R] (M : Matrix n n R) :
    (diagProj M)ᵀ = diagProj M := Matrix.diagonal_transpose M.diag

@[simp] theorem diag_diagProj {n R : Type*} [DecidableEq n] [Zero R] (M : Matrix n n R) :
    (diagProj M).diag = M.diag := Matrix.diag_diagonal M.diag

@[simp] theorem diagProj_diagonal {n R : Type*} [DecidableEq n] [Zero R] (d : n → R) :
    diagProj (Matrix.diagonal d) = Matrix.diagonal d := by rw [diagProj_def, Matrix.diag_diagonal]

@[simp] theorem diagProj_idem {n R : Type*} [DecidableEq n] [Zero R] (M : Matrix n n R) :
    diagProj (diagProj M) = diagProj M := by
  rw [diagProj_def (diagProj M), diag_diagProj, ← diagProj_def]

@[simp] theorem diagProj_zero {n R : Type*} [DecidableEq n] [Zero R] :
    diagProj (0 : Matrix n n R) = 0 := Matrix.diagonal_zero

@[simp] theorem diagProj_one {n R : Type*} [DecidableEq n] [Zero R] [One R] :
    diagProj (1 : Matrix n n R) = 1 := by rw [diagProj_def, Matrix.diag_one, Matrix.diagonal_one']

@[simp] theorem diagProj_add {n R : Type*} [DecidableEq n] [AddZeroClass R] (M N : Matrix n n R) :
    diagProj (M + N) = diagProj M + diagProj N := (Matrix.diagonal_add M.diag N.diag).symm

@[simp] theorem diagProj_neg {n R : Type*} [DecidableEq n] [NegZeroClass R] (M : Matrix n n R) :
    diagProj (-M) = -diagProj M := (Matrix.diagonal_neg M.diag).symm

@[simp] theorem diagProj_sub {n R : Type*} [DecidableEq n] [SubNegZeroMonoid R]
    (M N : Matrix n n R) :
    diagProj (M - N) = diagProj M - diagProj N := (Matrix.diagonal_sub M.diag N.diag).symm

@[simp] theorem diagProj_smul {n S R : Type*} [DecidableEq n] [Zero R] [SMulZeroClass S R]
    (c : S) (M : Matrix n n R) :
    diagProj (c • M) = c • diagProj M := Matrix.diagonal_smul c M.diag

@[simp] theorem mul_diagProj {m n R : Type*} [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocSemiring R] (A : Matrix m n R) (M : Matrix n n R) (i : m) (j : n) :
    (A * diagProj M) i j = A i j * M j j := Matrix.mul_diagonal M.diag A i j

@[simp] theorem diagProj_mul {m n R : Type*} [Fintype m] [DecidableEq m]
    [NonUnitalNonAssocSemiring R] (M : Matrix m m R) (B : Matrix m n R) (i : m) (j : n) :
    (diagProj M * B) i j = M i i * B i j := Matrix.diagonal_mul M.diag B i j

/-- Right bimodule compatibility `diagProj (M * Matrix.diagonal d) = diagProj M * diagonal d`. -/
theorem diagProj_mul_diagonal {n R : Type*} [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocSemiring R] (M : Matrix n n R) (d : n → R) :
    diagProj (M * Matrix.diagonal d) = diagProj M * Matrix.diagonal d := by
  rw [diagProj_def, diagProj_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact Matrix.mul_diagonal d M i i

/-- Left bimodule compatibility `diagProj (Matrix.diagonal d * M) = diagonal d * diagProj M`. -/
theorem diagProj_diagonal_mul {n R : Type*} [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocSemiring R] (d : n → R) (M : Matrix n n R) :
    diagProj (Matrix.diagonal d * M) = Matrix.diagonal d * diagProj M := by
  rw [diagProj_def, diagProj_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact Matrix.diagonal_mul d M i i

/-- Product of `Matrix.diagonal d` with `diagProj M` equals `diagProj (Matrix.diagonal d * M)`. -/
theorem diagonal_mul_diagProj {n R : Type*} [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocSemiring R] (d : n → R) (M : Matrix n n R) :
    Matrix.diagonal d * diagProj M = diagProj (Matrix.diagonal d * M) :=
  (diagProj_diagonal_mul d M).symm

/-- `diagProj M = 0` if and only if every diagonal entry of `M` vanishes. -/
theorem diagProj_eq_zero_iff {n R : Type*} [DecidableEq n] [Zero R] {M : Matrix n n R} :
    diagProj M = 0 ↔ ∀ i : n, M i i = 0 := by
  rw [diagProj_def, Matrix.diagonal_eq_zero, funext_iff]; rfl

/-- `diagProj M = 1` if and only if every diagonal entry of `M` equals `1`. -/
theorem diagProj_eq_one_iff {n R : Type*} [DecidableEq n] [Zero R] [One R] {M : Matrix n n R} :
    diagProj M = 1 ↔ ∀ i : n, M i i = 1 := by
  rw [diagProj_def, Matrix.diagonal_eq_one, funext_iff]; rfl

/-- Characterization of `Matrix.unitColNormSet r n` by `diagProj (Aᵀ * A) = 1`. -/
theorem mem_unitColNormSet_iff_diagProj {r n : Type*} [Fintype r] [DecidableEq n]
    {A : Matrix r n ℝ} : A ∈ unitColNormSet r n ↔ diagProj (Aᵀ * A) = 1 := by
  rw [mem_unitColNormSet_iff, diagProj_eq_one_iff]
  exact forall_congr' fun j ↦ by simp [Matrix.mul_apply, sq]

end DiagProj

/-! ### 2. Product-of-spheres homeomorphism -/

section SphereHomeomorph

/-- Canonical homeomorphism between the oblique matrix set `Matrix.unitColNormSet r n` and the
product of `n` unit spheres `Metric.sphere (0 : EuclideanSpace ℝ r) 1` given columnwise. -/
@[expose] noncomputable def obliqueSphereHomeomorph (r n : Type*) [Fintype r] :
    unitColNormSet r n ≃ₜ (n → Metric.sphere (0 : EuclideanSpace ℝ r) 1) where
  toFun A j := ⟨WithLp.toLp 2 (A.val.col j),
    mem_sphere_zero_iff_norm.mpr ((mem_unitColNormSet_iff_norm_col.mp A.property) j)⟩
  invFun s := ⟨Matrix.of fun i j ↦ (s j : EuclideanSpace ℝ r).ofLp i,
    mem_unitColNormSet_iff_norm_col.mpr fun j ↦ by
      have hcol : (WithLp.toLp 2 ((Matrix.of fun i j ↦
          (s j : EuclideanSpace ℝ r).ofLp i).col j) : EuclideanSpace ℝ r) =
          (s j : EuclideanSpace ℝ r) := PiLp.ext fun _ ↦ rfl
      rw [hcol]; exact mem_sphere_zero_iff_norm.mp (s j).property⟩
  left_inv A := Subtype.ext <| Matrix.ext fun _ _ ↦ rfl
  right_inv s := funext fun j ↦ Subtype.ext <| PiLp.ext fun _ ↦ rfl
  continuous_toFun := continuous_pi fun j ↦ Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
      (continuous_subtypeVal (p := (· ∈ unitColNormSet r n))).matrix_elem i j) _
  continuous_invFun := Continuous.subtype_mk (continuous_matrix fun i j ↦
    (continuous_apply i).comp <| (PiLp.continuous_ofLp 2 _).comp <|
      continuous_subtypeVal.comp (continuous_apply j)) _

@[simp] theorem obliqueSphereHomeomorph_apply {r n : Type*} [Fintype r]
    (A : unitColNormSet r n) (j : n) :
    (obliqueSphereHomeomorph r n A j : EuclideanSpace ℝ r) = WithLp.toLp 2 (A.val.col j) := rfl

@[simp] theorem obliqueSphereHomeomorph_symm_apply {r n : Type*} [Fintype r]
    (s : n → Metric.sphere (0 : EuclideanSpace ℝ r) 1) (i : r) (j : n) :
    ((obliqueSphereHomeomorph r n).symm s : Matrix r n ℝ) i j =
      (s j : EuclideanSpace ℝ r).ofLp i := rfl

end SphereHomeomorph

/-! ### 3. Tangent and normal subspaces, embedded submanifold structure, and projections -/

section FrobeniusHelpers

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

private lemma frobenius_module_smul_eq {r n : Type*} [Fintype r] [Fintype n]
    (c : ℝ) (A : Matrix r n ℝ) :
    frobeniusInnerProductSpace.toNormedSpace.toModule.smul c A = c • A := by
  refine ext_inner_right ℝ fun B ↦ ?_
  rw [frobenius_inner_smul_left, starRingEnd_apply, star_trivial]
  exact @real_inner_smul_left (Matrix r n ℝ) frobeniusSeminormedAddCommGroup
    frobeniusInnerProductSpace A B c

private lemma real_frobenius_inner_eq_trace {r n : Type*} [Fintype r] [Fintype n]
    (A B : Matrix r n ℝ) : ⟪A, B⟫ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul A B

/-- Frobenius-norm topology on `Matrix r n α`, used for the embedded submanifold structure on
`Matrix.unitColNormSet r n`. -/
protected noncomputable abbrev obliqueFrobeniusTopologicalSpace
    (r n : Type*) [Fintype r] [Fintype n] (α : Type*) [SeminormedAddCommGroup α] :
    TopologicalSpace (Matrix r n α) :=
  (Matrix.frobeniusSeminormedAddCommGroup (m := r) (n := n) (α := α)).toPseudoMetricSpace
    |>.toUniformSpace |>.toTopologicalSpace

end FrobeniusHelpers

section TangentAndNormal

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n]

/-- Euclidean tangent subspace `{Z : Matrix r n ℝ | diagProj (Aᵀ * Z) = 0}` at `A`. -/
@[expose] def obliqueTangentSubspace (A : Matrix r n ℝ) :
    @Submodule ℝ (Matrix r n ℝ) _ _ frobeniusInnerProductSpace.toNormedSpace.toModule :=
  @Submodule.mk ℝ (Matrix r n ℝ) _ _ frobeniusInnerProductSpace.toNormedSpace.toModule
    { carrier := {Z : Matrix r n ℝ | diagProj (Aᵀ * Z) = 0}
      add_mem' := fun {Z₁ Z₂} hZ₁ hZ₂ ↦ by
        change diagProj (Aᵀ * (Z₁ + Z₂)) = 0; rw [Matrix.mul_add, diagProj_add, hZ₁, hZ₂, add_zero]
      zero_mem' := by change diagProj (Aᵀ * (0 : Matrix r n ℝ)) = 0; simp }
    (fun c {Z} hZ ↦ by
      change diagProj (Aᵀ * frobeniusInnerProductSpace.toNormedSpace.toModule.smul c Z) = 0
      rw [frobenius_module_smul_eq, Matrix.mul_smul, diagProj_smul, hZ, smul_zero])

theorem obliqueTangentSubspace_def (A : Matrix r n ℝ) :
    (obliqueTangentSubspace A : Set (Matrix r n ℝ)) = {Z | diagProj (Aᵀ * Z) = 0} := rfl

@[simp, grind =] theorem mem_obliqueTangentSubspace_iff {A Z : Matrix r n ℝ} :
    Z ∈ obliqueTangentSubspace A ↔ diagProj (Aᵀ * Z) = 0 := Iff.rfl

/-- Columnwise inner-product characterization of `Matrix.obliqueTangentSubspace`. -/
theorem mem_obliqueTangentSubspace_iff_forall_sum {A Z : Matrix r n ℝ} :
    Z ∈ obliqueTangentSubspace A ↔ ∀ j : n, ∑ i : r, A i j * Z i j = 0 := by
  rw [mem_obliqueTangentSubspace_iff, diagProj_eq_zero_iff]
  exact forall_congr' fun j ↦ by simp [Matrix.mul_apply]

/-- Euclidean normal subspace `{N : Matrix r n ℝ | ∃ d : n → ℝ, N = A * diagonal d}` at `A`. -/
@[expose] def obliqueNormalSubspace (A : Matrix r n ℝ) :
    @Submodule ℝ (Matrix r n ℝ) _ _ frobeniusInnerProductSpace.toNormedSpace.toModule :=
  @Submodule.mk ℝ (Matrix r n ℝ) _ _ frobeniusInnerProductSpace.toNormedSpace.toModule
    { carrier := {N : Matrix r n ℝ | ∃ d : n → ℝ, N = A * Matrix.diagonal d}
      add_mem' := by
        rintro _ _ ⟨d₁, rfl⟩ ⟨d₂, rfl⟩
        exact ⟨d₁ + d₂, by rw [← Matrix.mul_add, Matrix.diagonal_add]; rfl⟩
      zero_mem' := ⟨0, by simp⟩ }
    (by rintro c _ ⟨d, rfl⟩; refine ⟨c • d, ?_⟩
        change frobeniusInnerProductSpace.toNormedSpace.toModule.smul c (A * Matrix.diagonal d) =
          A * Matrix.diagonal (c • d)
        rw [frobenius_module_smul_eq]; ext i j; simp [Matrix.mul_diagonal])

theorem obliqueNormalSubspace_def (A : Matrix r n ℝ) :
    (obliqueNormalSubspace A : Set (Matrix r n ℝ)) = {N | ∃ d, N = A * Matrix.diagonal d} := rfl

@[grind =] theorem mem_obliqueNormalSubspace_iff {A N : Matrix r n ℝ} :
    N ∈ obliqueNormalSubspace A ↔ ∃ d : n → ℝ, N = A * Matrix.diagonal d := Iff.rfl

/-- Right multiplication of `A` by any diagonal matrix belongs to `obliqueNormalSubspace A`. -/
theorem mul_diagonal_mem_obliqueNormalSubspace (A : Matrix r n ℝ) (d : n → ℝ) :
    A * Matrix.diagonal d ∈ obliqueNormalSubspace A := ⟨d, rfl⟩

/-- Every tangent matrix in `obliqueTangentSubspace A` is Frobenius-orthogonal to every normal
matrix in `obliqueNormalSubspace A`. -/
theorem inner_eq_zero_of_mem_obliqueTangentSubspace_of_mem_obliqueNormalSubspace
    {A Z N : Matrix r n ℝ} (hZ : Z ∈ obliqueTangentSubspace A)
    (hN : N ∈ obliqueNormalSubspace A) : ⟪Z, N⟫ = 0 := by
  rcases mem_obliqueNormalSubspace_iff.mp hN with ⟨d, rfl⟩
  have hsum := mem_obliqueTangentSubspace_iff_forall_sum.mp hZ
  rw [real_frobenius_inner_eq_trace, ← Matrix.mul_assoc, Matrix.trace]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal]
  have h0 : (Zᵀ * A) j j = 0 := by simpa [Matrix.mul_apply, mul_comm] using hsum j
  rw [h0, zero_mul]

/-- `obliqueNormalSubspace A` lies in the Frobenius orthogonal complement of
`obliqueTangentSubspace A`. -/
theorem obliqueNormalSubspace_le_orthogonal (A : Matrix r n ℝ) :
    obliqueNormalSubspace A ≤ (obliqueTangentSubspace A)ᗮ := fun _ hN ↦
  (Submodule.mem_orthogonal _ _).mpr fun _ hZ ↦
    inner_eq_zero_of_mem_obliqueTangentSubspace_of_mem_obliqueNormalSubspace hZ hN

/-- Closed-form Euclidean normal projection `obliqueNormalProj A Z = A * diagProj (Aᵀ * Z)`. -/
@[expose] noncomputable def obliqueNormalProj (A Z : Matrix r n ℝ) : Matrix r n ℝ :=
  A * diagProj (Aᵀ * Z)

theorem obliqueNormalProj_def (A Z : Matrix r n ℝ) :
    obliqueNormalProj A Z = A * diagProj (Aᵀ * Z) := rfl

@[simp] theorem obliqueNormalProj_zero_right (A : Matrix r n ℝ) : obliqueNormalProj A 0 = 0 := by
  simp [obliqueNormalProj_def]

@[simp] theorem obliqueNormalProj_neg_right (A Z : Matrix r n ℝ) :
    obliqueNormalProj A (-Z) = -obliqueNormalProj A Z := by simp [obliqueNormalProj_def]

@[simp] theorem obliqueNormalProj_add_right (A Z₁ Z₂ : Matrix r n ℝ) :
    obliqueNormalProj A (Z₁ + Z₂) = obliqueNormalProj A Z₁ + obliqueNormalProj A Z₂ := by
  rw [obliqueNormalProj_def, obliqueNormalProj_def, obliqueNormalProj_def,
    Matrix.mul_add, diagProj_add, Matrix.mul_add]

@[simp] theorem obliqueNormalProj_sub_right (A Z₁ Z₂ : Matrix r n ℝ) :
    obliqueNormalProj A (Z₁ - Z₂) = obliqueNormalProj A Z₁ - obliqueNormalProj A Z₂ := by
  rw [obliqueNormalProj_def, obliqueNormalProj_def, obliqueNormalProj_def,
    Matrix.mul_sub, diagProj_sub, Matrix.mul_sub]

@[simp] theorem obliqueNormalProj_smul_right (A : Matrix r n ℝ) (c : ℝ) (Z : Matrix r n ℝ) :
    obliqueNormalProj A (c • Z) = c • obliqueNormalProj A Z := by
  rw [obliqueNormalProj_def, obliqueNormalProj_def, Matrix.mul_smul, diagProj_smul,
    Matrix.mul_smul]

/-- Closed-form Euclidean tangent projection `obliqueTangentProj A Z = Z - A * diagProj (Aᵀ * Z)`.
-/
@[expose] noncomputable def obliqueTangentProj (A Z : Matrix r n ℝ) : Matrix r n ℝ :=
  Z - A * diagProj (Aᵀ * Z)

theorem obliqueTangentProj_def (A Z : Matrix r n ℝ) :
    obliqueTangentProj A Z = Z - A * diagProj (Aᵀ * Z) := rfl

@[simp] theorem obliqueTangentProj_zero_right (A : Matrix r n ℝ) : obliqueTangentProj A 0 = 0 := by
  simp [obliqueTangentProj_def]

@[simp] theorem obliqueTangentProj_neg_right (A Z : Matrix r n ℝ) :
    obliqueTangentProj A (-Z) = -obliqueTangentProj A Z := by
  rw [obliqueTangentProj_def, obliqueTangentProj_def, Matrix.mul_neg, diagProj_neg,
    Matrix.mul_neg, sub_neg_eq_add, neg_sub]; abel

@[simp] theorem obliqueTangentProj_add_right (A Z₁ Z₂ : Matrix r n ℝ) :
    obliqueTangentProj A (Z₁ + Z₂) = obliqueTangentProj A Z₁ + obliqueTangentProj A Z₂ := by
  rw [obliqueTangentProj_def, obliqueTangentProj_def, obliqueTangentProj_def,
    Matrix.mul_add, diagProj_add, Matrix.mul_add]; abel

@[simp] theorem obliqueTangentProj_sub_right (A Z₁ Z₂ : Matrix r n ℝ) :
    obliqueTangentProj A (Z₁ - Z₂) = obliqueTangentProj A Z₁ - obliqueTangentProj A Z₂ := by
  rw [obliqueTangentProj_def, obliqueTangentProj_def, obliqueTangentProj_def,
    Matrix.mul_sub, diagProj_sub, Matrix.mul_sub]; abel

@[simp] theorem obliqueTangentProj_smul_right (A : Matrix r n ℝ) (c : ℝ) (Z : Matrix r n ℝ) :
    obliqueTangentProj A (c • Z) = c • obliqueTangentProj A Z := by
  rw [obliqueTangentProj_def, obliqueTangentProj_def, Matrix.mul_smul, diagProj_smul,
    Matrix.mul_smul, smul_sub]

/-- Normal-plus-tangent decomposition: `obliqueNormalProj A Z + obliqueTangentProj A Z = Z`. -/
theorem obliqueNormalProj_add_obliqueTangentProj (A Z : Matrix r n ℝ) :
    obliqueNormalProj A Z + obliqueTangentProj A Z = Z := by
  rw [obliqueNormalProj_def, obliqueTangentProj_def, add_sub_cancel]

/-- Subtracting `obliqueTangentProj A Z` from `Z` yields `obliqueNormalProj A Z`. -/
theorem sub_obliqueTangentProj_eq_obliqueNormalProj (A Z : Matrix r n ℝ) :
    Z - obliqueTangentProj A Z = obliqueNormalProj A Z := by
  rw [obliqueNormalProj_def, obliqueTangentProj_def, sub_sub_cancel]

/-- `obliqueNormalProj A Z` always belongs to `Matrix.obliqueNormalSubspace A`. -/
theorem obliqueNormalProj_mem_obliqueNormalSubspace (A Z : Matrix r n ℝ) :
    obliqueNormalProj A Z ∈ obliqueNormalSubspace A := ⟨(Aᵀ * Z).diag, rfl⟩

/-- For `A ∈ unitColNormSet r n`, `obliqueTangentProj A Z ∈ obliqueTangentSubspace A`. -/
theorem obliqueTangentProj_mem_obliqueTangentSubspace {A : Matrix r n ℝ}
    (hA : A ∈ unitColNormSet r n) (Z : Matrix r n ℝ) :
    obliqueTangentProj A Z ∈ obliqueTangentSubspace A := by
  rw [mem_obliqueTangentSubspace_iff, obliqueTangentProj_def, Matrix.mul_sub, diagProj_sub,
    ← Matrix.mul_assoc, diagProj_def (Aᵀ * Z), diagProj_mul_diagonal,
    mem_unitColNormSet_iff_diagProj.mp hA, Matrix.one_mul, ← diagProj_def, sub_self]

/-- For `A ∈ unitColNormSet r n`, `(obliqueTangentSubspace A)ᗮ = obliqueNormalSubspace A`. -/
theorem orthogonal_obliqueTangentSubspace_eq_obliqueNormalSubspace {A : Matrix r n ℝ}
    (hA : A ∈ unitColNormSet r n) : (obliqueTangentSubspace A)ᗮ = obliqueNormalSubspace A := by
  refine le_antisymm (fun Z hZ ↦ ?_) (obliqueNormalSubspace_le_orthogonal A)
  have hP_mem : obliqueTangentProj A Z ∈ obliqueTangentSubspace A :=
    obliqueTangentProj_mem_obliqueTangentSubspace hA Z
  have hZ_orth : ⟪Z, obliqueTangentProj A Z⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hZ _ hP_mem
  have hN_mem : Z - obliqueTangentProj A Z ∈ obliqueNormalSubspace A := by
    rw [sub_obliqueTangentProj_eq_obliqueNormalProj]
    exact obliqueNormalProj_mem_obliqueNormalSubspace A Z
  have hres_orth : ⟪Z - obliqueTangentProj A Z, obliqueTangentProj A Z⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp (obliqueNormalSubspace_le_orthogonal A hN_mem) _ hP_mem
  rw [inner_sub_left, hZ_orth, zero_sub, neg_eq_zero] at hres_orth
  simpa only [inner_self_eq_zero.mp hres_orth, sub_zero] using hN_mem

/-- Every oblique tangent subspace is closed in the Frobenius topology, hence complete. -/
instance instHasOrthogonalProjectionObliqueTangentSubspace (A : Matrix r n ℝ) :
    (obliqueTangentSubspace A).HasOrthogonalProjection := by
  have hclosed : IsClosed (obliqueTangentSubspace A : Set (Matrix r n ℝ)) := by
    rw [obliqueTangentSubspace_def]
    exact isClosed_singleton.preimage (continuous_pi fun i ↦
      (continuous_const.matrix_mul continuous_id).matrix_elem i i).matrix_diagonal
  exact @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Matrix r n ℝ) _ _ _
    (obliqueTangentSubspace A) hclosed.completeSpace_coe

/-- On `Matrix r n ℝ` with the Frobenius inner product, `Submodule.starProjection` onto
`obliqueTangentSubspace A` at `A ∈ unitColNormSet r n` agrees with `obliqueTangentProj A`. -/
theorem starProjection_obliqueTangentSubspace_apply {A : Matrix r n ℝ}
    (hA : A ∈ unitColNormSet r n) (Z : Matrix r n ℝ) :
    (obliqueTangentSubspace A).starProjection Z = obliqueTangentProj A Z :=
  Submodule.eq_starProjection_of_mem_orthogonal
    (obliqueTangentProj_mem_obliqueTangentSubspace hA Z)
    (obliqueNormalSubspace_le_orthogonal A
      (sub_obliqueTangentProj_eq_obliqueNormalProj A Z ▸
        obliqueNormalProj_mem_obliqueNormalSubspace A Z))

/-- `Matrix.obliqueTangentProj A` fixes every element of `Matrix.obliqueTangentSubspace A`. -/
theorem obliqueTangentProj_eq_self_of_mem {A Z : Matrix r n ℝ}
    (hZ : Z ∈ obliqueTangentSubspace A) : obliqueTangentProj A Z = Z := by
  rw [obliqueTangentProj_def, mem_obliqueTangentSubspace_iff.mp hZ, Matrix.mul_zero, sub_zero]

/-- For `A ∈ unitColNormSet r n`, `Matrix.obliqueTangentProj A` is idempotent. -/
theorem obliqueTangentProj_idempotent {A : Matrix r n ℝ} (hA : A ∈ unitColNormSet r n)
    (Z : Matrix r n ℝ) : obliqueTangentProj A (obliqueTangentProj A Z) = obliqueTangentProj A Z :=
  obliqueTangentProj_eq_self_of_mem (obliqueTangentProj_mem_obliqueTangentSubspace hA Z)

/-- For `A ∈ unitColNormSet r n`, `obliqueTangentProj A Z = 0 ↔ Z ∈ obliqueNormalSubspace A`. -/
theorem obliqueTangentProj_eq_zero_iff_mem_obliqueNormalSubspace {A : Matrix r n ℝ}
    (hA : A ∈ unitColNormSet r n) (Z : Matrix r n ℝ) :
    obliqueTangentProj A Z = 0 ↔ Z ∈ obliqueNormalSubspace A := by
  refine ⟨fun h0 ↦ ?_, fun hN ↦ ?_⟩
  · rw [← obliqueNormalProj_add_obliqueTangentProj A Z, h0, add_zero]
    exact obliqueNormalProj_mem_obliqueNormalSubspace A Z
  · rcases mem_obliqueNormalSubspace_iff.mp hN with ⟨d, rfl⟩
    rw [obliqueTangentProj_def, ← Matrix.mul_assoc, diagProj_mul_diagonal,
      mem_unitColNormSet_iff_diagProj.mp hA, Matrix.one_mul, sub_self]

/-- Squared Frobenius norm `‖obliqueNormalProj A Z‖ ^ 2 = ‖diagProj (Aᵀ * Z)‖ ^ 2` at
`A ∈ unitColNormSet r n`. -/
theorem norm_obliqueNormalProj_sq {A : Matrix r n ℝ} (hA : A ∈ unitColNormSet r n)
    (Z : Matrix r n ℝ) : ‖obliqueNormalProj A Z‖ ^ 2 = ‖diagProj (Aᵀ * Z)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, obliqueNormalProj_def,
    diagProj_def, frobenius_norm_diagonal, EuclideanSpace.real_norm_sq_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : ∑ i : r, (A * Matrix.diagonal (Aᵀ * Z).diag) i j *
      (A * Matrix.diagonal (Aᵀ * Z).diag) i j = ((Aᵀ * Z).diag j) ^ 2 * ∑ i : r, (A i j) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_diagonal]; ring
  rw [hsum, hA j, mul_one]

/-- **Pythagorean Frobenius norm formula** for `obliqueTangentProj` at `A ∈ unitColNormSet r n`:
`‖obliqueTangentProj A Z‖ ^ 2 = ‖Z‖ ^ 2 - ‖diagProj (Aᵀ * Z)‖ ^ 2`. -/
theorem norm_obliqueTangentProj_sq {A : Matrix r n ℝ} (hA : A ∈ unitColNormSet r n)
    (Z : Matrix r n ℝ) : ‖obliqueTangentProj A Z‖ ^ 2 = ‖Z‖ ^ 2 - ‖diagProj (Aᵀ * Z)‖ ^ 2 := by
  have horth : ⟪obliqueNormalProj A Z, obliqueTangentProj A Z⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_eq_zero_of_mem_obliqueTangentSubspace_of_mem_obliqueNormalSubspace
      (obliqueTangentProj_mem_obliqueTangentSubspace hA Z)
      (obliqueNormalProj_mem_obliqueNormalSubspace A Z)
  have hpyth : ‖Z‖ ^ 2 = ‖obliqueNormalProj A Z‖ ^ 2 + ‖obliqueTangentProj A Z‖ ^ 2 := by
    conv_lhs => rw [← obliqueNormalProj_add_obliqueTangentProj A Z]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  rw [norm_obliqueNormalProj_sq hA Z] at hpyth; linarith

end TangentAndNormal

/-! #### Smooth embedded submanifold structure on `Matrix.unitColNormSet r n` -/

section Submanifold

open scoped Matrix.Norms.Frobenius
attribute [local instance] PaperLib.Matrix.obliqueFrobeniusTopologicalSpace

private noncomputable def frobeniusPiContinuousLinearEquiv (r n : Type*) [Fintype r] [Fintype n] :
    Matrix r n ℝ ≃L[ℝ] (r → n → ℝ) :=
  AddEquiv.toRealLinearEquiv
    { toFun := fun A i j ↦ A i j, invFun := Matrix.of,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    continuous_id continuous_id

private noncomputable def frobeniusEntryCLM (r n : Type*) [Fintype r] [Fintype n]
    (i : r) (j : n) : Matrix r n ℝ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.proj i)).comp
    (frobeniusPiContinuousLinearEquiv r n).toContinuousLinearMap

private lemma frobeniusEntryCLM_apply {r n : Type*} [Fintype r] [Fintype n]
    (i : r) (j : n) (A : Matrix r n ℝ) : frobeniusEntryCLM r n i j A = A i j := rfl

private noncomputable def obliqueConstraintMap (r n : Type*) [Fintype r] :
    Matrix r n ℝ → (n → ℝ) := fun A j ↦ (∑ i : r, (A i j) ^ 2) - 1

private lemma preimage_obliqueConstraintMap_zero (r n : Type*) [Fintype r] :
    obliqueConstraintMap r n ⁻¹' {0} = unitColNormSet r n := by
  ext A; simp [obliqueConstraintMap, funext_iff, sub_eq_zero]

private lemma contDiff_obliqueConstraintMap (r n : Type*) [Fintype r] [Fintype n] :
    ContDiff ℝ ∞ (obliqueConstraintMap r n) := by
  rw [contDiff_pi]; intro j
  exact (ContDiff.sum (s := (Finset.univ : Finset r)) fun i _ ↦
    ((frobeniusEntryCLM r n i j).contDiff (n := ∞)).pow 2).sub
      (contDiff_const (c := (1 : ℝ)) (n := ∞))

private lemma hasFDerivAt_obliqueConstraintMap {r n : Type*} [Fintype r] [Fintype n]
    (A : Matrix r n ℝ) :
    HasFDerivAt (obliqueConstraintMap r n)
      (ContinuousLinearMap.pi fun j : n ↦
        ∑ i : r, (2 * A i j) • frobeniusEntryCLM r n i j) A := by
  refine hasFDerivAt_pi.mpr fun j ↦ ?_
  have hsum : HasFDerivAt (fun B : Matrix r n ℝ ↦ ∑ i : r, (B i j) ^ 2)
      (∑ i : r, (2 * A i j) • frobeniusEntryCLM r n i j) A := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hL : HasFDerivAt (frobeniusEntryCLM r n i j) (frobeniusEntryCLM r n i j) A :=
      (frobeniusEntryCLM r n i j).hasFDerivAt
    have hsr : (frobeniusEntryCLM r n i j).smulRight (A i j) =
        A i j • frobeniusEntryCLM r n i j := by ext Z; simp [frobeniusEntryCLM_apply, mul_comm]
    have hmul := hL.smul hL
    rw [frobeniusEntryCLM_apply, hsr, ← add_smul, ← two_mul] at hmul
    exact hmul.congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun B ↦ by simp [sq, frobeniusEntryCLM_apply]))
  have hsub := hsum.sub (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) A)
  rwa [sub_zero] at hsub

private lemma isRegularValue_obliqueConstraintMap_zero (r n : Type*) [Fintype r] [Fintype n] :
    TauCeti.IsRegularValue 𝓘(ℝ, Matrix r n ℝ) 𝓘(ℝ, n → ℝ) (obliqueConstraintMap r n) 0 := by
  rw [TauCeti.isRegularValue_iff]; intro A hA
  have hA_mem : A ∈ unitColNormSet r n := by
    rw [← preimage_obliqueConstraintMap_zero, Set.mem_preimage, Set.mem_singleton_iff]; exact hA
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv, (hasFDerivAt_obliqueConstraintMap A).fderiv]
  intro v; refine ⟨Matrix.of fun i j ↦ (v j / 2) * A i j, funext fun j ↦ ?_⟩
  simp only [ContinuousLinearMap.pi_apply, sum_apply, smul_apply, smul_eq_mul,
    frobeniusEntryCLM_apply, Matrix.of_apply]
  have hcalc : ∑ i : r, 2 * A i j * (v j / 2 * A i j) = v j * ∑ i : r, (A i j) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcalc, hA_mem j, mul_one]

/-- Under the Frobenius norm, the oblique matrix set `Matrix.unitColNormSet r n` (`[Nonempty r]`)
is a smooth (`C^∞`) embedded submanifold of `Matrix r n ℝ` of dimension `(|r| - 1) * |n|`. -/
theorem isEmbeddedSubmanifold_unitColNormSet (r n : Type*) [Fintype r] [Nonempty r] [Fintype n] :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix r n ℝ) ∞
      ((Fintype.card r - 1) * Fintype.card n) (unitColNormSet r n) := by
  have : FiniteDimensional ℝ (Matrix r n ℝ) :=
    (frobeniusPiContinuousLinearEquiv r n).symm.toLinearEquiv.finiteDimensional
  have hfin_mat : Module.finrank ℝ (Matrix r n ℝ) = Fintype.card r * Fintype.card n := by
    rw [(frobeniusPiContinuousLinearEquiv r n).toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp
  have hfin_pi : Module.finrank ℝ (n → ℝ) = Fintype.card n := by simp
  have hdim_eq : Module.finrank ℝ (Matrix r n ℝ) - Module.finrank ℝ (n → ℝ) =
      (Fintype.card r - 1) * Fintype.card n := by rw [hfin_mat, hfin_pi, Nat.sub_one_mul]
  rw [← preimage_obliqueConstraintMap_zero, ← hdim_eq]
  refine Manifold.isEmbeddedSubmanifold_preimage_regularValue (J := 𝓘(ℝ, n → ℝ))
    (by simp) (contDiff_obliqueConstraintMap r n).contMDiff
    (by simp [ModelWithCorners.isInteriorPoint_iff])
    (isRegularValue_obliqueConstraintMap_zero r n) ?_
  rw [hfin_mat, hfin_pi]; exact Nat.le_mul_of_pos_left _ Fintype.card_pos

/-- Membership in `Manifold.submanifoldTangentSubspace` of `Matrix.unitColNormSet r n` at
`A ∈ unitColNormSet r n` is equivalent to `diagProj (Aᵀ * Z) = 0`. -/
theorem mem_submanifoldTangentSubspace_unitColNormSet_iff {r n : Type*} [Fintype r] [Fintype n]
    [DecidableEq n] {A : Matrix r n ℝ} (hA : A ∈ unitColNormSet r n)
    (Z : TangentSpace 𝓘(ℝ, Matrix r n ℝ) A) :
    Z ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix r n ℝ) (unitColNormSet r n) A ↔
      diagProj (Aᵀ * NormedSpace.fromTangentSpace A Z) = 0 := by
  have : FiniteDimensional ℝ (Matrix r n ℝ) :=
    (frobeniusPiContinuousLinearEquiv r n).symm.toLinearEquiv.finiteDimensional
  have hA' : A ∈ obliqueConstraintMap r n ⁻¹' {0} := by rwa [preimage_obliqueConstraintMap_zero]
  rw [← preimage_obliqueConstraintMap_zero,
    Manifold.submanifoldTangentSubspace_preimage_regularValue (J := 𝓘(ℝ, n → ℝ))
      (r := ∞) (by simp) (contDiff_obliqueConstraintMap r n).contMDiff
      (by simp [ModelWithCorners.isInteriorPoint_iff])
      (isRegularValue_obliqueConstraintMap_zero r n) hA',
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    (hasFDerivAt_obliqueConstraintMap A).mfderiv_apply, EmbeddingLike.map_eq_zero_iff,
    diagProj_eq_zero_iff]
  refine (funext_iff (f := (ContinuousLinearMap.pi fun j : n ↦
      ∑ i : r, (2 * A i j) • frobeniusEntryCLM r n i j) (NormedSpace.fromTangentSpace A Z))
    (g := 0)).trans (forall_congr' fun j ↦ ?_)
  simp only [ContinuousLinearMap.pi_apply, sum_apply, smul_apply, smul_eq_mul, Pi.zero_apply,
    frobeniusEntryCLM_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have h2 : (∑ i : r, 2 * A i j * (NormedSpace.fromTangentSpace A Z) i j) =
      2 * ∑ i : r, A i j * (NormedSpace.fromTangentSpace A Z) i j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h2, mul_eq_zero]; norm_num

/-- At any `A ∈ unitColNormSet r n`, `Manifold.submanifoldTangentSubspace` of
`Matrix.unitColNormSet r n` coincides with `Matrix.obliqueTangentSubspace A` along
`NormedSpace.fromTangentSpace A`. -/
theorem submanifoldTangentSubspace_unitColNormSet_eq {r n : Type*} [Fintype r] [Fintype n]
    [DecidableEq n] {A : Matrix r n ℝ} (hA : A ∈ unitColNormSet r n) :
    (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix r n ℝ) (unitColNormSet r n) A :
      Set (TangentSpace 𝓘(ℝ, Matrix r n ℝ) A)) =
      {Z | NormedSpace.fromTangentSpace A Z ∈ obliqueTangentSubspace A} := by
  ext Z; exact mem_submanifoldTangentSubspace_unitColNormSet_iff hA Z

end Submanifold

/-! ### 4. Metric retraction on the oblique manifold -/

section MetricRetraction

open WithLp

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n]

/-- Column-normalization metric retraction on the oblique manifold:
`obliqueMetricRetraction A Z = (A + Z) * Matrix.diagonal fun j ↦ (√(((A + Z)ᵀ * (A + Z)) j j))⁻¹`.
-/
@[expose] noncomputable def obliqueMetricRetraction (A Z : Matrix r n ℝ) : Matrix r n ℝ :=
  (A + Z) * Matrix.diagonal fun j ↦ (Real.sqrt (((A + Z)ᵀ * (A + Z)) j j))⁻¹

theorem obliqueMetricRetraction_def (A Z : Matrix r n ℝ) :
    obliqueMetricRetraction A Z =
      (A + Z) * Matrix.diagonal fun j ↦ (Real.sqrt (((A + Z)ᵀ * (A + Z)) j j))⁻¹ := rfl

@[simp, grind =] theorem obliqueMetricRetraction_apply (A Z : Matrix r n ℝ) (i : r) (j : n) :
    obliqueMetricRetraction A Z i j =
      (A i j + Z i j) * (Real.sqrt (((A + Z)ᵀ * (A + Z)) j j))⁻¹ := by
  rw [obliqueMetricRetraction_def, Matrix.mul_diagonal, Matrix.add_apply]

/-- Column-norm reformulation of `Matrix.obliqueMetricRetraction`. -/
theorem obliqueMetricRetraction_eq_mul_diagonal_norm_inv (A Z : Matrix r n ℝ) :
    obliqueMetricRetraction A Z =
      (A + Z) * Matrix.diagonal fun j ↦ (‖(toLp 2 ((A + Z).col j) : EuclideanSpace ℝ r)‖)⁻¹ := by
  rw [obliqueMetricRetraction_def]; congr 2; ext j; congr 1
  rw [← Real.sqrt_sq (norm_nonneg (toLp 2 ((A + Z).col j) : EuclideanSpace ℝ r)),
    EuclideanSpace.real_norm_sq_eq]; congr 1; simp [Matrix.mul_apply, sq]

open scoped Matrix.Norms.Frobenius in
/-- When every column of `A + Z` is nonzero, `obliqueMetricRetraction A Z` belongs to the
Frobenius metric projection `NormedSpace.metricProjSet (unitColNormSet r n) (A + Z)`. -/
theorem obliqueMetricRetraction_mem_metricProjSet {A Z : Matrix r n ℝ}
    (hAZ : ∀ j : n, (A + Z).col j ≠ 0) :
    obliqueMetricRetraction A Z ∈ NormedSpace.metricProjSet (unitColNormSet r n) (A + Z) := by
  rw [metricProjSet_unitColNormSet_eq_singleton_mul_diagonal hAZ, Set.mem_singleton_iff]
  exact obliqueMetricRetraction_eq_mul_diagonal_norm_inv A Z

/-- When every column of `A + Z` is nonzero, `obliqueMetricRetraction A Z ∈ unitColNormSet r n`. -/
theorem obliqueMetricRetraction_mem_unitColNormSet {A Z : Matrix r n ℝ}
    (hAZ : ∀ j : n, (A + Z).col j ≠ 0) : obliqueMetricRetraction A Z ∈ unitColNormSet r n := by
  open scoped Matrix.Norms.Frobenius in exact (obliqueMetricRetraction_mem_metricProjSet hAZ).1

open scoped Matrix.Norms.Frobenius in
/-- For `A ∈ unitColNormSet r n` and `Z ∈ obliqueTangentSubspace A`,
`diagProj ((A + Z)ᵀ * (A + Z)) = 1 + diagProj (Zᵀ * Z)`. -/
theorem diagProj_transpose_add_mul_add_of_mem_obliqueTangentSubspace {A Z : Matrix r n ℝ}
    (hA : A ∈ unitColNormSet r n) (hZ : Z ∈ obliqueTangentSubspace A) :
    diagProj ((A + Z)ᵀ * (A + Z)) = 1 + diagProj (Zᵀ * Z) := by
  have hAZ : diagProj (Aᵀ * Z) = 0 := mem_obliqueTangentSubspace_iff.mp hZ
  have hZA : diagProj (Zᵀ * A) = 0 := by
    rw [← diagProj_transpose, transpose_mul, transpose_transpose, hAZ]
  rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, diagProj_add, diagProj_add,
    diagProj_add, mem_unitColNormSet_iff_diagProj.mp hA, hAZ, hZA, add_zero, zero_add]

open scoped Matrix.Norms.Frobenius in
/-- Every column of `A + Z` is nonzero for `A ∈ unitColNormSet r n`,
`Z ∈ obliqueTangentSubspace A`. -/
theorem col_add_ne_zero_of_mem_obliqueTangentSubspace {A Z : Matrix r n ℝ}
    (hA : A ∈ unitColNormSet r n) (hZ : Z ∈ obliqueTangentSubspace A) (j : n) :
    (A + Z).col j ≠ 0 := fun h0 ↦ by
  have hdiag := congr_fun (congr_fun
    (diagProj_transpose_add_mul_add_of_mem_obliqueTangentSubspace hA hZ) j) j
  have hcol0 : ∀ i : r, (A + Z) i j = 0 := fun i ↦ congr_fun h0 i
  have hlhs : diagProj ((A + Z)ᵀ * (A + Z)) j j = 0 := by simp [Matrix.mul_apply, hcol0]
  have hrhs : (1 + diagProj (Zᵀ * Z)) j j = 1 + ∑ i : r, (Z i j) ^ 2 := by
    simp [Matrix.mul_apply, sq]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (Z i j)]

open scoped Matrix.Norms.Frobenius in
/-- For `A ∈ unitColNormSet r n` and `Z ∈ obliqueTangentSubspace A`,
`obliqueMetricRetraction A Z ∈ unitColNormSet r n`. -/
theorem obliqueMetricRetraction_mem_unitColNormSet_of_mem_tangent {A Z : Matrix r n ℝ}
    (hA : A ∈ unitColNormSet r n) (hZ : Z ∈ obliqueTangentSubspace A) :
    obliqueMetricRetraction A Z ∈ unitColNormSet r n :=
  obliqueMetricRetraction_mem_unitColNormSet (col_add_ne_zero_of_mem_obliqueTangentSubspace hA hZ)

/-- Entrywise nonnegativity preservation: `0 ≤ (A + Z) i j` implies
`0 ≤ obliqueMetricRetraction A Z i j`. -/
theorem obliqueMetricRetraction_nonneg {A Z : Matrix r n ℝ}
    (hAZ : ∀ i j, 0 ≤ (A + Z) i j) (i : r) (j : n) : 0 ≤ obliqueMetricRetraction A Z i j := by
  rw [obliqueMetricRetraction_apply, ← Matrix.add_apply]
  exact mul_nonneg (hAZ i j) (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Zero-step consistency: for `A ∈ unitColNormSet r n`, `obliqueMetricRetraction A 0 = A`. -/
theorem obliqueMetricRetraction_zero_eq_self {A : Matrix r n ℝ} (hA : A ∈ unitColNormSet r n) :
    obliqueMetricRetraction A 0 = A := by
  ext i j; have hAj : (Aᵀ * A) j j = 1 := by simpa [Matrix.mul_apply, sq] using hA j
  simp [hAj]

end MetricRetraction

/-! ### 5. Columnwise simplex set, Hadamard-square equivalence, and `lHalfQuasiNorm` -/

section SimplexSet

/-- Columnwise probability simplex matrix set `{H | (∀ i j, 0 ≤ H i j) ∧ ∀ j, ∑ i, H i j = 1}`. -/
@[expose] def unitSimplexColSet (r n : Type*) [Fintype r] : Set (Matrix r n ℝ) :=
  {H : Matrix r n ℝ | (∀ i j, 0 ≤ H i j) ∧ ∀ j, ∑ i, H i j = 1}

theorem unitSimplexColSet_def (r n : Type*) [Fintype r] :
    unitSimplexColSet r n = {H : Matrix r n ℝ | (∀ i j, 0 ≤ H i j) ∧ ∀ j, ∑ i, H i j = 1} := rfl

@[grind =] theorem mem_unitSimplexColSet_iff {r n : Type*} [Fintype r] {H : Matrix r n ℝ} :
    H ∈ unitSimplexColSet r n ↔ (∀ i j, 0 ≤ H i j) ∧ ∀ j, ∑ i, H i j = 1 := Iff.rfl

/-- `H ∈ unitSimplexColSet r n` iff every column `H.col j` belongs to `Convexity.StdSimplex ℝ r`. -/
theorem mem_unitSimplexColSet_iff_col_mem_stdSimplex {r n : Type*} [Fintype r] {H : Matrix r n ℝ} :
    H ∈ unitSimplexColSet r n ↔
      ∀ j : n, H.col j ∈ Set.range (fun t : Convexity.StdSimplex ℝ r ↦ ⇑t.weights) := by
  rw [mem_unitSimplexColSet_iff]
  simp only [Convexity.StdSimplex.range_toFun_comp_weights, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_ofPred_eq, Matrix.col_apply, forall_and]; rw [forall_comm]

/-- `Matrix.unitSimplexColSet r n` is convex over `ℝ`. -/
theorem convex_unitSimplexColSet (r n : Type*) [Fintype r] : Convex ℝ (unitSimplexColSet r n) := by
  intro H₁ hH₁ H₂ hH₂ a b ha hb hab
  refine ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hH₁.1 i j)) (mul_nonneg hb (hH₂.1 i j)), fun j ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hH₁.2 j, hH₂.2 j, mul_one]; exact hab

/-- `Matrix.unitSimplexColSet r n` is closed in the matrix topology. -/
theorem isClosed_unitSimplexColSet (r n : Type*) [Fintype r] :
    IsClosed (unitSimplexColSet r n) := by
  have heq : unitSimplexColSet r n =
      (⋂ i : r, ⋂ j : n, (fun H : Matrix r n ℝ ↦ H i j) ⁻¹' Set.Ici 0) ∩
        ⋂ j : n, (fun H : Matrix r n ℝ ↦ ∑ i : r, H i j) ⁻¹' {1} := by
    ext H; simp [mem_unitSimplexColSet_iff]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_Ici.preimage (continuous_id.matrix_elem i j)).inter
    (isClosed_iInter fun j ↦ isClosed_singleton.preimage
      (continuous_finsetSum _ fun i _ ↦ continuous_id.matrix_elem i j))

/-- `Matrix.unitSimplexColSet r n` is compact in the matrix topology. -/
theorem isCompact_unitSimplexColSet (r n : Type*) [Fintype r] :
    IsCompact (unitSimplexColSet r n) := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).matrix.of_isClosed_subset
    (isClosed_unitSimplexColSet r n) fun H hH i j ↦ ⟨hH.1 i j, ?_⟩
  rw [← hH.2 j]
  exact Finset.single_le_sum (f := fun k : r ↦ H k j) (fun k _ ↦ hH.1 k j) (Finset.mem_univ i)

/-- The Hadamard square `A ⊙ A` of any `A ∈ unitColNormSet r n` lies in `unitSimplexColSet r n`. -/
theorem hadamard_self_mem_unitSimplexColSet {r n : Type*} [Fintype r] {A : Matrix r n ℝ}
    (hA : A ∈ unitColNormSet r n) : A ⊙ A ∈ unitSimplexColSet r n :=
  ⟨fun i j ↦ mul_self_nonneg (A i j), fun j ↦ by simpa [sq] using hA j⟩

/-- Every matrix `H ∈ unitSimplexColSet r n` admits an entrywise nonnegative oblique square root
`A ∈ unitColNormSet r n` satisfying `H = A ⊙ A`. -/
theorem exists_nonneg_mem_unitColNormSet_hadamard_of_mem_unitSimplexColSet {r n : Type*}
    [Fintype r] {H : Matrix r n ℝ} (hH : H ∈ unitSimplexColSet r n) :
    ∃ A ∈ unitColNormSet r n, (∀ i j, 0 ≤ A i j) ∧ H = A ⊙ A := by
  refine ⟨Matrix.of fun i j ↦ Real.sqrt (H i j), fun j ↦ ?_,
    fun i j ↦ Real.sqrt_nonneg (H i j), Matrix.ext fun i j ↦ (Real.mul_self_sqrt (hH.1 i j)).symm⟩
  simp_rw [Matrix.of_apply, Real.sq_sqrt (hH.1 _ j)]; exact hH.2 j

/-- **Hadamard-square equivalence between the simplex matrix set and the oblique manifold**:
`H ∈ unitSimplexColSet r n ↔ ∃ A ∈ unitColNormSet r n, H = A ⊙ A`. -/
theorem mem_unitSimplexColSet_iff_exists_mem_unitColNormSet_hadamard {r n : Type*} [Fintype r]
    {H : Matrix r n ℝ} : H ∈ unitSimplexColSet r n ↔ ∃ A ∈ unitColNormSet r n, H = A ⊙ A := by
  refine ⟨fun hH ↦ ?_, fun ⟨A, hA, hH_eq⟩ ↦ hH_eq ▸ hadamard_self_mem_unitSimplexColSet hA⟩
  obtain ⟨A, hA, -, hH_eq⟩ := exists_nonneg_mem_unitColNormSet_hadamard_of_mem_unitSimplexColSet hH
  exact ⟨A, hA, hH_eq⟩

end SimplexSet

section LHalfQuasiNorm

variable {r n : Type*} [Fintype r] [Fintype n]

/-- Entrywise $\ell_{1/2}^{1/2}$ functional `lHalfQuasiNorm H = ∑ i, ∑ j, Real.sqrt (H i j)` on
`Matrix r n ℝ` (whose square `(lHalfQuasiNorm H) ^ 2` is the $\ell_{1/2}$ quasi-norm on entrywise
nonnegative matrices; note `Real.sqrt` vanishes on nonpositive entries). -/
@[expose] noncomputable def lHalfQuasiNorm (H : Matrix r n ℝ) : ℝ :=
  ∑ i : r, ∑ j : n, Real.sqrt (H i j)

theorem lHalfQuasiNorm_def (H : Matrix r n ℝ) :
    lHalfQuasiNorm H = ∑ i : r, ∑ j : n, Real.sqrt (H i j) := rfl

/-- `Matrix.lHalfQuasiNorm` is always nonnegative. -/
theorem lHalfQuasiNorm_nonneg (H : Matrix r n ℝ) : 0 ≤ lHalfQuasiNorm H :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

@[simp] theorem lHalfQuasiNorm_zero : lHalfQuasiNorm (0 : Matrix r n ℝ) = 0 := by
  simp [lHalfQuasiNorm_def]

/-- On entrywise nonnegative matrices, `lHalfQuasiNorm H = 0` iff `H = 0`. -/
theorem lHalfQuasiNorm_eq_zero_iff_of_nonneg {H : Matrix r n ℝ} (hH : ∀ i j, 0 ≤ H i j) :
    lHalfQuasiNorm H = 0 ↔ H = 0 := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h0 ↦ by rw [h0, lHalfQuasiNorm_zero]⟩
  rw [lHalfQuasiNorm_def] at h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun i' : r ↦ ∑ j' : n, Real.sqrt (H i' j'))
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).mp h i (Finset.mem_univ i)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun j' : n ↦ Real.sqrt (H i j'))
    (fun _ _ ↦ Real.sqrt_nonneg _)).mp hi j (Finset.mem_univ j)
  exact (Real.sqrt_eq_zero (hH i j)).mp hij

/-- **Hadamard-square $\ell_{1/2}$-to-$\ell_1$ identity**: `lHalfQuasiNorm (A ⊙ A) = A.entryL1Norm`.
-/
theorem lHalfQuasiNorm_hadamard_self (A : Matrix r n ℝ) :
    lHalfQuasiNorm (A ⊙ A) = A.entryL1Norm := by
  rw [lHalfQuasiNorm_def, entryL1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hadamard_apply, ← sq, Real.sqrt_sq_eq_abs]

/-- Positive $1/2$-homogeneity: for `0 ≤ c`, `lHalfQuasiNorm (c • H) = √c * lHalfQuasiNorm H`. -/
theorem lHalfQuasiNorm_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (H : Matrix r n ℝ) :
    lHalfQuasiNorm (c • H) = Real.sqrt c * lHalfQuasiNorm H := by
  rw [lHalfQuasiNorm_def, lHalfQuasiNorm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ Real.sqrt_mul hc (H i j)

/-- Subadditivity of `Matrix.lHalfQuasiNorm` (`∑ √(H₁ + H₂) ≤ ∑ √H₁ + ∑ √H₂`). -/
theorem lHalfQuasiNorm_add_le (H₁ H₂ : Matrix r n ℝ) :
    lHalfQuasiNorm (H₁ + H₂) ≤ lHalfQuasiNorm H₁ + lHalfQuasiNorm H₂ := by
  have hle (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by
    by_cases hx : 0 ≤ x; · rw [Real.sq_sqrt hx]
    linarith [sq_nonneg (Real.sqrt x)]
  rw [lHalfQuasiNorm_def, lHalfQuasiNorm_def, lHalfQuasiNorm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.add_apply]
  by_cases hsum : H₁ i j + H₂ i j ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hsum]
    exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · push Not at hsum
    refine (sq_le_sq₀ (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
    rw [Real.sq_sqrt hsum.le]
    nlinarith [hle (H₁ i j), hle (H₂ i j), Real.sqrt_nonneg (H₁ i j), Real.sqrt_nonneg (H₂ i j)]

end LHalfQuasiNorm

/-! ### 6. Concrete witnesses on `Fin 2 × Fin 1`, `Fin 1 × Fin 2`, and `Fin 2 × Fin 2` -/

section Witnesses

private lemma one_mem_unitSimplexColSet_fin2 :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ unitSimplexColSet (Fin 2) (Fin 2) :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
   fun j ↦ by fin_cases j <;> simp [Matrix.one_apply]⟩

private lemma lHalfQuasiNorm_one_fin2 : lHalfQuasiNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  simp [lHalfQuasiNorm_def, Fin.sum_univ_two, Matrix.one_apply]; norm_num

private def swapSimplexFin2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma swapSimplexFin2_mem_unitSimplexColSet :
    swapSimplexFin2 ∈ unitSimplexColSet (Fin 2) (Fin 2) :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [swapSimplexFin2],
   fun j ↦ by fin_cases j <;> simp [swapSimplexFin2]⟩

private lemma lHalfQuasiNorm_swapSimplexFin2 : lHalfQuasiNorm swapSimplexFin2 = 2 := by
  simp [lHalfQuasiNorm_def, swapSimplexFin2, Fin.sum_univ_two]; norm_num

/-- Non-homogeneity witness: `lHalfQuasiNorm (4 • 1) = 4 ≠ 8 = 4 * lHalfQuasiNorm 1` on `Fin 2`. -/
theorem exists_lHalfQuasiNorm_smul_ne :
    ∃ (c : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ),
      0 < c ∧ H ∈ unitSimplexColSet (Fin 2) (Fin 2) ∧
        lHalfQuasiNorm (c • H) ≠ c * lHalfQuasiNorm H := by
  refine ⟨4, 1, by norm_num, one_mem_unitSimplexColSet_fin2, ?_⟩
  rw [lHalfQuasiNorm_smul_nonneg (by norm_num : (0 : ℝ) ≤ 4), lHalfQuasiNorm_one_fin2,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

/-- Non-convexity witness: `lHalfQuasiNorm` is not convex on `unitSimplexColSet (Fin 2) (Fin 2)`. -/
theorem not_convexOn_lHalfQuasiNorm_unitSimplexColSet :
    ¬ ConvexOn ℝ (unitSimplexColSet (Fin 2) (Fin 2)) lHalfQuasiNorm := by
  intro hconv
  have hineq := hconv.2 one_mem_unitSimplexColSet_fin2 swapSimplexFin2_mem_unitSimplexColSet
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : lHalfQuasiNorm ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 / 2 : ℝ) • swapSimplexFin2) = 4 * Real.sqrt (1 / 2) := by
    simp [lHalfQuasiNorm_def, swapSimplexFin2, Fin.sum_univ_two, Matrix.one_apply]; ring
  rw [lHalfQuasiNorm_one_fin2, lHalfQuasiNorm_swapSimplexFin2, hmid] at hineq
  simp only [smul_eq_mul] at hineq
  have hsq : (4 * Real.sqrt (1 / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- Non-subadditivity witness for `(lHalfQuasiNorm ·) ^ 2` on `unitSimplexColSet (Fin 2) (Fin 2)`.
-/
theorem exists_lHalfQuasiNorm_sq_add_gt :
    ∃ H₁ ∈ unitSimplexColSet (Fin 2) (Fin 2), ∃ H₂ ∈ unitSimplexColSet (Fin 2) (Fin 2),
      lHalfQuasiNorm H₁ ^ 2 + lHalfQuasiNorm H₂ ^ 2 < lHalfQuasiNorm (H₁ + H₂) ^ 2 := by
  refine ⟨1, one_mem_unitSimplexColSet_fin2, swapSimplexFin2,
    swapSimplexFin2_mem_unitSimplexColSet, ?_⟩
  have hsum : lHalfQuasiNorm ((1 : Matrix (Fin 2) (Fin 2) ℝ) + swapSimplexFin2) = 4 := by
    simp [lHalfQuasiNorm_def, swapSimplexFin2, Fin.sum_univ_two, Matrix.one_apply]; norm_num
  rw [lHalfQuasiNorm_one_fin2, lHalfQuasiNorm_swapSimplexFin2, hsum]; norm_num

/-- Strict containment witness: `stiefelMatrixSet (Fin 2) (Fin 2) ⊂ unitColNormSet (Fin 2) (Fin 2)`.
-/
theorem stiefelMatrixSet_ssubset_unitColNormSet_fin2 :
    stiefelMatrixSet (Fin 2) (Fin 2) ⊂ unitColNormSet (Fin 2) (Fin 2) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨stiefelMatrixSet_subset_unitColNormSet (Fin 2) (Fin 2),
    fun heq ↦ ?_⟩
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hB_ob : B ∈ unitColNormSet (Fin 2) (Fin 2) := fun j ↦ by fin_cases j <;> simp [B]
  have h01 := congr_fun (congr_fun (isOrthonormalCols_iff.mp (heq ▸ hB_ob)) 0) 1
  simp [B, Matrix.mul_apply] at h01

/-- `unitColNormSet (Fin 2) (Fin 1)` ($\mathcal{OB}(2, 1) \cong S^1$) is infinite. -/
theorem infinite_unitColNormSet_fin2_fin1 : (unitColNormSet (Fin 2) (Fin 1)).Infinite := by
  let f : Set.Icc (0 : ℝ) 1 → unitColNormSet (Fin 2) (Fin 1) := fun t ↦
    ⟨Matrix.of fun i _ ↦ if i = 0 then t.val else Real.sqrt (1 - t.val ^ 2), fun j ↦ by
      fin_cases j; rw [Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Matrix.of_apply, ↓reduceIte, h10]; rw [Real.sq_sqrt
          (by nlinarith [t.property.1, t.property.2])]
      ring⟩
  have hinj : Function.Injective f := fun t₁ t₂ h ↦ Subtype.ext <| by
    simpa [f] using congr_fun (congr_fun (congrArg Subtype.val h) 0) 0
  have : Infinite (Set.Icc (0 : ℝ) 1) := Set.Icc.infinite (by norm_num : (0 : ℝ) < 1)
  exact Set.infinite_coe_iff.mp (Infinite.of_injective f hinj)

private noncomputable def sphereEuclideanSpaceFin1EquivBool :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ≃ Bool where
  toFun x := decide (0 ≤ x.val.ofLp 0)
  invFun b := ⟨(WithLp.toLp 2 (fun _ : Fin 1 ↦ if b then (1 : ℝ) else -1) :
      EuclideanSpace ℝ (Fin 1)), by
    rw [mem_sphere_zero_iff_norm]; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq]; cases b <;> simp⟩
  left_inv x := by
    apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i
    have hx : (x.val.ofLp 0) ^ 2 = 1 := by
      have h2 := EuclideanSpace.real_norm_sq_eq x.val
      rw [mem_sphere_zero_iff_norm.mp x.property, one_pow, Fintype.sum_unique] at h2; exact h2.symm
    rcases sq_eq_one_iff.mp hx with hpos | hneg <;> simp [*]
  right_inv b := by cases b <;> simp

/-- In contrast to `unitColNormSet (Fin 2) (Fin 1)`, `Fin 2 → S⁰` is finite of cardinality `4`. -/
theorem natCard_sphere_euclideanSpace_fin1_fun_fin2 :
    Nat.card (Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) = 4 := by
  rw [Nat.card_congr (Equiv.arrowCongr (Equiv.refl (Fin 2)) sphereEuclideanSpaceFin1EquivBool)]
  simp

/-- Consequently `unitColNormSet (Fin 1) (Fin 2)` has cardinality `4`. -/
theorem natCard_unitColNormSet_fin1_fin2 : Nat.card (unitColNormSet (Fin 1) (Fin 2)) = 4 := by
  rw [Nat.card_congr (obliqueSphereHomeomorph (Fin 1) (Fin 2)).toEquiv]
  exact natCard_sphere_euclideanSpace_fin1_fun_fin2

open scoped Matrix.Norms.Frobenius in
/-- Concrete positive and negative witnesses on `Matrix (Fin 2) (Fin 1) ℝ`:
for `A = (1, 0)ᵀ` and `Z = (0, 1)ᵀ`, we have `A ∈ unitColNormSet (Fin 2) (Fin 1)`,
`Z ∈ obliqueTangentSubspace A`, `A ∉ obliqueTangentSubspace A`, `A ∈ obliqueNormalSubspace A`,
`obliqueTangentProj A (A + Z) = Z`, `obliqueNormalProj A (A + Z) = A`,
`obliqueMetricRetraction A Z = (Real.sqrt 2)⁻¹ • (A + Z)`, and
`obliqueMetricRetraction A (-A) ∉ unitColNormSet (Fin 2) (Fin 1)`. -/
theorem oblique_witness_fin2_fin1 :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    A ∈ unitColNormSet (Fin 2) (Fin 1) ∧ Z ≠ 0 ∧ Z ∈ obliqueTangentSubspace A ∧
      A ∉ obliqueTangentSubspace A ∧ A ∈ obliqueNormalSubspace A ∧
      obliqueTangentProj A (A + Z) = Z ∧ obliqueNormalProj A (A + Z) = A ∧
      obliqueMetricRetraction A Z = (Real.sqrt 2)⁻¹ • (A + Z) ∧
      obliqueMetricRetraction A (-A) ∉ unitColNormSet (Fin 2) (Fin 1) := by
  intro A Z
  have hA : A ∈ unitColNormSet (Fin 2) (Fin 1) := fun j ↦ by fin_cases j; simp [A]
  have hZ_ne : Z ≠ 0 := fun h0 ↦ by have h1 := congr_fun (congr_fun h0 1) 0; simp [Z] at h1
  have hZ : Z ∈ obliqueTangentSubspace A := by
    rw [mem_obliqueTangentSubspace_iff_forall_sum]; intro j; fin_cases j; simp [A, Z]
  have hA_not_tan : A ∉ obliqueTangentSubspace A := fun hmem ↦ by
    have h0 := (mem_obliqueTangentSubspace_iff_forall_sum.mp hmem) 0; simp [A] at h0
  have hA_norm : A ∈ obliqueNormalSubspace A := ⟨1, by rw [Matrix.diagonal_one', Matrix.mul_one]⟩
  have htan : obliqueTangentProj A (A + Z) = Z := by
    rw [obliqueTangentProj_add_right,
      (obliqueTangentProj_eq_zero_iff_mem_obliqueNormalSubspace hA A).mpr hA_norm, zero_add,
      obliqueTangentProj_eq_self_of_mem hZ]
  have hnorm : obliqueNormalProj A (A + Z) = A := by
    have hsum := obliqueNormalProj_add_obliqueTangentProj A (A + Z)
    rw [htan] at hsum; exact add_right_cancel hsum
  have hret : obliqueMetricRetraction A Z = (Real.sqrt 2)⁻¹ • (A + Z) := by
    ext i j; obtain rfl : j = 0 := Subsingleton.elim j 0
    have hgram : ((A + Z)ᵀ * (A + Z)) 0 0 = 2 := by
      simp [A, Z, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
    rw [obliqueMetricRetraction_apply, hgram, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      mul_comm]
  have hneg : obliqueMetricRetraction A (-A) ∉ unitColNormSet (Fin 2) (Fin 1) := fun hmem ↦ by
    have h0 := hmem 0; simp [obliqueMetricRetraction_apply] at h0
  exact ⟨hA, hZ_ne, hZ, hA_not_tan, hA_norm, htan, hnorm, hret, hneg⟩

open scoped Matrix.Norms.Frobenius in
/-- Concrete rational witnesses on `Matrix (Fin 2) (Fin 2) ℝ`: for
$A = \begin{pmatrix} 1 & 3/5 \\ 0 & 4/5 \end{pmatrix}$ and
$Z = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$, `A ∈ unitColNormSet (Fin 2) (Fin 2)`,
`A ∉ stiefelMatrixSet (Fin 2) (Fin 2)`, `Z ∈ obliqueTangentSubspace A`,
`Z ∉ stiefelTangentSubspace A`, `A ⊙ A ∈ unitSimplexColSet (Fin 2) (Fin 2)`,
`A ∉ unitSimplexColSet (Fin 2) (Fin 2)`, and `lHalfQuasiNorm (A ⊙ A) = 12 / 5`. -/
theorem oblique_witness_fin2_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if j = 0 then (if i = 0 then 1 else 0) else (if i = 0 then 3 / 5 else 4 / 5)
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    A ∈ unitColNormSet (Fin 2) (Fin 2) ∧ A ∉ stiefelMatrixSet (Fin 2) (Fin 2) ∧
      Z ∈ obliqueTangentSubspace A ∧ Z ∉ stiefelTangentSubspace A ∧
      A ⊙ A ∈ unitSimplexColSet (Fin 2) (Fin 2) ∧ A ∉ unitSimplexColSet (Fin 2) (Fin 2) ∧
      lHalfQuasiNorm (A ⊙ A) = 12 / 5 := by
  intro A Z
  have hA : A ∈ unitColNormSet (Fin 2) (Fin 2) := fun j ↦ by
    fin_cases j <;> simp [A, Fin.sum_univ_two]; norm_num
  have hA_not_st : A ∉ stiefelMatrixSet (Fin 2) (Fin 2) := fun hst ↦ by
    have h01 := congr_fun (congr_fun (isOrthonormalCols_iff.mp hst) 0) 1
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hZ_ob : Z ∈ obliqueTangentSubspace A := by
    rw [mem_obliqueTangentSubspace_iff_forall_sum]; intro j; fin_cases j <;> simp [A, Z]
  have hZ_not_st : Z ∉ stiefelTangentSubspace A := fun hst ↦ by
    have h01 := congr_fun (congr_fun (mem_stiefelTangentSubspace_iff.mp hst) 0) 1
    simp [A, Z, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hAA_sim : A ⊙ A ∈ unitSimplexColSet (Fin 2) (Fin 2) :=
    hadamard_self_mem_unitSimplexColSet hA
  have hA_not_sim : A ∉ unitSimplexColSet (Fin 2) (Fin 2) := fun hsim ↦ by
    have h1 := hsim.2 1; simp [A, Fin.sum_univ_two] at h1; linarith
  have hlhalf : lHalfQuasiNorm (A ⊙ A) = 12 / 5 := by
    rw [lHalfQuasiNorm_hadamard_self, entryL1Norm_def]; simp [A, Fin.sum_univ_two]; norm_num
  exact ⟨hA, hA_not_st, hZ_ob, hZ_not_st, hAA_sim, hA_not_sim, hlhalf⟩

end Witnesses

end PaperLib.Matrix
