module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.MoorePenrose

/-!
# Gram Matrices, Pseudoinverse Projections, and Regularized Gram Inverses

Finite-family Gram and cross-Gram inner-product infrastructure in real inner product spaces `X`,
connecting finite generator families `ψ : Fin d → X` and their span `tangentSpan ψ` to
normal-equation exactness, Riesz representation on `tangentSpan ψ`, dual-metric kernel
invariance, Moore–Penrose pseudoinverse projections, orthogonal least squares, penalized
quadratic subproblems, spectral whitening into an orthonormal basis of `tangentSpan ψ`, and
spectral/Tikhonov regularizations of square and positive semidefinite matrices. All results are
proved under standard Lean axioms.

## Main declarations

- **Cross-Gram matrices, inner-product vectors & tangent combinations**:
  `Optimization.crossGram`, `Optimization.innerVec`, `Optimization.tangentCombine`,
  `Optimization.tangentSpan`, `Optimization.finiteDimensional_tangentSpan`,
  `Optimization.hasOrthogonalProjection_tangentSpan`, `Optimization.mem_tangentSpan_iff`,
  `Optimization.tangentCombine_mem_tangentSpan`.
- **Inner product, norm & kernel identities**:
  `Optimization.inner_tangentCombine_left`, `Optimization.inner_tangentCombine_right`,
  `Optimization.innerVec_tangentCombine`, `Optimization.inner_tangentCombine_tangentCombine`,
  `Optimization.norm_sq_tangentCombine`, `Optimization.gram_mulVec_eq_zero_iff`.
- **Normal-equation exactness, Riesz representation & dual-metric invariance**:
  `Optimization.gram_mul_covariancePseudoInverse_mulVec_of_ortho_ker`,
  `Optimization.gram_mulVec_covariancePseudoInverse_mulVec_of_ortho_ker`,
  `Optimization.covariancePseudoInverse_mul_gram_mulVec_of_ortho_ker`,
  `Optimization.inner_tangentCombine_covariancePseudoInverse_eq`,
  `Optimization.eq_tangentCombine_covariancePseudoInverse_of_inner_eq`,
  `Optimization.covariancePseudoInverse_gram_mul_gram_mul_covariancePseudoInverse`.
- **Moore–Penrose projections, least squares & penalized quadratics**:
  `Optimization.tangentCombine_covariancePseudoInverse_mulVec`,
  `Optimization.tangentCombine_covariancePseudoInverse_innerVec_eq_starProjection`,
  `Optimization.tangentCombine_covariancePseudoInverse_crossGram_eq_starProjection`,
  `Optimization.norm_sub_tangentCombine_sq_eq`,
  `Optimization.isMinOn_norm_sub_tangentCombine_iff`,
  `Optimization.norm_covariancePseudoInverse_innerVec_le`,
  `Optimization.norm_covariancePseudoInverse_innerVec_eq_iff`,
  `Optimization.isMinOn_penalizedQuad_iff`,
  `Optimization.isMinOn_penalizedQuad_covariancePseudoInverse`,
  `Optimization.norm_le_of_isMinOn_penalizedQuad`,
  `Optimization.norm_eq_iff_of_isMinOn_penalizedQuad`.
- **Spectral decomposition, orthonormalization & regularized inverses**:
  `Optimization.gramMatrix_eq_eigenvectorUnitary_mul_diagonal`,
  `Optimization.covariancePseudoInverse_gram_eq_eigenvectorUnitary_mul_diagonal`,
  `Optimization.posEigenIdx`, `Optimization.whitenMatrix`,
  `Optimization.whitenMatrix_transpose_mul_self`, `Optimization.orthonormalTangentFamily`,
  `Optimization.orthonormal_orthonormalTangentFamily`,
  `Optimization.span_orthonormalTangentFamily`,
  `Optimization.card_posEigenIdx_eq_finrank_tangentSpan`, `Optimization.tikhonovInv`,
  `Optimization.spectralCutoffInv`, `Optimization.spectralFloorInv`,
  `Optimization.spectralLowProj`, `Optimization.spectralFloorInv_eq_add`,
  `Optimization.posDef_add_smul_one`, `Optimization.posDef_tikhonovInv`,
  `Optimization.posDef_spectralFloorInv`, `Optimization.posSemidef_spectralCutoffInv`,
  `Optimization.toEuclideanLin_spectralLowProj`,
  `Optimization.spectralCutoffInv_zero_of_posSemidef`,
  `Optimization.tendsto_tikhonovInv_mulVec_of_mem_range`,
  `Optimization.tendsto_smul_tikhonovInv_atTop`,
  `Optimization.rankDeficient_gramProjection_witness`.

## References

* Anthony Nouy, Agustín Somacal, *Natural gradient descent with momentum*, arXiv:2604.15554
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Set Submodule
open scoped InnerProductSpace MatrixOrder Topology

namespace Optimization

section TangentFamily

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Cross-Gram matrix of `ψ : Fin m → X` and `φ : Fin n → X` with entries `⟪ψ i, φ j⟫_ℝ`. -/
def crossGram {m n : ℕ} (ψ : Fin m → X) (φ : Fin n → X) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ⟪ψ i, φ j⟫_ℝ

theorem crossGram_def {m n : ℕ} (ψ : Fin m → X) (φ : Fin n → X) :
    crossGram ψ φ = Matrix.of fun i j ↦ ⟪ψ i, φ j⟫_ℝ := by rfl

@[simp, grind =]
theorem crossGram_apply {m n : ℕ} (ψ : Fin m → X) (φ : Fin n → X) (i : Fin m) (j : Fin n) :
    crossGram ψ φ i j = ⟪ψ i, φ j⟫_ℝ := by rfl

/-- The self cross-Gram matrix `crossGram ψ ψ` equals `Matrix.gram ℝ ψ`. -/
theorem crossGram_self_eq_gram {d : ℕ} (ψ : Fin d → X) : crossGram ψ ψ = Matrix.gram ℝ ψ := by
  ext i j; simp

/-- Transposing a cross-Gram matrix swaps the two generator families. -/
theorem crossGram_transpose {m n : ℕ} (ψ : Fin m → X) (φ : Fin n → X) :
    (crossGram ψ φ)ᵀ = crossGram φ ψ := by
  ext i j; simp [real_inner_comm]

/-- Vector of inner products `i ↦ ⟪ψ i, w⟫_ℝ` of `ψ : Fin d → X` against `w : X`. -/
def innerVec {d : ℕ} (ψ : Fin d → X) (w : X) : Fin d → ℝ := fun i ↦ ⟪ψ i, w⟫_ℝ

theorem innerVec_def {d : ℕ} (ψ : Fin d → X) (w : X) : innerVec ψ w = fun i ↦ ⟪ψ i, w⟫_ℝ := by
  rfl

@[simp, grind =]
theorem innerVec_apply {d : ℕ} (ψ : Fin d → X) (w : X) (i : Fin d) :
    innerVec ψ w i = ⟪ψ i, w⟫_ℝ := by rfl

@[simp]
theorem innerVec_zero {d : ℕ} (ψ : Fin d → X) : innerVec ψ 0 = 0 := by ext i; simp

theorem innerVec_add {d : ℕ} (ψ : Fin d → X) (w₁ w₂ : X) :
    innerVec ψ (w₁ + w₂) = innerVec ψ w₁ + innerVec ψ w₂ := by ext i; simp [inner_add_right]

theorem innerVec_smul {d : ℕ} (ψ : Fin d → X) (r : ℝ) (w : X) :
    innerVec ψ (r • w) = r • innerVec ψ w := by ext i; simp [inner_smul_right]

/-- Linear combination `∑ i, c.ofLp i • ψ i` of `ψ : Fin d → X` with Euclidean coordinates `c`. -/
def tangentCombine {d : ℕ} (ψ : Fin d → X) (c : EuclideanSpace ℝ (Fin d)) : X :=
  ∑ i, c.ofLp i • ψ i

theorem tangentCombine_def {d : ℕ} (ψ : Fin d → X) (c : EuclideanSpace ℝ (Fin d)) :
    tangentCombine ψ c = ∑ i, c.ofLp i • ψ i := by rfl

@[simp]
theorem tangentCombine_zero {d : ℕ} (ψ : Fin d → X) : tangentCombine ψ 0 = 0 := by
  simp [tangentCombine_def]

theorem tangentCombine_add {d : ℕ} (ψ : Fin d → X) (c₁ c₂ : EuclideanSpace ℝ (Fin d)) :
    tangentCombine ψ (c₁ + c₂) = tangentCombine ψ c₁ + tangentCombine ψ c₂ := by
  simp [tangentCombine_def, add_smul, Finset.sum_add_distrib]

theorem tangentCombine_smul {d : ℕ} (ψ : Fin d → X) (r : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    tangentCombine ψ (r • c) = r • tangentCombine ψ c := by
  simp [tangentCombine_def, smul_smul, Finset.smul_sum]

theorem tangentCombine_sub {d : ℕ} (ψ : Fin d → X) (c₁ c₂ : EuclideanSpace ℝ (Fin d)) :
    tangentCombine ψ (c₁ - c₂) = tangentCombine ψ c₁ - tangentCombine ψ c₂ := by
  simp [tangentCombine_def, sub_smul, Finset.sum_sub_distrib]

theorem tangentCombine_neg {d : ℕ} (ψ : Fin d → X) (c : EuclideanSpace ℝ (Fin d)) :
    tangentCombine ψ (-c) = -tangentCombine ψ c := by simp [tangentCombine_def]

@[simp]
theorem tangentCombine_single {d : ℕ} (ψ : Fin d → X) (i : Fin d) (r : ℝ) :
    tangentCombine ψ (EuclideanSpace.single i r) = r • ψ i := by simp [tangentCombine_def]

/-- Subspace of `X` spanned by the finite generator family `ψ : Fin d → X`. -/
def tangentSpan {d : ℕ} (ψ : Fin d → X) : Submodule ℝ X := Submodule.span ℝ (Set.range ψ)

theorem tangentSpan_def {d : ℕ} (ψ : Fin d → X) :
    tangentSpan ψ = Submodule.span ℝ (Set.range ψ) := by rfl

/-- `tangentSpan ψ` is finite-dimensional because it is spanned by a finite family. -/
instance finiteDimensional_tangentSpan {d : ℕ} (ψ : Fin d → X) :
    FiniteDimensional ℝ (tangentSpan ψ) := by
  rw [tangentSpan_def]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ)

/-- `tangentSpan ψ` admits an orthogonal projection as a finite-dimensional subspace. -/
instance hasOrthogonalProjection_tangentSpan {d : ℕ} (ψ : Fin d → X) :
    (tangentSpan ψ).HasOrthogonalProjection := inferInstance

/-- Membership in `tangentSpan ψ` is equivalent to representability via `tangentCombine ψ`. -/
theorem mem_tangentSpan_iff {d : ℕ} (ψ : Fin d → X) (v : X) :
    v ∈ tangentSpan ψ ↔ ∃ c : EuclideanSpace ℝ (Fin d), tangentCombine ψ c = v := by
  rw [tangentSpan_def, Submodule.mem_span_range_iff_exists_fun ℝ]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨WithLp.toLp 2 c, by simpa [tangentCombine_def] using hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c.ofLp, by simpa [tangentCombine_def] using hc⟩⟩

@[simp]
theorem tangentCombine_mem_tangentSpan {d : ℕ} (ψ : Fin d → X) (c : EuclideanSpace ℝ (Fin d)) :
    tangentCombine ψ c ∈ tangentSpan ψ := (mem_tangentSpan_iff ψ _).mpr ⟨c, rfl⟩

/-! ### Inner Product, Norm, and Kernel Identities -/

/-- Left inner product with a tangent combination reduces to a dot product with `innerVec ψ w`. -/
theorem inner_tangentCombine_left {d : ℕ} (ψ : Fin d → X)
    (c : EuclideanSpace ℝ (Fin d)) (w : X) :
    ⟪tangentCombine ψ c, w⟫_ℝ = c.ofLp ⬝ᵥ innerVec ψ w := by
  simp [tangentCombine_def, sum_inner, real_inner_smul_left, dotProduct]

/-- Right inner product with `tangentCombine ψ c` equals `innerVec ψ w ⬝ᵥ c.ofLp`. -/
theorem inner_tangentCombine_right {d : ℕ} (ψ : Fin d → X)
    (w : X) (c : EuclideanSpace ℝ (Fin d)) :
    ⟪w, tangentCombine ψ c⟫_ℝ = innerVec ψ w ⬝ᵥ c.ofLp := by
  rw [real_inner_comm, inner_tangentCombine_left, dotProduct_comm]

/-- Applying `innerVec ψ` to `tangentCombine φ c` yields `crossGram ψ φ *ᵥ c.ofLp`. -/
@[simp]
theorem innerVec_tangentCombine {m n : ℕ} (ψ : Fin m → X) (φ : Fin n → X)
    (c : EuclideanSpace ℝ (Fin n)) :
    innerVec ψ (tangentCombine φ c) = crossGram ψ φ *ᵥ c.ofLp := by
  ext i
  simp [tangentCombine_def, inner_sum, real_inner_smul_right, Matrix.mulVec, dotProduct, mul_comm]

/-- Inner product between two tangent combinations equals `c₁.ofLp ⬝ᵥ (crossGram ψ φ *ᵥ c₂.ofLp)`.
-/
theorem inner_tangentCombine_tangentCombine {m n : ℕ} (ψ : Fin m → X) (φ : Fin n → X)
    (c₁ : EuclideanSpace ℝ (Fin m)) (c₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪tangentCombine ψ c₁, tangentCombine φ c₂⟫_ℝ = c₁.ofLp ⬝ᵥ (crossGram ψ φ *ᵥ c₂.ofLp) := by
  rw [inner_tangentCombine_left, innerVec_tangentCombine]

/-- Squared norm of a tangent combination equals `c.ofLp ⬝ᵥ (Matrix.gram ℝ ψ *ᵥ c.ofLp)`. -/
theorem norm_sq_tangentCombine {d : ℕ} (ψ : Fin d → X) (c : EuclideanSpace ℝ (Fin d)) :
    ‖tangentCombine ψ c‖ ^ 2 = c.ofLp ⬝ᵥ (Matrix.gram ℝ ψ *ᵥ c.ofLp) := by
  rw [← real_inner_self_eq_norm_sq, inner_tangentCombine_tangentCombine, crossGram_self_eq_gram]

/-- The Gram matrix kernel coincides with the synthesis kernel of `tangentCombine ψ`. -/
theorem gram_mulVec_eq_zero_iff {d : ℕ} (ψ : Fin d → X) (c : EuclideanSpace ℝ (Fin d)) :
    Matrix.gram ℝ ψ *ᵥ c.ofLp = 0 ↔ tangentCombine ψ c = 0 := by
  constructor
  · intro hGc
    have hnorm : ‖tangentCombine ψ c‖ ^ 2 = 0 := by
      rw [norm_sq_tangentCombine, hGc, dotProduct_zero]
    simpa using sq_eq_zero_iff.mp hnorm
  · intro hc
    rw [← crossGram_self_eq_gram, ← innerVec_tangentCombine, hc, innerVec_zero]

/-! ### Normal-Equation Exactness, Riesz Representation, and Dual-Metric Invariance -/

/-- For any `b : Fin d → ℝ` orthogonal to `ker (tangentCombine ψ)`,
`Matrix.gram ℝ ψ * (Matrix.gram ℝ ψ).covariancePseudoInverse` fixes `b`. -/
theorem gram_mul_covariancePseudoInverse_mulVec_of_ortho_ker {d : ℕ} (ψ : Fin d → X)
    {b : Fin d → ℝ}
    (hb : ∀ c : EuclideanSpace ℝ (Fin d), tangentCombine ψ c = 0 → c.ofLp ⬝ᵥ b = 0) :
    (Matrix.gram ℝ ψ * (Matrix.gram ℝ ψ).covariancePseudoInverse) *ᵥ b = b := by
  set G := Matrix.gram ℝ ψ
  set Gdag := G.covariancePseudoInverse
  set z : Fin d → ℝ := b - (G * Gdag) *ᵥ b
  have hmul : G * Gdag * G = G :=
    Matrix.mul_covariancePseudoInverse_mul (Matrix.posSemidef_gram ℝ ψ)
  have hcomm : G * Gdag = Gdag * G := (Matrix.commute_covariancePseudoInverse G).eq
  have hGz : G *ᵥ z = 0 := by
    dsimp only [z]
    rw [mulVec_sub, mulVec_mulVec, hcomm, ← Matrix.mul_assoc, hmul, sub_self]
  have hz1 : z ⬝ᵥ b = 0 :=
    hb (WithLp.toLp 2 z) ((gram_mulVec_eq_zero_iff ψ (WithLp.toLp 2 z)).mp hGz)
  have hz2 : z ⬝ᵥ ((G * Gdag) *ᵥ b) = 0 := by
    have hGt : Gᵀ = G := (Matrix.isHermitian_gram ℝ ψ).eq
    calc
      z ⬝ᵥ ((G * Gdag) *ᵥ b) = (Gᵀ *ᵥ z) ⬝ᵥ (Gdag *ᵥ b) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      _ = (G *ᵥ z) ⬝ᵥ (Gdag *ᵥ b) := by rw [hGt]
      _ = 0 := by rw [hGz, zero_dotProduct]
  have hzz : z ⬝ᵥ z = 0 := by simp only [z, dotProduct_sub, hz1, hz2, sub_zero]
  exact (sub_eq_zero.mp (dotProduct_self_eq_zero.mp hzz)).symm

/-- Normal-equation exactness `G *ᵥ (G† *ᵥ b) = b` for `b` orthogonal to
`ker (tangentCombine ψ)`. -/
theorem gram_mulVec_covariancePseudoInverse_mulVec_of_ortho_ker {d : ℕ} (ψ : Fin d → X)
    {b : Fin d → ℝ}
    (hb : ∀ c : EuclideanSpace ℝ (Fin d), tangentCombine ψ c = 0 → c.ofLp ⬝ᵥ b = 0) :
    Matrix.gram ℝ ψ *ᵥ ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ b) = b := by
  rw [mulVec_mulVec, gram_mul_covariancePseudoInverse_mulVec_of_ortho_ker ψ hb]

/-- Commuted normal-equation exactness `(G† * G) *ᵥ b = b` for `b` orthogonal to
`ker (tangentCombine ψ)`. -/
theorem covariancePseudoInverse_mul_gram_mulVec_of_ortho_ker {d : ℕ} (ψ : Fin d → X)
    {b : Fin d → ℝ}
    (hb : ∀ c : EuclideanSpace ℝ (Fin d), tangentCombine ψ c = 0 → c.ofLp ⬝ᵥ b = 0) :
    ((Matrix.gram ℝ ψ).covariancePseudoInverse * Matrix.gram ℝ ψ) *ᵥ b = b := by
  rw [(Matrix.commute_covariancePseudoInverse (Matrix.gram ℝ ψ)).symm.eq,
    gram_mul_covariancePseudoInverse_mulVec_of_ortho_ker ψ hb]

/-- Riesz representation on `tangentSpan ψ`: for any `ℝ`-linear form `ℓ` on `X`, synthesizing
`(Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ (fun i ↦ ℓ (ψ i))` represents `ℓ` on
`tangentSpan ψ`. -/
theorem inner_tangentCombine_covariancePseudoInverse_eq {d : ℕ}
    {F : Type*} [FunLike F X ℝ] [LinearMapClass F ℝ X ℝ]
    (ψ : Fin d → X) (ℓ : F) {w : X} (hw : w ∈ tangentSpan ψ) :
    ⟪tangentCombine ψ
        (WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ fun i ↦ ℓ (ψ i))),
      w⟫_ℝ = ℓ w := by
  set b : Fin d → ℝ := fun i ↦ ℓ (ψ i)
  have hmap : ∀ c : EuclideanSpace ℝ (Fin d), c.ofLp ⬝ᵥ b = ℓ (tangentCombine ψ c) := fun c ↦ by
    simp [tangentCombine_def, b, dotProduct, map_sum, map_smul]
  have hb : ∀ c : EuclideanSpace ℝ (Fin d), tangentCombine ψ c = 0 → c.ofLp ⬝ᵥ b = 0 :=
    fun c hc ↦ by rw [hmap c, hc, map_zero]
  obtain ⟨c, rfl⟩ := (mem_tangentSpan_iff ψ w).mp hw
  set G := Matrix.gram ℝ ψ
  have hGt : Gᵀ = G := (Matrix.isHermitian_gram ℝ ψ).eq
  calc
    ⟪tangentCombine ψ (WithLp.toLp 2 (G.covariancePseudoInverse *ᵥ b)), tangentCombine ψ c⟫_ℝ
        = (G.covariancePseudoInverse *ᵥ b) ⬝ᵥ (G *ᵥ c.ofLp) := by
          rw [inner_tangentCombine_tangentCombine, crossGram_self_eq_gram]
    _ = (G *ᵥ (G.covariancePseudoInverse *ᵥ b)) ⬝ᵥ c.ofLp := by
          rw [dotProduct_mulVec, ← mulVec_transpose, hGt]
    _ = b ⬝ᵥ c.ofLp := by rw [gram_mulVec_covariancePseudoInverse_mulVec_of_ortho_ker ψ hb]
    _ = ℓ (tangentCombine ψ c) := by rw [dotProduct_comm, hmap c]

/-- Uniqueness of the Riesz representer on `tangentSpan ψ` synthesized from `G† *ᵥ (ℓ ∘ ψ)`. -/
theorem eq_tangentCombine_covariancePseudoInverse_of_inner_eq {d : ℕ}
    {F : Type*} [FunLike F X ℝ] [LinearMapClass F ℝ X ℝ]
    (ψ : Fin d → X) (ℓ : F) {u : X} (hu : u ∈ tangentSpan ψ)
    (hinner : ∀ w ∈ tangentSpan ψ, ⟪u, w⟫_ℝ = ℓ w) :
    u = tangentCombine ψ
      (WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ fun i ↦ ℓ (ψ i))) := by
  set r := tangentCombine ψ
    (WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ fun i ↦ ℓ (ψ i)))
  have hmem : u - r ∈ tangentSpan ψ :=
    (tangentSpan ψ).sub_mem hu (tangentCombine_mem_tangentSpan _ _)
  have hself : ⟪u - r, u - r⟫_ℝ = 0 := by
    rw [inner_sub_left, hinner _ hmem,
      inner_tangentCombine_covariancePseudoInverse_eq ψ ℓ hmem, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- Dual-metric kernel-invariance identity: if `ψ_X : Fin d → X` and `ψ_W : Fin d → W` have the
same synthesis kernel, then `G_X† * G_X * G_W† = G_W†`. -/
theorem covariancePseudoInverse_gram_mul_gram_mul_covariancePseudoInverse
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {d : ℕ}
    (ψ_X : Fin d → X) (ψ_W : Fin d → W)
    (hker : ∀ c : EuclideanSpace ℝ (Fin d),
      tangentCombine ψ_X c = 0 ↔ tangentCombine ψ_W c = 0) :
    (Matrix.gram ℝ ψ_X).covariancePseudoInverse * Matrix.gram ℝ ψ_X *
        (Matrix.gram ℝ ψ_W).covariancePseudoInverse =
      (Matrix.gram ℝ ψ_W).covariancePseudoInverse := by
  set GX := Matrix.gram ℝ ψ_X
  set GW := Matrix.gram ℝ ψ_W
  have hcol : ∀ v : Fin d → ℝ, (GX.covariancePseudoInverse * GX) *ᵥ
      (GW.covariancePseudoInverse *ᵥ v) = GW.covariancePseudoInverse *ᵥ v := by
    intro v
    refine covariancePseudoInverse_mul_gram_mulVec_of_ortho_ker ψ_X fun c hcX ↦ ?_
    have hcW : GW *ᵥ c.ofLp = 0 := (gram_mulVec_eq_zero_iff ψ_W c).mpr ((hker c).mp hcX)
    have hGdag_c : GW.covariancePseudoInverse *ᵥ c.ofLp = 0 := by
      have hpen : GW.covariancePseudoInverse =
          (GW.covariancePseudoInverse * GW.covariancePseudoInverse) * GW := by
        calc
          GW.covariancePseudoInverse
              = GW.covariancePseudoInverse * (GW * GW.covariancePseudoInverse) := by
                rw [← Matrix.mul_assoc, Matrix.covariancePseudoInverse_mul_self_mul]
          _ = (GW.covariancePseudoInverse * GW.covariancePseudoInverse) * GW := by
                rw [(Matrix.commute_covariancePseudoInverse GW).eq, Matrix.mul_assoc]
      conv_lhs => rw [hpen]
      rw [← mulVec_mulVec, hcW, mulVec_zero]
    have hGt : (GW.covariancePseudoInverse)ᵀ = GW.covariancePseudoInverse :=
      (Matrix.posSemidef_covariancePseudoInverse GW).isHermitian.eq
    calc
      c.ofLp ⬝ᵥ (GW.covariancePseudoInverse *ᵥ v)
          = ((GW.covariancePseudoInverse)ᵀ *ᵥ c.ofLp) ⬝ᵥ v := by
            rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = (GW.covariancePseudoInverse *ᵥ c.ofLp) ⬝ᵥ v := by rw [hGt]
      _ = 0 := by rw [hGdag_c, zero_dotProduct]
  ext i j
  have h := congrFun (hcol fun k ↦ if k = j then 1 else 0) i
  rw [mulVec_mulVec] at h
  simpa [Matrix.mulVec, dotProduct] using h

/-! ### Moore–Penrose Pseudoinverse Projections, Least Squares, and Penalized Quadratics -/

private lemma covariancePseudoInverse_mul_gram_mulVec_innerVec {d : ℕ} (ψ : Fin d → X) (w : X) :
    ((Matrix.gram ℝ ψ).covariancePseudoInverse * Matrix.gram ℝ ψ) *ᵥ innerVec ψ w =
      innerVec ψ w :=
  covariancePseudoInverse_mul_gram_mulVec_of_ortho_ker ψ fun c hc ↦ by
    rw [← inner_tangentCombine_left, hc, inner_zero_left]

/-- Applying `G† G` to `c` leaves `tangentCombine ψ c` invariant even when `G` is singular. -/
theorem tangentCombine_covariancePseudoInverse_mulVec {d : ℕ} (ψ : Fin d → X)
    (c : EuclideanSpace ℝ (Fin d)) :
    tangentCombine ψ
        (WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ
          (Matrix.gram ℝ ψ *ᵥ c.ofLp))) =
      tangentCombine ψ c := by
  set G := Matrix.gram ℝ ψ
  set u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (G.covariancePseudoInverse *ᵥ (G *ᵥ c.ofLp))
  have hGu : G *ᵥ (u - c).ofLp = 0 := by
    change G *ᵥ (u.ofLp - c.ofLp) = 0
    have hu : G *ᵥ u.ofLp = G *ᵥ c.ofLp := by
      change G *ᵥ (G.covariancePseudoInverse *ᵥ (G *ᵥ c.ofLp)) = G *ᵥ c.ofLp
      rw [mulVec_mulVec, mulVec_mulVec,
        Matrix.mul_covariancePseudoInverse_mul (Matrix.posSemidef_gram ℝ ψ)]
    rw [mulVec_sub, hu, sub_self]
  have hdiff : tangentCombine ψ u - tangentCombine ψ c = 0 := by
    rw [← tangentCombine_sub]
    exact (gram_mulVec_eq_zero_iff ψ (u - c)).mp hGu
  exact sub_eq_zero.mp hdiff

/-- Synthesizing `G† *ᵥ innerVec ψ w` yields `(tangentSpan ψ).starProjection w`. -/
theorem tangentCombine_covariancePseudoInverse_innerVec_eq_starProjection
    {d : ℕ} (ψ : Fin d → X) (w : X) :
    tangentCombine ψ
        (WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ innerVec ψ w)) =
      (tangentSpan ψ).starProjection w := by
  set G := Matrix.gram ℝ ψ
  set Gdag := G.covariancePseudoInverse
  set p : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Gdag *ᵥ innerVec ψ w)
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (tangentCombine_mem_tangentSpan ψ p) fun z hz ↦ ?_).symm
  obtain ⟨c, rfl⟩ := (mem_tangentSpan_iff ψ z).mp hz
  rw [inner_sub_left, sub_eq_zero]
  have hGt : Gᵀ = G := (Matrix.isHermitian_gram ℝ ψ).eq
  have hcomm : Gdag * G = G * Gdag := (Matrix.commute_covariancePseudoInverse G).symm.eq
  calc
    ⟪w, tangentCombine ψ c⟫_ℝ = innerVec ψ w ⬝ᵥ c.ofLp := inner_tangentCombine_right ψ w c
    _ = ((Gdag * G) *ᵥ innerVec ψ w) ⬝ᵥ c.ofLp := by
      rw [covariancePseudoInverse_mul_gram_mulVec_innerVec]
    _ = ((G * Gdag) *ᵥ innerVec ψ w) ⬝ᵥ c.ofLp := by rw [hcomm]
    _ = (Gdag *ᵥ innerVec ψ w) ⬝ᵥ (G *ᵥ c.ofLp) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hGt]
    _ = ⟪tangentCombine ψ p, tangentCombine ψ c⟫_ℝ := by
      rw [inner_tangentCombine_tangentCombine, crossGram_self_eq_gram]

/-- Cross-Gram Moore–Penrose projection identity onto `tangentSpan ψ`. -/
theorem tangentCombine_covariancePseudoInverse_crossGram_eq_starProjection
    {d m : ℕ} (ψ : Fin d → X) (φ : Fin m → X) (p : EuclideanSpace ℝ (Fin m)) :
    tangentCombine ψ
        (WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ
          (crossGram ψ φ *ᵥ p.ofLp))) =
      (tangentSpan ψ).starProjection (tangentCombine φ p) := by
  rw [← innerVec_tangentCombine]
  exact tangentCombine_covariancePseudoInverse_innerVec_eq_starProjection ψ (tangentCombine φ p)

/-- Pythagorean orthogonal decomposition of `‖w - tangentCombine ψ c‖ ^ 2` around
`(tangentSpan ψ).starProjection w`. -/
theorem norm_sub_tangentCombine_sq_eq {d : ℕ} (ψ : Fin d → X)
    (w : X) (c : EuclideanSpace ℝ (Fin d)) :
    ‖w - tangentCombine ψ c‖ ^ 2 =
      ‖w - (tangentSpan ψ).starProjection w‖ ^ 2 +
        ‖(tangentSpan ψ).starProjection w - tangentCombine ψ c‖ ^ 2 := by
  have horth : ⟪w - (tangentSpan ψ).starProjection w,
      (tangentSpan ψ).starProjection w - tangentCombine ψ c⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero w _
      ((tangentSpan ψ).sub_mem (Submodule.starProjection_apply_mem (tangentSpan ψ) w)
        (tangentCombine_mem_tangentSpan ψ c))
  have hsplit : w - tangentCombine ψ c =
      (w - (tangentSpan ψ).starProjection w) +
        ((tangentSpan ψ).starProjection w - tangentCombine ψ c) := by abel
  rw [hsplit]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth

/-- Global minimizers of `c ↦ ‖w - tangentCombine ψ c‖ ^ 2` are characterized by
`Matrix.gram ℝ ψ *ᵥ c.ofLp = innerVec ψ w`. -/
theorem isMinOn_norm_sub_tangentCombine_iff {d : ℕ} (ψ : Fin d → X)
    (w : X) (c : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun c' ↦ ‖w - tangentCombine ψ c'‖ ^ 2) Set.univ c ↔
      Matrix.gram ℝ ψ *ᵥ c.ofLp = innerVec ψ w := by
  have hproj_iff : IsMinOn (fun c' ↦ ‖w - tangentCombine ψ c'‖ ^ 2) Set.univ c ↔
      tangentCombine ψ c = (tangentSpan ψ).starProjection w := by
    constructor
    · intro hmin
      set c₀ := WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ innerVec ψ w)
      have hc₀ : tangentCombine ψ c₀ = (tangentSpan ψ).starProjection w :=
        tangentCombine_covariancePseudoInverse_innerVec_eq_starProjection ψ w
      have hle : ‖w - tangentCombine ψ c‖ ^ 2 ≤ ‖w - tangentCombine ψ c₀‖ ^ 2 :=
        hmin (Set.mem_univ c₀)
      rw [hc₀, norm_sub_tangentCombine_sq_eq ψ w c] at hle
      have hsq : ‖(tangentSpan ψ).starProjection w - tangentCombine ψ c‖ ^ 2 = 0 :=
        le_antisymm (by linarith) (sq_nonneg _)
      exact (sub_eq_zero.mp (by simpa using sq_eq_zero_iff.mp hsq)).symm
    · intro hEq c' _
      change ‖w - tangentCombine ψ c‖ ^ 2 ≤ ‖w - tangentCombine ψ c'‖ ^ 2
      rw [norm_sub_tangentCombine_sq_eq ψ w c, norm_sub_tangentCombine_sq_eq ψ w c', hEq,
        sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
  rw [hproj_iff]
  constructor
  · intro hEq
    ext i
    have hinner : ⟪w - (tangentSpan ψ).starProjection w, ψ i⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero w (ψ i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [inner_sub_left, sub_eq_zero, ← hEq] at hinner
    calc
      (Matrix.gram ℝ ψ *ᵥ c.ofLp) i = innerVec ψ (tangentCombine ψ c) i := by
        rw [innerVec_tangentCombine, crossGram_self_eq_gram]
      _ = ⟪tangentCombine ψ c, ψ i⟫_ℝ := real_inner_comm _ _
      _ = ⟪w, ψ i⟫_ℝ := hinner.symm
      _ = innerVec ψ w i := real_inner_comm _ _
  · intro hnormal
    calc
      tangentCombine ψ c = tangentCombine ψ
          (WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ
            (Matrix.gram ℝ ψ *ᵥ c.ofLp))) :=
        (tangentCombine_covariancePseudoInverse_mulVec ψ c).symm
      _ = tangentCombine ψ
            (WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ innerVec ψ w)) := by
        rw [hnormal]
      _ = (tangentSpan ψ).starProjection w :=
        tangentCombine_covariancePseudoInverse_innerVec_eq_starProjection ψ w

private lemma norm_sq_eq_pseudoinverse_add_diff {d : ℕ} (ψ : Fin d → X)
    (w : X) (c : EuclideanSpace ℝ (Fin d))
    (hc : Matrix.gram ℝ ψ *ᵥ c.ofLp = innerVec ψ w) :
    ‖c‖ ^ 2 =
      ‖WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ innerVec ψ w)‖ ^ 2 +
        ‖c - WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ innerVec ψ w)‖ ^ 2 := by
  set G := Matrix.gram ℝ ψ
  set c₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (G.covariancePseudoInverse *ᵥ innerVec ψ w)
  set P := G.covariancePseudoInverse * G
  have hc₀_eq : c₀.ofLp = P *ᵥ c.ofLp := by
    change G.covariancePseudoInverse *ᵥ innerVec ψ w = (G.covariancePseudoInverse * G) *ᵥ c.ofLp
    rw [← hc, mulVec_mulVec]
  have hPt : Pᵀ = P := (Matrix.isHermitian_covariancePseudoInverse_mul G).eq
  have hPP : P * P = P := by
    simp only [P, ← Matrix.mul_assoc]; rw [Matrix.covariancePseudoInverse_mul_self_mul G]
  have horth : ⟪c₀, c - c₀⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (c.ofLp - c₀.ofLp) ⬝ᵥ star c₀.ofLp = 0
    rw [star_trivial, dotProduct_comm, hc₀_eq]
    calc
      (P *ᵥ c.ofLp) ⬝ᵥ (c.ofLp - P *ᵥ c.ofLp)
          = (c.ofLp ᵥ* P) ⬝ᵥ (c.ofLp - P *ᵥ c.ofLp) := by rw [← mulVec_transpose, hPt]
      _ = c.ofLp ⬝ᵥ (P *ᵥ c.ofLp - (P * P) *ᵥ c.ofLp) := by
        rw [← dotProduct_mulVec, mulVec_sub, mulVec_mulVec]
      _ = 0 := by rw [hPP, sub_self, dotProduct_zero]
  have hsplit : c = c₀ + (c - c₀) := by abel
  conv_lhs => rw [hsplit]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth

/-- Minimum-norm property of the Moore–Penrose pseudoinverse least-squares solution. -/
theorem norm_covariancePseudoInverse_innerVec_le {d : ℕ} (ψ : Fin d → X)
    (w : X) (c : EuclideanSpace ℝ (Fin d))
    (hc : Matrix.gram ℝ ψ *ᵥ c.ofLp = innerVec ψ w) :
    ‖WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ innerVec ψ w)‖ ≤ ‖c‖ := by
  have hsq :
      ‖WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ innerVec ψ w)‖ ^ 2 ≤
        ‖c‖ ^ 2 := by
    rw [norm_sq_eq_pseudoinverse_add_diff ψ w c hc]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact abs_le_of_sq_le_sq' hsq (norm_nonneg c) |>.2

/-- Uniqueness of the minimum-norm least-squares solution: a solution `c` to
`Matrix.gram ℝ ψ *ᵥ c.ofLp = innerVec ψ w` attains the minimal norm if and only if it equals
the Moore–Penrose pseudoinverse solution. -/
theorem norm_covariancePseudoInverse_innerVec_eq_iff {d : ℕ} (ψ : Fin d → X)
    (w : X) (c : EuclideanSpace ℝ (Fin d))
    (hc : Matrix.gram ℝ ψ *ᵥ c.ofLp = innerVec ψ w) :
    ‖WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ innerVec ψ w)‖ = ‖c‖ ↔
      c = WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ innerVec ψ w) := by
  set c₀ := WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ innerVec ψ w)
  constructor
  · intro heq
    have hsq := norm_sq_eq_pseudoinverse_add_diff ψ w c hc
    change ‖c‖ ^ 2 = ‖c₀‖ ^ 2 + ‖c - c₀‖ ^ 2 at hsq
    rw [heq] at hsq
    have hzero : ‖c - c₀‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (by simpa using sq_eq_zero_iff.mp hzero)
  · rintro rfl; rfl

private lemma penalizedQuad_eq_norm_sq_sub {d : ℕ} (ψ : Fin d → X) {b : Fin d → ℝ}
    (hb : ∀ c : EuclideanSpace ℝ (Fin d), tangentCombine ψ c = 0 → c.ofLp ⬝ᵥ b = 0)
    {s : ℝ} (hs : 0 < s) (δ : EuclideanSpace ℝ (Fin d)) :
    let g := tangentCombine ψ (WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ b))
    b ⬝ᵥ δ.ofLp + (1 / (2 * s)) * (δ.ofLp ⬝ᵥ (Matrix.gram ℝ ψ *ᵥ δ.ofLp)) =
      (1 / (2 * s)) * ‖(-s • g) - tangentCombine ψ δ‖ ^ 2 - (s / 2) * ‖g‖ ^ 2 := by
  intro g
  have hbg : innerVec ψ g = b := by
    dsimp only [g]
    rw [innerVec_tangentCombine, crossGram_self_eq_gram]
    exact gram_mulVec_covariancePseudoInverse_mulVec_of_ortho_ker ψ hb
  have hneg : (-s • g) - tangentCombine ψ δ = -(s • g + tangentCombine ψ δ) := by
    rw [neg_smul]; abel
  have hsq : ‖(-s • g) - tangentCombine ψ δ‖ ^ 2 =
      s ^ 2 * ‖g‖ ^ 2 + 2 * s * (b ⬝ᵥ δ.ofLp) + δ.ofLp ⬝ᵥ (Matrix.gram ℝ ψ *ᵥ δ.ofLp) := by
    rw [hneg, norm_neg, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hs.le, mul_pow,
      inner_smul_left, RCLike.conj_to_real, inner_tangentCombine_right, hbg,
      norm_sq_tangentCombine ψ δ]
    ring
  have hs0 : s ≠ 0 := hs.ne'
  rw [hsq]; field_simp; ring

/-- Global minimizers of `δ ↦ b ⬝ᵥ δ.ofLp + (1 / (2 * s)) * (δ.ofLp ⬝ᵥ (Matrix.gram ℝ ψ *ᵥ δ.ofLp))`
(`0 < s`) for `b` orthogonal to `ker (tangentCombine ψ)` satisfy `G *ᵥ δ.ofLp = -s • b`. -/
theorem isMinOn_penalizedQuad_iff {d : ℕ} (ψ : Fin d → X) {b : Fin d → ℝ}
    (hb : ∀ c : EuclideanSpace ℝ (Fin d), tangentCombine ψ c = 0 → c.ofLp ⬝ᵥ b = 0)
    {s : ℝ} (hs : 0 < s) (δ : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun δ' : EuclideanSpace ℝ (Fin d) ↦
        b ⬝ᵥ δ'.ofLp + (1 / (2 * s)) * (δ'.ofLp ⬝ᵥ (Matrix.gram ℝ ψ *ᵥ δ'.ofLp)))
      Set.univ δ ↔ Matrix.gram ℝ ψ *ᵥ δ.ofLp = -s • b := by
  set g := tangentCombine ψ (WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ b))
  have hbg : innerVec ψ g = b := by
    dsimp only [g]
    rw [innerVec_tangentCombine, crossGram_self_eq_gram]
    exact gram_mulVec_covariancePseudoInverse_mulVec_of_ortho_ker ψ hb
  have hpos : 0 < 1 / (2 * s) := div_pos one_pos (mul_pos two_pos hs)
  have hequiv :
      IsMinOn (fun δ' : EuclideanSpace ℝ (Fin d) ↦
          b ⬝ᵥ δ'.ofLp + (1 / (2 * s)) * (δ'.ofLp ⬝ᵥ (Matrix.gram ℝ ψ *ᵥ δ'.ofLp)))
        Set.univ δ ↔
      IsMinOn (fun δ' ↦ ‖(-s • g) - tangentCombine ψ δ'‖ ^ 2) Set.univ δ := by
    simp only [isMinOn_univ_iff]
    constructor <;> intro hmin δ'
    · have hle := hmin δ'
      rw [penalizedQuad_eq_norm_sq_sub ψ hb hs δ, penalizedQuad_eq_norm_sq_sub ψ hb hs δ'] at hle
      exact le_of_mul_le_mul_left (by linarith) hpos
    · have hmul := mul_le_mul_of_nonneg_left (hmin δ') hpos.le
      rw [penalizedQuad_eq_norm_sq_sub ψ hb hs δ, penalizedQuad_eq_norm_sq_sub ψ hb hs δ']
      linarith
  rw [hequiv, isMinOn_norm_sub_tangentCombine_iff, innerVec_smul, hbg]

/-- `WithLp.toLp 2 (-s • ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ b))` globally minimizes the
penalized quadratic subproblem on `Set.univ`. -/
theorem isMinOn_penalizedQuad_covariancePseudoInverse {d : ℕ} (ψ : Fin d → X) {b : Fin d → ℝ}
    (hb : ∀ c : EuclideanSpace ℝ (Fin d), tangentCombine ψ c = 0 → c.ofLp ⬝ᵥ b = 0)
    {s : ℝ} (hs : 0 < s) :
    IsMinOn (fun δ' : EuclideanSpace ℝ (Fin d) ↦
        b ⬝ᵥ δ'.ofLp + (1 / (2 * s)) * (δ'.ofLp ⬝ᵥ (Matrix.gram ℝ ψ *ᵥ δ'.ofLp)))
      Set.univ (WithLp.toLp 2 (-s • ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ b))) := by
  rw [isMinOn_penalizedQuad_iff ψ hb hs]
  change Matrix.gram ℝ ψ *ᵥ (-s • ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ b)) = -s • b
  rw [Matrix.mulVec_smul, gram_mulVec_covariancePseudoInverse_mulVec_of_ortho_ker ψ hb]

private lemma innerVec_neg_smul_representer {d : ℕ} (ψ : Fin d → X) {b : Fin d → ℝ}
    (hb : ∀ c : EuclideanSpace ℝ (Fin d), tangentCombine ψ c = 0 → c.ofLp ⬝ᵥ b = 0) (s : ℝ) :
    innerVec ψ (-s • tangentCombine ψ
      (WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ b))) = -s • b := by
  rw [innerVec_smul, innerVec_tangentCombine, crossGram_self_eq_gram,
    gram_mulVec_covariancePseudoInverse_mulVec_of_ortho_ker ψ hb]

/-- Minimal-norm property of `-s • (G† *ᵥ b)` among penalized quadratic global minimizers. -/
theorem norm_le_of_isMinOn_penalizedQuad {d : ℕ} (ψ : Fin d → X) {b : Fin d → ℝ}
    (hb : ∀ c : EuclideanSpace ℝ (Fin d), tangentCombine ψ c = 0 → c.ofLp ⬝ᵥ b = 0)
    {s : ℝ} (hs : 0 < s) {δ : EuclideanSpace ℝ (Fin d)}
    (hδ : IsMinOn (fun δ' : EuclideanSpace ℝ (Fin d) ↦
        b ⬝ᵥ δ'.ofLp + (1 / (2 * s)) * (δ'.ofLp ⬝ᵥ (Matrix.gram ℝ ψ *ᵥ δ'.ofLp))) Set.univ δ) :
    ‖WithLp.toLp 2 (-s • ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ b))‖ ≤ ‖δ‖ := by
  have hbg := innerVec_neg_smul_representer ψ hb s
  have hle := norm_covariancePseudoInverse_innerVec_le ψ _ δ
    (hbg.symm ▸ (isMinOn_penalizedQuad_iff ψ hb hs δ).mp hδ)
  rwa [hbg, Matrix.mulVec_smul] at hle

/-- Uniqueness of the minimal-norm global minimizer of the penalized quadratic subproblem. -/
theorem norm_eq_iff_of_isMinOn_penalizedQuad {d : ℕ} (ψ : Fin d → X) {b : Fin d → ℝ}
    (hb : ∀ c : EuclideanSpace ℝ (Fin d), tangentCombine ψ c = 0 → c.ofLp ⬝ᵥ b = 0)
    {s : ℝ} (hs : 0 < s) {δ : EuclideanSpace ℝ (Fin d)}
    (hδ : IsMinOn (fun δ' : EuclideanSpace ℝ (Fin d) ↦
        b ⬝ᵥ δ'.ofLp + (1 / (2 * s)) * (δ'.ofLp ⬝ᵥ (Matrix.gram ℝ ψ *ᵥ δ'.ofLp))) Set.univ δ) :
    ‖WithLp.toLp 2 (-s • ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ b))‖ = ‖δ‖ ↔
      δ = WithLp.toLp 2 (-s • ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ b)) := by
  have hbg := innerVec_neg_smul_representer ψ hb s
  have hiff := norm_covariancePseudoInverse_innerVec_eq_iff ψ _ δ
    (hbg.symm ▸ (isMinOn_penalizedQuad_iff ψ hb hs δ).mp hδ)
  rwa [hbg, Matrix.mulVec_smul] at hiff

/-! ### Spectral Decomposition and Orthonormalization of Generating Families -/

/-- Orthogonal spectral diagonalization `G = U * diagonal λ * Uᵀ` of `Matrix.gram ℝ ψ`. -/
theorem gramMatrix_eq_eigenvectorUnitary_mul_diagonal {d : ℕ} (ψ : Fin d → X) :
    Matrix.gram ℝ ψ =
      ((Matrix.isHermitian_gram ℝ ψ).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.diagonal (Matrix.isHermitian_gram ℝ ψ).eigenvalues *
        ((Matrix.isHermitian_gram ℝ ψ).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  have h := (Matrix.isHermitian_gram ℝ ψ).spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h

/-- Spectral diagonalization of `(Matrix.gram ℝ ψ).covariancePseudoInverse` in the eigenbasis
of `Matrix.gram ℝ ψ`. -/
theorem covariancePseudoInverse_gram_eq_eigenvectorUnitary_mul_diagonal
    {d : ℕ} (ψ : Fin d → X) :
    (Matrix.gram ℝ ψ).covariancePseudoInverse =
      ((Matrix.isHermitian_gram ℝ ψ).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.diagonal (fun i ↦ ((Matrix.isHermitian_gram ℝ ψ).eigenvalues i)⁻¹) *
        ((Matrix.isHermitian_gram ℝ ψ).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  rw [Matrix.covariancePseudoInverse_of_posSemidef (Matrix.posSemidef_gram ℝ ψ),
    (Matrix.isHermitian_gram ℝ ψ).cfc_eq]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Function.comp_def]

/-- Subtype of indices `i : Fin d` of strictly positive eigenvalues of `Matrix.gram ℝ ψ`. -/
abbrev posEigenIdx {d : ℕ} (ψ : Fin d → X) : Type :=
  {i : Fin d // 0 < (Matrix.isHermitian_gram ℝ ψ).eigenvalues i}

/-- Whitening matrix `Q` of size `(posEigenIdx ψ) × Fin d` satisfying `Qᵀ * Q = G†`. -/
noncomputable def whitenMatrix {d : ℕ} (ψ : Fin d → X) : Matrix (posEigenIdx ψ) (Fin d) ℝ :=
  Matrix.of fun a j ↦
    (Real.sqrt ((Matrix.isHermitian_gram ℝ ψ).eigenvalues a.val))⁻¹ *
      (Matrix.isHermitian_gram ℝ ψ).eigenvectorUnitary j a.val

theorem whitenMatrix_def {d : ℕ} (ψ : Fin d → X) :
    whitenMatrix ψ = Matrix.of fun a j ↦
      (Real.sqrt ((Matrix.isHermitian_gram ℝ ψ).eigenvalues a.val))⁻¹ *
        (Matrix.isHermitian_gram ℝ ψ).eigenvectorUnitary j a.val := by rfl

@[simp, grind =]
theorem whitenMatrix_apply {d : ℕ} (ψ : Fin d → X) (a : posEigenIdx ψ) (j : Fin d) :
    whitenMatrix ψ a j =
      (Real.sqrt ((Matrix.isHermitian_gram ℝ ψ).eigenvalues a.val))⁻¹ *
        (Matrix.isHermitian_gram ℝ ψ).eigenvectorUnitary j a.val := by rfl

/-- Gram-factorization identity `(whitenMatrix ψ)ᵀ * whitenMatrix ψ = G†`. -/
theorem whitenMatrix_transpose_mul_self {d : ℕ} (ψ : Fin d → X) :
    (whitenMatrix ψ)ᵀ * whitenMatrix ψ = (Matrix.gram ℝ ψ).covariancePseudoInverse := by
  rw [covariancePseudoInverse_gram_eq_eigenvectorUnitary_mul_diagonal ψ]
  set hG := Matrix.isHermitian_gram ℝ ψ
  set U : Matrix (Fin d) (Fin d) ℝ := ↑hG.eigenvectorUnitary
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hterm : ∀ a : posEigenIdx ψ,
      (whitenMatrix ψ)ᵀ j a * whitenMatrix ψ a k =
        U j a.val * (hG.eigenvalues a.val)⁻¹ * U k a.val := fun a ↦ by
    simp only [Matrix.transpose_apply, whitenMatrix_apply]
    have hsq : (Real.sqrt (hG.eigenvalues a.val))⁻¹ * (Real.sqrt (hG.eigenvalues a.val))⁻¹ =
        (hG.eigenvalues a.val)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt a.property.le]
    calc
      ((Real.sqrt (hG.eigenvalues a.val))⁻¹ * U j a.val) *
          ((Real.sqrt (hG.eigenvalues a.val))⁻¹ * U k a.val)
          = U j a.val * ((Real.sqrt (hG.eigenvalues a.val))⁻¹ *
              (Real.sqrt (hG.eigenvalues a.val))⁻¹) * U k a.val := by ring
      _ = U j a.val * (hG.eigenvalues a.val)⁻¹ * U k a.val := by rw [hsq]
  simp_rw [hterm]
  have hsub := Fintype.sum_subtype_add_sum_subtype
    (fun i : Fin d ↦ 0 < hG.eigenvalues i) (fun i ↦ U j i * (hG.eigenvalues i)⁻¹ * U k i)
  have hzero : (∑ a : {i : Fin d // ¬ 0 < hG.eigenvalues i},
      U j a.val * (hG.eigenvalues a.val)⁻¹ * U k a.val) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      have h0 : hG.eigenvalues a.val = 0 :=
        le_antisymm (not_lt.mp a.property) ((Matrix.posSemidef_gram ℝ ψ).eigenvalues_nonneg a.val)
      simp [h0]
  rw [hzero, add_zero] at hsub
  rw [hsub]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mul_apply, Matrix.diagonal_apply]

/-- Orthonormalized tangent family `φ a = ∑ j, whitenMatrix ψ a j • ψ j` on `posEigenIdx ψ`. -/
noncomputable def orthonormalTangentFamily {d : ℕ} (ψ : Fin d → X) (a : posEigenIdx ψ) : X :=
  ∑ j, whitenMatrix ψ a j • ψ j

theorem orthonormalTangentFamily_def {d : ℕ} (ψ : Fin d → X) (a : posEigenIdx ψ) :
    orthonormalTangentFamily ψ a = ∑ j, whitenMatrix ψ a j • ψ j := by rfl

private lemma transpose_eigenvectorUnitary_mulVec_whitenMatrix {d : ℕ} (ψ : Fin d → X)
    (c : posEigenIdx ψ) (i : Fin d) :
    (((Matrix.isHermitian_gram ℝ ψ).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ
      whitenMatrix ψ c) i =
      if i = c.val then (Real.sqrt ((Matrix.isHermitian_gram ℝ ψ).eigenvalues c.val))⁻¹ else 0 := by
  set hG := Matrix.isHermitian_gram ℝ ψ
  set U : Matrix (Fin d) (Fin d) ℝ := ↑hG.eigenvectorUnitary
  have hUU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hmul : (Uᵀ *ᵥ whitenMatrix ψ c) i =
      (Real.sqrt (hG.eigenvalues c.val))⁻¹ * (Uᵀ * U) i c.val := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, whitenMatrix_apply,
      Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul, hUU, Matrix.one_apply]
  by_cases h : i = c.val <;> simp [h]

/-- The whitened tangent family `orthonormalTangentFamily ψ` is orthonormal in `X`. -/
theorem orthonormal_orthonormalTangentFamily {d : ℕ} (ψ : Fin d → X) :
    Orthonormal ℝ (orthonormalTangentFamily ψ) := by
  rw [orthonormal_iff_ite]
  intro a b
  set hG := Matrix.isHermitian_gram ℝ ψ
  set U : Matrix (Fin d) (Fin d) ℝ := ↑hG.eigenvectorUnitary
  have ha : orthonormalTangentFamily ψ a =
      tangentCombine ψ (WithLp.toLp 2 (whitenMatrix ψ a)) := by
    rw [orthonormalTangentFamily_def, tangentCombine_def]
  have hb : orthonormalTangentFamily ψ b =
      tangentCombine ψ (WithLp.toLp 2 (whitenMatrix ψ b)) := by
    rw [orthonormalTangentFamily_def, tangentCombine_def]
  rw [ha, hb, inner_tangentCombine_tangentCombine, crossGram_self_eq_gram]
  conv_lhs => rw [gramMatrix_eq_eigenvectorUnitary_mul_diagonal ψ]
  change (whitenMatrix ψ a) ⬝ᵥ
      ((U * Matrix.diagonal hG.eigenvalues * Uᵀ) *ᵥ whitenMatrix ψ b) =
    if a = b then 1 else 0
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  have hUmul := transpose_eigenvectorUnitary_mulVec_whitenMatrix ψ
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hterm : ∀ i : Fin d, (Uᵀ *ᵥ whitenMatrix ψ a) i *
        (hG.eigenvalues i * (Uᵀ *ᵥ whitenMatrix ψ a) i) =
        if i = a.val then (Real.sqrt (hG.eigenvalues a.val))⁻¹ *
          (hG.eigenvalues a.val * (Real.sqrt (hG.eigenvalues a.val))⁻¹) else 0 := fun i ↦ by
      rw [hUmul a i]; by_cases hia : i = a.val <;> simp [hia]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
    calc
      (Real.sqrt (hG.eigenvalues a.val))⁻¹ *
          (hG.eigenvalues a.val * (Real.sqrt (hG.eigenvalues a.val))⁻¹)
          = hG.eigenvalues a.val * ((Real.sqrt (hG.eigenvalues a.val))⁻¹ *
              (Real.sqrt (hG.eigenvalues a.val))⁻¹) := by ring
      _ = hG.eigenvalues a.val * (hG.eigenvalues a.val)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt a.property.le]
      _ = 1 := mul_inv_cancel₀ a.property.ne'
  · have hne : a.val ≠ b.val := Subtype.coe_ne_coe.mpr hab
    simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hUmul a i, hUmul b i]
    by_cases hia : i = a.val <;> simp [hia, hne]

/-- The orthonormal family `orthonormalTangentFamily ψ` spans `tangentSpan ψ`. -/
theorem span_orthonormalTangentFamily {d : ℕ} (ψ : Fin d → X) :
    Submodule.span ℝ (Set.range (orthonormalTangentFamily ψ)) = tangentSpan ψ := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [orthonormalTangentFamily_def, tangentSpan_def]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [tangentSpan_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    set Q := whitenMatrix ψ
    set G := Matrix.gram ℝ ψ
    set α : posEigenIdx ψ → ℝ := Q *ᵥ (G *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp)
    have hψj : ψ j = ∑ a : posEigenIdx ψ, α a • orthonormalTangentFamily ψ a := by
      have hvec : G.covariancePseudoInverse *ᵥ
          (G *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) = Qᵀ *ᵥ α := by
        rw [(whitenMatrix_transpose_mul_self ψ).symm, ← mulVec_mulVec]
      calc
        ψ j = tangentCombine ψ (EuclideanSpace.single j (1 : ℝ)) := by simp
        _ = tangentCombine ψ (WithLp.toLp 2 (G.covariancePseudoInverse *ᵥ
              (G *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp))) :=
          (tangentCombine_covariancePseudoInverse_mulVec ψ (EuclideanSpace.single j 1)).symm
        _ = tangentCombine ψ (WithLp.toLp 2 (Qᵀ *ᵥ α)) := by rw [hvec]
        _ = ∑ k : Fin d, (∑ a : posEigenIdx ψ, Q a k * α a) • ψ k := by
          rw [tangentCombine_def]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.mulVec, dotProduct]
        _ = ∑ a : posEigenIdx ψ, α a • ∑ k : Fin d, Q a k • ψ k := by
          simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
        _ = ∑ a : posEigenIdx ψ, α a • orthonormalTangentFamily ψ a := by
          simp_rw [orthonormalTangentFamily_def]; rfl
    rw [hψj]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- The number of strictly positive eigenvalues of `Matrix.gram ℝ ψ` equals
`Module.finrank ℝ (tangentSpan ψ)`. -/
theorem card_posEigenIdx_eq_finrank_tangentSpan {d : ℕ} (ψ : Fin d → X) :
    Fintype.card (posEigenIdx ψ) = Module.finrank ℝ (tangentSpan ψ) := by
  rw [← span_orthonormalTangentFamily ψ,
    finrank_span_eq_card (orthonormal_orthonormalTangentFamily ψ).linearIndependent]

end TangentFamily

/-! ### Regularized Gram Inverses -/

section RegularizedInverses

/-- Tikhonov-regularized inverse `(G + ε • 1)⁻¹` of a square matrix `G`. -/
noncomputable def tikhonovInv {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := (G + ε • 1)⁻¹

theorem tikhonovInv_def {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    tikhonovInv G ε = (G + ε • 1)⁻¹ := by rfl

/-- Spectral-cutoff pseudoinverse of `G` at threshold `ε`. -/
noncomputable def spectralCutoffInv {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := cfc (fun x : ℝ ↦ if ε < x then x⁻¹ else 0) G

theorem spectralCutoffInv_def {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    spectralCutoffInv G ε = cfc (fun x : ℝ ↦ if ε < x then x⁻¹ else 0) G := by rfl

/-- Spectrally floored inverse `cfc (fun x ↦ (max x ε)⁻¹) G` clamping eigenvalues up to `ε`. -/
noncomputable def spectralFloorInv {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := cfc (fun x : ℝ ↦ (max x ε)⁻¹) G

theorem spectralFloorInv_def {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    spectralFloorInv G ε = cfc (fun x : ℝ ↦ (max x ε)⁻¹) G := by rfl

/-- Low-eigenvalue spectral projector `cfc ((Set.Iic ε).indicator 1) G` onto eigenvalues `≤ ε`. -/
noncomputable def spectralLowProj {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := cfc ((Set.Iic ε).indicator 1) G

theorem spectralLowProj_def {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    spectralLowProj G ε = cfc ((Set.Iic ε).indicator 1) G := by rfl

/-- Spectral flooring decomposes into `spectralCutoffInv G ε + ε⁻¹ • spectralLowProj G ε`. -/
theorem spectralFloorInv_eq_add {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    spectralFloorInv G ε = spectralCutoffInv G ε + ε⁻¹ • spectralLowProj G ε := by
  by_cases hG : G.IsHermitian
  · have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ G) := G.finite_real_spectrum.continuousOn
    rw [spectralFloorInv_def, spectralCutoffInv_def, spectralLowProj_def,
      ← cfc_smul ε⁻¹ ((Set.Iic ε).indicator 1) G (hcont _),
      ← cfc_add G _ _ (hcont _) (hcont _)]
    refine cfc_congr fun x _ ↦ ?_
    rcases lt_or_ge ε x with hx | hx
    · simp [hx, not_le.mpr hx, max_eq_left hx.le]
    · simp [hx, not_lt.mpr hx]
  · have hG' : ¬ IsSelfAdjoint G := by rwa [← Matrix.isHermitian_iff_isSelfAdjoint]
    simp [spectralFloorInv_def, spectralCutoffInv_def, spectralLowProj_def,
      cfc_apply_of_not_predicate G hG']

private lemma isUnit_eigenvectorUnitary {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hGh : G.IsHermitian) :
    IsUnit (hGh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨⟨_, _, Unitary.coe_mul_star_self hGh.eigenvectorUnitary,
    Unitary.coe_star_mul_self hGh.eigenvectorUnitary⟩, rfl⟩

/-- Adding `ε • 1` (`0 < ε`) to positive semidefinite `G` yields a positive definite matrix. -/
theorem posDef_add_smul_one {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (G + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  (Matrix.PosDef.one.smul hε).posSemidef_add hG

/-- `tikhonovInv G ε` is positive definite for positive semidefinite `G` and `0 < ε`. -/
theorem posDef_tikhonovInv {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) {ε : ℝ} (hε : 0 < ε) : (tikhonovInv G ε).PosDef := by
  rw [tikhonovInv_def]; exact (posDef_add_smul_one hG hε).inv

/-- `spectralFloorInv G ε` is positive definite for positive semidefinite `G` and `0 < ε`. -/
theorem posDef_spectralFloorInv {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) {ε : ℝ} (hε : 0 < ε) : (spectralFloorInv G ε).PosDef := by
  have hGh : G.IsHermitian := hG.isHermitian
  rw [spectralFloorInv_def, hGh.cfc_eq]
  have hdiag : (Matrix.diagonal fun i ↦ (max (hGh.eigenvalues i) ε)⁻¹).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (lt_of_lt_of_le hε (le_max_right _ _))
  simpa [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def] using
    (isUnit_eigenvectorUnitary hGh).posDef_star_right_conjugate_iff.mpr hdiag

/-- `spectralCutoffInv G ε` is positive semidefinite for positive semidefinite `G` and `0 ≤ ε`. -/
theorem posSemidef_spectralCutoffInv {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) : (spectralCutoffInv G ε).PosSemidef := by
  have hGh : G.IsHermitian := hG.isHermitian
  rw [spectralCutoffInv_def, hGh.cfc_eq]
  have hdiag : (Matrix.diagonal fun i ↦
      if ε < hGh.eigenvalues i then (hGh.eigenvalues i)⁻¹ else 0).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    split_ifs with hx
    · exact inv_nonneg.mpr (hε.trans hx.le)
    · exact le_rfl
  simpa [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def] using
    (isUnit_eigenvectorUnitary hGh).posSemidef_star_right_conjugate_iff.mpr hdiag

/-- `(spectralLowProj G ε).toEuclideanLin` projects orthogonally onto eigenvalues in `(-∞, ε]`. -/
theorem toEuclideanLin_spectralLowProj {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.IsHermitian) (ε : ℝ) :
    (spectralLowProj G ε).toEuclideanLin =
      (Module.End.pointSpectralSubspace G.toEuclideanLin (Set.Iic ε)).starProjection := by
  rw [spectralLowProj_def]; exact hG.toEuclideanLin_cfc_indicator (Set.Iic ε)

/-- At threshold `ε = 0`, `spectralCutoffInv G 0 = G.covariancePseudoInverse` for `G ≥ 0`. -/
theorem spectralCutoffInv_zero_of_posSemidef {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) : spectralCutoffInv G 0 = G.covariancePseudoInverse := by
  rw [spectralCutoffInv_def, Matrix.covariancePseudoInverse_of_posSemidef hG]
  refine cfc_congr fun x hx ↦ ?_
  rcases (spectrum_nonneg_of_nonneg hG.nonneg hx).eq_or_lt with rfl | hpos <;> simp [*]

private lemma tikhonovInv_eq_cfc {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    tikhonovInv G ε = cfc (fun x : ℝ ↦ (x + ε)⁻¹) G := by
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ G) := G.finite_real_spectrum.continuousOn
  have hden : ∀ x ∈ spectrum ℝ G, x + ε ≠ 0 := fun x hx ↦
    (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hG.nonneg hx) hε).ne'
  have hpoly : cfc (fun x : ℝ ↦ x + ε) G = G + ε • 1 := by
    have hadd := cfc_add G (fun x : ℝ ↦ x) (fun _ ↦ ε) (hcont _) (hcont _)
    simpa only [cfc_id' ℝ G hG.isHermitian.isSelfAdjoint,
      cfc_const ε G hG.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one] using hadd
  rw [tikhonovInv_def, ← hpoly, nonsing_inv_eq_ringInverse,
    cfc_inv (fun x : ℝ ↦ x + ε) G hden (hcont _) hG.isHermitian.isSelfAdjoint]

private lemma tendsto_tikhonovInv_mul_self {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) :
    Tendsto (fun ε : ℝ ↦ tikhonovInv G ε * G) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (G.covariancePseudoInverse * G)) := by
  have hlim : Tendsto (fun ε : ℝ ↦ cfc (fun x : ℝ ↦ x / (x + ε)) G)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cfc (fun x : ℝ ↦ x⁻¹ * x) G)) := by
    refine TauCeti.tendsto_matrix_cfc_fun (fun x ↦ ?_) G
    by_cases hx : x = 0
    · simp [hx]
    · have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
        continuousWithinAt_id.tendsto
      convert (tendsto_const_nhds (x := x)).div
        ((tendsto_const_nhds (x := x)).add hid) (by simpa using hx) using 1
      simp [hx]
  have htarget : cfc (fun x : ℝ ↦ x⁻¹ * x) G = G.covariancePseudoInverse * G := by
    rw [Matrix.covariancePseudoInverse_of_posSemidef hG, hG.isHermitian.cfc_mul]
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [tikhonovInv_eq_cfc hG hε, hG.isHermitian.cfc_mul]
  exact cfc_congr fun x _ ↦ by simp [div_eq_mul_inv, mul_comm]

/-- For `G ≥ 0` and `y ∈ LinearMap.range G.toEuclideanLin`, `tikhonovInv G ε *ᵥ y → G† *ᵥ y` as
`ε → 0⁺`. -/
theorem tendsto_tikhonovInv_mulVec_of_mem_range {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ LinearMap.range G.toEuclideanLin) :
    Tendsto (fun ε : ℝ ↦ tikhonovInv G ε *ᵥ y) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (G.covariancePseudoInverse *ᵥ y)) := by
  obtain ⟨x, rfl⟩ := hy
  have hy_vec : (G.toEuclideanLin x : Fin d → ℝ) = G *ᵥ x.ofLp := rfl
  have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M *ᵥ x.ofLp) :=
    continuous_pi fun i ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hmul := (hcont.tendsto (G.covariancePseudoInverse * G)).comp
    (tendsto_tikhonovInv_mul_self hG)
  simpa only [Function.comp_def, hy_vec, mulVec_mulVec] using hmul

/-- High-damping asymptotics of the Tikhonov-regularized inverse: for any square matrix `G`,
if `s ε / ε → c` as `ε → +∞`, then `s ε • tikhonovInv G ε → c • 1`. -/
theorem tendsto_smul_tikhonovInv_atTop {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    {s : ℝ → ℝ} {c : ℝ} (hs : Tendsto (fun ε : ℝ ↦ s ε / ε) atTop (𝓝 c)) :
    Tendsto (fun ε : ℝ ↦ s ε • tikhonovInv G ε) atTop (𝓝 (c • 1)) := by
  let A : ℝ → Matrix (Fin d) (Fin d) ℝ := fun u ↦ 1 + u • G
  have hA_cont : Continuous A := by dsimp only [A]; fun_prop
  have hA0 : A 0 = 1 := by simp [A]
  have hdet_lim : Tendsto (fun u : ℝ ↦ (A u).det) (𝓝 0) (𝓝 1) := by
    simpa [hA0] using hA_cont.matrix_det.tendsto 0
  have hdet_ne : ∀ᶠ u : ℝ in 𝓝 0, (A u).det ≠ 0 := hdet_lim.eventually_ne one_ne_zero
  have hadj_lim : Tendsto (fun u : ℝ ↦ (A u).adjugate) (𝓝 0) (𝓝 1) := by
    simpa [hA0, Matrix.adjugate_one] using hA_cont.matrix_adjugate.tendsto 0
  have hinv_lim : Tendsto (fun u : ℝ ↦ (A u)⁻¹) (𝓝 0) (𝓝 1) := by
    have hmul : Tendsto (fun u : ℝ ↦ ((A u).det)⁻¹ • (A u).adjugate) (𝓝 0)
        (𝓝 ((1 : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
      (hdet_lim.inv₀ one_ne_zero).smul hadj_lim
    rw [inv_one, one_smul] at hmul
    exact hmul.congr fun u ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hcomp_inv : Tendsto (fun ε : ℝ ↦ (A ε⁻¹)⁻¹) atTop (𝓝 1) :=
    hinv_lim.comp tendsto_inv_atTop_zero
  have hcomp_ne : ∀ᶠ ε : ℝ in atTop, (A ε⁻¹).det ≠ 0 :=
    tendsto_inv_atTop_zero.eventually hdet_ne
  refine (hs.smul hcomp_inv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hcomp_ne] with ε hε hdet
  have hε0 : ε ≠ 0 := hε.ne'
  have hunit : IsUnit (A ε⁻¹).det := isUnit_iff_ne_zero.mpr hdet
  have hfac : G + ε • (1 : Matrix (Fin d) (Fin d) ℝ) = ε • A ε⁻¹ := by
    dsimp only [A]; rw [smul_add, smul_smul, mul_inv_cancel₀ hε0, one_smul, add_comm]
  have hinv_smul : (ε • A ε⁻¹)⁻¹ = ε⁻¹ • (A ε⁻¹)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hε0, one_smul,
      Matrix.mul_nonsing_inv _ hunit]
  rw [tikhonovInv_def, hfac, hinv_smul, smul_smul, div_eq_mul_inv]

end RegularizedInverses

/-! ### Non-Vacuity and Singular-Gram Witnesses -/

section Witnesses

/-- Rank-deficient `Fin 2` witness with singular Gram matrix `Matrix.of ![![1, 2], ![2, 4]]`. -/
theorem rankDeficient_gramProjection_witness (w : EuclideanSpace ℝ (Fin 2)) :
    let ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[2, 0]]
    Matrix.gram ℝ ψ = Matrix.of ![![1, 2], ![2, 4]] ∧
      (Matrix.gram ℝ ψ).det = 0 ∧
      Fintype.card (posEigenIdx ψ) = 1 ∧
      Orthonormal ℝ (orthonormalTangentFamily ψ) ∧
      tangentCombine ψ
          (WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ innerVec ψ w)) =
        (tangentSpan ψ).starProjection w := by
  intro ψ
  have hgram : Matrix.gram ℝ ψ = Matrix.of ![![1, 2], ![2, 4]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ψ, Matrix.gram_apply, Matrix.of_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Fin.isValue,
        star_trivial] <;>
      norm_num
  have hdet : (Matrix.gram ℝ ψ).det = 0 := by rw [hgram, Matrix.det_fin_two]; norm_num
  have hspan : tangentSpan ψ = Submodule.span ℝ {(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))} := by
    rw [tangentSpan_def]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h1 : ψ 1 = (2 : ℝ) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
        ext k; fin_cases k <;> simp [ψ]
      fin_cases i
      · exact Submodule.subset_span (Set.mem_singleton _)
      · change ψ 1 ∈ Submodule.span ℝ {(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))}
        rw [h1]
        exact Submodule.smul_mem _ 2 (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨0, rfl⟩
  have hfin : Module.finrank ℝ (tangentSpan ψ) = 1 := by
    rw [hspan, finrank_span_singleton]
    intro h0
    have h1 : (1 : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    norm_num at h1
  have hcard : Fintype.card (posEigenIdx ψ) = 1 := by
    rw [card_posEigenIdx_eq_finrank_tangentSpan, hfin]
  exact ⟨hgram, hdet, hcard, orthonormal_orthonormalTangentFamily ψ,
    tangentCombine_covariancePseudoInverse_innerVec_eq_starProjection ψ w⟩

end Witnesses

end Optimization
