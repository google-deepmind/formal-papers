module

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian

/-!
# Hypersphere Decomposition Covariance Kernels and Tensor-Product Kernels

This module formalizes the hypersphere-decomposition Cholesky parameterization of finite-index
covariance kernels (Zhou, Qian, and Zhou 2011) together with output-as-input (OAI) tensor-product
covariance kernels under standard Lean axioms:

1. **Hypersphere Cholesky Parameterization**: `ProbabilityTheory.hypersphereCoord`,
   `ProbabilityTheory.hypersphereFactor`, `ProbabilityTheory.hypersphereEmbedding`,
   `ProbabilityTheory.hypersphereKernelMatrix`, and `ProbabilityTheory.hypersphereKernel`,
   together with unit-sphere row normalization (`ProbabilityTheory.sum_sq_hypersphereCoord`,
   `ProbabilityTheory.norm_hypersphereEmbedding`), lower-triangular structure
   (`ProbabilityTheory.isLowerTriangular_hypersphereFactor`), constant diagonal `σ²`,
   symmetry, positive semidefiniteness, covariance-kernel validity
   (`ProbabilityTheory.isCovarianceKernel_hypersphereKernel`), determinant formula
   (`ProbabilityTheory.det_hypersphereFactor`), strict positive definiteness criteria
   (`ProbabilityTheory.posDef_hypersphereKernelMatrix`,
   `ProbabilityTheory.not_posDef_hypersphereKernelMatrix_of_sin_eq_zero`), and explicit `l = 2`
   witnesses attaining strictly negative off-diagonal covariance and the singular boundary.
2. **Output-as-Input Tensor-Product Covariance Kernels**:
   `ProbabilityTheory.tensorProductKernel`, Schur-product closure
   (`ProbabilityTheory.IsCovarianceKernel.tensorProduct`), positive definiteness of real
   Kronecker products (`ProbabilityTheory.posDef_kronecker`,
   `ProbabilityTheory.posDef_tensorProductKernel_grid`), and validity of OAI tensor-product
   kernels with a hypersphere output kernel
   (`ProbabilityTheory.isCovarianceKernel_oai_hypersphere`,
   `ProbabilityTheory.posDef_oai_hypersphere_grid`).

## Main declarations

* `ProbabilityTheory.hypersphereCoord`, `ProbabilityTheory.hypersphereCoord_def`,
  `ProbabilityTheory.hypersphereCoord_of_lt`, `ProbabilityTheory.hypersphereCoord_diag`,
  `ProbabilityTheory.hypersphereCoord_of_gt`, `ProbabilityTheory.hypersphereCoord_zero_zero`,
  `ProbabilityTheory.sum_sq_hypersphereCoord`.
* `ProbabilityTheory.hypersphereFactor`, `ProbabilityTheory.hypersphereFactor_def`,
  `ProbabilityTheory.hypersphereFactor_apply`,
  `ProbabilityTheory.isLowerTriangular_hypersphereFactor`,
  `ProbabilityTheory.det_hypersphereFactor`.
* `ProbabilityTheory.hypersphereEmbedding`, `ProbabilityTheory.hypersphereEmbedding_def`,
  `ProbabilityTheory.hypersphereEmbedding_apply`,
  `ProbabilityTheory.inner_hypersphereEmbedding`, `ProbabilityTheory.norm_hypersphereEmbedding`.
* `ProbabilityTheory.hypersphereKernelMatrix`, `ProbabilityTheory.hypersphereKernelMatrix_def`,
  `ProbabilityTheory.hypersphereKernelMatrix_apply`,
  `ProbabilityTheory.hypersphereKernelMatrix_apply_eq_inner`,
  `ProbabilityTheory.hypersphereKernelMatrix_diag`,
  `ProbabilityTheory.isSymm_hypersphereKernelMatrix`,
  `ProbabilityTheory.posSemidef_hypersphereKernelMatrix`,
  `ProbabilityTheory.det_hypersphereKernelMatrix`,
  `ProbabilityTheory.posDef_hypersphereKernelMatrix`,
  `ProbabilityTheory.not_posDef_hypersphereKernelMatrix_of_sin_eq_zero`.
* `ProbabilityTheory.hypersphereKernel`, `ProbabilityTheory.hypersphereKernel_def`,
  `ProbabilityTheory.hypersphereKernel_apply`,
  `ProbabilityTheory.isCovarianceKernel_hypersphereKernel`,
  `ProbabilityTheory.hypersphereKernel_fin_two_offDiag`,
  `ProbabilityTheory.posDef_hypersphereKernelMatrix_two_pi_div_three`,
  `ProbabilityTheory.hypersphereKernel_two_pi_div_three_offDiag`,
  `ProbabilityTheory.exists_posDef_hypersphereKernelMatrix_neg_offDiag`,
  `ProbabilityTheory.not_posDef_hypersphereKernelMatrix_pi`.
* `ProbabilityTheory.tensorProductKernel`, `ProbabilityTheory.tensorProductKernel_def`,
  `ProbabilityTheory.tensorProductKernel_apply`,
  `ProbabilityTheory.IsCovarianceKernel.tensorProduct`,
  `ProbabilityTheory.posDef_kronecker`,
  `ProbabilityTheory.matrix_tensorProductKernel_eq_kronecker`,
  `ProbabilityTheory.posDef_tensorProductKernel_grid`,
  `ProbabilityTheory.isCovarianceKernel_oai_hypersphere`,
  `ProbabilityTheory.posDef_oai_hypersphere_grid`.

## References

* Julien Pelamatti, Rodolphe Le Riche, Céline Helbert, Christophette Blanchet-Scalliet,
  *Coupling and selecting constraints in Bayesian optimization under uncertainties*,
  arXiv:2204.00527 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Matrix WithLp
open scoped Kronecker Matrix RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Hypersphere coordinates and Cholesky factor -/

section Hypersphere

variable {l : ℕ}

/-- Entry `(i, j)` of the unit-radius lower-triangular hypersphere coordinate matrix determined by
the angle matrix `θ : Fin l → Fin l → ℝ`.

For `j < i`, the entry is `(∏_{k < j} sin (θ i k)) * cos (θ i j)`; on the diagonal `j = i`, it is
`∏_{k < i} sin (θ i k)`; above the diagonal `i < j`, it vanishes. -/
noncomputable def hypersphereCoord (θ : Fin l → Fin l → ℝ) (i j : Fin l) : ℝ :=
  if j.val < i.val then
    (∏ k ∈ Finset.univ.filter (fun k : Fin l ↦ k.val < j.val), Real.sin (θ i k)) * Real.cos (θ i j)
  else if j.val = i.val then
    ∏ k ∈ Finset.univ.filter (fun k : Fin l ↦ k.val < i.val), Real.sin (θ i k)
  else
    0

/-- Definitional expansion of `hypersphereCoord`. -/
theorem hypersphereCoord_def (θ : Fin l → Fin l → ℝ) (i j : Fin l) :
    hypersphereCoord θ i j =
      if j.val < i.val then
        (∏ k ∈ Finset.univ.filter (fun k : Fin l ↦ k.val < j.val), Real.sin (θ i k)) * Real.cos
            (θ i j)
      else if j.val = i.val then
        ∏ k ∈ Finset.univ.filter (fun k : Fin l ↦ k.val < i.val), Real.sin (θ i k)
      else
        0 := rfl

/-- Below-diagonal formula for `hypersphereCoord` when `j.1 < i.1`. -/
theorem hypersphereCoord_of_lt {θ : Fin l → Fin l → ℝ} {i j : Fin l} (h : j.val < i.val) :
    hypersphereCoord θ i j =
      (∏ k ∈ Finset.univ.filter (fun k : Fin l ↦ k.val < j.val), Real.sin (θ i k)) *
        Real.cos (θ i j) := by
  simp [hypersphereCoord_def, h]

/-- Diagonal formula for `hypersphereCoord`. -/
@[simp, grind =]
theorem hypersphereCoord_diag (θ : Fin l → Fin l → ℝ) (i : Fin l) :
    hypersphereCoord θ i i =
      ∏ k ∈ Finset.univ.filter (fun k : Fin l ↦ k.val < i.val), Real.sin (θ i k) := by
  simp [hypersphereCoord_def]

/-- Above-diagonal vanishing of `hypersphereCoord` when `i.1 < j.1`. -/
theorem hypersphereCoord_of_gt {θ : Fin l → Fin l → ℝ} {i j : Fin l} (h : i.val < j.val) :
    hypersphereCoord θ i j = 0 := by
  have hlt : ¬ j.val < i.val := Nat.not_lt_of_gt h
  have heq : j.val ≠ i.val := Nat.ne_of_gt h
  simp [hypersphereCoord_def, hlt, heq]

/-- Top-left entry of the hypersphere coordinate matrix equals `1` whenever `l ≠ 0`. -/
theorem hypersphereCoord_zero_zero [NeZero l] (θ : Fin l → Fin l → ℝ) :
    hypersphereCoord θ 0 0 = 1 := by
  simp [hypersphereCoord_diag]

private lemma filter_lt_succ_eq_insert {m : ℕ} (hm : m < l) :
    Finset.univ.filter (fun j : Fin l ↦ j.val < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin l ↦ j.val < m)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma sum_sq_hypersphereCoord_prefix (θ : Fin l → Fin l → ℝ) (i : Fin l) :
    ∀ m ≤ i.val,
      (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.val < m), (hypersphereCoord θ i j) ^ 2) +
        (∏ k ∈ Finset.univ.filter (fun k : Fin l ↦ k.val < m), Real.sin (θ i k)) ^ 2 = 1 := by
  intro m
  induction m with
  | zero =>
      intro _
      simp
  | succ m ih =>
      intro hm
      have hml : m < l := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm) i.isLt.le
      let jm : Fin l := ⟨m, hml⟩
      have hnotmem : jm ∉ Finset.univ.filter (fun j : Fin l ↦ j.val < m) := by
        simp [jm]
      have hfilt := filter_lt_succ_eq_insert (l := l) hml
      rw [hfilt, Finset.sum_insert hnotmem, Finset.prod_insert hnotmem]
      have hjm_lt : jm.val < i.val := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      rw [hypersphereCoord_of_lt hjm_lt]
      set P : ℝ := ∏ k ∈ Finset.univ.filter (fun k : Fin l ↦ k.val < m), Real.sin (θ i k)
      have htrig : (P * Real.cos (θ i jm)) ^ 2 + (Real.sin (θ i jm) * P) ^ 2 = P ^ 2 := by
        calc
          (P * Real.cos (θ i jm)) ^ 2 + (Real.sin (θ i jm) * P) ^ 2
              = P ^ 2 * (Real.cos (θ i jm) ^ 2 + Real.sin (θ i jm) ^ 2) := by ring
          _ = P ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = P ^ 2 := mul_one _
      have hih := ih (Nat.le_of_succ_le hm)
      linarith

/-- Every row of the unit-radius hypersphere coordinate matrix lies on the unit sphere in `ℝ^l`:
`∑ j : Fin l, (hypersphereCoord θ i j) ^ 2 = 1`. -/
theorem sum_sq_hypersphereCoord (θ : Fin l → Fin l → ℝ) (i : Fin l) :
    ∑ j : Fin l, (hypersphereCoord θ i j) ^ 2 = 1 := by
  have hsplit :
      ∑ j : Fin l, (hypersphereCoord θ i j) ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.val ≤ i.val), (hypersphereCoord θ i j) ^ 2 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
    have hgt : i.val < j.val := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      exact hj
    rw [hypersphereCoord_of_gt hgt, zero_pow two_ne_zero]
  have hle_eq :
      Finset.univ.filter (fun j : Fin l ↦ j.val ≤ i.val) =
        insert i (Finset.univ.filter (fun j : Fin l ↦ j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hi_notmem : i ∉ Finset.univ.filter (fun j : Fin l ↦ j.val < i.val) := by simp
  rw [hsplit, hle_eq, Finset.sum_insert hi_notmem, hypersphereCoord_diag, add_comm]
  exact sum_sq_hypersphereCoord_prefix θ i i.val le_rfl

/-- Lower-triangular hypersphere Cholesky factor `L(σ, θ)` with entries
`L_{i,j} = σ * hypersphereCoord θ i j`. -/
noncomputable def hypersphereFactor (σ : ℝ) (θ : Fin l → Fin l → ℝ) :
    Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j ↦ σ * hypersphereCoord θ i j

/-- Definitional expansion of `hypersphereFactor`. -/
theorem hypersphereFactor_def (σ : ℝ) (θ : Fin l → Fin l → ℝ) :
    hypersphereFactor σ θ = Matrix.of fun i j ↦ σ * hypersphereCoord θ i j := rfl

/-- Entrywise evaluation of `hypersphereFactor`. -/
@[simp, grind =]
theorem hypersphereFactor_apply (σ : ℝ) (θ : Fin l → Fin l → ℝ) (i j : Fin l) :
    hypersphereFactor σ θ i j = σ * hypersphereCoord θ i j := rfl

/-- The hypersphere Cholesky factor `hypersphereFactor σ θ` is lower triangular. -/
theorem isLowerTriangular_hypersphereFactor (σ : ℝ) (θ : Fin l → Fin l → ℝ) :
    (hypersphereFactor σ θ).IsLowerTriangular := by
  intro i j hij
  have hgt : i.val < j.val := hij
  rw [hypersphereFactor_apply, hypersphereCoord_of_gt hgt, mul_zero]

/-- Determinant of the lower-triangular hypersphere Cholesky factor:
`det L(σ, θ) = σ ^ l * ∏ i, ∏_{k < i} sin (θ i k)`. -/
theorem det_hypersphereFactor (σ : ℝ) (θ : Fin l → Fin l → ℝ) :
    (hypersphereFactor σ θ).det =
      σ ^ l * ∏ i : Fin l, ∏ k ∈ Finset.univ.filter (fun k : Fin l ↦ k.val < i.val),
        Real.sin (θ i k) := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_hypersphereFactor σ θ)]
  simp only [hypersphereFactor_apply, hypersphereCoord_diag, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Hypersphere feature embedding `φ_i ∈ EuclideanSpace ℝ (Fin l)` given by row `i` of
`hypersphereFactor σ θ`. -/
noncomputable def hypersphereEmbedding (σ : ℝ) (θ : Fin l → Fin l → ℝ) (i : Fin l) :
    EuclideanSpace ℝ (Fin l) :=
  WithLp.toLp 2 (fun j ↦ hypersphereFactor σ θ i j)

/-- Definitional expansion of `hypersphereEmbedding`. -/
theorem hypersphereEmbedding_def (σ : ℝ) (θ : Fin l → Fin l → ℝ) (i : Fin l) :
    hypersphereEmbedding σ θ i = WithLp.toLp 2 (fun j ↦ hypersphereFactor σ θ i j) := rfl

/-- Coordinate evaluation of `hypersphereEmbedding`. -/
@[simp, grind =]
theorem hypersphereEmbedding_apply (σ : ℝ) (θ : Fin l → Fin l → ℝ) (i j : Fin l) :
    hypersphereEmbedding σ θ i j = σ * hypersphereCoord θ i j := rfl

/-- Hypersphere covariance kernel matrix `K(σ, θ) = L(σ, θ) * L(σ, θ)ᵀ`. -/
noncomputable def hypersphereKernelMatrix (σ : ℝ) (θ : Fin l → Fin l → ℝ) :
    Matrix (Fin l) (Fin l) ℝ :=
  hypersphereFactor σ θ * (hypersphereFactor σ θ)ᵀ

/-- Definitional expansion of `hypersphereKernelMatrix`. -/
theorem hypersphereKernelMatrix_def (σ : ℝ) (θ : Fin l → Fin l → ℝ) :
    hypersphereKernelMatrix σ θ = hypersphereFactor σ θ * (hypersphereFactor σ θ)ᵀ := rfl

/-- Entrywise expansion of `hypersphereKernelMatrix` as a scaled inner product of hypersphere
coordinate rows. -/
theorem hypersphereKernelMatrix_apply (σ : ℝ) (θ : Fin l → Fin l → ℝ) (i j : Fin l) :
    hypersphereKernelMatrix σ θ i j =
      σ ^ 2 * ∑ k : Fin l, hypersphereCoord θ i k * hypersphereCoord θ j k := by
  rw [hypersphereKernelMatrix_def, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.transpose_apply, hypersphereFactor_apply]
  ring

/-- Hypersphere covariance kernel on `Fin l`, defined as the entries of
`hypersphereKernelMatrix σ θ`. -/
noncomputable def hypersphereKernel (σ : ℝ) (θ : Fin l → Fin l → ℝ) (i j : Fin l) : ℝ :=
  hypersphereKernelMatrix σ θ i j

/-- Definitional expansion of `hypersphereKernel`. -/
theorem hypersphereKernel_def (σ : ℝ) (θ : Fin l → Fin l → ℝ) :
    hypersphereKernel σ θ = fun i j ↦ hypersphereKernelMatrix σ θ i j := rfl

/-- Evaluation of `hypersphereKernel` at `(i, j)`. -/
@[simp, grind =]
theorem hypersphereKernel_apply (σ : ℝ) (θ : Fin l → Fin l → ℝ) (i j : Fin l) :
    hypersphereKernel σ θ i j = hypersphereKernelMatrix σ θ i j := rfl

/-- Each entry of `hypersphereKernelMatrix` equals the Euclidean inner product of the corresponding
hypersphere feature vectors. -/
theorem hypersphereKernelMatrix_apply_eq_inner (σ : ℝ) (θ : Fin l → Fin l → ℝ) (i j : Fin l) :
    hypersphereKernelMatrix σ θ i j =
      inner ℝ (hypersphereEmbedding σ θ i) (hypersphereEmbedding σ θ j) := by
  rw [hypersphereKernelMatrix_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, hypersphereEmbedding_apply]
  ring

/-- The Euclidean inner product of two hypersphere embeddings equals the hypersphere kernel. -/
theorem inner_hypersphereEmbedding (σ : ℝ) (θ : Fin l → Fin l → ℝ) (i j : Fin l) :
    inner ℝ (hypersphereEmbedding σ θ i) (hypersphereEmbedding σ θ j) =
      hypersphereKernel σ θ i j :=
  (hypersphereKernelMatrix_apply_eq_inner σ θ i j).symm

/-- Every diagonal entry of `hypersphereKernelMatrix σ θ` equals the constant variance `σ ^ 2`. -/
@[simp, grind =]
theorem hypersphereKernelMatrix_diag (σ : ℝ) (θ : Fin l → Fin l → ℝ) (i : Fin l) :
    hypersphereKernelMatrix σ θ i i = σ ^ 2 := by
  rw [hypersphereKernelMatrix_apply]
  simp_rw [← sq]
  rw [sum_sq_hypersphereCoord, mul_one]

/-- Every hypersphere embedding vector lies on the sphere of radius `|σ|` in
`EuclideanSpace ℝ (Fin l)`. -/
theorem norm_hypersphereEmbedding (σ : ℝ) (θ : Fin l → Fin l → ℝ) (i : Fin l) :
    ‖hypersphereEmbedding σ θ i‖ = |σ| := by
  have hsq : ‖hypersphereEmbedding σ θ i‖ ^ 2 = σ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_hypersphereEmbedding, hypersphereKernel_apply,
      hypersphereKernelMatrix_diag]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

/-- The hypersphere kernel matrix is symmetric. -/
theorem isSymm_hypersphereKernelMatrix (σ : ℝ) (θ : Fin l → Fin l → ℝ) :
    (hypersphereKernelMatrix σ θ).IsSymm := by
  rw [Matrix.IsSymm, hypersphereKernelMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The hypersphere kernel matrix is positive semidefinite for all `σ : ℝ` and angles `θ`. -/
theorem posSemidef_hypersphereKernelMatrix (σ : ℝ) (θ : Fin l → Fin l → ℝ) :
    (hypersphereKernelMatrix σ θ).PosSemidef := by
  simpa [hypersphereKernelMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (hypersphereFactor σ θ)

/-- The hypersphere kernel `hypersphereKernel σ θ` is a valid covariance kernel on `Fin l` for all
scale parameters `σ : ℝ` and angle matrices `θ`. -/
theorem isCovarianceKernel_hypersphereKernel (σ : ℝ) (θ : Fin l → Fin l → ℝ) :
    IsCovarianceKernel (hypersphereKernel σ θ) := fun _ ↦
  (posSemidef_hypersphereKernelMatrix σ θ).submatrix Subtype.val

/-- Determinant of the hypersphere kernel matrix equals the square of the Cholesky factor's
determinant. -/
theorem det_hypersphereKernelMatrix (σ : ℝ) (θ : Fin l → Fin l → ℝ) :
    (hypersphereKernelMatrix σ θ).det = (hypersphereFactor σ θ).det ^ 2 := by
  rw [hypersphereKernelMatrix_def, Matrix.det_mul, Matrix.det_transpose, sq]

/-- If `σ ≠ 0` and `Real.sin (θ i k) ≠ 0` for all strictly lower-triangular indices `k.1 < i.1`,
then `hypersphereKernelMatrix σ θ` is strictly positive definite. -/
theorem posDef_hypersphereKernelMatrix {σ : ℝ} {θ : Fin l → Fin l → ℝ} (hσ : σ ≠ 0)
    (hsin : ∀ i k : Fin l, k.val < i.val → Real.sin (θ i k) ≠ 0) :
    (hypersphereKernelMatrix σ θ).PosDef := by
  rw [(posSemidef_hypersphereKernelMatrix σ θ).posDef_iff_det_ne_zero,
    det_hypersphereKernelMatrix]
  refine pow_ne_zero 2 ?_
  rw [det_hypersphereFactor]
  refine mul_ne_zero (pow_ne_zero l hσ) ?_
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact hsin i k hk

/-- If `Real.sin (θ i k) = 0` for some strictly lower-triangular pair `k.1 < i.1`, then
`hypersphereKernelMatrix σ θ` is singular and hence not positive definite. -/
theorem not_posDef_hypersphereKernelMatrix_of_sin_eq_zero (σ : ℝ) {θ : Fin l → Fin l → ℝ}
    (hsin : ∃ i k : Fin l, k.val < i.val ∧ Real.sin (θ i k) = 0) :
    ¬ (hypersphereKernelMatrix σ θ).PosDef := by
  intro hpd
  have hdet : (hypersphereKernelMatrix σ θ).det ≠ 0 :=
    (posSemidef_hypersphereKernelMatrix σ θ).posDef_iff_det_ne_zero.mp hpd
  obtain ⟨i, k, hki, hzero⟩ := hsin
  have hinner :
      ∏ k' ∈ Finset.univ.filter (fun k' : Fin l ↦ k'.val < i.val), Real.sin (θ i k') = 0 :=
    Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki⟩) hzero
  have houter :
      ∏ i' : Fin l, ∏ k' ∈ Finset.univ.filter (fun k' : Fin l ↦ k'.val < i'.val),
        Real.sin (θ i' k') = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hinner
  have hfac : (hypersphereFactor σ θ).det = 0 := by
    rw [det_hypersphereFactor, houter, mul_zero]
  exact hdet (by rw [det_hypersphereKernelMatrix, hfac, zero_pow two_ne_zero])

/-! ### Explicit `l = 2` formula and negative-correlation / boundary witnesses -/

/-- For two levels (`l = 2`), the off-diagonal hypersphere covariance equals
`σ ^ 2 * Real.cos (θ 1 0)`. -/
theorem hypersphereKernel_fin_two_offDiag (σ : ℝ) (θ : Fin 2 → Fin 2 → ℝ) :
    hypersphereKernel σ θ 0 1 = σ ^ 2 * Real.cos (θ 1 0) := by
  rw [hypersphereKernel_apply, hypersphereKernelMatrix_apply, Fin.sum_univ_two]
  have h00 : hypersphereCoord θ 0 0 = 1 := hypersphereCoord_zero_zero θ
  have h01 : hypersphereCoord θ 0 1 = 0 := hypersphereCoord_of_gt (by decide)
  have h10 : hypersphereCoord θ 1 0 = Real.cos (θ 1 0) := by
    rw [hypersphereCoord_of_lt (by decide)]
    simp
  rw [h00, h01, h10]
  ring

/-- At angle `2 * π / 3` (with `σ = 1`), the `2 × 2` hypersphere kernel matrix is strictly
positive definite. -/
theorem posDef_hypersphereKernelMatrix_two_pi_div_three :
    (hypersphereKernelMatrix (1 : ℝ) (fun _ _ : Fin 2 ↦ 2 * Real.pi / 3)).PosDef := by
  refine posDef_hypersphereKernelMatrix one_ne_zero fun i k _ ↦ ?_
  have hangle : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [hangle, Real.sin_pi_sub, Real.sin_pi_div_three]
  positivity

/-- At angle `2 * π / 3` (with `σ = 1`), the `2 × 2` hypersphere kernel attains the strictly
negative off-diagonal covariance `-1 / 2`. -/
theorem hypersphereKernel_two_pi_div_three_offDiag :
    hypersphereKernel (1 : ℝ) (fun _ _ : Fin 2 ↦ 2 * Real.pi / 3) 0 1 = -(1 / 2) := by
  rw [hypersphereKernel_fin_two_offDiag]
  have hangle : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [hangle, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

/-- Concrete witness that the `2 × 2` hypersphere kernel admits strictly positive definite matrices
with strictly negative off-diagonal covariance. -/
theorem exists_posDef_hypersphereKernelMatrix_neg_offDiag :
    ∃ θ : Fin 2 → Fin 2 → ℝ,
      (hypersphereKernelMatrix (1 : ℝ) θ).PosDef ∧ hypersphereKernel (1 : ℝ) θ 0 1 < 0 := by
  refine ⟨fun _ _ ↦ 2 * Real.pi / 3, posDef_hypersphereKernelMatrix_two_pi_div_three, ?_⟩
  rw [hypersphereKernel_two_pi_div_three_offDiag]
  norm_num

/-- At the boundary angle `π`, the `2 × 2` hypersphere kernel matrix is singular and not positive
definite. -/
theorem not_posDef_hypersphereKernelMatrix_pi (σ : ℝ) :
    ¬ (hypersphereKernelMatrix σ (fun _ _ : Fin 2 ↦ Real.pi)).PosDef :=
  not_posDef_hypersphereKernelMatrix_of_sin_eq_zero σ ⟨1, 0, by decide, Real.sin_pi⟩

end Hypersphere

/-! ### Output-as-input (OAI) tensor-product covariance kernels -/

section TensorProductKernel

variable {X P : Type*}

/-- Pointwise tensor-product (separable) kernel on `X × P` formed from factor kernels
`kX : X → X → ℝ` and `kP : P → P → ℝ`. -/
def tensorProductKernel (kX : X → X → ℝ) (kP : P → P → ℝ) : (X × P) → (X × P) → ℝ :=
  fun a b ↦ kX a.1 b.1 * kP a.2 b.2

/-- Definitional expansion of `tensorProductKernel`. -/
theorem tensorProductKernel_def (kX : X → X → ℝ) (kP : P → P → ℝ) :
    tensorProductKernel kX kP = fun a b ↦ kX a.1 b.1 * kP a.2 b.2 := rfl

/-- Evaluation of `tensorProductKernel` at pairs `a b : X × P`. -/
@[simp, grind =]
theorem tensorProductKernel_apply (kX : X → X → ℝ) (kP : P → P → ℝ) (a b : X × P) :
    tensorProductKernel kX kP a b = kX a.1 b.1 * kP a.2 b.2 := rfl

/-- The tensor product of two covariance kernels is a covariance kernel (via the Schur product
theorem `Matrix.PosSemidef.hadamard`). -/
theorem IsCovarianceKernel.tensorProduct {kX : X → X → ℝ} {kP : P → P → ℝ}
    (hkX : IsCovarianceKernel kX) (hkP : IsCovarianceKernel kP) :
    IsCovarianceKernel (tensorProductKernel kX kP) := fun I ↦ by
  have heq :
      (Matrix.of fun a b : I ↦ tensorProductKernel kX kP a b) =
        (Matrix.of fun a b : I ↦ kX a.val.1 b.val.1) ⊙
            (Matrix.of fun a b : I ↦ kP a.val.2 b.val.2) := by
    ext a b
    simp [Matrix.hadamard_apply]
  exact heq ▸ (hkX.comp Prod.fst I).hadamard (hkP.comp Prod.snd I)

/-- The Kronecker product `A ⊗ₖ B` of two real positive definite matrices on finite index types is
positive definite. -/
theorem posDef_kronecker {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (A ⊗ₖ B).PosDef :=
  hA.kronecker hB

/-- On any product design `m × n`, the Gram matrix of `tensorProductKernel kX kP` equals the
Kronecker product of the factor Gram matrices. -/
theorem matrix_tensorProductKernel_eq_kronecker {m n : Type*} (kX : X → X → ℝ) (kP : P → P → ℝ)
    (x : m → X) (p : n → P) :
    (Matrix.of fun a b : m × n ↦ tensorProductKernel kX kP (x a.1, p a.2) (x b.1, p b.2)) =
      (Matrix.of fun i j : m ↦ kX (x i) (x j)) ⊗ₖ (Matrix.of fun i j : n ↦ kP (p i) (p j)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

/-- On a finite product design `m × n`, the Gram matrix of `tensorProductKernel kX kP` is positive
definite whenever both factor Gram matrices are positive definite. -/
theorem posDef_tensorProductKernel_grid {m n : Type*} [Finite m] [Finite n]
    {kX : X → X → ℝ} {kP : P → P → ℝ} {x : m → X} {p : n → P}
    (hX : (Matrix.of fun i j : m ↦ kX (x i) (x j)).PosDef)
    (hP : (Matrix.of fun i j : n ↦ kP (p i) (p j)).PosDef) :
    (Matrix.of fun a b : m × n ↦
      tensorProductKernel kX kP (x a.1, p a.2) (x b.1, p b.2)).PosDef := by
  rw [matrix_tensorProductKernel_eq_kronecker]
  exact posDef_kronecker hX hP

/-- **Output-as-input (OAI) hypersphere covariance kernel**: pairing any covariance kernel `kX` on
`X` with `hypersphereKernel σ θ` on `Fin l` produces a valid covariance kernel on `X × Fin l`. -/
theorem isCovarianceKernel_oai_hypersphere {l : ℕ} {kX : X → X → ℝ} (hkX : IsCovarianceKernel kX)
    (σ : ℝ) (θ : Fin l → Fin l → ℝ) :
    IsCovarianceKernel (tensorProductKernel kX (hypersphereKernel σ θ)) :=
  hkX.tensorProduct (isCovarianceKernel_hypersphereKernel σ θ)

/-- On a finite input design `x : m → X` paired with all `l` output levels `Fin l`, the OAI
hypersphere Gram matrix is strictly positive definite whenever the input Gram matrix is positive
definite, `σ ≠ 0`, and all strictly lower-triangular sine factors are nonzero. -/
theorem posDef_oai_hypersphere_grid {m : Type*} [Finite m] {l : ℕ}
    {kX : X → X → ℝ} {x : m → X} {σ : ℝ} {θ : Fin l → Fin l → ℝ}
    (hX : (Matrix.of fun i j : m ↦ kX (x i) (x j)).PosDef) (hσ : σ ≠ 0)
    (hsin : ∀ i k : Fin l, k.val < i.val → Real.sin (θ i k) ≠ 0) :
    (Matrix.of fun a b : m × Fin l ↦
      tensorProductKernel kX (hypersphereKernel σ θ) (x a.1, a.2) (x b.1, b.2)).PosDef := by
  refine posDef_tensorProductKernel_grid (p := id) hX ?_
  have hP : (Matrix.of fun i j : Fin l ↦ hypersphereKernel σ θ (id i) (id j)) =
      hypersphereKernelMatrix σ θ := by
    ext i j
    rfl
  rw [hP]
  exact posDef_hypersphereKernelMatrix hσ hsin

end TensorProductKernel

end ProbabilityTheory
