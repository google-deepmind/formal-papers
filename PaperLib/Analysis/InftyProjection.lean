module

public import PaperLib.Analysis.BanachLocalTheory.BanachMazur
public import PaperLib.Analysis.BanachLocalTheory.ProjectionConstant

import PaperLib.Analysis.BanachLocalTheory.GrunbaumProjection

/-!
# Finite $\ell_\infty$ Operators, Projection Constants, and Small-Projection Rigidity

This module develops theory for operators on finite-dimensional supremum
spaces $\ell_\infty^n(\mathbb{K}) = \mathrm{PiLp}\;\infty\;(\mathrm{fun}\;\_ \mapsto \mathbb{K})$,
exact finite-dimensional projection constant attainment and evaluations, finite-dimensional
$\ell_\infty^N$ approximation via dual-sphere nets, and the canonical open conjecture bounding the
Banach--Mazur distance to $\ell_\infty^m(\mathbb{R})$ under $\lambda(E) < 4/3$.

## Main declarations

- **Matrix representation and exact $\ell_\infty$ operator norm** (`ContinuousLinearMap`):
  - `ContinuousLinearMap.toPiLpTopMatrix`, `ContinuousLinearMap.toPiLpTopMatrix_def`,
    `ContinuousLinearMap.toPiLpTopMatrix_apply`,
    `ContinuousLinearMap.apply_eq_sum_toPiLpTopMatrix`,
    `ContinuousLinearMap.toPiLpTopMatrix_id`, `ContinuousLinearMap.toPiLpTopMatrix_comp`,
    `ContinuousLinearMap.ofPiLpTopMatrix`, `ContinuousLinearMap.ofPiLpTopMatrix_def`,
    `ContinuousLinearMap.ofPiLpTopMatrix_apply`,
    `ContinuousLinearMap.toPiLpTopMatrix_ofPiLpTopMatrix`,
    `ContinuousLinearMap.ofPiLpTopMatrix_toPiLpTopMatrix`:
    canonical matrix representation of operators between finite $\ell_\infty$ spaces.
  - `ContinuousLinearMap.opNorm_piLp_top_le_iff`,
    `ContinuousLinearMap.sum_norm_toPiLpTopMatrix_le_opNorm`,
    `ContinuousLinearMap.opNorm_piLp_top_eq_sup'`:
    exact row-$\ell_1$-sum characterization of the operator norm on finite $\ell_\infty$ spaces.
- **Projection constant identities and attainment** (`Submodule`, `NormedSpace`):
  - `Submodule.projectionConstant_eq_relativeProjectionConstant_piLp_top`:
    $\lambda_{\mathbb{K}}(V) = \lambda_{\mathbb{K}}(V, \ell_\infty(\iota, \mathbb{K}))$ for every
    subspace $V \subseteq \ell_\infty(\iota, \mathbb{K})$.
  - `Submodule.relativeProjectionConstant_lt_top`,
    `Submodule.exists_retraction_enorm_eq_relativeProjectionConstant`,
    `Submodule.exists_retraction_norm_eq_relativeProjectionConstant`,
    `Submodule.exists_proj_piLp_top_norm_eq_projectionConstant`:
    finiteness and compactness attainment of minimal-norm retractions and projections in finite
    dimensions over $\mathbb{R}$ or $\mathbb{C}$.
  - `NormedSpace.projectionConstant_le_banachMazurDist_piLp_top`,
    `NormedSpace.projectionConstant_toReal_le_banachMazurDist_piLp_top`:
    $\lambda_{\mathbb{K}}(E) \le d_{\mathrm{BM}}(E, \ell_\infty^m(\mathbb{K}))$ for every
    finite-dimensional normed space $E$ of dimension $m$.
  - `NormedSpace.nonempty_linearIsometryEquiv_piLp_top_of_finrank_eq_one`,
    `NormedSpace.banachMazurDist_piLp_top_of_finrank_eq_one`:
    exact one-dimensional classification and Banach--Mazur distance `1`.
- **Finite-dimensional $\ell_\infty^N$ approximation and canonical open conjecture**
  (`NormedSpace`):
  - `NormedSpace.exists_submodule_piLp_top_banachMazurDist_lt`:
    $(1 + \varepsilon)$-isometric embedding of any finite-dimensional real normed space into
    $\ell_\infty^N(\mathbb{R})$ via a finite net on the dual unit sphere.
  - `NormedSpace.SmallProjectionPiLpTopBMConjecture`,
    `NormedSpace.smallProjectionPiLpTopBMConjecture_def`,
    `NormedSpace.smallProjectionPiLpTopBMConjecture_iff`,
    `NormedSpace.smallProjectionPiLpTopBMConjecture_iff_forall_finiteDimensional`,
    `NormedSpace.banachMazurDist_piLp_top_le_of_smallProjectionPiLpTopBMConjecture`,
    `NormedSpace.banachMazurDist_piLp_top_le_of_finrank_eq_one`:
    canonical open conjecture for $\lambda(V) < 4/3$, its equivalence for general
    finite-dimensional real spaces, conditional deduction, and unconditional $1$-dimensional case.
- **Concrete witnesses** (`ContinuousLinearMap`, `NormedSpace`):
  - `ContinuousLinearMap.opNorm_piLp_top_hadamard_fin2`,
    `ContinuousLinearMap.opNorm_piLp_top_shear_fin2`,
    `NormedSpace.projectionConstant_top_piLp_top_fin_two`,
    `NormedSpace.banachMazurDist_top_piLp_top_fin_two`,
    `NormedSpace.zeroSumHyperplanePiLpTop`,
    `NormedSpace.instNontrivialZeroSumHyperplanePiLpTop`,
    `NormedSpace.projectionConstant_zeroSumHyperplanePiLpTop`:
    positive contraction, non-contraction, $\lambda = 1$ planar subspace, and exact
    $\lambda = 4/3$ zero-sum hyperplane boundary witness in $\ell_\infty^3(\mathbb{R})$.
-/

public section

open Module Metric Set Filter Topology
open scoped ENNReal NNReal Matrix

/-! ### Matrix representation and exact $\ell_\infty$ operator norm -/

namespace ContinuousLinearMap

section MatrixRep

variable {𝕜 ι κ μ : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]

/-- The matrix representing a continuous linear operator
`T : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜)` in the standard bases
`PiLp.basisFun ∞ 𝕜 ι` and `PiLp.basisFun ∞ 𝕜 κ`. -/
def toPiLpTopMatrix (T : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜)) :
    Matrix κ ι 𝕜 :=
  (Matrix.toLpLin ∞ ∞).symm T.toLinearMap

/-- Defining formula for `ContinuousLinearMap.toPiLpTopMatrix`. -/
theorem toPiLpTopMatrix_def (T : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜)) :
    T.toPiLpTopMatrix = (Matrix.toLpLin ∞ ∞).symm T.toLinearMap :=
  (rfl)

/-- Reconstructing the underlying linear map of `T` from `T.toPiLpTopMatrix`. -/
@[simp]
theorem toLpLin_toPiLpTopMatrix
    (T : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜)) :
    Matrix.toLpLin ∞ ∞ T.toPiLpTopMatrix = T.toLinearMap := by
  rw [toPiLpTopMatrix_def]
  exact (Matrix.toLpLin ∞ ∞).apply_symm_apply T.toLinearMap

/-- Coordinatewise action of `T` expressed as a matrix-vector sum against `T.toPiLpTopMatrix`. -/
theorem apply_eq_sum_toPiLpTopMatrix
    (T : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜))
    (x : PiLp ∞ (fun _ : ι ↦ 𝕜)) (i : κ) :
    T x i = ∑ j : ι, T.toPiLpTopMatrix i j * x j := by
  have h := congrArg (fun f : PiLp ∞ (fun _ : ι ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜) ↦ f x i)
    (toLpLin_toPiLpTopMatrix T)
  rw [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct] at h
  exact h.symm

/-- Each matrix entry `T.toPiLpTopMatrix i j` equals the `i`-th coordinate of `T` applied to
the `j`-th standard basis vector `PiLp.basisFun ∞ 𝕜 ι j`. -/
@[simp, grind =]
theorem toPiLpTopMatrix_apply
    (T : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜)) (i : κ) (j : ι) :
    T.toPiLpTopMatrix i j = T (PiLp.basisFun ∞ 𝕜 ι j) i := by
  rw [apply_eq_sum_toPiLpTopMatrix T (PiLp.basisFun ∞ 𝕜 ι j) i]
  simp [PiLp.basisFun_apply]

/-- The identity operator on `PiLp ∞ (fun _ : ι ↦ 𝕜)` is represented by the identity matrix. -/
@[simp]
theorem toPiLpTopMatrix_id :
    (ContinuousLinearMap.id 𝕜 (PiLp ∞ (fun _ : ι ↦ 𝕜))).toPiLpTopMatrix = 1 := by
  rw [toPiLpTopMatrix_def]
  exact Matrix.toLpLin_symm_id ∞

/-- Matrix representation of a composition of operators between finite `ℓ_∞` spaces. -/
theorem toPiLpTopMatrix_comp [Fintype κ] [DecidableEq κ]
    (S : PiLp ∞ (fun _ : κ ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : μ ↦ 𝕜))
    (T : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜)) :
    (S.comp T).toPiLpTopMatrix = S.toPiLpTopMatrix * T.toPiLpTopMatrix := by
  rw [toPiLpTopMatrix_def, toPiLpTopMatrix_def, toPiLpTopMatrix_def]
  exact Matrix.toLpLin_symm_comp ∞ ∞ ∞ S.toLinearMap T.toLinearMap

end MatrixRep

section OfMatrix

variable {𝕜 ι κ : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The continuous linear operator `PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜)`
represented by a matrix `A : Matrix κ ι 𝕜` in the standard bases. -/
noncomputable def ofPiLpTopMatrix (A : Matrix κ ι 𝕜) :
    PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜) :=
  (Matrix.toLpLin ∞ ∞ A).mkContinuous (∑ i : κ, ∑ j : ι, ‖A i j‖) fun x ↦ by
    rw [PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · simp
    · refine ciSup_le fun i ↦ ?_
      rw [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
      calc ‖∑ j : ι, A i j * x j‖
          ≤ ∑ j : ι, ‖A i j * x j‖ := norm_sum_le _ _
        _ = ∑ j : ι, ‖A i j‖ * ‖x j‖ := by simp_rw [norm_mul]
        _ ≤ ∑ j : ι, ‖A i j‖ * ‖x‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
        _ = (∑ j : ι, ‖A i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ i' : κ, ∑ j : ι, ‖A i' j‖) * ‖x‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
            exact Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (Finset.mem_univ i)

/-- Defining formula for `ContinuousLinearMap.ofPiLpTopMatrix`. -/
theorem ofPiLpTopMatrix_def (A : Matrix κ ι 𝕜) (x : PiLp ∞ (fun _ : ι ↦ 𝕜)) :
    ofPiLpTopMatrix A x = (Matrix.toLpLin ∞ ∞ A) x :=
  (rfl)

/-- Coordinatewise evaluation of `ContinuousLinearMap.ofPiLpTopMatrix`. -/
@[simp, grind =]
theorem ofPiLpTopMatrix_apply (A : Matrix κ ι 𝕜) (x : PiLp ∞ (fun _ : ι ↦ 𝕜)) (i : κ) :
    ofPiLpTopMatrix A x i = ∑ j : ι, A i j * x j := by
  rw [ofPiLpTopMatrix_def, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]

/-- Reconstructing the matrix of `ofPiLpTopMatrix A` recovers `A`. -/
@[simp]
theorem toPiLpTopMatrix_ofPiLpTopMatrix (A : Matrix κ ι 𝕜) :
    (ofPiLpTopMatrix A).toPiLpTopMatrix = A := by
  rw [toPiLpTopMatrix_def]
  exact (Matrix.toLpLin ∞ ∞).symm_apply_apply A

/-- Reconstructing `T` from its matrix representation recovers `T`. -/
@[simp]
theorem ofPiLpTopMatrix_toPiLpTopMatrix
    (T : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜)) :
    ofPiLpTopMatrix T.toPiLpTopMatrix = T := by
  ext x i
  change (Matrix.toLpLin ∞ ∞ T.toPiLpTopMatrix x) i = T x i
  rw [toLpLin_toPiLpTopMatrix]
  rfl

end OfMatrix

section OpNorm

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- **Row-sum characterization of the `ℓ_∞` operator norm.** For any continuous `𝕜`-linear map
`T : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜)` over `𝕜 ∈ {ℝ, ℂ}` and any `C ≥ 0`,
`‖T‖ ≤ C` if and only if every row `ℓ_1`-sum `∑ j, ‖T.toPiLpTopMatrix i j‖` is at most `C`. -/
theorem opNorm_piLp_top_le_iff
    (T : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜)) {C : ℝ} (hC : 0 ≤ C) :
    ‖T‖ ≤ C ↔ ∀ i : κ, ∑ j : ι, ‖T.toPiLpTopMatrix i j‖ ≤ C := by
  constructor
  · intro hT i
    let u : PiLp ∞ (fun _ : ι ↦ 𝕜) :=
      WithLp.toLp ∞ fun j ↦
        if T.toPiLpTopMatrix i j = 0 then 0
        else (RCLike.ofReal ‖T.toPiLpTopMatrix i j‖) / T.toPiLpTopMatrix i j
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [PiLp.norm_eq_ciSup]
      rcases isEmpty_or_nonempty ι with hι | hι
      · simp
      · refine ciSup_le fun j ↦ ?_
        change ‖if T.toPiLpTopMatrix i j = 0 then (0 : 𝕜)
          else (RCLike.ofReal ‖T.toPiLpTopMatrix i j‖) / T.toPiLpTopMatrix i j‖ ≤ 1
        split_ifs with h0
        · simp
        · rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.2 h0)]
    have hTu_val : T u i = RCLike.ofReal (∑ j : ι, ‖T.toPiLpTopMatrix i j‖) := by
      rw [apply_eq_sum_toPiLpTopMatrix, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change T.toPiLpTopMatrix i j *
        (if T.toPiLpTopMatrix i j = 0 then (0 : 𝕜)
          else (RCLike.ofReal ‖T.toPiLpTopMatrix i j‖) / T.toPiLpTopMatrix i j) =
        RCLike.ofReal ‖T.toPiLpTopMatrix i j‖
      split_ifs with h0
      · simp only [h0, norm_zero, RCLike.ofReal_zero, mul_zero]
      · exact mul_div_cancel₀ _ h0
    have hsum_eq : ∑ j : ι, ‖T.toPiLpTopMatrix i j‖ = ‖T u i‖ := by
      rw [hTu_val, RCLike.norm_ofReal,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    calc ∑ j : ι, ‖T.toPiLpTopMatrix i j‖
        = ‖T u i‖ := hsum_eq
      _ ≤ ‖T u‖ := PiLp.norm_apply_le (T u) i
      _ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
      _ ≤ C * 1 := mul_le_mul hT hu_norm (norm_nonneg u) hC
      _ = C := mul_one C
  · intro hrows
    refine T.opNorm_le_bound hC fun x ↦ ?_
    rw [PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · simp [mul_nonneg hC (norm_nonneg x)]
    · refine ciSup_le fun i ↦ ?_
      rw [apply_eq_sum_toPiLpTopMatrix]
      calc ‖∑ j : ι, T.toPiLpTopMatrix i j * x j‖
          ≤ ∑ j : ι, ‖T.toPiLpTopMatrix i j * x j‖ := norm_sum_le _ _
        _ = ∑ j : ι, ‖T.toPiLpTopMatrix i j‖ * ‖x j‖ := by
          simp_rw [norm_mul]
        _ ≤ ∑ j : ι, ‖T.toPiLpTopMatrix i j‖ * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
        _ = (∑ j : ι, ‖T.toPiLpTopMatrix i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (hrows i) (norm_nonneg x)

/-- Every row `ℓ_1`-sum of `T.toPiLpTopMatrix` is at most the operator norm `‖T‖`. -/
theorem sum_norm_toPiLpTopMatrix_le_opNorm
    (T : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜)) (i : κ) :
    ∑ j : ι, ‖T.toPiLpTopMatrix i j‖ ≤ ‖T‖ :=
  (T.opNorm_piLp_top_le_iff (norm_nonneg T)).1 le_rfl i

/-- **Exact `ℓ_∞` operator norm formula.** When `κ` is nonempty, the operator norm of
`T : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜)` equals the maximum over `i : κ` of
the row `ℓ_1`-sums `∑ j : ι, ‖T.toPiLpTopMatrix i j‖`. -/
theorem opNorm_piLp_top_eq_sup' [Nonempty κ]
    (T : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : κ ↦ 𝕜)) :
    ‖T‖ = Finset.univ.sup' Finset.univ_nonempty (fun i : κ ↦ ∑ j : ι, ‖T.toPiLpTopMatrix i j‖) := by
  have hsup_nonneg : 0 ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : κ ↦ ∑ j : ι, ‖T.toPiLpTopMatrix i j‖) := by
    let i₀ : κ := Classical.arbitrary κ
    exact (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans
      (Finset.le_sup' (fun i : κ ↦ ∑ j : ι, ‖T.toPiLpTopMatrix i j‖) (Finset.mem_univ i₀))
  refine le_antisymm ?_ ?_
  · rw [T.opNorm_piLp_top_le_iff hsup_nonneg]
    intro i
    exact Finset.le_sup' (fun i : κ ↦ ∑ j : ι, ‖T.toPiLpTopMatrix i j‖) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact T.sum_norm_toPiLpTopMatrix_le_opNorm i

end OpNorm

end ContinuousLinearMap

/-! ### Projection constant identities and finite-dimensional attainment -/

namespace Submodule

section PiLpTopProjection

variable {𝕜 : Type*} {ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- **Absolute equals relative projection constant inside finite `ℓ_∞` spaces.** For any
subspace `V` of `PiLp ∞ (fun _ : ι ↦ 𝕜)` over `𝕜 ∈ {ℝ, ℂ}`, the absolute projection constant
`NormedSpace.projectionConstant 𝕜 V` equals the relative projection constant
`V.relativeProjectionConstant`. -/
theorem projectionConstant_eq_relativeProjectionConstant_piLp_top
    (V : Submodule 𝕜 (PiLp ∞ (fun _ : ι ↦ 𝕜))) :
    NormedSpace.projectionConstant 𝕜 V = V.relativeProjectionConstant := by
  refine le_antisymm ?_ V.relativeProjectionConstant_le_projectionConstant
  rw [NormedSpace.projectionConstant_le_iff]
  intro X _ _ j
  let M : Submodule 𝕜 X := LinearMap.range j.toLinearMap
  let e : V ≃ₗᵢ[𝕜] M := j.equivRange
  let T : M →L[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜) :=
    V.subtypeL.comp e.symm.toLinearIsometry.toContinuousLinearMap
  obtain ⟨T', hT'ext, hT'norm⟩ := M.exists_extension_piLp_top T
  have hT'_le : ‖T'‖ ≤ 1 := by
    rw [hT'norm]
    calc ‖T‖
        ≤ ‖V.subtypeL‖ * ‖e.symm.toLinearIsometry.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := by
          gcongr
          · exact V.subtypeₗᵢ.norm_toContinuousLinearMap_le
          · exact e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      _ = 1 := one_mul 1
  rw [Submodule.relativeProjectionConstant_def V]
  refine le_iInf fun R ↦ ?_
  let P : X →L[𝕜] M :=
    e.toLinearIsometry.toContinuousLinearMap.comp ((R : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] V).comp T')
  have hP : ∀ z : M, P z = z := by
    intro z
    change e ((R : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] V) (T' z)) = z
    rw [hT'ext z]
    change e ((R : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] V) (V.subtypeL (e.symm z))) = z
    rw [Submodule.subtypeL_apply, R.property (e.symm z), e.apply_symm_apply z]
  refine (M.relativeProjectionConstant_le_of_retraction P hP).trans ?_
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖P‖
      ≤ ‖e.toLinearIsometry.toContinuousLinearMap‖ *
          ‖(R : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] V).comp T'‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖(R : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] V)‖ * ‖T'‖) := by
        gcongr
        · exact e.toLinearIsometry.norm_toContinuousLinearMap_le
        · exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖(R : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] V)‖ * 1) := by
        gcongr
    _ = ‖(R : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] V)‖ := by ring

end PiLpTopProjection

section Attainment

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every finite-dimensional subspace over `ℝ` or `ℂ` has finite relative projection constant. -/
theorem relativeProjectionConstant_lt_top (M : Submodule 𝕜 X) [FiniteDimensional 𝕜 M] :
    M.relativeProjectionConstant < ⊤ :=
  M.relativeProjectionConstant_le_sqrt_finrank.trans_lt ENNReal.ofReal_lt_top

/-- **Attainment of relative projection constants in finite dimensions (extended norm).** For
every subspace `M` of a finite-dimensional normed space `X` over `ℝ` or `ℂ`, there exists a
continuous linear retraction `P : X →L[𝕜] M` attaining `‖P‖ₑ = M.relativeProjectionConstant`. -/
theorem exists_retraction_enorm_eq_relativeProjectionConstant
    [FiniteDimensional 𝕜 X] (M : Submodule 𝕜 X) :
    ∃ P : X →L[𝕜] M, (∀ y : M, P y = y) ∧ ‖P‖ₑ = M.relativeProjectionConstant := by
  have : ProperSpace (X →L[𝕜] M) := FiniteDimensional.proper 𝕜 (X →L[𝕜] M)
  obtain ⟨P₀, hP₀, _⟩ := M.relativeProjectionConstant_lt_iff.1 M.relativeProjectionConstant_lt_top
  let R : ℝ := ‖P₀‖
  let K : Set (X →L[𝕜] M) :=
    Metric.closedBall (0 : X →L[𝕜] M) R ∩ {P : X →L[𝕜] M | ∀ y : M, P y = y}
  have hK_closed : IsClosed {P : X →L[𝕜] M | ∀ y : M, P y = y} := by
    have heq : {P : X →L[𝕜] M | ∀ y : M, P y = y} =
        ⋂ y : M, {P : X →L[𝕜] M | P (y : X) = y} := by
      ext P
      simp
    rw [heq]
    refine isClosed_iInter fun y ↦ isClosed_eq ?_ continuous_const
    exact (ContinuousLinearMap.apply 𝕜 M (y : X)).continuous
  have hK : IsCompact K := (isCompact_closedBall (0 : X →L[𝕜] M) R).inter_right hK_closed
  have hP₀K : P₀ ∈ K := ⟨mem_closedBall_zero_iff.2 le_rfl, hP₀⟩
  obtain ⟨P, hPK, hPmin⟩ := hK.exists_isMinOn ⟨P₀, hP₀K⟩ continuous_norm.continuousOn
  have hP_retract : ∀ y : M, P y = y := hPK.2
  have hP_le_R : ‖P‖ ≤ R := mem_closedBall_zero_iff.1 hPK.1
  refine ⟨P, hP_retract,
    le_antisymm ?_ (M.relativeProjectionConstant_le_of_retraction P hP_retract)⟩
  rw [M.le_relativeProjectionConstant_iff]
  intro Q hQ
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt ‖Q‖ R with hQR | hQR
  · exact hPmin ⟨mem_closedBall_zero_iff.2 hQR, hQ⟩
  · exact hP_le_R.trans hQR.le

/-- **Attainment of relative projection constants in finite dimensions (real norm).** For every
subspace `M` of a finite-dimensional normed space `X` over `ℝ` or `ℂ`, there exists a continuous
linear retraction `P : X →L[𝕜] M` with `‖P‖ = M.relativeProjectionConstant.toReal`. -/
theorem exists_retraction_norm_eq_relativeProjectionConstant
    [FiniteDimensional 𝕜 X] (M : Submodule 𝕜 X) :
    ∃ P : X →L[𝕜] M, (∀ y : M, P y = y) ∧ ‖P‖ = M.relativeProjectionConstant.toReal := by
  obtain ⟨P, hP, hPnorm⟩ := M.exists_retraction_enorm_eq_relativeProjectionConstant
  refine ⟨P, hP, ?_⟩
  rw [← hPnorm, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg P)]

/-- **Attainment of projection constants by ambient idempotents in `ℓ_∞`.** Every subspace
`V ⊆ PiLp ∞ (fun _ : ι ↦ 𝕜)` over `𝕜 ∈ {ℝ, ℂ}` is the range of an idempotent continuous linear
projection `P : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜)` with
`‖P‖ = (NormedSpace.projectionConstant 𝕜 V).toReal`. -/
theorem exists_proj_piLp_top_norm_eq_projectionConstant {ι : Type*} [Fintype ι]
    (V : Submodule 𝕜 (PiLp ∞ (fun _ : ι ↦ 𝕜))) :
    ∃ P : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜),
      IsIdempotentElem P ∧ LinearMap.range P.toLinearMap = V ∧
        ‖P‖ = (NormedSpace.projectionConstant 𝕜 V).toReal := by
  obtain ⟨R, hR, hRnorm⟩ := V.exists_retraction_norm_eq_relativeProjectionConstant
  let P : PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜) := V.subtypeL.comp R
  refine ⟨P, ?_, ?_, ?_⟩
  · ext x i
    change ((R (V.subtypeL (R x)) : V) : PiLp ∞ (fun _ : ι ↦ 𝕜)) i =
      ((R x : V) : PiLp ∞ (fun _ : ι ↦ 𝕜)) i
    rw [Submodule.subtypeL_apply, hR (R x)]
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact (R x).property
    · intro y hy
      refine ⟨y, ?_⟩
      change (R (V.subtypeL ⟨y, hy⟩) : PiLp ∞ (fun _ : ι ↦ 𝕜)) = y
      rw [Submodule.subtypeL_apply, hR ⟨y, hy⟩]
  · rw [V.projectionConstant_eq_relativeProjectionConstant_piLp_top, ← hRnorm]
    refine le_antisymm ?_ ?_
    · calc ‖P‖
          ≤ ‖V.subtypeL‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖R‖ := by
            gcongr
            exact V.subtypeₗᵢ.norm_toContinuousLinearMap_le
        _ = ‖R‖ := one_mul _
    · refine R.opNorm_le_bound (norm_nonneg P) fun x ↦ ?_
      have hRx : ‖R x‖ = ‖P x‖ := by
        change ‖R x‖ = ‖(R x : PiLp ∞ (fun _ : ι ↦ 𝕜))‖
        exact (Submodule.norm_coe (R x)).symm
      rw [hRx]
      exact P.le_opNorm x

end Attainment

end Submodule

namespace NormedSpace

section FiniteDimBounds

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Upper bound on projection constants via Banach–Mazur distance to `ℓ_∞^m`.** Every
finite-dimensional normed space `E` over `𝕜 ∈ {ℝ, ℂ}` satisfies
`λ_𝕜(E) ≤ ENNReal.ofReal (d_BM(E, PiLp ∞ (fun _ : Fin (Module.finrank 𝕜 E) ↦ 𝕜)))`. -/
theorem projectionConstant_le_banachMazurDist_piLp_top [FiniteDimensional 𝕜 E] :
    projectionConstant 𝕜 E ≤
      ENNReal.ofReal (TauCeti.banachMazurDist 𝕜 E
        (PiLp ∞ (fun _ : Fin (Module.finrank 𝕜 E) ↦ 𝕜))) := by
  let F := PiLp ∞ (fun _ : Fin (Module.finrank 𝕜 E) ↦ 𝕜)
  have hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 F := by
    have hF : Module.finrank 𝕜 F = Module.finrank 𝕜 E := by
      rw [LinearEquiv.finrank_eq (WithLp.linearEquiv ∞ 𝕜 (Fin (Module.finrank 𝕜 E) → 𝕜)),
        Module.finrank_fin_fun]
    exact hF.symm
  have hne : Nonempty (E ≃L[𝕜] F) :=
    ⟨FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hdim |>.some⟩
  rw [TauCeti.banachMazurDist_def, ENNReal.ofReal_iInf]
  refine le_iInf fun T ↦ ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [projectionConstant_le_iff]
  intro X _ _ j
  let M : Submodule 𝕜 X := LinearMap.range j.toLinearMap
  let e_j : E ≃ₗᵢ[𝕜] M := j.equivRange
  let S : M →L[𝕜] F := (T : E →L[𝕜] F).comp e_j.symm.toLinearIsometry.toContinuousLinearMap
  obtain ⟨S', hS'ext, hS'norm⟩ := M.exists_extension_piLp_top S
  let P : X →L[𝕜] M :=
    e_j.toLinearIsometry.toContinuousLinearMap.comp ((T.symm : F →L[𝕜] E).comp S')
  have hP : ∀ y : M, P y = y := by
    intro y
    change e_j ((T.symm : F →L[𝕜] E) (S' y)) = y
    rw [hS'ext y]
    change e_j (T.symm (T (e_j.symm y))) = y
    rw [T.symm_apply_apply, e_j.apply_symm_apply]
  refine (M.relativeProjectionConstant_le_of_retraction P hP).trans ?_
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hS'_le : ‖S'‖ ≤ ‖(T : E →L[𝕜] F)‖ := by
    rw [hS'norm]
    calc ‖S‖
        ≤ ‖(T : E →L[𝕜] F)‖ * ‖e_j.symm.toLinearIsometry.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(T : E →L[𝕜] F)‖ * 1 := by
          gcongr
          exact e_j.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      _ = ‖(T : E →L[𝕜] F)‖ := mul_one _
  calc ‖P‖
      ≤ ‖e_j.toLinearIsometry.toContinuousLinearMap‖ *
          ‖(T.symm : F →L[𝕜] E).comp S'‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖(T.symm : F →L[𝕜] E)‖ * ‖S'‖) := by
        gcongr
        · exact e_j.toLinearIsometry.norm_toContinuousLinearMap_le
        · exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖(T.symm : F →L[𝕜] E)‖ * ‖(T : E →L[𝕜] F)‖) := by gcongr
    _ = ‖(T : E →L[𝕜] F)‖ * ‖(T.symm : F →L[𝕜] E)‖ := by ring

/-- Real-valued version of `NormedSpace.projectionConstant_le_banachMazurDist_piLp_top`. -/
theorem projectionConstant_toReal_le_banachMazurDist_piLp_top [FiniteDimensional 𝕜 E] :
    (projectionConstant 𝕜 E).toReal ≤
      TauCeti.banachMazurDist 𝕜 E (PiLp ∞ (fun _ : Fin (Module.finrank 𝕜 E) ↦ 𝕜)) :=
  ENNReal.toReal_le_of_le_ofReal TauCeti.banachMazurDist_nonneg
    projectionConstant_le_banachMazurDist_piLp_top

/-- **One-dimensional isometric classification.** Every `1`-dimensional normed space over `ℝ` or
`ℂ` is linearly isometrically equivalent to `PiLp ∞ (fun _ : Fin 1 ↦ 𝕜)`. -/
theorem nonempty_linearIsometryEquiv_piLp_top_of_finrank_eq_one
    (h : Module.finrank 𝕜 E = 1) :
    Nonempty (E ≃ₗᵢ[𝕜] PiLp ∞ (fun _ : Fin 1 ↦ 𝕜)) := by
  have hpos : 0 < Module.finrank 𝕜 E := by omega
  have : FiniteDimensional 𝕜 E := Module.finite_of_finrank_pos hpos
  obtain ⟨x₀, hx₀⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  let u : E := (RCLike.ofReal (K := 𝕜) ‖x₀‖)⁻¹ • x₀
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx₀_pos, inv_mul_cancel₀ hx₀_pos.ne']
  let L : PiLp ∞ (fun _ : Fin 1 ↦ 𝕜) →ₗ[𝕜] E :=
    { toFun := fun f ↦ f 0 • u
      map_add' := fun f g ↦ by simp [add_smul]
      map_smul' := fun c f ↦ by simp [smul_smul] }
  let Li : PiLp ∞ (fun _ : Fin 1 ↦ 𝕜) →ₗᵢ[𝕜] E :=
    { toLinearMap := L
      norm_map' := fun f ↦ by
        change ‖f 0 • u‖ = ‖f‖
        rw [norm_smul, hu, mul_one, PiLp.norm_eq_ciSup, ciSup_unique, Fin.default_eq_zero] }
  have hdim : Module.finrank 𝕜 (PiLp ∞ (fun _ : Fin 1 ↦ 𝕜)) = Module.finrank 𝕜 E := by
    rw [h, LinearEquiv.finrank_eq (WithLp.linearEquiv ∞ 𝕜 (Fin 1 → 𝕜)), Module.finrank_fin_fun]
  exact ⟨(Li.toLinearIsometryEquiv hdim).symm⟩

/-- Every `1`-dimensional normed space over `ℝ` or `ℂ` has Banach–Mazur distance `1` to
`PiLp ∞ (fun _ : Fin 1 ↦ 𝕜)`. -/
theorem banachMazurDist_piLp_top_of_finrank_eq_one (h : Module.finrank 𝕜 E = 1) :
    TauCeti.banachMazurDist 𝕜 E (PiLp ∞ (fun _ : Fin 1 ↦ 𝕜)) = 1 := by
  have hpos : 0 < Module.finrank 𝕜 E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨e⟩ := nonempty_linearIsometryEquiv_piLp_top_of_finrank_eq_one h
  exact e.banachMazurDist_eq_one

end FiniteDimBounds

/-! ### Finite-dimensional $\ell_\infty^N$ approximation and canonical open conjecture -/

section ApproximationAndConjecture

/-- **Finite-dimensional `(1 + ε)`-embedding into `ℓ_∞^N(ℝ)`.** For every finite-dimensional real
normed space `E` and every `ε > 0`, there exist `N : ℕ` and a subspace
`V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))` such that `E ≃L[ℝ] V` and
`TauCeti.banachMazurDist ℝ E V < 1 + ε`. -/
theorem exists_submodule_piLp_top_banachMazurDist_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))),
      Nonempty (E ≃L[ℝ] V) ∧ TauCeti.banachMazurDist ℝ E V < 1 + ε := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨0, ⊥, ?_, ?_⟩
    · refine ⟨{ toLinearEquiv :=
          { toFun := fun _ ↦ 0
            invFun := fun _ ↦ 0
            left_inv := fun x ↦ Subsingleton.elim 0 x
            right_inv := fun y ↦ Subsingleton.elim 0 y
            map_add' := fun _ _ ↦ (add_zero 0).symm
            map_smul' := fun a _ ↦ (smul_zero a).symm } }⟩
    · let V₀ : Submodule ℝ (PiLp ∞ (fun _ : Fin 0 ↦ ℝ)) := ⊥
      let e0 : E ≃L[ℝ] V₀ :=
        { toLinearEquiv :=
            { toFun := fun _ ↦ 0
              invFun := fun _ ↦ 0
              left_inv := fun x ↦ Subsingleton.elim 0 x
              right_inv := fun y ↦ Subsingleton.elim 0 y
              map_add' := fun _ _ ↦ (add_zero 0).symm
              map_smul' := fun a _ ↦ (smul_zero a).symm } }
      refine (TauCeti.banachMazurDist_le e0).trans_lt ?_
      have hT0 : (e0 : E →L[ℝ] V₀) = 0 := Subsingleton.elim _ _
      rw [hT0, norm_zero, zero_mul]
      linarith
  · set η : ℝ := ε / (2 * (ε + 1)) with hη_def
    have hη_pos : 0 < η := by positivity
    have hη_lt_one : η < 1 := by
      rw [hη_def, div_lt_one (by positivity)]
      linarith
    have h1η_pos : 0 < 1 - η := sub_pos.2 hη_lt_one
    have h1η_inv : (1 - η)⁻¹ < 1 + ε := by
      rw [inv_lt_iff_one_lt_mul₀ h1η_pos]
      have hprod : (1 - η) * (1 + ε) = 1 + ε / 2 := by
        rw [hη_def]
        field_simp
        ring
      rw [mul_comm, hprod]
      linarith
    have hcomp : IsCompact (Metric.sphere (0 : StrongDual ℝ E) 1) := isCompact_sphere 0 1
    have hcov_ball : Metric.sphere (0 : StrongDual ℝ E) 1 ⊆
        ⋃ f : Metric.sphere (0 : StrongDual ℝ E) 1, Metric.ball (f : StrongDual ℝ E) η :=
      fun f hf ↦ Set.mem_iUnion.2 ⟨⟨f, hf⟩, Metric.mem_ball_self hη_pos⟩
    obtain ⟨t, ht_cov⟩ := hcomp.elim_finite_subcover
      (fun f : Metric.sphere (0 : StrongDual ℝ E) 1 ↦ Metric.ball (f : StrongDual ℝ E) η)
      (fun _ ↦ Metric.isOpen_ball) hcov_ball
    let N : ℕ := t.card
    let eFin : Fin N ≃ {f : Metric.sphere (0 : StrongDual ℝ E) 1 // f ∈ t} :=
      (Finset.equivFin t).symm
    let coord : Fin N → StrongDual ℝ E := fun i ↦ (eFin i).val.val
    have hcoord_norm : ∀ i : Fin N, ‖coord i‖ = 1 := fun i ↦
      mem_sphere_zero_iff_norm.1 (eFin i).val.property
    let Φlin : E →ₗ[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ) :=
      { toFun := fun x ↦ WithLp.toLp ∞ fun i ↦ coord i x
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun r x ↦ by ext i; simp }
    have hΦ_le : ∀ x : E, ‖Φlin x‖ ≤ 1 * ‖x‖ := by
      intro x
      rw [one_mul, PiLp.norm_eq_ciSup]
      rcases isEmpty_or_nonempty (Fin N) with hN | hN
      · simp [norm_nonneg]
      · refine ciSup_le fun i ↦ ?_
        change ‖coord i x‖ ≤ ‖x‖
        calc ‖coord i x‖ ≤ ‖coord i‖ * ‖x‖ := (coord i).le_opNorm x
          _ = 1 * ‖x‖ := by rw [hcoord_norm i]
          _ = ‖x‖ := one_mul _
    let Φ : E →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ) := Φlin.mkContinuous 1 hΦ_le
    have hΦ_low : ∀ x : E, (1 - η) * ‖x‖ ≤ ‖Φ x‖ := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.2 hx)
        have hg_sph : g ∈ Metric.sphere (0 : StrongDual ℝ E) 1 :=
          mem_sphere_zero_iff_norm.2 hg_norm
        obtain ⟨f, hf_mem, hgf⟩ := Set.mem_iUnion₂.1 (ht_cov hg_sph)
        let i : Fin N := eFin.symm ⟨f, hf_mem⟩
        have hcoord_i : coord i = f.val := by simp [coord, i]
        have hgf_norm : ‖g - f.val‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hgf
        have hdiff : ‖x‖ - ‖f.val x‖ ≤ η * ‖x‖ := by
          have h1 : ‖x‖ - ‖f.val x‖ ≤ ‖(g - f.val) x‖ := by
            have hgx' : g x = ‖x‖ := by simpa using hgx
            have hsub_abs : ‖x‖ - ‖f.val x‖ ≤ ‖g x - f.val x‖ := by
              rw [← hgx', Real.norm_eq_abs, Real.norm_eq_abs]
              linarith [abs_sub_abs_le_abs_sub (g x) (f.val x), le_abs_self (g x)]
            simpa [sub_apply] using hsub_abs
          exact h1.trans <| ((g - f.val).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right hgf_norm.le (norm_nonneg x))
        have hfi_le : ‖f.val x‖ ≤ ‖Φ x‖ := by
          rw [← hcoord_i]
          exact PiLp.norm_apply_le (Φ x) i
        linarith
    have hinj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hlow := hΦ_low x
      rw [hx, norm_zero] at hlow
      exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg x]) (norm_nonneg x))
    let V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)) := LinearMap.range Φ.toLinearMap
    let T₀ : E ≃ₗ[ℝ] V := LinearEquiv.ofInjective Φ.toLinearMap hinj
    have hT₀_to : ∀ x : E, ‖T₀ x‖ ≤ 1 * ‖x‖ := fun x ↦ by
      change ‖Φlin x‖ ≤ 1 * ‖x‖
      exact hΦ_le x
    have hT₀_inv : ∀ y : V, ‖T₀.symm y‖ ≤ (1 - η)⁻¹ * ‖y‖ := fun y ↦ by
      obtain ⟨x, rfl⟩ := T₀.surjective y
      have hx : ‖T₀ x‖ = ‖Φ x‖ := rfl
      rw [T₀.symm_apply_apply, hx, le_inv_mul_iff₀ h1η_pos]
      exact hΦ_low x
    let T : E ≃L[ℝ] V := T₀.toContinuousLinearEquivOfBounds 1 (1 - η)⁻¹ hT₀_to hT₀_inv
    refine ⟨N, V, ⟨T⟩, (TauCeti.banachMazurDist_le T).trans_lt ?_⟩
    have hT_le : ‖(T : E →L[ℝ] V)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one hT₀_to
    have hTinv_le : ‖(T.symm : V →L[ℝ] E)‖ ≤ (1 - η)⁻¹ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) hT₀_inv
    calc ‖(T : E →L[ℝ] V)‖ * ‖(T.symm : V →L[ℝ] E)‖
        ≤ 1 * (1 - η)⁻¹ := mul_le_mul hT_le hTinv_le (norm_nonneg _) zero_le_one
      _ = (1 - η)⁻¹ := one_mul _
      _ < 1 + ε := h1η_inv

/-- **The Small-Projection Banach--Mazur Conjecture for subspaces of $\ell_\infty^N(\mathbb{R})$**
(Deregowska--Lewandowska, 2026, `arXiv:2610.06141`, Conjecture 1.1; open problem, stated strictly
as a `Prop` predicate).

Every nontrivial linear subspace $V \subseteq \ell_\infty^N(\mathbb{R})$ whose absolute projection
constant satisfies $\lambda_{\mathbb{R}}(V) < 4 / 3$ satisfies the dimension-free quantitative
Banach--Mazur estimate
$$
  d_{\mathrm{BM}}\bigl(V,\, \ell_\infty^{\dim V}(\mathbb{R})\bigr)
  \le \frac{\lambda_{\mathbb{R}}(V)}{4 - 3\,\lambda_{\mathbb{R}}(V)}.
$$ -/
def SmallProjectionPiLpTopBMConjecture : Prop :=
  ∀ {N : ℕ} (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) [Nontrivial V],
    NormedSpace.projectionConstant ℝ V < ENNReal.ofReal (4 / 3) →
      TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ)) ≤
        (NormedSpace.projectionConstant ℝ V).toReal /
          (4 - 3 * (NormedSpace.projectionConstant ℝ V).toReal)

/-- Definitional equality for `NormedSpace.SmallProjectionPiLpTopBMConjecture`. -/
theorem smallProjectionPiLpTopBMConjecture_def :
    SmallProjectionPiLpTopBMConjecture =
      (∀ {N : ℕ} (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) [Nontrivial V],
        NormedSpace.projectionConstant ℝ V < ENNReal.ofReal (4 / 3) →
          TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ)) ≤
            (NormedSpace.projectionConstant ℝ V).toReal /
              (4 - 3 * (NormedSpace.projectionConstant ℝ V).toReal)) :=
  (rfl)

/-- Unfolding characterization of `NormedSpace.SmallProjectionPiLpTopBMConjecture`. -/
theorem smallProjectionPiLpTopBMConjecture_iff :
    SmallProjectionPiLpTopBMConjecture ↔
      ∀ {N : ℕ} (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) [Nontrivial V],
        NormedSpace.projectionConstant ℝ V < ENNReal.ofReal (4 / 3) →
          TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ)) ≤
            (NormedSpace.projectionConstant ℝ V).toReal /
              (4 - 3 * (NormedSpace.projectionConstant ℝ V).toReal) :=
  Iff.rfl

/-- **Equivalence with all finite-dimensional real normed spaces.** The open conjecture
`SmallProjectionPiLpTopBMConjecture` for subspaces of finite $\ell_\infty^N(\mathbb{R})$ spaces is
equivalent to the same Banach--Mazur bound for every nontrivial finite-dimensional real normed space
$E$ satisfying $\lambda_{\mathbb{R}}(E) < 4 / 3$. -/
theorem smallProjectionPiLpTopBMConjecture_iff_forall_finiteDimensional :
    SmallProjectionPiLpTopBMConjecture ↔
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E],
        NormedSpace.projectionConstant ℝ E < ENNReal.ofReal (4 / 3) →
          TauCeti.banachMazurDist ℝ E (PiLp ∞ (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ)) ≤
            (NormedSpace.projectionConstant ℝ E).toReal /
              (4 - 3 * (NormedSpace.projectionConstant ℝ E).toReal) := by
  constructor
  · intro hConj E _ _ _ _ hpc
    let n : ℕ := Module.finrank ℝ E
    let lam0 : ℝ := (projectionConstant ℝ E).toReal
    have hpc_ge : 1 ≤ projectionConstant ℝ E := one_le_projectionConstant
    have hpc_ne_top : projectionConstant ℝ E ≠ ⊤ := (lt_trans hpc ENNReal.ofReal_lt_top).ne
    have hlam0_ge : 1 ≤ lam0 := by
      simpa [lam0] using ENNReal.toReal_mono hpc_ne_top hpc_ge
    have hlam0_pos : 0 < lam0 := zero_lt_one.trans_le hlam0_ge
    have hlam0_lt : lam0 < 4 / 3 := by
      rw [← ENNReal.ofReal_toReal hpc_ne_top, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hpc
      exact hpc
    have hden_pos : 0 < 4 - 3 * lam0 := by linarith
    let eps0 : ℝ := (4 / 3 - lam0) / (2 * lam0)
    have heps0_pos : 0 < eps0 := div_pos (by linarith) (by positivity)
    let f : ℝ → ℝ := fun ε ↦ (1 + ε) * (((1 + ε) * lam0) / (4 - 3 * ((1 + ε) * lam0)))
    have hbound_eventually : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        TauCeti.banachMazurDist ℝ E (PiLp ∞ (fun _ : Fin n ↦ ℝ)) ≤ f ε := by
      filter_upwards [Ioo_mem_nhdsGT heps0_pos] with ε hε
      have hε_pos : 0 < ε := hε.1
      have hε_mul : ε * lam0 < (4 / 3 - lam0) / 2 := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * lam0)).1 hε.2
        linarith
      have hε_prod : (1 + ε) * lam0 < 4 / 3 := by linarith
      have hdenε_pos : 0 < 4 - 3 * ((1 + ε) * lam0) := by linarith
      obtain ⟨N, V, hEV, hd_lt⟩ := exists_submodule_piLp_top_banachMazurDist_lt (E := E) hε_pos
      let T : E ≃L[ℝ] V := hEV.some
      have hV_nt : Nontrivial V := T.injective.nontrivial
      have hV_dim : Module.finrank ℝ V = n := T.symm.toLinearEquiv.finrank_eq
      have hpcV_le_enn : projectionConstant ℝ V ≤ ENNReal.ofReal ((1 + ε) * lam0) := by
        calc projectionConstant ℝ V
            ≤ ENNReal.ofReal (TauCeti.banachMazurDist ℝ E V) * projectionConstant ℝ E :=
              projectionConstant_le_banachMazurDist_mul hEV
          _ = ENNReal.ofReal (TauCeti.banachMazurDist ℝ E V) * ENNReal.ofReal lam0 := by
              rw [ENNReal.ofReal_toReal hpc_ne_top]
          _ = ENNReal.ofReal (TauCeti.banachMazurDist ℝ E V * lam0) :=
              (ENNReal.ofReal_mul TauCeti.banachMazurDist_nonneg).symm
          _ ≤ ENNReal.ofReal ((1 + ε) * lam0) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hd_lt.le hlam0_pos.le)
      have hpcV_lt : projectionConstant ℝ V < ENNReal.ofReal (4 / 3) :=
        hpcV_le_enn.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hε_prod)
      let lamV : ℝ := (projectionConstant ℝ V).toReal
      have hlamV_nonneg : 0 ≤ lamV := ENNReal.toReal_nonneg
      have hlamV_le : lamV ≤ (1 + ε) * lam0 :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hpcV_le_enn
      have hV_bm : TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin n ↦ ℝ)) ≤
          lamV / (4 - 3 * lamV) := by
        have hcon := hConj V hpcV_lt
        have hcongr : PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ) ≃ₗᵢ[ℝ]
            PiLp ∞ (fun _ : Fin n ↦ ℝ) :=
          LinearIsometryEquiv.piLpCongrLeft ∞ ℝ ℝ (finCongr hV_dim)
        rwa [hcongr.banachMazurDist_congr_right] at hcon
      have hdenV_pos : 0 < 4 - 3 * lamV := by linarith only [hlamV_le, hε_prod]
      have hmono : lamV / (4 - 3 * lamV) ≤ ((1 + ε) * lam0) / (4 - 3 * ((1 + ε) * lam0)) := by
        rw [div_le_div_iff₀ hdenV_pos hdenε_pos, mul_sub, mul_sub]
        have hcomm : lamV * (3 * ((1 + ε) * lam0)) = (1 + ε) * lam0 * (3 * lamV) := by ring
        have h4 : lamV * 4 ≤ (1 + ε) * lam0 * 4 := by linarith only [hlamV_le]
        linarith only [h4, hcomm]
      calc TauCeti.banachMazurDist ℝ E (PiLp ∞ (fun _ : Fin n ↦ ℝ))
          ≤ TauCeti.banachMazurDist ℝ E V *
              TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin n ↦ ℝ)) :=
            TauCeti.banachMazurDist_triangle hEV
        _ ≤ (1 + ε) * (((1 + ε) * lam0) / (4 - 3 * ((1 + ε) * lam0))) :=
            mul_le_mul hd_lt.le (hV_bm.trans hmono) TauCeti.banachMazurDist_nonneg (by positivity)
    have hf_cont : ContinuousAt f 0 := by
      refine (continuousAt_const.add continuousAt_id).mul ?_
      refine ((continuousAt_const.add continuousAt_id).mul continuousAt_const).div ?_ ?_
      · exact continuousAt_const.sub
          (continuousAt_const.mul
            ((continuousAt_const.add continuousAt_id).mul continuousAt_const))
      · simp; linarith only [hden_pos]
    have hf_lim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (lam0 / (4 - 3 * lam0))) := by
      have h0 : f 0 = lam0 / (4 - 3 * lam0) := by simp [f]
      rw [← h0]
      exact hf_cont.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hf_lim hbound_eventually
  · intro hAll N V hV hpc
    exact hAll V hpc

/-- **Conditional finite-dimensional Banach--Mazur bound under**
`SmallProjectionPiLpTopBMConjecture`. Assuming `SmallProjectionPiLpTopBMConjecture`, every
nontrivial finite-dimensional real normed space `E` with
`projectionConstant ℝ E < ENNReal.ofReal (4 / 3)` satisfies the explicit Banach--Mazur bound
`d_BM(E, ℓ_∞^m(ℝ)) ≤ λ(E) / (4 - 3 λ(E))`. -/
theorem banachMazurDist_piLp_top_le_of_smallProjectionPiLpTopBMConjecture
    (h : SmallProjectionPiLpTopBMConjecture) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hpc : projectionConstant ℝ E < ENNReal.ofReal (4 / 3)) :
    TauCeti.banachMazurDist ℝ E (PiLp ∞ (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ)) ≤
      (projectionConstant ℝ E).toReal / (4 - 3 * (projectionConstant ℝ E).toReal) :=
  smallProjectionPiLpTopBMConjecture_iff_forall_finiteDimensional.1 h E hpc

/-- **Unconditional one-dimensional case of the small-projection bound.** Every `1`-dimensional
real normed space unconditionally satisfies `projectionConstant ℝ E = 1 < ENNReal.ofReal (4 / 3)`
and `d_BM(E, ℓ_∞^1(ℝ)) = 1 ≤ λ(E) / (4 - 3 λ(E))`. -/
theorem banachMazurDist_piLp_top_le_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Module.finrank ℝ E = 1) :
    projectionConstant ℝ E < ENNReal.ofReal (4 / 3) ∧
      TauCeti.banachMazurDist ℝ E (PiLp ∞ (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ)) ≤
        (projectionConstant ℝ E).toReal / (4 - 3 * (projectionConstant ℝ E).toReal) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hpc : projectionConstant ℝ E = 1 := projectionConstant_eq_one_of_finrank_eq_one h
  have hbm : TauCeti.banachMazurDist ℝ E
      (PiLp ∞ (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ)) = 1 := by
    have hcongr : PiLp ∞ (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ) ≃ₗᵢ[ℝ]
        PiLp ∞ (fun _ : Fin 1 ↦ ℝ) :=
      LinearIsometryEquiv.piLpCongrLeft ∞ ℝ ℝ (finCongr h)
    rw [hcongr.banachMazurDist_congr_right]
    exact banachMazurDist_piLp_top_of_finrank_eq_one h
  refine ⟨?_, ?_⟩
  · rw [hpc]
    exact ENNReal.one_lt_ofReal.2 (by norm_num)
  · rw [hpc, hbm]
    norm_num

end ApproximationAndConjecture

end NormedSpace

/-! ### Concrete witnesses and sharpness benchmarks -/

section Witnesses

namespace ContinuousLinearMap

/-- **Positive `2 × 2` contraction matrix norm evaluation on `ℓ_∞^2(ℝ)`.** The Walsh--Hadamard
averaging-difference matrix `[[1 / 2, 1 / 2], [1 / 2, -1 / 2]]` induces a continuous linear operator
on `PiLp ∞ (fun _ : Fin 2 ↦ ℝ)` of exact operator norm `1`. -/
theorem opNorm_piLp_top_hadamard_fin2 :
    ‖ofPiLpTopMatrix (Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, -1 / 2]])‖ = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, -1 / 2]]
  let T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := ofPiLpTopMatrix A
  rw [T.opNorm_piLp_top_eq_sup']
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, ‖T.toPiLpTopMatrix i j‖ = 1 := by
    intro i
    rw [toPiLpTopMatrix_ofPiLpTopMatrix, Fin.sum_univ_two]
    fin_cases i <;> norm_num [A]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hrow i).le) ?_
  exact (hrow 0).symm.trans_le
    (Finset.le_sup' (fun i : Fin 2 ↦ ∑ j : Fin 2, ‖T.toPiLpTopMatrix i j‖) (Finset.mem_univ 0))

/-- **Negative `2 × 2` non-contraction matrix norm witness on `ℓ_∞^2(ℝ)`.** The upper shear matrix
`[[1, 1], [0, 1]]` induces a continuous linear operator on `PiLp ∞ (fun _ : Fin 2 ↦ ℝ)` with exact
operator norm `2 > 1`. -/
theorem opNorm_piLp_top_shear_fin2 :
    ‖ofPiLpTopMatrix (Matrix.of ![![(1 : ℝ), 1], ![0, 1]])‖ = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  let T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := ofPiLpTopMatrix A
  rw [T.opNorm_piLp_top_eq_sup']
  have hrow0 : ∑ j : Fin 2, ‖T.toPiLpTopMatrix 0 j‖ = 2 := by
    rw [toPiLpTopMatrix_ofPiLpTopMatrix, Fin.sum_univ_two]
    norm_num [A]
  have hrow1 : ∑ j : Fin 2, ‖T.toPiLpTopMatrix 1 j‖ = 1 := by
    rw [toPiLpTopMatrix_ofPiLpTopMatrix, Fin.sum_univ_two]
    norm_num [A]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i
    · exact hrow0.le
    · exact hrow1.trans_le (by norm_num)
  · exact hrow0.symm.trans_le
      (Finset.le_sup' (fun i : Fin 2 ↦ ∑ j : Fin 2, ‖T.toPiLpTopMatrix i j‖) (Finset.mem_univ 0))

end ContinuousLinearMap

namespace NormedSpace

/-- **Positive subspace witness (`V = ⊤` in `ℓ_∞^2(ℝ)`).** The full planar supremum space
`⊤ : Submodule ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ))` satisfies `projectionConstant = 1 < 4 / 3`. -/
theorem projectionConstant_top_piLp_top_fin_two :
    projectionConstant ℝ (⊤ : Submodule ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ))) = 1 ∧
      projectionConstant ℝ (⊤ : Submodule ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ))) <
        ENNReal.ofReal (4 / 3) := by
  have h1 : projectionConstant ℝ (⊤ : Submodule ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ))) = 1 := by
    rw [Submodule.projectionConstant_eq_relativeProjectionConstant_piLp_top,
      Submodule.relativeProjectionConstant_top]
  exact ⟨h1, h1.symm ▸ ENNReal.one_lt_ofReal.2 (by norm_num)⟩

/-- **Positive Banach--Mazur witness (`V = ⊤` in `ℓ_∞^2(ℝ)`).** For
`V = ⊤ : Submodule ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ))`, `d_BM(V, ℓ_∞^(dim V)(ℝ)) = 1`. -/
theorem banachMazurDist_top_piLp_top_fin_two :
    TauCeti.banachMazurDist ℝ (⊤ : Submodule ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)))
      (PiLp ∞ (fun _ :
        Fin (Module.finrank ℝ (⊤ : Submodule ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)))) ↦ ℝ)) = 1 := by
  let V : Submodule ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) := ⊤
  have hdim : Module.finrank ℝ V = 2 := by
    rw [finrank_top, LinearEquiv.finrank_eq (WithLp.linearEquiv ∞ ℝ (Fin 2 → ℝ)),
      Module.finrank_fin_fun]
  have : Nontrivial V := by
    let v₀ : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ ![1, 0]
    exact ⟨⟨0, ⟨v₀, Submodule.mem_top⟩, fun h ↦ by
      have := congrArg (fun z : V ↦ z.val 0) h
      norm_num [v₀] at this⟩⟩
  let e : V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ) :=
    { toLinearEquiv := Submodule.topEquiv
      norm_map' := fun _ ↦ rfl }
  let eDim : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) ≃ₗᵢ[ℝ]
      PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ) :=
    LinearIsometryEquiv.piLpCongrLeft ∞ ℝ ℝ (finCongr hdim.symm)
  exact (e.trans eDim).banachMazurDist_eq_one

/-- The two-dimensional zero-sum hyperplane `ker (x₀ + x₁ + x₂)` inside `PiLp ∞ (Fin 3 → ℝ)`. -/
noncomputable def zeroSumHyperplanePiLpTop : Submodule ℝ (PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) :=
  LinearMap.ker
    ({ toFun := fun x ↦ x 0 + x 1 + x 2
       map_add' := fun x y ↦ by dsimp; ring
       map_smul' := fun r x ↦ by dsimp; ring } : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) →ₗ[ℝ] ℝ)

/-- Membership criterion for `NormedSpace.zeroSumHyperplanePiLpTop`. -/
@[simp, grind =]
theorem mem_zeroSumHyperplanePiLpTop_iff (x : PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) :
    x ∈ zeroSumHyperplanePiLpTop ↔ x 0 + x 1 + x 2 = 0 :=
  Iff.rfl

/-- The two-dimensional zero-sum hyperplane `ker (x₀ + x₁ + x₂)` is nontrivial. -/
instance instNontrivialZeroSumHyperplanePiLpTop : Nontrivial zeroSumHyperplanePiLpTop := by
  let v₀ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp ∞ ![1, -1, 0]
  have hv₀ : v₀ ∈ zeroSumHyperplanePiLpTop := by
    rw [mem_zeroSumHyperplanePiLpTop_iff]
    norm_num [v₀]
  exact ⟨⟨0, ⟨v₀, hv₀⟩, fun h ↦ by
    have := congrArg (fun z : zeroSumHyperplanePiLpTop ↦ z.val 0) h
    norm_num [v₀] at this⟩⟩

private lemma relativeProjectionConstant_zeroSumHyperplanePiLpTop_le :
    zeroSumHyperplanePiLpTop.relativeProjectionConstant ≤ ENNReal.ofReal (4 / 3) := by
  let Q₀lin : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) →ₗ[ℝ] PiLp ∞ (fun _ : Fin 3 ↦ ℝ) :=
    { toFun := fun x ↦ WithLp.toLp ∞ fun i ↦ x i - (x 0 + x 1 + x 2) / 3
      map_add' := fun x y ↦ by ext i; simp only [PiLp.add_apply]; ring
      map_smul' := fun r x ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hQ₀_bound : ∀ x : PiLp ∞ (fun _ : Fin 3 ↦ ℝ), ‖Q₀lin x‖ ≤ (4 / 3 : ℝ) * ‖x‖ := by
    intro x
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    change |x i - (x 0 + x 1 + x 2) / 3| ≤ (4 / 3 : ℝ) * ‖x‖
    have hx0 : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
    have hx1 : |x 1| ≤ ‖x‖ := PiLp.norm_apply_le x 1
    have hx2 : |x 2| ≤ ‖x‖ := PiLp.norm_apply_le x 2
    have habs1 : |(-1 / 3 : ℝ)| = 1 / 3 := by norm_num
    have habs2 : |(2 / 3 : ℝ)| = 2 / 3 := by norm_num
    fin_cases i
    · change |x 0 - (x 0 + x 1 + x 2) / 3| ≤ (4 / 3 : ℝ) * ‖x‖
      have hid : x 0 - (x 0 + x 1 + x 2) / 3 = (2 / 3) * x 0 + (-1 / 3) * x 1 + (-1 / 3) * x 2 := by
        ring
      rw [hid]
      calc |(2 / 3) * x 0 + (-1 / 3) * x 1 + (-1 / 3) * x 2|
          ≤ |(2 / 3) * x 0 + (-1 / 3) * x 1| + |(-1 / 3) * x 2| := abs_add_le _ _
        _ ≤ |(2 / 3) * x 0| + |(-1 / 3) * x 1| + |(-1 / 3) * x 2| := by gcongr; exact abs_add_le _ _
        _ = (2 / 3) * |x 0| + (1 / 3) * |x 1| + (1 / 3) * |x 2| := by
            simp only [abs_mul, habs1, habs2]
        _ ≤ (2 / 3) * ‖x‖ + (1 / 3) * ‖x‖ + (1 / 3) * ‖x‖ := by gcongr
        _ = (4 / 3 : ℝ) * ‖x‖ := by ring
    · change |x 1 - (x 0 + x 1 + x 2) / 3| ≤ (4 / 3 : ℝ) * ‖x‖
      have hid : x 1 - (x 0 + x 1 + x 2) / 3 = (-1 / 3) * x 0 + (2 / 3) * x 1 + (-1 / 3) * x 2 := by
        ring
      rw [hid]
      calc |(-1 / 3) * x 0 + (2 / 3) * x 1 + (-1 / 3) * x 2|
          ≤ |(-1 / 3) * x 0 + (2 / 3) * x 1| + |(-1 / 3) * x 2| := abs_add_le _ _
        _ ≤ |(-1 / 3) * x 0| + |(2 / 3) * x 1| + |(-1 / 3) * x 2| := by gcongr; exact abs_add_le _ _
        _ = (1 / 3) * |x 0| + (2 / 3) * |x 1| + (1 / 3) * |x 2| := by
            simp only [abs_mul, habs1, habs2]
        _ ≤ (1 / 3) * ‖x‖ + (2 / 3) * ‖x‖ + (1 / 3) * ‖x‖ := by gcongr
        _ = (4 / 3 : ℝ) * ‖x‖ := by ring
    · change |x 2 - (x 0 + x 1 + x 2) / 3| ≤ (4 / 3 : ℝ) * ‖x‖
      have hid : x 2 - (x 0 + x 1 + x 2) / 3 = (-1 / 3) * x 0 + (-1 / 3) * x 1 + (2 / 3) * x 2 := by
        ring
      rw [hid]
      calc |(-1 / 3) * x 0 + (-1 / 3) * x 1 + (2 / 3) * x 2|
          ≤ |(-1 / 3) * x 0 + (-1 / 3) * x 1| + |(2 / 3) * x 2| := abs_add_le _ _
        _ ≤ |(-1 / 3) * x 0| + |(-1 / 3) * x 1| + |(2 / 3) * x 2| := by gcongr; exact abs_add_le _ _
        _ = (1 / 3) * |x 0| + (1 / 3) * |x 1| + (2 / 3) * |x 2| := by
            simp only [abs_mul, habs1, habs2]
        _ ≤ (1 / 3) * ‖x‖ + (1 / 3) * ‖x‖ + (2 / 3) * ‖x‖ := by gcongr
        _ = (4 / 3 : ℝ) * ‖x‖ := by ring
  let Q₀ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin 3 ↦ ℝ) :=
    Q₀lin.mkContinuous (4 / 3) hQ₀_bound
  have hQ₀_mem : ∀ x : PiLp ∞ (fun _ : Fin 3 ↦ ℝ), Q₀ x ∈ zeroSumHyperplanePiLpTop := by
    intro x
    rw [mem_zeroSumHyperplanePiLpTop_iff]
    change (x 0 - (x 0 + x 1 + x 2) / 3) + (x 1 - (x 0 + x 1 + x 2) / 3) +
      (x 2 - (x 0 + x 1 + x 2) / 3) = 0
    ring
  let P₀ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) →L[ℝ] zeroSumHyperplanePiLpTop :=
    Q₀.codRestrict zeroSumHyperplanePiLpTop hQ₀_mem
  have hP₀_retract : ∀ y : zeroSumHyperplanePiLpTop, P₀ y = y := by
    intro y
    apply Subtype.ext
    ext i
    change y.val i - (y.val 0 + y.val 1 + y.val 2) / 3 = y.val i
    have hy : y.val 0 + y.val 1 + y.val 2 = 0 :=
        (mem_zeroSumHyperplanePiLpTop_iff y.val).1 y.property
    rw [hy, zero_div, sub_zero]
  have hP₀_norm : ‖P₀‖ ≤ 4 / 3 := by
    refine P₀.opNorm_le_bound (by norm_num) fun x ↦ ?_
    change ‖Q₀ x‖ ≤ (4 / 3) * ‖x‖
    exact hQ₀_bound x
  refine (zeroSumHyperplanePiLpTop.relativeProjectionConstant_le_of_retraction P₀
    hP₀_retract).trans ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hP₀_norm

private lemma le_relativeProjectionConstant_zeroSumHyperplanePiLpTop :
    ENNReal.ofReal (4 / 3) ≤ zeroSumHyperplanePiLpTop.relativeProjectionConstant := by
  rw [Submodule.le_relativeProjectionConstant_iff]
  intro P hP
  let Q : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin 3 ↦ ℝ) :=
    zeroSumHyperplanePiLpTop.subtypeL.comp P
  let e₀ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp ∞ ![1, 0, 0]
  let e₁ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp ∞ ![0, 1, 0]
  let e₂ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp ∞ ![0, 0, 1]
  let w : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := e₀ - Q e₀
  have hdiff01 : e₀ - e₁ ∈ zeroSumHyperplanePiLpTop := by
    rw [mem_zeroSumHyperplanePiLpTop_iff]; norm_num [e₀, e₁]
  have hdiff02 : e₀ - e₂ ∈ zeroSumHyperplanePiLpTop := by
    rw [mem_zeroSumHyperplanePiLpTop_iff]; norm_num [e₀, e₂]
  have hQ01 : Q e₀ - Q e₁ = e₀ - e₁ := by
    have := congrArg Subtype.val (hP ⟨e₀ - e₁, hdiff01⟩)
    simpa [Q, map_sub] using this
  have hQ02 : Q e₀ - Q e₂ = e₀ - e₂ := by
    have := congrArg Subtype.val (hP ⟨e₀ - e₂, hdiff02⟩)
    simpa [Q, map_sub] using this
  have hw0 : Q e₀ = e₀ - w := by simp only [w]; abel
  have hw1 : Q e₁ = e₁ - w := by
    calc Q e₁ = Q e₀ - (Q e₀ - Q e₁) := by abel
      _ = Q e₀ - (e₀ - e₁) := by rw [hQ01]
      _ = (e₀ - w) - (e₀ - e₁) := by rw [hw0]
      _ = e₁ - w := by abel
  have hw2 : Q e₂ = e₂ - w := by
    calc Q e₂ = Q e₀ - (Q e₀ - Q e₂) := by abel
      _ = Q e₀ - (e₀ - e₂) := by rw [hQ02]
      _ = (e₀ - w) - (e₀ - e₂) := by rw [hw0]
      _ = e₂ - w := by abel
  have hwsum : w 0 + w 1 + w 2 = 1 := by
    have hQsum : Q e₀ 0 + Q e₀ 1 + Q e₀ 2 = 0 :=
      (mem_zeroSumHyperplanePiLpTop_iff (Q e₀)).1 (P e₀).property
    simp only [w, PiLp.sub_apply]
    norm_num [e₀]
    linarith only [hQsum]
  let u₀ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := e₀ - e₁ - e₂
  let u₁ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := e₁ - e₀ - e₂
  let u₂ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := e₂ - e₀ - e₁
  have hu_norm : ∀ u : PiLp ∞ (fun _ : Fin 3 ↦ ℝ),
      (∀ i : Fin 3, ‖u i‖ ≤ 1) → ‖u‖ ≤ 1 := fun u hu ↦ by
    rw [PiLp.norm_eq_ciSup]
    exact ciSup_le hu
  have hu₀ : ‖u₀‖ ≤ 1 := hu_norm u₀ fun i ↦ by fin_cases i <;> norm_num [u₀, e₀, e₁, e₂]
  have hu₁ : ‖u₁‖ ≤ 1 := hu_norm u₁ fun i ↦ by fin_cases i <;> norm_num [u₁, e₀, e₁, e₂]
  have hu₂ : ‖u₂‖ ≤ 1 := hu_norm u₂ fun i ↦ by fin_cases i <;> norm_num [u₂, e₀, e₁, e₂]
  have hQ_le_P : ‖Q‖ ≤ ‖P‖ := by
    refine Q.opNorm_le_bound (norm_nonneg P) fun x ↦ ?_
    change ‖(P x : PiLp ∞ (fun _ : Fin 3 ↦ ℝ))‖ ≤ ‖P‖ * ‖x‖
    rw [Submodule.norm_coe]
    exact P.le_opNorm x
  have hcoord : ∀ (i : Fin 3) (u : PiLp ∞ (fun _ : Fin 3 ↦ ℝ)),
      ‖u‖ ≤ 1 → Q u i = 1 + w i → 1 + w i ≤ ‖P‖ := by
    intro i u hu hQui
    calc 1 + w i ≤ |1 + w i| := le_abs_self _
      _ = ‖Q u i‖ := by rw [← hQui, Real.norm_eq_abs]
      _ ≤ ‖Q u‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖Q‖ * ‖u‖ := Q.le_opNorm u
      _ ≤ ‖P‖ * 1 := mul_le_mul hQ_le_P hu (norm_nonneg _) (norm_nonneg P)
      _ = ‖P‖ := mul_one _
  have hc0 : 1 + w 0 ≤ ‖P‖ := hcoord 0 u₀ hu₀ <| by
    have hQu : Q u₀ = e₀ - e₁ - e₂ + w := by
      calc Q u₀ = Q e₀ - Q e₁ - Q e₂ := by simp only [u₀, map_sub]
        _ = (e₀ - w) - (e₁ - w) - (e₂ - w) := by rw [hw0, hw1, hw2]
        _ = e₀ - e₁ - e₂ + w := by abel
    rw [hQu, PiLp.add_apply, PiLp.sub_apply, PiLp.sub_apply]
    norm_num [e₀, e₁, e₂]
  have hc1 : 1 + w 1 ≤ ‖P‖ := hcoord 1 u₁ hu₁ <| by
    have hQu : Q u₁ = e₁ - e₀ - e₂ + w := by
      calc Q u₁ = Q e₁ - Q e₀ - Q e₂ := by simp only [u₁, map_sub]
        _ = (e₁ - w) - (e₀ - w) - (e₂ - w) := by rw [hw0, hw1, hw2]
        _ = e₁ - e₀ - e₂ + w := by abel
    rw [hQu, PiLp.add_apply, PiLp.sub_apply, PiLp.sub_apply]
    norm_num [e₀, e₁, e₂]
  have hc2 : 1 + w 2 ≤ ‖P‖ := hcoord 2 u₂ hu₂ <| by
    have hQu : Q u₂ = e₂ - e₀ - e₁ + w := by
      calc Q u₂ = Q e₂ - Q e₀ - Q e₁ := by simp only [u₂, map_sub]
        _ = (e₂ - w) - (e₀ - w) - (e₁ - w) := by rw [hw0, hw1, hw2]
        _ = e₂ - e₀ - e₁ + w := by abel
    rw [hQu, PiLp.add_apply, PiLp.sub_apply, PiLp.sub_apply]
    norm_num [e₀, e₁, e₂]
  have hP_ge : (4 / 3 : ℝ) ≤ ‖P‖ := by linarith only [hwsum, hc0, hc1, hc2]
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hP_ge

/-- **Negative and boundary-sharpness witness (`λ = 4 / 3` inside `ℓ_∞^3(ℝ)`).** The two-dimensional
zero-sum hyperplane `V = ker (x₀ + x₁ + x₂)` in `PiLp ∞ (fun _ : Fin 3 ↦ ℝ)` has exact projection
constant `projectionConstant ℝ V = ENNReal.ofReal (4 / 3)`, demonstrating both `1 < λ(V)` and exact
saturation of the `< 4 / 3` threshold in `SmallProjectionPiLpTopBMConjecture`. -/
theorem projectionConstant_zeroSumHyperplanePiLpTop :
    projectionConstant ℝ zeroSumHyperplanePiLpTop = ENNReal.ofReal (4 / 3) ∧
      1 < projectionConstant ℝ zeroSumHyperplanePiLpTop ∧
      ¬ projectionConstant ℝ zeroSumHyperplanePiLpTop < ENNReal.ofReal (4 / 3) := by
  have hrel : zeroSumHyperplanePiLpTop.relativeProjectionConstant = ENNReal.ofReal (4 / 3) :=
    le_antisymm relativeProjectionConstant_zeroSumHyperplanePiLpTop_le
      le_relativeProjectionConstant_zeroSumHyperplanePiLpTop
  rw [zeroSumHyperplanePiLpTop.projectionConstant_eq_relativeProjectionConstant_piLp_top, hrel]
  refine ⟨rfl, ENNReal.one_lt_ofReal.2 (by norm_num), lt_irrefl _⟩

end NormedSpace

end Witnesses
