module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import PaperLib.Analysis.InnerProductSpace.RiccatiSubspace
public import PaperLib.Analysis.Spectral.HolomorphicProjection
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Singular Cut-Cell Block Matrices: Subspaces, Block Norms, and Asymptotic Scaling

Foundational definitions and asymptotic block-scaling estimates for parameterized
$(m + n) \times (m + n)$ complex block matrices of the form
\[
  A_\alpha =
  \begin{pmatrix}
    -\alpha^{-p} \Gamma + R_\alpha & B_\alpha \\
    C_\alpha & Q_\alpha
  \end{pmatrix},
  \qquad p > 0.
\]

## Main declarations

* `Matrix.cutCellSubspace`, `Matrix.cutCellSubspace_def`, `Matrix.mem_cutCellSubspace_iff`,
  `Matrix.cutCellSubspace_eq_span`, `Matrix.finrank_cutCellSubspace`,
  `Matrix.starProjection_cutCellSubspace_eq`: the canonical cut-cell coordinate subspace
  $\mathbb{C}^m \oplus \{0\}$ in $\mathbb{C}^{m + n}$ and its orthogonal projection.
* `Matrix.cutCellSubspacePerm`, `Matrix.cutCellSubspacePerm_def`,
  `Matrix.mem_cutCellSubspacePerm_iff`, `Matrix.cutCellSubspacePerm_eq_span`,
  `Matrix.finrank_cutCellSubspacePerm`, `Matrix.starProjection_cutCellSubspacePerm_eq`:
  reindexed cut-cell subspaces along any coordinate equivalence `(Fin m ⊕ Fin n) ≃ ι`.
* `Matrix.l2_opNorm_toBlocks₁₁_le`, `Matrix.l2_opNorm_toBlocks₁₂_le`,
  `Matrix.l2_opNorm_toBlocks₂₁_le`, `Matrix.l2_opNorm_toBlocks₂₂_le`,
  `Matrix.l2_opNorm_fromBlocks_le`: `ℓ²` operator-norm bounds for `2 × 2` block matrices.
* `Matrix.SingularBlockFamily`, `Matrix.SingularBlockFamily.matrix`,
  `Matrix.SingularBlockFamily.matrix_def`, `Matrix.SingularBlockFamily.IsAsymptoticCutCell`,
  `Matrix.SingularBlockFamily.IsAsymptoticCutCell.of_entrywise`: parameterized singular
  cut-cell block-matrix families and entrywise/norm asymptotic cut-cell assumptions.

## References

* Justo E. Karell, *Spectral Analysis and Redistribution Thresholds for Cut-Cell Finite-Volume
  Methods*, arXiv:2607.28808 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter Metric Polynomial Set Topology
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Cut-cell coordinate subspaces and permutation transfer -/

namespace Matrix

section CutCellSubspace

private lemma toEuclideanCLM_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) (k : ι) :
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A x).ofLp k = ∑ j, A k j * x.ofLp j := by
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_apply]
  rfl

private def cutCellProjMat (m n : ℕ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (0 : Matrix (Fin m) (Fin n) ℂ)
    0 (0 : Matrix (Fin n) (Fin n) ℂ)

/-- The canonical cut-cell coordinate subspace `ℂ^m ⊕ {0}` in `EuclideanSpace ℂ (Fin m ⊕ Fin n)`,
defined as the range of the orthogonal block projector `diag(I_m, 0)`. -/
def cutCellSubspace (m n : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin m ⊕ Fin n)) :=
  LinearMap.range (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ)
    (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (0 : Matrix (Fin m) (Fin n) ℂ)
      0 0)).toLinearMap

/-- Definitional expansion of `Matrix.cutCellSubspace`. -/
theorem cutCellSubspace_def (m n : ℕ) :
    cutCellSubspace m n =
      LinearMap.range (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ)
        (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (0 : Matrix (Fin m) (Fin n) ℂ)
          0 0)).toLinearMap :=
  rfl

private lemma toEuclideanCLM_cutCellProjMat_apply (m n : ℕ)
    (x : EuclideanSpace ℂ (Fin m ⊕ Fin n)) :
    (∀ i : Fin m,
      Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (cutCellProjMat m n) x (Sum.inl i) =
        x (Sum.inl i)) ∧
    (∀ j : Fin n,
      Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (cutCellProjMat m n) x (Sum.inr j) =
        0) := by
  constructor
  · intro i
    rw [toEuclideanCLM_apply_eq, Fintype.sum_sum_type]
    simp [cutCellProjMat, Matrix.one_apply]
  · intro j
    rw [toEuclideanCLM_apply_eq, Fintype.sum_sum_type]
    simp [cutCellProjMat]

/-- A vector in `EuclideanSpace ℂ (Fin m ⊕ Fin n)` lies in `Matrix.cutCellSubspace m n` if and
only if all of its regular coordinates `Sum.inr j` vanish. -/
@[simp, grind =]
theorem mem_cutCellSubspace_iff (m n : ℕ) (x : EuclideanSpace ℂ (Fin m ⊕ Fin n)) :
    x ∈ cutCellSubspace m n ↔ ∀ j : Fin n, x (Sum.inr j) = 0 := by
  rw [cutCellSubspace_def]
  change x ∈ LinearMap.range
    (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (cutCellProjMat m n)).toLinearMap ↔ _
  constructor
  · rintro ⟨y, rfl⟩ j
    exact (toEuclideanCLM_cutCellProjMat_apply m n y).2 j
  · intro hx
    refine ⟨x, PiLp.ext ?_⟩
    rintro (i | j)
    · exact (toEuclideanCLM_cutCellProjMat_apply m n x).1 i
    · exact (toEuclideanCLM_cutCellProjMat_apply m n x).2 j |>.trans (hx j).symm

/-- `Matrix.cutCellSubspace m n` is spanned by the standard basis vectors `e_{inl i}`
(`i : Fin m`). -/
theorem cutCellSubspace_eq_span (m n : ℕ) :
    cutCellSubspace m n =
      Submodule.span ℂ (Set.range fun i : Fin m ↦ EuclideanSpace.single (Sum.inl i) (1 : ℂ)) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [mem_cutCellSubspace_iff] at hx
    have hdecomp : x = ∑ i : Fin m, x (Sum.inl i) • EuclideanSpace.single (Sum.inl i) (1 : ℂ) := by
      refine PiLp.ext ?_
      rintro (i₀ | j₀)
      · simp [Pi.single_apply]
      · simp [hx j₀]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_cutCellSubspace_iff]
    intro j
    simp

/-- The complex dimension of `Matrix.cutCellSubspace m n` is `m`. -/
@[simp]
theorem finrank_cutCellSubspace (m n : ℕ) :
    Module.finrank ℂ (cutCellSubspace m n) = m := by
  rw [cutCellSubspace_eq_span]
  have horth : Orthonormal ℂ
      (fun i : Fin m ↦ EuclideanSpace.single (Sum.inl i : Fin m ⊕ Fin n) (1 : ℂ)) := by
    rw [orthonormal_iff_ite]
    intro i₁ i₂
    by_cases h : i₁ = i₂
    · subst h; simp
    · simp [EuclideanSpace.inner_single_left, h]
  rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]

/-- The orthogonal projection onto `Matrix.cutCellSubspace m n` is the continuous linear map of the
block matrix `diag(I_m, 0)`. -/
theorem starProjection_cutCellSubspace_eq (m n : ℕ) :
    (cutCellSubspace m n).starProjection =
      Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ)
        (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (0 : Matrix (Fin m) (Fin n) ℂ) 0 0) := by
  let P := Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (cutCellProjMat m n)
  change (cutCellSubspace m n).starProjection = P
  refine ContinuousLinearMap.ext fun x ↦ ?_
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := cutCellSubspace m n)
    ((mem_cutCellSubspace_iff m n (P x)).mpr (toEuclideanCLM_cutCellProjMat_apply m n x).2)
    fun w hw ↦ ?_
  rw [mem_cutCellSubspace_iff] at hw
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  have h1 : ∀ i : Fin m, inner ℂ ((x - P x) (Sum.inl i)) (w (Sum.inl i)) = 0 := fun i ↦ by
    have hi : (P x) (Sum.inl i) = x (Sum.inl i) :=
      (toEuclideanCLM_cutCellProjMat_apply m n x).1 i
    simp [PiLp.sub_apply, hi]
  have h2 : ∀ j : Fin n, inner ℂ ((x - P x) (Sum.inr j)) (w (Sum.inr j)) = 0 := fun j ↦ by
    simp [hw j]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_congr rfl fun j _ ↦ h2 j]
  simp

/-- The reordered cut-cell coordinate subspace in `EuclideanSpace ℂ ι` along an equivalence
`e : (Fin m ⊕ Fin n) ≃ ι`. -/
def cutCellSubspacePerm (m n : ℕ) {ι : Type*} [Fintype ι]
    (e : (Fin m ⊕ Fin n) ≃ ι) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  (cutCellSubspace m n).map (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearIsometry.toLinearMap

/-- Definitional expansion of `Matrix.cutCellSubspacePerm`. -/
theorem cutCellSubspacePerm_def (m n : ℕ) {ι : Type*} [Fintype ι]
    (e : (Fin m ⊕ Fin n) ≃ ι) :
    cutCellSubspacePerm m n e =
      (cutCellSubspace m n).map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearIsometry.toLinearMap :=
  rfl

/-- A vector in `EuclideanSpace ℂ ι` lies in `Matrix.cutCellSubspacePerm m n e` if and only if
its coordinates at all regular indices `e (Sum.inr j)` vanish. -/
@[simp, grind =]
theorem mem_cutCellSubspacePerm_iff (m n : ℕ) {ι : Type*} [Fintype ι]
    (e : (Fin m ⊕ Fin n) ≃ ι) (x : EuclideanSpace ℂ ι) :
    x ∈ cutCellSubspacePerm m n e ↔ ∀ j : Fin n, x (e (Sum.inr j)) = 0 := by
  let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  rw [cutCellSubspacePerm_def, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    rw [mem_cutCellSubspace_iff] at hy
    simpa [Φ] using hy j
  · intro hx
    refine ⟨Φ.symm x, (mem_cutCellSubspace_iff m n (Φ.symm x)).mpr fun j ↦ ?_,
      Φ.apply_symm_apply x⟩
    simpa [Φ] using hx j

/-- `Matrix.cutCellSubspacePerm m n e` is spanned by the reordered cut-cell basis vectors
`e_{e (inl i)}` (`i : Fin m`). -/
theorem cutCellSubspacePerm_eq_span (m n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : (Fin m ⊕ Fin n) ≃ ι) :
    cutCellSubspacePerm m n e =
      Submodule.span ℂ
        (Set.range fun i : Fin m ↦ EuclideanSpace.single (e (Sum.inl i)) (1 : ℂ)) := by
  let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  rw [cutCellSubspacePerm_def, cutCellSubspace_eq_span, Submodule.map_span, ← Set.range_comp]
  congr 1
  ext y
  simp only [Set.mem_range, Function.comp_apply, LinearIsometry.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, PiLp.ext fun k ↦ ?_⟩
  · simp
  · simp

/-- The complex dimension of `Matrix.cutCellSubspacePerm m n e` is `m`. -/
@[simp]
theorem finrank_cutCellSubspacePerm (m n : ℕ) {ι : Type*} [Fintype ι]
    (e : (Fin m ⊕ Fin n) ≃ ι) :
    Module.finrank ℂ (cutCellSubspacePerm m n e) = m := by
  rw [cutCellSubspacePerm_def]
  have hmap : (cutCellSubspace m n).map
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearIsometry.toLinearMap =
      (cutCellSubspace m n).map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearEquiv.toLinearMap := rfl
  rw [hmap, LinearEquiv.finrank_map_eq
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearEquiv, finrank_cutCellSubspace]

/-- Conjugation formula for `Matrix.toEuclideanCLM` under reindexing `e : ι ≃ κ`. -/
lemma toEuclideanCLM_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℂ) (e : ι ≃ κ) :
    Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (M.reindex e e) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearIsometry.toContinuousLinearMap ∘L
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M ∘L
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          e).symm.toLinearIsometry.toContinuousLinearMap := by
  ext x k
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, toEuclideanCLM_apply_eq, Matrix.reindex_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  simpa [Matrix.submatrix_apply] using
    Equiv.sum_comp e.symm fun j ↦ M (e.symm k) j * x.ofLp (e j)

private lemma adjoint_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (Φ : E ≃ₗᵢ[ℂ] F) :
    ContinuousLinearMap.adjoint Φ.toLinearIsometry.toContinuousLinearMap =
      Φ.symm.toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  refine ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simpa using Φ.inner_map_map x (Φ.symm y)

/-- The orthogonal projection onto `Matrix.cutCellSubspacePerm m n e` is the continuous linear map
of the reordered block projector `(fromBlocks 1 0 0 0).reindex e e`. -/
theorem starProjection_cutCellSubspacePerm_eq (m n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : (Fin m ⊕ Fin n) ≃ ι) :
    (cutCellSubspacePerm m n e).starProjection =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        ((Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (0 : Matrix (Fin m) (Fin n) ℂ)
          0 0).reindex e e) := by
  let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  rw [cutCellSubspacePerm_def, Submodule.starProjection_map_linearIsometry Φ.toLinearIsometry,
    starProjection_cutCellSubspace_eq, toEuclideanCLM_reindex, adjoint_linearIsometryEquiv Φ]

end CutCellSubspace

/-! ### 2. Block-matrix operator norm estimates -/

section BlockNorms

private def inlCLM (m n : ℕ) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m ⊕ Fin n) :=
  (LinearIsometry.piLpExtendByZero 2 ℂ ℂ ⟨Sum.inl, Sum.inl_injective⟩).toContinuousLinearMap

private def inrCLM (m n : ℕ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m ⊕ Fin n) :=
  (LinearIsometry.piLpExtendByZero 2 ℂ ℂ ⟨Sum.inr, Sum.inr_injective⟩).toContinuousLinearMap

private def fstCLM (m n : ℕ) :
    EuclideanSpace ℂ (Fin m ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x (Sum.inl i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private def sndCLM (m n : ℕ) :
    EuclideanSpace ℂ (Fin m ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ x (Sum.inr j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma norm_inlCLM_le (m n : ℕ) : ‖inlCLM m n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact (LinearIsometry.piLpExtendByZero 2 ℂ ℂ ⟨Sum.inl, Sum.inl_injective⟩).norm_map x |>.le

private lemma norm_inrCLM_le (m n : ℕ) : ‖inrCLM m n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact (LinearIsometry.piLpExtendByZero 2 ℂ ℂ ⟨Sum.inr, Sum.inr_injective⟩).norm_map x |>.le

private lemma norm_fstCLM_le (m n : ℕ) : ‖fstCLM m n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, fstCLM,
      LinearMap.coe_toContinuousLinearMap']
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma norm_sndCLM_le (m n : ℕ) : ‖sndCLM m n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, sndCLM,
      LinearMap.coe_toContinuousLinearMap']
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma inlCLM_apply_inl (m n : ℕ) (u : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    (inlCLM m n u).ofLp (Sum.inl i) = u.ofLp i :=
  LinearIsometry.piLpExtendByZero_apply_apply ⟨Sum.inl, Sum.inl_injective⟩ u i

private lemma inlCLM_apply_inr (m n : ℕ) (u : EuclideanSpace ℂ (Fin m)) (j : Fin n) :
    (inlCLM m n u).ofLp (Sum.inr j) = 0 :=
  LinearIsometry.piLpExtendByZero_apply_eq_zero (by simp) u

private lemma inrCLM_apply_inl (m n : ℕ) (v : EuclideanSpace ℂ (Fin n)) (i : Fin m) :
    (inrCLM m n v).ofLp (Sum.inl i) = 0 :=
  LinearIsometry.piLpExtendByZero_apply_eq_zero (by simp) v

private lemma inrCLM_apply_inr (m n : ℕ) (v : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (inrCLM m n v).ofLp (Sum.inr j) = v.ofLp j :=
  LinearIsometry.piLpExtendByZero_apply_apply ⟨Sum.inr, Sum.inr_injective⟩ v j

private lemma l2_opNorm_rect_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖A‖ = ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ :=
  Matrix.l2_opNorm_def A

private lemma rect_clm_apply_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin n)) (i : Fin m) :
    ((Matrix.toEuclideanLin A).toContinuousLinearMap u).ofLp i = ∑ j, A i j * u.ofLp j :=
  rfl

private lemma norm_clm_comp_comp_le {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : G →L[ℂ] H) (B : F →L[ℂ] G) (C : E →L[ℂ] F) (hA : ‖A‖ ≤ 1) (hC : ‖C‖ ≤ 1) :
    ‖A ∘L B ∘L C‖ ≤ ‖B‖ := by
  calc ‖A ∘L B ∘L C‖ ≤ ‖A‖ * ‖B ∘L C‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖B‖ * ‖C‖) :=
        mul_le_mul hA (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖B‖ * 1) := by gcongr
    _ = ‖B‖ := by ring

private lemma toBlocks_clm_eq {m n : ℕ} (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) :
    (Matrix.toEuclideanLin M.toBlocks₁₁).toContinuousLinearMap =
        fstCLM m n ∘L Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) M ∘L inlCLM m n ∧
      (Matrix.toEuclideanLin M.toBlocks₁₂).toContinuousLinearMap =
        fstCLM m n ∘L Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) M ∘L inrCLM m n ∧
      (Matrix.toEuclideanLin M.toBlocks₂₁).toContinuousLinearMap =
        sndCLM m n ∘L Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) M ∘L inlCLM m n ∧
      (Matrix.toEuclideanLin M.toBlocks₂₂).toContinuousLinearMap =
        sndCLM m n ∘L Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) M ∘L inrCLM m n := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext u k
  · change ((Matrix.toEuclideanLin M.toBlocks₁₁).toContinuousLinearMap u).ofLp k =
      ((Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) M) (inlCLM m n u)).ofLp (Sum.inl k)
    rw [rect_clm_apply_eq, toEuclideanCLM_apply_eq, Fintype.sum_sum_type]
    simp only [inlCLM_apply_inl, inlCLM_apply_inr, mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  · change ((Matrix.toEuclideanLin M.toBlocks₁₂).toContinuousLinearMap u).ofLp k =
      ((Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) M) (inrCLM m n u)).ofLp (Sum.inl k)
    rw [rect_clm_apply_eq, toEuclideanCLM_apply_eq, Fintype.sum_sum_type]
    simp only [inrCLM_apply_inl, inrCLM_apply_inr, mul_zero, Finset.sum_const_zero, zero_add]
    rfl
  · change ((Matrix.toEuclideanLin M.toBlocks₂₁).toContinuousLinearMap u).ofLp k =
      ((Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) M) (inlCLM m n u)).ofLp (Sum.inr k)
    rw [rect_clm_apply_eq, toEuclideanCLM_apply_eq, Fintype.sum_sum_type]
    simp only [inlCLM_apply_inl, inlCLM_apply_inr, mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  · change ((Matrix.toEuclideanLin M.toBlocks₂₂).toContinuousLinearMap u).ofLp k =
      ((Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) M) (inrCLM m n u)).ofLp (Sum.inr k)
    rw [rect_clm_apply_eq, toEuclideanCLM_apply_eq, Fintype.sum_sum_type]
    simp only [inrCLM_apply_inl, inrCLM_apply_inr, mul_zero, Finset.sum_const_zero, zero_add]
    rfl

/-- The `ℓ²` operator norm of the `(1, 1)` block of a block matrix is at most the `ℓ²` operator
norm of the full matrix. -/
theorem l2_opNorm_toBlocks₁₁_le {m n : ℕ} (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) :
    ‖M.toBlocks₁₁‖ ≤ ‖M‖ := by
  rw [l2_opNorm_rect_eq, (toBlocks_clm_eq M).1, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact norm_clm_comp_comp_le _ _ _ (norm_fstCLM_le m n) (norm_inlCLM_le m n)

/-- The `ℓ²` operator norm of the `(1, 2)` block of a block matrix is at most the `ℓ²` operator
norm of the full matrix. -/
theorem l2_opNorm_toBlocks₁₂_le {m n : ℕ} (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) :
    ‖M.toBlocks₁₂‖ ≤ ‖M‖ := by
  rw [l2_opNorm_rect_eq, (toBlocks_clm_eq M).2.1, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact norm_clm_comp_comp_le _ _ _ (norm_fstCLM_le m n) (norm_inrCLM_le m n)

/-- The `ℓ²` operator norm of the `(2, 1)` block of a block matrix is at most the `ℓ²` operator
norm of the full matrix. -/
theorem l2_opNorm_toBlocks₂₁_le {m n : ℕ} (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) :
    ‖M.toBlocks₂₁‖ ≤ ‖M‖ := by
  rw [l2_opNorm_rect_eq, (toBlocks_clm_eq M).2.2.1, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact norm_clm_comp_comp_le _ _ _ (norm_sndCLM_le m n) (norm_inlCLM_le m n)

/-- The `ℓ²` operator norm of the `(2, 2)` block of a block matrix is at most the `ℓ²` operator
norm of the full matrix. -/
theorem l2_opNorm_toBlocks₂₂_le {m n : ℕ} (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) :
    ‖M.toBlocks₂₂‖ ≤ ‖M‖ := by
  rw [l2_opNorm_rect_eq, (toBlocks_clm_eq M).2.2.2, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact norm_clm_comp_comp_le _ _ _ (norm_sndCLM_le m n) (norm_inrCLM_le m n)

/-- The `ℓ²` operator norm of a `2 × 2` block matrix is at most the sum of the `ℓ²` operator
norms of its four blocks. -/
theorem l2_opNorm_fromBlocks_le {m n : ℕ}
    (M₁₁ : Matrix (Fin m) (Fin m) ℂ) (M₁₂ : Matrix (Fin m) (Fin n) ℂ)
    (M₂₁ : Matrix (Fin n) (Fin m) ℂ) (M₂₂ : Matrix (Fin n) (Fin n) ℂ) :
    ‖Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂‖ ≤ ‖M₁₁‖ + ‖M₁₂‖ + ‖M₂₁‖ + ‖M₂₂‖ := by
  let T₁₁ := (Matrix.toEuclideanLin M₁₁).toContinuousLinearMap
  let T₁₂ := (Matrix.toEuclideanLin M₁₂).toContinuousLinearMap
  let T₂₁ := (Matrix.toEuclideanLin M₂₁).toContinuousLinearMap
  let T₂₂ := (Matrix.toEuclideanLin M₂₂).toContinuousLinearMap
  have hclm : Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ)
      (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) =
      inlCLM m n ∘L T₁₁ ∘L fstCLM m n + inlCLM m n ∘L T₁₂ ∘L sndCLM m n +
        inrCLM m n ∘L T₂₁ ∘L fstCLM m n + inrCLM m n ∘L T₂₂ ∘L sndCLM m n := by
    ext x (i | j)
    · change (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ)
          (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) x).ofLp (Sum.inl i) =
        (inlCLM m n (T₁₁ (fstCLM m n x))).ofLp (Sum.inl i) +
          (inlCLM m n (T₁₂ (sndCLM m n x))).ofLp (Sum.inl i) +
          (inrCLM m n (T₂₁ (fstCLM m n x))).ofLp (Sum.inl i) +
          (inrCLM m n (T₂₂ (sndCLM m n x))).ofLp (Sum.inl i)
      rw [toEuclideanCLM_apply_eq, Fintype.sum_sum_type, inlCLM_apply_inl, inlCLM_apply_inl,
        inrCLM_apply_inl, inrCLM_apply_inl, add_zero, add_zero, rect_clm_apply_eq,
        rect_clm_apply_eq]
      rfl
    · change (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ)
          (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) x).ofLp (Sum.inr j) =
        (inlCLM m n (T₁₁ (fstCLM m n x))).ofLp (Sum.inr j) +
          (inlCLM m n (T₁₂ (sndCLM m n x))).ofLp (Sum.inr j) +
          (inrCLM m n (T₂₁ (fstCLM m n x))).ofLp (Sum.inr j) +
          (inrCLM m n (T₂₂ (sndCLM m n x))).ofLp (Sum.inr j)
      rw [toEuclideanCLM_apply_eq, Fintype.sum_sum_type, inlCLM_apply_inr, inlCLM_apply_inr,
        inrCLM_apply_inr, inrCLM_apply_inr, zero_add, zero_add, rect_clm_apply_eq,
        rect_clm_apply_eq]
      rfl
  rw [← Matrix.l2_opNorm_toEuclideanCLM, hclm, l2_opNorm_rect_eq M₁₁, l2_opNorm_rect_eq M₁₂,
    l2_opNorm_rect_eq M₂₁, l2_opNorm_rect_eq M₂₂]
  have h1 := norm_clm_comp_comp_le (inlCLM m n) T₁₁ (fstCLM m n)
    (norm_inlCLM_le m n) (norm_fstCLM_le m n)
  have h2 := norm_clm_comp_comp_le (inlCLM m n) T₁₂ (sndCLM m n)
    (norm_inlCLM_le m n) (norm_sndCLM_le m n)
  have h3 := norm_clm_comp_comp_le (inrCLM m n) T₂₁ (fstCLM m n)
    (norm_inrCLM_le m n) (norm_fstCLM_le m n)
  have h4 := norm_clm_comp_comp_le (inrCLM m n) T₂₂ (sndCLM m n)
    (norm_inrCLM_le m n) (norm_sndCLM_le m n)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)

private lemma l2_opNorm_le_of_entry_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hentry : ∀ i j, ‖A i j‖ ≤ ε) :
    ‖A‖ ≤ Real.sqrt m * ε * Real.sqrt n := by
  rw [l2_opNorm_rect_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  simpa using Matrix.norm_toEuclideanLin_le_of_entry_le hentry x

end BlockNorms

/-! ### 3. Singular cut-cell block-matrix families -/

section SingularBlockFamily

/-- A parameterized $(m + n) \times (m + n)$ complex block-matrix family
\[
  A_\alpha =
  \begin{pmatrix}
    -\alpha^{-p} \Gamma + R_\alpha & B_\alpha \\
    C_\alpha & Q_\alpha
  \end{pmatrix},
\]
modeling a finite-volume or spatial discretization with $m$ cut cells scaling like $\alpha^{-p}$
and $n$ regular cells. -/
@[ext]
structure SingularBlockFamily (m n : ℕ) (p : ℝ) where
  /-- Leading cut-cell coefficient matrix $\Gamma \in \mathbb{C}^{m \times m}$. -/
  Gamma : Matrix (Fin m) (Fin m) ℂ
  /-- Lower-order cut-cell remainder block $R_\alpha \in \mathbb{C}^{m \times m}$. -/
  R : ℝ → Matrix (Fin m) (Fin m) ℂ
  /-- Cut-to-regular coupling block $B_\alpha \in \mathbb{C}^{m \times n}$. -/
  B : ℝ → Matrix (Fin m) (Fin n) ℂ
  /-- Regular-to-cut coupling block $C_\alpha \in \mathbb{C}^{n \times m}$. -/
  C : ℝ → Matrix (Fin n) (Fin m) ℂ
  /-- Regular-cell block $Q_\alpha \in \mathbb{C}^{n \times n}$. -/
  Q : ℝ → Matrix (Fin n) (Fin n) ℂ

namespace SingularBlockFamily

variable {m n : ℕ} {p : ℝ}

/-- The $(m + n) \times (m + n)$ block matrix `A_α` associated with a `SingularBlockFamily` at
parameter `α : ℝ`. -/
def matrix (S : SingularBlockFamily m n p) (α : ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (-((α ^ (-p) : ℝ) : ℂ) • S.Gamma + S.R α) (S.B α) (S.C α) (S.Q α)

/-- Definitional expansion of `Matrix.SingularBlockFamily.matrix`. -/
theorem matrix_def (S : SingularBlockFamily m n p) (α : ℝ) :
    S.matrix α =
      Matrix.fromBlocks (-((α ^ (-p) : ℝ) : ℂ) • S.Gamma + S.R α) (S.B α) (S.C α) (S.Q α) :=
  rfl

@[simp]
theorem matrix_toBlocks₁₁ (S : SingularBlockFamily m n p) (α : ℝ) :
    (S.matrix α).toBlocks₁₁ = -((α ^ (-p) : ℝ) : ℂ) • S.Gamma + S.R α :=
  rfl

@[simp]
theorem matrix_toBlocks₁₂ (S : SingularBlockFamily m n p) (α : ℝ) :
    (S.matrix α).toBlocks₁₂ = S.B α :=
  rfl

@[simp]
theorem matrix_toBlocks₂₁ (S : SingularBlockFamily m n p) (α : ℝ) :
    (S.matrix α).toBlocks₂₁ = S.C α :=
  rfl

@[simp]
theorem matrix_toBlocks₂₂ (S : SingularBlockFamily m n p) (α : ℝ) :
    (S.matrix α).toBlocks₂₂ = S.Q α :=
  rfl

@[simp]
theorem matrix_apply_inl_inl (S : SingularBlockFamily m n p) (α : ℝ) (i j : Fin m) :
    S.matrix α (Sum.inl i) (Sum.inl j) = -((α ^ (-p) : ℝ) : ℂ) * S.Gamma i j + S.R α i j := by
  simp [matrix_def]

@[simp]
theorem matrix_apply_inl_inr (S : SingularBlockFamily m n p) (α : ℝ) (i : Fin m) (j : Fin n) :
    S.matrix α (Sum.inl i) (Sum.inr j) = S.B α i j :=
  rfl

@[simp]
theorem matrix_apply_inr_inl (S : SingularBlockFamily m n p) (α : ℝ) (i : Fin n) (j : Fin m) :
    S.matrix α (Sum.inr i) (Sum.inl j) = S.C α i j :=
  rfl

@[simp]
theorem matrix_apply_inr_inr (S : SingularBlockFamily m n p) (α : ℝ) (i j : Fin n) :
    S.matrix α (Sum.inr i) (Sum.inr j) = S.Q α i j :=
  rfl

/-- Asymptotic cut-cell block structure assumptions as $\alpha \to 0^+$:
$p > 0$, $\det(\Gamma) \ne 0$, $\|\alpha^p R_\alpha\| \to 0$, $\|B_\alpha\| = O(\alpha^{-p})$,
$\|C_\alpha\| = O(1)$, and $\|Q_\alpha\| = O(1)$. -/
structure IsAsymptoticCutCell (S : SingularBlockFamily m n p) : Prop where
  /-- Positive singular scaling exponent $p > 0$. -/
  p_pos : 0 < p
  /-- Invertibility of the leading cut-cell coefficient matrix $\Gamma$. -/
  det_ne_zero : S.Gamma.det ≠ 0
  /-- Sub-leading remainder decay $\|\alpha^p R_\alpha\| \to 0$ as $\alpha \to 0^+$. -/
  tendsto_R : Filter.Tendsto (fun α : ℝ ↦ ‖((α ^ p : ℝ) : ℂ) • S.R α‖) (𝓝[>] 0) (𝓝 0)
  /-- Cut-to-regular coupling growth $\|B_\alpha\| = O(\alpha^{-p})$ as $\alpha \to 0^+$. -/
  isBigO_B : (fun α : ℝ ↦ ‖S.B α‖) =O[𝓝[>] 0] (fun α ↦ α ^ (-p))
  /-- Regular-to-cut coupling bound $\|C_\alpha\| = O(1)$ as $\alpha \to 0^+$. -/
  isBigO_C : (fun α : ℝ ↦ ‖S.C α‖) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))
  /-- Regular block bound $\|Q_\alpha\| = O(1)$ as $\alpha \to 0^+$. -/
  isBigO_Q : (fun α : ℝ ↦ ‖S.Q α‖) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))

/-- Characterization of `IsAsymptoticCutCell` as a conjunction of its fields. -/
theorem isAsymptoticCutCell_iff (S : SingularBlockFamily m n p) :
    S.IsAsymptoticCutCell ↔
      0 < p ∧ S.Gamma.det ≠ 0 ∧
      Filter.Tendsto (fun α : ℝ ↦ ‖((α ^ p : ℝ) : ℂ) • S.R α‖) (𝓝[>] 0) (𝓝 0) ∧
      (fun α : ℝ ↦ ‖S.B α‖) =O[𝓝[>] 0] (fun α ↦ α ^ (-p)) ∧
      (fun α : ℝ ↦ ‖S.C α‖) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) ∧
      (fun α : ℝ ↦ ‖S.Q α‖) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
  ⟨fun h ↦ ⟨h.p_pos, h.det_ne_zero, h.tendsto_R, h.isBigO_B, h.isBigO_C, h.isBigO_Q⟩,
   fun ⟨hp, hdet, hR, hB, hC, hQ⟩ ↦ ⟨hp, hdet, hR, hB, hC, hQ⟩⟩

private lemma isBigO_norm_entrywise {r s : ℕ} (M : ℝ → Matrix (Fin r) (Fin s) ℂ) {g : ℝ → ℝ}
    (hM : ∀ i j, (fun α : ℝ ↦ M α i j) =O[𝓝[>] 0] g) :
    (fun α : ℝ ↦ ‖M α‖) =O[𝓝[>] 0] g := by
  have hM' : ∀ p : Fin r × Fin s,
      ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ α in 𝓝[>] 0, ‖M α p.1 p.2‖ ≤ c * ‖g α‖ := fun ⟨i, j⟩ ↦ by
    obtain ⟨c, hc⟩ := (hM i j).bound
    exact ⟨max c 0, le_max_right _ _, hc.mono fun α hα ↦
      hα.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  choose c hc0 hc using hM'
  let C : ℝ := Real.sqrt r * (∑ p : Fin r × Fin s, c p) * Real.sqrt s
  have hC0 : 0 ≤ C :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun p _ ↦ hc0 p))
      (Real.sqrt_nonneg _)
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  have hall : ∀ᶠ α in 𝓝[>] 0, ∀ p : Fin r × Fin s, ‖M α p.1 p.2‖ ≤ c p * ‖g α‖ :=
    Filter.eventually_all.mpr hc
  filter_upwards [hall] with α hα
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hentry : ∀ i j, ‖M α i j‖ ≤ (∑ p : Fin r × Fin s, c p) * ‖g α‖ := fun i j ↦
    (hα (i, j)).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun p _ ↦ hc0 p) (Finset.mem_univ (i, j))) (norm_nonneg _))
  exact (l2_opNorm_le_of_entry_le
    (mul_nonneg (Finset.sum_nonneg fun p _ ↦ hc0 p) (norm_nonneg _)) hentry).trans_eq
    (by simp [C]; ring)

/-- Entrywise constructor for `IsAsymptoticCutCell`: entrywise convergence
`((α ^ p : ℝ) : ℂ) * S.R α i j → 0` and entrywise `=O[𝓝[>] 0]` bounds on `S.B`, `S.C`, `S.Q`
imply the `ℓ²` operator-norm assumptions of `IsAsymptoticCutCell`. -/
theorem IsAsymptoticCutCell.of_entrywise (S : SingularBlockFamily m n p)
    (hp : 0 < p) (hdet : S.Gamma.det ≠ 0)
    (hR : ∀ i j, Filter.Tendsto (fun α : ℝ ↦ ((α ^ p : ℝ) : ℂ) * S.R α i j) (𝓝[>] 0) (𝓝 0))
    (hB : ∀ i j, (fun α : ℝ ↦ S.B α i j) =O[𝓝[>] 0] (fun α ↦ α ^ (-p)))
    (hC : ∀ i j, (fun α : ℝ ↦ S.C α i j) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)))
    (hQ : ∀ i j, (fun α : ℝ ↦ S.Q α i j) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) :
    S.IsAsymptoticCutCell := by
  refine ⟨hp, hdet, ?_, isBigO_norm_entrywise S.B hB, isBigO_norm_entrywise S.C hC,
    isBigO_norm_entrywise S.Q hQ⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · filter_upwards with α
    have hzero : ((α ^ p : ℝ) : ℂ) • S.R α = 0 := Subsingleton.elim _ _
    simpa [hzero] using hε
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hentry_ev : ∀ i j : Fin m,
      ∀ᶠ α in 𝓝[>] 0, ‖((α ^ p : ℝ) : ℂ) * S.R α i j‖ ≤ ε / (2 * m) := fun i j ↦
    (Metric.tendsto_nhds.mp (hR i j) (ε / (2 * m)) (by positivity)).mono fun α hα ↦
      (by simpa [dist_zero_right] using hα.le)
  filter_upwards [Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr (hentry_ev i)]
    with α hα
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hle := l2_opNorm_le_of_entry_le (A := ((α ^ p : ℝ) : ℂ) • S.R α)
    (ε := ε / (2 * m)) (by positivity) fun i j ↦ by simpa using hα i j
  have hsq : Real.sqrt m * (ε / (2 * m)) * Real.sqrt m = ε / 2 := by
    calc Real.sqrt m * (ε / (2 * m)) * Real.sqrt m
        = (Real.sqrt m * Real.sqrt m) * (ε / (2 * m)) := by ring
      _ = m * (ε / (2 * m)) := by rw [Real.mul_self_sqrt hm_pos.le]
      _ = ε / 2 := by field_simp [hm_pos.ne']
  linarith [hle.trans_eq hsq]

end SingularBlockFamily

end SingularBlockFamily

end Matrix
