/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.MatrixRiccati
public import PaperLib.Analysis.ODE.PeanoBaker.LinearSystem
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Rectangular Matrix Riccati Equations and Dual Radon Equivalence

Carathéodory and classical $C^1$ theory for the rectangular `n × m` matrix Riccati equation
`W'(x) + W(x) * P(x) * W(x) + W(x) * B(x) - A(x) * W(x) - Q(x) = 0` with `W(0) = W₀` over
`RCLike 𝕜` (`ℝ` or `ℂ`) via Radon's dual block linearization, together with equivalence bridges to
the canonical `ODE.IsMatrixRiccatiSolOnOver`, `ODE.IsMatrixRiccatiSolOn`, and
`ODE.IsRadonLinearSolOn` predicates from `PaperLib.Analysis.ODE.MatrixRiccati`.

## Main declarations

* `Matrix.radonBlockRight`, `Matrix.radonBlockRight_def`, `Matrix.radonBlockRight_apply`,
  `Matrix.radonBlockLeft`, `Matrix.radonBlockLeft_def`, `Matrix.radonBlockLeft_apply`,
  `Matrix.isBoundedIntegrableOn_radonBlockRight`, `Matrix.isBoundedIntegrableOn_radonBlockLeft`,
  `Matrix.continuousOn_radonBlockRight`, `Matrix.continuousOn_radonBlockLeft`.
* `Matrix.radonRightMat`, `Matrix.radonRightMat_def`, `Matrix.radonLeftMat`,
  `Matrix.radonLeftMat_def`, `Matrix.radonRightTop`, `Matrix.radonRightTop_def`,
  `Matrix.radonRightTop_zero`, `Matrix.radonRightBot`, `Matrix.radonRightBot_def`,
  `Matrix.radonRightBot_zero`, `Matrix.radonLeftFst`, `Matrix.radonLeftFst_def`,
  `Matrix.radonLeftFst_zero`, `Matrix.radonLeftSnd`, `Matrix.radonLeftSnd_def`,
  `Matrix.radonLeftSnd_zero`, `Matrix.fromRows_radonRightTop_radonRightBot`,
  `Matrix.fromCols_radonLeftFst_radonLeftSnd`.
* `Matrix.continuousOn_radonRightTop`, `Matrix.continuousOn_radonRightBot`,
  `Matrix.continuousOn_radonLeftFst`, `Matrix.continuousOn_radonLeftSnd`,
  `Matrix.absolutelyContinuousOnInterval_radonRightTop`,
  `Matrix.absolutelyContinuousOnInterval_radonRightBot`,
  `Matrix.absolutelyContinuousOnInterval_radonLeftFst`,
  `Matrix.absolutelyContinuousOnInterval_radonLeftSnd`,
  `Matrix.ae_hasDerivAt_radonRightTop`, `Matrix.ae_hasDerivAt_radonRightBot`,
  `Matrix.ae_hasDerivAt_radonLeftFst`, `Matrix.ae_hasDerivAt_radonLeftSnd`,
  `Matrix.hasDerivWithinAt_radonRightTop_of_continuousOn`,
  `Matrix.hasDerivWithinAt_radonRightBot_of_continuousOn`,
  `Matrix.hasDerivWithinAt_radonLeftFst_of_continuousOn`,
  `Matrix.hasDerivWithinAt_radonLeftSnd_of_continuousOn`.
* `Matrix.IsMatrixRiccatiSolOn`, `Matrix.isMatrixRiccatiSolOn_def`,
  `Matrix.isMatrixRiccatiSolOn_iff`, `Matrix.isMatrixRiccatiSolOn_iff_eq_add_intervalIntegral`,
  `Matrix.IsClassicalMatrixRiccatiSolOn`, `Matrix.isClassicalMatrixRiccatiSolOn_def`,
  `Matrix.isClassicalMatrixRiccatiSolOn_iff`,
  `Matrix.IsClassicalMatrixRiccatiSolOn.continuousOn`,
  `Matrix.IsClassicalMatrixRiccatiSolOn.isMatrixRiccatiSolOn`,
  `Matrix.IsMatrixRiccatiSolOn.isClassicalMatrixRiccatiSolOn_of_continuousOn`,
  `Matrix.isMatrixRiccatiSolOn_zero_iff_ae_zero`, `Matrix.isMatrixRiccatiSolOn_zero_iff_eqOn_zero`.
* `Matrix.radon_compatibility`, `Matrix.det_radonLeftSnd_eq`,
  `Matrix.isUnit_radonLeftSnd_iff_isUnit_radonRightBot`, `Matrix.radonRight_eq_radonLeft`,
  `Matrix.exists_pos_isUnit_radonRightBot`, `Matrix.locallyLipschitzOn_isUnit_inv`,
  `Matrix.hasDerivAt_matrix_inv_of_hasDerivAt`, `Matrix.isMatrixRiccatiSolOn_radonQuotient`,
  `Matrix.isClassicalMatrixRiccatiSolOn_radonQuotient`,
  `Matrix.eqOn_radonQuotient_of_isMatrixRiccatiSolOn`,
  `Matrix.exists_isMatrixRiccatiSolOn_iff_forall_isUnit`.
* **Canonical `ODE` unification bridges**: `Matrix.isClassicalMatrixRiccatiSolOn_iff_odeOver`,
  `Matrix.isClassicalMatrixRiccatiSolOn_iff_ode`,
  `Matrix.isMatrixRiccatiSolOn_iff_odeOver_of_continuousOn`,
  `Matrix.isMatrixRiccatiSolOn_iff_ode_of_continuousOn`,
  `Matrix.isRadonLinearSolOn_radonRight_of_continuousOn`.

## References

* Yimin Yan, *The General Solutions of Linear ODE and Riccati Equation*, arXiv:1006.4804 (2011)
  (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory Set
open scoped Interval Matrix Matrix.Norms.Operator Nat NNReal Topology

noncomputable section

namespace Matrix

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### Private matrix calculus and block-projection helpers -/

section Helpers

private def rectMulLM (l p q 𝕜 : Type*) [Fintype p] [RCLike 𝕜] :
    Matrix l p 𝕜 →ₗ[ℝ] Matrix p q 𝕜 →ₗ[ℝ] Matrix l q 𝕜 where
  toFun M :=
    { toFun := fun N ↦ M * N
      map_add' := fun X Y ↦ Matrix.mul_add M X Y
      map_smul' := fun c X ↦ Matrix.mul_smul M c X }
  map_add' M₁ M₂ := LinearMap.ext fun N ↦ Matrix.add_mul M₁ M₂ N
  map_smul' c M := LinearMap.ext fun N ↦ Matrix.smul_mul c M N

private def rectMulCLM (l p q 𝕜 : Type*) [Fintype l] [Fintype p] [Fintype q] [RCLike 𝕜] :
    Matrix l p 𝕜 →L[ℝ] Matrix p q 𝕜 →L[ℝ] Matrix l q 𝕜 :=
  LinearMap.mkContinuous₂ (rectMulLM l p q 𝕜) 1 fun M N ↦ by
    simpa only [rectMulLM, LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      Matrix.linfty_opNorm_mul M N

@[simp]
private lemma rectMulCLM_apply {l p q 𝕜 : Type*} [Fintype l] [Fintype p] [Fintype q] [RCLike 𝕜]
    (M : Matrix l p 𝕜) (N : Matrix p q 𝕜) : rectMulCLM l p q 𝕜 M N = M * N := rfl

private lemma lipschitzWith_one_of_norm_le {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} (hsub : ∀ x y, f x - f y = f (x - y))
    (hnorm : ∀ x, ‖f x‖ ≤ ‖x‖) : LipschitzWith 1 f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [dist_eq_norm, hsub] using hnorm (x - y)

private lemma ac_matrix_mul {l p q 𝕜 : Type*} [Fintype l] [Fintype p] [Fintype q] [RCLike 𝕜]
    {f : ℝ → Matrix l p 𝕜} {g : ℝ → Matrix p q 𝕜} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ f t * g t) a b :=
  (hf.prodMk hg).comp_of_contDiffAt
    fun _ _ ↦ (rectMulCLM l p q 𝕜).isBoundedBilinearMap.contDiff.contDiffAt

private lemma continuousOn_matrix_mul {l p q 𝕜 : Type*} [Fintype l] [Fintype p] [Fintype q]
    [RCLike 𝕜] {f : ℝ → Matrix l p 𝕜} {g : ℝ → Matrix p q 𝕜} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun t ↦ f t * g t) s :=
  ((rectMulCLM l p q 𝕜).continuous.comp_continuousOn hf).clm_apply hg

private lemma hasDerivAt_matrix_mul {l p q 𝕜 : Type*} [Fintype l] [Fintype p] [Fintype q]
    [RCLike 𝕜] {f : ℝ → Matrix l p 𝕜} {g : ℝ → Matrix p q 𝕜}
    {f' : Matrix l p 𝕜} {g' : Matrix p q 𝕜} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t :=
  (((rectMulCLM l p q 𝕜).hasFDerivAt.comp_hasDerivAt t hf).clm_apply hg).congr_deriv (by simp)

private lemma hasDerivWithinAt_matrix_mul {l p q 𝕜 : Type*} [Fintype l] [Fintype p] [Fintype q]
    [RCLike 𝕜] {f : ℝ → Matrix l p 𝕜} {g : ℝ → Matrix p q 𝕜}
    {f' : Matrix l p 𝕜} {g' : Matrix p q 𝕜} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun r ↦ f r * g r) (f' * g t + f t * g') s t :=
  (((rectMulCLM l p q 𝕜).hasFDerivAt.comp_hasDerivWithinAt t hf).clm_apply hg).congr_deriv
    (by simp)

private lemma isBoundedIntegrableOn_matrix_mul {l p q 𝕜 : Type*} [Fintype l] [Fintype p]
    [Fintype q] [RCLike 𝕜] {f : ℝ → Matrix l p 𝕜} {g : ℝ → Matrix p q 𝕜} {a b : ℝ}
    (hf : PeanoBaker.IsBoundedIntegrableOn f a b) (hg : PeanoBaker.IsBoundedIntegrableOn g a b) :
    PeanoBaker.IsBoundedIntegrableOn (fun t ↦ f t * g t) a b := by
  obtain ⟨Cf, hCf0, hCf⟩ := hf.exists_nonneg_bound
  obtain ⟨Cg, _, hCg⟩ := hg.exists_nonneg_bound
  have hint : IntegrableOn (fun t ↦ f t * g t) (Icc a b) volume := by
    refine (hg.integrableOn.norm.const_mul (max Cf 0)).mono'
      ((rectMulCLM l p q 𝕜).isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
        (hf.integrableOn.aestronglyMeasurable.prodMk hg.integrableOn.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right ((hCf t ht).trans (le_max_left Cf 0)) (norm_nonneg _))
  exact ⟨hf.le, hint, Cf * Cg, fun t ht ↦
    (Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul (hCf t ht) (hCg t ht) (norm_nonneg _) hCf0)⟩

private def toRows₁CLM (m₁ m₂ n 𝕜 : Type*) [Fintype m₁] [Fintype m₂] [Fintype n] [RCLike 𝕜] :
    Matrix (m₁ ⊕ m₂) n 𝕜 →L[ℝ] Matrix m₁ n 𝕜 :=
  { toLinearMap :=
      { toFun := Matrix.toRows₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    cont := by
      rw [Matrix.linftyOpTopologicalSpace_eq, Matrix.linftyOpTopologicalSpace_eq]
      exact continuous_matrix fun i j ↦ continuous_id.matrix_elem (Sum.inl i) j }

private def toRows₂CLM (m₁ m₂ n 𝕜 : Type*) [Fintype m₁] [Fintype m₂] [Fintype n] [RCLike 𝕜] :
    Matrix (m₁ ⊕ m₂) n 𝕜 →L[ℝ] Matrix m₂ n 𝕜 :=
  { toLinearMap :=
      { toFun := Matrix.toRows₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    cont := by
      rw [Matrix.linftyOpTopologicalSpace_eq, Matrix.linftyOpTopologicalSpace_eq]
      exact continuous_matrix fun i j ↦ continuous_id.matrix_elem (Sum.inr i) j }

private def toCols₁CLM (m n₁ n₂ 𝕜 : Type*) [Fintype m] [Fintype n₁] [Fintype n₂] [RCLike 𝕜] :
    Matrix m (n₁ ⊕ n₂) 𝕜 →L[ℝ] Matrix m n₁ 𝕜 :=
  { toLinearMap :=
      { toFun := Matrix.toCols₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    cont := by
      rw [Matrix.linftyOpTopologicalSpace_eq, Matrix.linftyOpTopologicalSpace_eq]
      exact continuous_matrix fun i j ↦ continuous_id.matrix_elem i (Sum.inl j) }

private def toCols₂CLM (m n₁ n₂ 𝕜 : Type*) [Fintype m] [Fintype n₁] [Fintype n₂] [RCLike 𝕜] :
    Matrix m (n₁ ⊕ n₂) 𝕜 →L[ℝ] Matrix m n₂ 𝕜 :=
  { toLinearMap :=
      { toFun := Matrix.toCols₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    cont := by
      rw [Matrix.linftyOpTopologicalSpace_eq, Matrix.linftyOpTopologicalSpace_eq]
      exact continuous_matrix fun i j ↦ continuous_id.matrix_elem i (Sum.inr j) }

private lemma lipschitz_toRows₁ (m₁ m₂ n 𝕜 : Type*) [Fintype m₁] [Fintype m₂] [Fintype n]
    [RCLike 𝕜] : LipschitzWith 1 (Matrix.toRows₁ : Matrix (m₁ ⊕ m₂) n 𝕜 → Matrix m₁ n 𝕜) :=
  lipschitzWith_one_of_norm_le (fun _ _ ↦ rfl) fun M ↦ by
    rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
    exact_mod_cast Finset.sup_le fun i _ ↦ Finset.le_sup (f := fun r ↦ ∑ j, ‖M r j‖₊)
      (Finset.mem_univ (Sum.inl i))

private lemma lipschitz_toRows₂ (m₁ m₂ n 𝕜 : Type*) [Fintype m₁] [Fintype m₂] [Fintype n]
    [RCLike 𝕜] : LipschitzWith 1 (Matrix.toRows₂ : Matrix (m₁ ⊕ m₂) n 𝕜 → Matrix m₂ n 𝕜) :=
  lipschitzWith_one_of_norm_le (fun _ _ ↦ rfl) fun M ↦ by
    rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
    exact_mod_cast Finset.sup_le fun i _ ↦ Finset.le_sup (f := fun r ↦ ∑ j, ‖M r j‖₊)
      (Finset.mem_univ (Sum.inr i))

private lemma lipschitz_toCols₁ (m n₁ n₂ 𝕜 : Type*) [Fintype m] [Fintype n₁] [Fintype n₂]
    [RCLike 𝕜] : LipschitzWith 1 (Matrix.toCols₁ : Matrix m (n₁ ⊕ n₂) 𝕜 → Matrix m n₁ 𝕜) :=
  lipschitzWith_one_of_norm_le (fun _ _ ↦ rfl) fun M ↦ by
    rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
    exact_mod_cast Finset.sup_le fun i _ ↦
      calc (∑ j : n₁, ‖M.toCols₁ i j‖₊)
        _ ≤ ∑ j : n₁ ⊕ n₂, ‖M i j‖₊ := by
            rw [Fintype.sum_sum_type]; exact le_add_of_nonneg_right (by positivity)
        _ ≤ Finset.univ.sup (fun r ↦ ∑ j, ‖M r j‖₊) :=
            Finset.le_sup (f := fun r ↦ ∑ j, ‖M r j‖₊) (Finset.mem_univ i)

private lemma lipschitz_toCols₂ (m n₁ n₂ 𝕜 : Type*) [Fintype m] [Fintype n₁] [Fintype n₂]
    [RCLike 𝕜] : LipschitzWith 1 (Matrix.toCols₂ : Matrix m (n₁ ⊕ n₂) 𝕜 → Matrix m n₂ 𝕜) :=
  lipschitzWith_one_of_norm_le (fun _ _ ↦ rfl) fun M ↦ by
    rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
    exact_mod_cast Finset.sup_le fun i _ ↦
      calc (∑ j : n₂, ‖M.toCols₂ i j‖₊)
        _ ≤ ∑ j : n₁ ⊕ n₂, ‖M i j‖₊ := by
            rw [Fintype.sum_sum_type]; exact le_add_of_nonneg_left (by positivity)
        _ ≤ Finset.univ.sup (fun r ↦ ∑ j, ‖M r j‖₊) :=
            Finset.le_sup (f := fun r ↦ ∑ j, ‖M r j‖₊) (Finset.mem_univ i)

private lemma norm_fromRows_le {m₁ m₂ n 𝕜 : Type*} [Fintype m₁] [Fintype m₂] [Fintype n] [RCLike 𝕜]
    (A : Matrix m₁ n 𝕜) (B : Matrix m₂ n 𝕜) : ‖Matrix.fromRows A B‖ ≤ max ‖A‖ ‖B‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  have hle : ((Finset.univ : Finset (m₁ ⊕ m₂)).sup
      (fun i ↦ ∑ j, ‖Matrix.fromRows A B i j‖₊) : ℝ≥0) ≤
      max (Finset.univ.sup fun i ↦ ∑ j, ‖A i j‖₊) (Finset.univ.sup fun i ↦ ∑ j, ‖B i j‖₊) :=
    Finset.sup_le fun i _ ↦ by
      rcases i with i | i
      · exact (Finset.le_sup (f := fun r ↦ ∑ j, ‖A r j‖₊) (Finset.mem_univ i)).trans
          (le_max_left _ _)
      · exact (Finset.le_sup (f := fun r ↦ ∑ j, ‖B r j‖₊) (Finset.mem_univ i)).trans
          (le_max_right _ _)
  exact_mod_cast hle

private lemma ac_fromRows {m₁ m₂ n 𝕜 : Type*} [Fintype m₁] [Fintype m₂] [Fintype n] [RCLike 𝕜]
    {f₁ : ℝ → Matrix m₁ n 𝕜} {f₂ : ℝ → Matrix m₂ n 𝕜} {a b : ℝ}
    (hf₁ : AbsolutelyContinuousOnInterval f₁ a b)
    (hf₂ : AbsolutelyContinuousOnInterval f₂ a b) :
    AbsolutelyContinuousOnInterval (fun s ↦ Matrix.fromRows (f₁ s) (f₂ s)) a b := by
  unfold AbsolutelyContinuousOnInterval at hf₁ hf₂ ⊢
  refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (fun s ↦ ?_)
    (by simpa using hf₁.add hf₂)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : Matrix.fromRows (f₁ (s.2 i).1) (f₂ (s.2 i).1) -
      Matrix.fromRows (f₁ (s.2 i).2) (f₂ (s.2 i).2) =
      Matrix.fromRows (f₁ (s.2 i).1 - f₁ (s.2 i).2) (f₂ (s.2 i).1 - f₂ (s.2 i).2) := by
    ext (_ | _) _ <;> simp
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  dsimp only
  rw [hsub]
  exact (norm_fromRows_le _ _).trans (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma hasDerivAt_toRows₁ {m₁ m₂ n 𝕜 : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    [RCLike 𝕜] {f : ℝ → Matrix (m₁ ⊕ m₂) n 𝕜} {f' : Matrix (m₁ ⊕ m₂) n 𝕜} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ (f s).toRows₁) f'.toRows₁ t := by
  convert (toRows₁CLM m₁ m₂ n 𝕜).hasFDerivAt.comp_hasDerivAt t hf <;> rfl

private lemma hasDerivAt_toRows₂ {m₁ m₂ n 𝕜 : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    [RCLike 𝕜] {f : ℝ → Matrix (m₁ ⊕ m₂) n 𝕜} {f' : Matrix (m₁ ⊕ m₂) n 𝕜} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ (f s).toRows₂) f'.toRows₂ t := by
  convert (toRows₂CLM m₁ m₂ n 𝕜).hasFDerivAt.comp_hasDerivAt t hf <;> rfl

private lemma hasDerivAt_toCols₁ {m n₁ n₂ 𝕜 : Type*} [Fintype m] [Fintype n₁] [Fintype n₂]
    [RCLike 𝕜] {f : ℝ → Matrix m (n₁ ⊕ n₂) 𝕜} {f' : Matrix m (n₁ ⊕ n₂) 𝕜} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ (f s).toCols₁) f'.toCols₁ t := by
  convert (toCols₁CLM m n₁ n₂ 𝕜).hasFDerivAt.comp_hasDerivAt t hf <;> rfl

private lemma hasDerivAt_toCols₂ {m n₁ n₂ 𝕜 : Type*} [Fintype m] [Fintype n₁] [Fintype n₂]
    [RCLike 𝕜] {f : ℝ → Matrix m (n₁ ⊕ n₂) 𝕜} {f' : Matrix m (n₁ ⊕ n₂) 𝕜} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ (f s).toCols₂) f'.toCols₂ t := by
  convert (toCols₂CLM m n₁ n₂ 𝕜).hasFDerivAt.comp_hasDerivAt t hf <;> rfl

private lemma hasDerivWithinAt_toRows₁ {m₁ m₂ n 𝕜 : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    [RCLike 𝕜] {f : ℝ → Matrix (m₁ ⊕ m₂) n 𝕜} {f' : Matrix (m₁ ⊕ m₂) n 𝕜} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun r ↦ (f r).toRows₁) f'.toRows₁ s t := by
  convert (toRows₁CLM m₁ m₂ n 𝕜).hasFDerivAt.comp_hasDerivWithinAt t hf <;> rfl

private lemma hasDerivWithinAt_toRows₂ {m₁ m₂ n 𝕜 : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    [RCLike 𝕜] {f : ℝ → Matrix (m₁ ⊕ m₂) n 𝕜} {f' : Matrix (m₁ ⊕ m₂) n 𝕜} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun r ↦ (f r).toRows₂) f'.toRows₂ s t := by
  convert (toRows₂CLM m₁ m₂ n 𝕜).hasFDerivAt.comp_hasDerivWithinAt t hf <;> rfl

private lemma hasDerivWithinAt_toCols₁ {m n₁ n₂ 𝕜 : Type*} [Fintype m] [Fintype n₁] [Fintype n₂]
    [RCLike 𝕜] {f : ℝ → Matrix m (n₁ ⊕ n₂) 𝕜} {f' : Matrix m (n₁ ⊕ n₂) 𝕜} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun r ↦ (f r).toCols₁) f'.toCols₁ s t := by
  convert (toCols₁CLM m n₁ n₂ 𝕜).hasFDerivAt.comp_hasDerivWithinAt t hf <;> rfl

private lemma hasDerivWithinAt_toCols₂ {m n₁ n₂ 𝕜 : Type*} [Fintype m] [Fintype n₁] [Fintype n₂]
    [RCLike 𝕜] {f : ℝ → Matrix m (n₁ ⊕ n₂) 𝕜} {f' : Matrix m (n₁ ⊕ n₂) 𝕜} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun r ↦ (f r).toCols₂) f'.toCols₂ s t := by
  convert (toCols₂CLM m n₁ n₂ 𝕜).hasFDerivAt.comp_hasDerivWithinAt t hf <;> rfl

private lemma hasDerivAt_fromRows {m₁ m₂ n 𝕜 : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    [RCLike 𝕜] {f₁ : ℝ → Matrix m₁ n 𝕜} {f₂ : ℝ → Matrix m₂ n 𝕜}
    {f₁' : Matrix m₁ n 𝕜} {f₂' : Matrix m₂ n 𝕜} {t : ℝ}
    (hf₁ : HasDerivAt f₁ f₁' t) (hf₂ : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun s ↦ Matrix.fromRows (f₁ s) (f₂ s)) (Matrix.fromRows f₁' f₂') t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have h1 := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp hf₁) hc
  have h2 := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp hf₂) hc
  filter_upwards [h1, h2] with h hh1 hh2
  have hsub : Matrix.fromRows (f₁ (t + h)) (f₂ (t + h)) - Matrix.fromRows (f₁ t) (f₂ t) -
      h • Matrix.fromRows f₁' f₂' =
      Matrix.fromRows (f₁ (t + h) - f₁ t - h • f₁') (f₂ (t + h) - f₂ t - h • f₂') := by
    ext (_ | _) _ <;> simp
  rw [hsub]
  exact (norm_fromRows_le _ _).trans (max_le hh1 hh2)

private lemma isBoundedIntegrableOn_fromBlocks {p₁ p₂ q₁ q₂ 𝕜 : Type*}
    [Fintype p₁] [Fintype p₂] [Fintype q₁] [Fintype q₂] [RCLike 𝕜]
    {A₁₁ : ℝ → Matrix p₁ q₁ 𝕜} {A₁₂ : ℝ → Matrix p₁ q₂ 𝕜}
    {A₂₁ : ℝ → Matrix p₂ q₁ 𝕜} {A₂₂ : ℝ → Matrix p₂ q₂ 𝕜} {a b : ℝ}
    (h₁₁ : PeanoBaker.IsBoundedIntegrableOn A₁₁ a b)
    (h₁₂ : PeanoBaker.IsBoundedIntegrableOn A₁₂ a b)
    (h₂₁ : PeanoBaker.IsBoundedIntegrableOn A₂₁ a b)
    (h₂₂ : PeanoBaker.IsBoundedIntegrableOn A₂₂ a b) :
    PeanoBaker.IsBoundedIntegrableOn (fun t ↦ Matrix.fromBlocks (A₁₁ t) (A₁₂ t) (A₂₁ t) (A₂₂ t))
      a b := by
  rw [PeanoBaker.isBoundedIntegrableOn_matrix_iff_entrywise]
  refine ⟨h₁₁.le, fun i j ↦ ?_⟩
  rcases i with i | i <;> rcases j with j | j
  · exact (PeanoBaker.isBoundedIntegrableOn_matrix_iff_entrywise.mp h₁₁).2 i j
  · exact (PeanoBaker.isBoundedIntegrableOn_matrix_iff_entrywise.mp h₁₂).2 i j
  · exact (PeanoBaker.isBoundedIntegrableOn_matrix_iff_entrywise.mp h₂₁).2 i j
  · exact (PeanoBaker.isBoundedIntegrableOn_matrix_iff_entrywise.mp h₂₂).2 i j

private lemma continuousOn_fromBlocks {p₁ p₂ q₁ q₂ 𝕜 : Type*}
    [Fintype p₁] [Fintype p₂] [Fintype q₁] [Fintype q₂] [RCLike 𝕜]
    {A₁₁ : ℝ → Matrix p₁ q₁ 𝕜} {A₁₂ : ℝ → Matrix p₁ q₂ 𝕜}
    {A₂₁ : ℝ → Matrix p₂ q₁ 𝕜} {A₂₂ : ℝ → Matrix p₂ q₂ 𝕜} {s : Set ℝ}
    (h₁₁ : ContinuousOn A₁₁ s) (h₁₂ : ContinuousOn A₁₂ s)
    (h₂₁ : ContinuousOn A₂₁ s) (h₂₂ : ContinuousOn A₂₂ s) :
    ContinuousOn (fun t ↦ Matrix.fromBlocks (A₁₁ t) (A₁₂ t) (A₂₁ t) (A₂₂ t)) s := by
  rw [Matrix.linftyOpTopologicalSpace_eq]
  rw [Matrix.linftyOpTopologicalSpace_eq] at h₁₁ h₁₂ h₂₁ h₂₂
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  rcases i with i | i <;> rcases j with j | j
  · exact (continuous_apply_apply i j).comp_continuousOn h₁₁
  · exact (continuous_apply_apply i j).comp_continuousOn h₁₂
  · exact (continuous_apply_apply i j).comp_continuousOn h₂₁
  · exact (continuous_apply_apply i j).comp_continuousOn h₂₂

private lemma hasDerivWithinAt_primitive_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} {b t : ℝ} (hg : ContinuousOn g (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (g t) (Icc 0 b) t := by
  rcases ht.1.trans ht.2 |>.eq_or_lt with hb0 | hb_pos
  · subst hb0; have h0 : t = 0 := le_antisymm ht.2 ht.1; subst h0; rw [Icc_self]
    simpa using (HasFDerivWithinAt.singleton (E := ℝ) (F := E)
      (f' := (ContinuousLinearMap.id ℝ ℝ).smulRight (g 0))).hasDerivWithinAt
  · have hfact : Fact (t ∈ Icc 0 b) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 b) (t := Icc 0 b)
      ((hg.intervalIntegrable_of_Icc hb_pos.le).mono_set
        (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hb_pos.le ▸ ht)))
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

private def skewRadonJ (m n 𝕜 : Type*) [DecidableEq m] [DecidableEq n] [Zero 𝕜] [One 𝕜] [Neg 𝕜] :
    Matrix (m ⊕ n) (n ⊕ m) 𝕜 :=
  Matrix.fromBlocks 0 (-1 : Matrix m m 𝕜) (1 : Matrix n n 𝕜) 0

end Helpers

/-! ### Block generators and dual Radon pairs -/

section RadonBlocks

variable {n m 𝕜 : Type*}

/-- Right-side `(n ⊕ m) × (n ⊕ m)` Radon block generator `[[A, Q], [P, B]]`. -/
@[expose] def radonBlockRight (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (t : ℝ) : Matrix (n ⊕ m) (n ⊕ m) 𝕜 :=
  Matrix.fromBlocks (A t) (Q t) (P t) (B t)

/-- Definitional unfolding of `Matrix.radonBlockRight`. -/
theorem radonBlockRight_def (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (t : ℝ) :
    radonBlockRight A B P Q t = Matrix.fromBlocks (A t) (Q t) (P t) (B t) := rfl

@[simp, grind =]
theorem radonBlockRight_apply (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (t : ℝ) (i j : n ⊕ m) :
    radonBlockRight A B P Q t i j =
      match i, j with
      | Sum.inl i₁, Sum.inl j₁ => A t i₁ j₁ | Sum.inl i₁, Sum.inr j₂ => Q t i₁ j₂
      | Sum.inr i₂, Sum.inl j₁ => P t i₂ j₁ | Sum.inr i₂, Sum.inr j₂ => B t i₂ j₂ := by
  rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂ <;> rfl

/-- Left-side `(m ⊕ n) × (m ⊕ n)` dual Radon block generator `[[-B, P], [Q, -A]]`. -/
@[expose] def radonBlockLeft [Neg 𝕜] (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (t : ℝ) : Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
  Matrix.fromBlocks (-B t) (P t) (Q t) (-A t)

/-- Definitional unfolding of `Matrix.radonBlockLeft`. -/
theorem radonBlockLeft_def [Neg 𝕜] (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (t : ℝ) :
    radonBlockLeft A B P Q t = Matrix.fromBlocks (-B t) (P t) (Q t) (-A t) := rfl

@[simp, grind =]
theorem radonBlockLeft_apply [Neg 𝕜] (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (t : ℝ) (i j : m ⊕ n) :
    radonBlockLeft A B P Q t i j =
      match i, j with
      | Sum.inl i₁, Sum.inl j₁ => -B t i₁ j₁ | Sum.inl i₁, Sum.inr j₂ => P t i₁ j₂
      | Sum.inr i₂, Sum.inl j₁ => Q t i₂ j₁ | Sum.inr i₂, Sum.inr j₂ => -A t i₂ j₂ := by
  rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂ <;> rfl

section Regularity
variable [Fintype n] [Fintype m] [RCLike 𝕜]
  {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜}

/-- `Matrix.radonBlockRight` is bounded and integrable on `[a, b]` when `A, B, P, Q` are. -/
theorem isBoundedIntegrableOn_radonBlockRight {a b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A a b) (hB : PeanoBaker.IsBoundedIntegrableOn B a b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P a b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q a b) :
    PeanoBaker.IsBoundedIntegrableOn (radonBlockRight A B P Q) a b :=
  isBoundedIntegrableOn_fromBlocks hA hQ hP hB

/-- `Matrix.radonBlockLeft` is bounded and integrable on `[a, b]` when `A, B, P, Q` are. -/
theorem isBoundedIntegrableOn_radonBlockLeft {a b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A a b) (hB : PeanoBaker.IsBoundedIntegrableOn B a b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P a b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q a b) :
    PeanoBaker.IsBoundedIntegrableOn (radonBlockLeft A B P Q) a b :=
  isBoundedIntegrableOn_fromBlocks hB.neg hP hQ hA.neg

/-- `Matrix.radonBlockRight` is continuous on `s` when `A, B, P, Q` are. -/
theorem continuousOn_radonBlockRight {s : Set ℝ} (hA : ContinuousOn A s) (hB : ContinuousOn B s)
    (hP : ContinuousOn P s) (hQ : ContinuousOn Q s) :
    ContinuousOn (radonBlockRight A B P Q) s := continuousOn_fromBlocks hA hQ hP hB

/-- `Matrix.radonBlockLeft` is continuous on `s` when `A, B, P, Q` are. -/
theorem continuousOn_radonBlockLeft {s : Set ℝ} (hA : ContinuousOn A s) (hB : ContinuousOn B s)
    (hP : ContinuousOn P s) (hQ : ContinuousOn Q s) :
    ContinuousOn (radonBlockLeft A B P Q) s := continuousOn_fromBlocks hB.neg hP hQ hA.neg

end Regularity

section DualPairs
variable [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [RCLike 𝕜]

/-- Full `(n ⊕ m) × m` right Radon linearization matrix `E[radonBlockRight] * fromRows W₀ 1`. -/
@[expose] def radonRightMat (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) (x : ℝ) :
    Matrix (n ⊕ m) m 𝕜 :=
  TauCeti.dysonSeriesLeft (radonBlockRight A B P Q) x * Matrix.fromRows W₀ (1 : Matrix m m 𝕜)

/-- Definitional unfolding of `Matrix.radonRightMat`. -/
theorem radonRightMat_def (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) (x : ℝ) :
    radonRightMat A B P Q W₀ x = TauCeti.dysonSeriesLeft (radonBlockRight A B P Q) x *
      Matrix.fromRows W₀ (1 : Matrix m m 𝕜) := rfl

/-- Full `n × (m ⊕ n)` left dual Radon linearization matrix `fromCols W₀ 1 * F[radonBlockLeft]`. -/
@[expose] def radonLeftMat (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) (x : ℝ) :
    Matrix n (m ⊕ n) 𝕜 :=
  Matrix.fromCols W₀ (1 : Matrix n n 𝕜) * TauCeti.dysonSeries (radonBlockLeft A B P Q) x

/-- Definitional unfolding of `Matrix.radonLeftMat`. -/
theorem radonLeftMat_def (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) (x : ℝ) :
    radonLeftMat A B P Q W₀ x = Matrix.fromCols W₀ (1 : Matrix n n 𝕜) *
      TauCeti.dysonSeries (radonBlockLeft A B P Q) x := rfl

/-- Upper `n × m` block `W₁(x)` of `radonRightMat`. -/
@[expose] def radonRightTop (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) (x : ℝ) : Matrix n m 𝕜 :=
  Matrix.toRows₁ (radonRightMat A B P Q W₀ x)

/-- Lower `m × m` denominator block `W₂(x)` of `radonRightMat`. -/
@[expose] def radonRightBot (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) (x : ℝ) : Matrix m m 𝕜 :=
  Matrix.toRows₂ (radonRightMat A B P Q W₀ x)

/-- Left `n × m` block `U₁(x)` of `radonLeftMat`. -/
@[expose] def radonLeftFst (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) (x : ℝ) : Matrix n m 𝕜 :=
  Matrix.toCols₁ (radonLeftMat A B P Q W₀ x)

/-- Right `n × n` denominator block `U₂(x)` of `radonLeftMat`. -/
@[expose] def radonLeftSnd (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) (x : ℝ) : Matrix n n 𝕜 :=
  Matrix.toCols₂ (radonLeftMat A B P Q W₀ x)

/-- Definitional unfolding of `Matrix.radonRightTop`. -/
theorem radonRightTop_def (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) (x : ℝ) :
    radonRightTop A B P Q W₀ x = Matrix.toRows₁ (radonRightMat A B P Q W₀ x) := rfl

/-- Definitional unfolding of `Matrix.radonRightBot`. -/
theorem radonRightBot_def (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) (x : ℝ) :
    radonRightBot A B P Q W₀ x = Matrix.toRows₂ (radonRightMat A B P Q W₀ x) := rfl

/-- Definitional unfolding of `Matrix.radonLeftFst`. -/
theorem radonLeftFst_def (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) (x : ℝ) :
    radonLeftFst A B P Q W₀ x = Matrix.toCols₁ (radonLeftMat A B P Q W₀ x) := rfl

/-- Definitional unfolding of `Matrix.radonLeftSnd`. -/
theorem radonLeftSnd_def (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) (x : ℝ) :
    radonLeftSnd A B P Q W₀ x = Matrix.toCols₂ (radonLeftMat A B P Q W₀ x) := rfl

@[simp, grind =] theorem radonRightTop_zero (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) :
    radonRightTop A B P Q W₀ 0 = W₀ := by simp [radonRightTop_def, radonRightMat_def]

@[simp, grind =] theorem radonRightBot_zero (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) :
    radonRightBot A B P Q W₀ 0 = 1 := by simp [radonRightBot_def, radonRightMat_def]

@[simp, grind =] theorem radonLeftFst_zero (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) :
    radonLeftFst A B P Q W₀ 0 = W₀ := by simp [radonLeftFst_def, radonLeftMat_def]

@[simp, grind =] theorem radonLeftSnd_zero (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) :
    radonLeftSnd A B P Q W₀ 0 = 1 := by simp [radonLeftSnd_def, radonLeftMat_def]

/-- Reassembling `radonRightTop` and `radonRightBot` via `Matrix.fromRows` gives `radonRightMat`. -/
@[simp] theorem fromRows_radonRightTop_radonRightBot (A : ℝ → Matrix n n 𝕜)
    (B : ℝ → Matrix m m 𝕜) (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜)
    (W₀ : Matrix n m 𝕜) (x : ℝ) :
    Matrix.fromRows (radonRightTop A B P Q W₀ x) (radonRightBot A B P Q W₀ x) =
      radonRightMat A B P Q W₀ x := Matrix.fromRows_toRows _

/-- Reassembling `radonLeftFst` and `radonLeftSnd` via `Matrix.fromCols` gives `radonLeftMat`. -/
@[simp] theorem fromCols_radonLeftFst_radonLeftSnd (A : ℝ → Matrix n n 𝕜)
    (B : ℝ → Matrix m m 𝕜) (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜)
    (W₀ : Matrix n m 𝕜) (x : ℝ) :
    Matrix.fromCols (radonLeftFst A B P Q W₀ x) (radonLeftSnd A B P Q W₀ x) =
      radonLeftMat A B P Q W₀ x := Matrix.fromCols_toCols _

section RadonReg
variable {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
  {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜}

private lemma continuousOn_radonRightMat (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    ContinuousOn (radonRightMat A B P Q W₀) (Icc 0 b) :=
  continuousOn_matrix_mul (PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn
    (isBoundedIntegrableOn_radonBlockRight hA hB hP hQ)) continuousOn_const

private lemma continuousOn_radonLeftMat (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    ContinuousOn (radonLeftMat A B P Q W₀) (Icc 0 b) :=
  continuousOn_matrix_mul continuousOn_const
    (PeanoBaker.continuousOn_dysonSeries_of_isBoundedIntegrableOn
      (isBoundedIntegrableOn_radonBlockLeft hA hB hP hQ))

/-- Continuity of `radonRightTop` on `[0, b]`. -/
theorem continuousOn_radonRightTop (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    ContinuousOn (radonRightTop A B P Q W₀) (Icc 0 b) :=
  (toRows₁CLM n m m 𝕜).continuous.comp_continuousOn (continuousOn_radonRightMat W₀ hA hB hP hQ)

/-- Continuity of `radonRightBot` on `[0, b]`. -/
theorem continuousOn_radonRightBot (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    ContinuousOn (radonRightBot A B P Q W₀) (Icc 0 b) :=
  (toRows₂CLM n m m 𝕜).continuous.comp_continuousOn (continuousOn_radonRightMat W₀ hA hB hP hQ)

/-- Continuity of `radonLeftFst` on `[0, b]`. -/
theorem continuousOn_radonLeftFst (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    ContinuousOn (radonLeftFst A B P Q W₀) (Icc 0 b) :=
  (toCols₁CLM n m n 𝕜).continuous.comp_continuousOn (continuousOn_radonLeftMat W₀ hA hB hP hQ)

/-- Continuity of `radonLeftSnd` on `[0, b]`. -/
theorem continuousOn_radonLeftSnd (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    ContinuousOn (radonLeftSnd A B P Q W₀) (Icc 0 b) :=
  (toCols₂CLM n m n 𝕜).continuous.comp_continuousOn (continuousOn_radonLeftMat W₀ hA hB hP hQ)

private lemma ac_radonRightMat (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    AbsolutelyContinuousOnInterval (radonRightMat A B P Q W₀) 0 b :=
  ac_matrix_mul (PeanoBaker.absolutelyContinuousOnInterval_dysonSeriesLeft
    (isBoundedIntegrableOn_radonBlockRight hA hB hP hQ))
    ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval)

private lemma ac_radonLeftMat (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    AbsolutelyContinuousOnInterval (radonLeftMat A B P Q W₀) 0 b :=
  ac_matrix_mul ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval)
    (PeanoBaker.absolutelyContinuousOnInterval_dysonSeries
      (isBoundedIntegrableOn_radonBlockLeft hA hB hP hQ))

/-- Absolute continuity of `radonRightTop` on `[0, b]`. -/
theorem absolutelyContinuousOnInterval_radonRightTop (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    AbsolutelyContinuousOnInterval (radonRightTop A B P Q W₀) 0 b :=
  (lipschitz_toRows₁ n m m 𝕜).comp_absolutelyContinuousOnInterval (ac_radonRightMat W₀ hA hB hP hQ)

/-- Absolute continuity of `radonRightBot` on `[0, b]`. -/
theorem absolutelyContinuousOnInterval_radonRightBot (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    AbsolutelyContinuousOnInterval (radonRightBot A B P Q W₀) 0 b :=
  (lipschitz_toRows₂ n m m 𝕜).comp_absolutelyContinuousOnInterval (ac_radonRightMat W₀ hA hB hP hQ)

/-- Absolute continuity of `radonLeftFst` on `[0, b]`. -/
theorem absolutelyContinuousOnInterval_radonLeftFst (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    AbsolutelyContinuousOnInterval (radonLeftFst A B P Q W₀) 0 b :=
  (lipschitz_toCols₁ n m n 𝕜).comp_absolutelyContinuousOnInterval (ac_radonLeftMat W₀ hA hB hP hQ)

/-- Absolute continuity of `radonLeftSnd` on `[0, b]`. -/
theorem absolutelyContinuousOnInterval_radonLeftSnd (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    AbsolutelyContinuousOnInterval (radonLeftSnd A B P Q W₀) 0 b :=
  (lipschitz_toCols₂ n m n 𝕜).comp_absolutelyContinuousOnInterval (ac_radonLeftMat W₀ hA hB hP hQ)

private lemma ae_hasDerivAt_radonRightMat (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    ∀ᵐ x ∂volume.restrict (Icc 0 b),
      HasDerivAt (radonRightMat A B P Q W₀)
        (radonBlockRight A B P Q x * radonRightMat A B P Q W₀ x) x := by
  have hm := isBoundedIntegrableOn_radonBlockRight hA hB hP hQ
  filter_upwards [PeanoBaker.ae_hasDerivAt_dysonSeriesLeft_of_isBoundedIntegrableOn hm] with x hx
  exact (hasDerivAt_matrix_mul hx
    (hasDerivAt_const x (Matrix.fromRows W₀ (1 : Matrix m m 𝕜)))).congr_deriv (by
      simp [radonRightMat_def, Matrix.mul_assoc])

private lemma ae_hasDerivAt_radonLeftMat (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    ∀ᵐ x ∂volume.restrict (Icc 0 b),
      HasDerivAt (radonLeftMat A B P Q W₀)
        (radonLeftMat A B P Q W₀ x * radonBlockLeft A B P Q x) x := by
  have hn := isBoundedIntegrableOn_radonBlockLeft hA hB hP hQ
  filter_upwards [PeanoBaker.ae_hasDerivAt_dysonSeries_of_isBoundedIntegrableOn hn] with x hx
  exact (hasDerivAt_matrix_mul
    (hasDerivAt_const x (Matrix.fromCols W₀ (1 : Matrix n n 𝕜))) hx).congr_deriv (by
      simp [radonLeftMat_def, Matrix.mul_assoc])

private lemma hasDerivWithinAt_radonRightMat (W₀ : Matrix n m 𝕜) {b x : ℝ}
    (hA : ContinuousOn A (Icc 0 b)) (hB : ContinuousOn B (Icc 0 b))
    (hP : ContinuousOn P (Icc 0 b)) (hQ : ContinuousOn Q (Icc 0 b)) (hx : x ∈ Icc 0 b) :
    HasDerivWithinAt (radonRightMat A B P Q W₀)
      (radonBlockRight A B P Q x * radonRightMat A B P Q W₀ x) (Icc 0 b) x := by
  have hE := PeanoBaker.hasDerivWithinAt_dysonSeriesLeft_of_continuousOn
    (continuousOn_radonBlockRight hA hB hP hQ) hx
  exact (hasDerivWithinAt_matrix_mul hE
    (hasDerivWithinAt_const x (Icc 0 b) (Matrix.fromRows W₀ (1 : Matrix m m 𝕜)))).congr_deriv (by
      simp [radonRightMat_def, Matrix.mul_assoc])

private lemma hasDerivWithinAt_radonLeftMat (W₀ : Matrix n m 𝕜) {b x : ℝ}
    (hA : ContinuousOn A (Icc 0 b)) (hB : ContinuousOn B (Icc 0 b))
    (hP : ContinuousOn P (Icc 0 b)) (hQ : ContinuousOn Q (Icc 0 b)) (hx : x ∈ Icc 0 b) :
    HasDerivWithinAt (radonLeftMat A B P Q W₀)
      (radonLeftMat A B P Q W₀ x * radonBlockLeft A B P Q x) (Icc 0 b) x := by
  have hF := PeanoBaker.hasDerivWithinAt_dysonSeries_of_continuousOn
    (continuousOn_radonBlockLeft hA hB hP hQ) hx
  exact (hasDerivWithinAt_matrix_mul
    (hasDerivWithinAt_const x (Icc 0 b) (Matrix.fromCols W₀ (1 : Matrix n n 𝕜))) hF).congr_deriv (by
      simp [radonLeftMat_def, Matrix.mul_assoc])

private lemma radonRightMat_mul_eq (W₀ : Matrix n m 𝕜) (x : ℝ) :
    radonBlockRight A B P Q x * radonRightMat A B P Q W₀ x =
      Matrix.fromRows (A x * radonRightTop A B P Q W₀ x + Q x * radonRightBot A B P Q W₀ x)
        (P x * radonRightTop A B P Q W₀ x + B x * radonRightBot A B P Q W₀ x) := by
  rw [← fromRows_radonRightTop_radonRightBot A B P Q W₀ x, radonBlockRight_def,
    Matrix.fromBlocks_mul_fromRows]

private lemma radonLeftMat_mul_eq (W₀ : Matrix n m 𝕜) (x : ℝ) :
    radonLeftMat A B P Q W₀ x * radonBlockLeft A B P Q x =
      Matrix.fromCols (radonLeftSnd A B P Q W₀ x * Q x - radonLeftFst A B P Q W₀ x * B x)
        (radonLeftFst A B P Q W₀ x * P x - radonLeftSnd A B P Q W₀ x * A x) := by
  rw [← fromCols_radonLeftFst_radonLeftSnd A B P Q W₀ x, radonBlockLeft_def,
    Matrix.fromCols_mul_fromBlocks]
  simp only [Matrix.mul_neg, sub_eq_add_neg, add_comm]

/-- Almost-everywhere differential equation `W₁'(x) = A(x) W₁(x) + Q(x) W₂(x)` on `[0, b]`. -/
theorem ae_hasDerivAt_radonRightTop (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    ∀ᵐ x ∂volume.restrict (Icc 0 b), HasDerivAt (radonRightTop A B P Q W₀)
      (A x * radonRightTop A B P Q W₀ x + Q x * radonRightBot A B P Q W₀ x) x := by
  filter_upwards [ae_hasDerivAt_radonRightMat W₀ hA hB hP hQ] with x hx
  exact (hasDerivAt_toRows₁ hx).congr_deriv (by rw [radonRightMat_mul_eq, Matrix.toRows₁_fromRows])

/-- Almost-everywhere differential equation `W₂'(x) = P(x) W₁(x) + B(x) W₂(x)` on `[0, b]`. -/
theorem ae_hasDerivAt_radonRightBot (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    ∀ᵐ x ∂volume.restrict (Icc 0 b), HasDerivAt (radonRightBot A B P Q W₀)
      (P x * radonRightTop A B P Q W₀ x + B x * radonRightBot A B P Q W₀ x) x := by
  filter_upwards [ae_hasDerivAt_radonRightMat W₀ hA hB hP hQ] with x hx
  exact (hasDerivAt_toRows₂ hx).congr_deriv (by rw [radonRightMat_mul_eq, Matrix.toRows₂_fromRows])

/-- Almost-everywhere differential equation `U₁'(x) = U₂(x) Q(x) - U₁(x) B(x)` on `[0, b]`. -/
theorem ae_hasDerivAt_radonLeftFst (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    ∀ᵐ x ∂volume.restrict (Icc 0 b), HasDerivAt (radonLeftFst A B P Q W₀)
      (radonLeftSnd A B P Q W₀ x * Q x - radonLeftFst A B P Q W₀ x * B x) x := by
  filter_upwards [ae_hasDerivAt_radonLeftMat W₀ hA hB hP hQ] with x hx
  exact (hasDerivAt_toCols₁ hx).congr_deriv (by rw [radonLeftMat_mul_eq, Matrix.toCols₁_fromCols])

/-- Almost-everywhere differential equation `U₂'(x) = U₁(x) P(x) - U₂(x) A(x)` on `[0, b]`. -/
theorem ae_hasDerivAt_radonLeftSnd (W₀ : Matrix n m 𝕜) {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    ∀ᵐ x ∂volume.restrict (Icc 0 b), HasDerivAt (radonLeftSnd A B P Q W₀)
      (radonLeftFst A B P Q W₀ x * P x - radonLeftSnd A B P Q W₀ x * A x) x := by
  filter_upwards [ae_hasDerivAt_radonLeftMat W₀ hA hB hP hQ] with x hx
  exact (hasDerivAt_toCols₂ hx).congr_deriv (by rw [radonLeftMat_mul_eq, Matrix.toCols₂_fromCols])

/-- Pointwise `HasDerivWithinAt` on `[0, b]` for `radonRightTop`. -/
theorem hasDerivWithinAt_radonRightTop_of_continuousOn (W₀ : Matrix n m 𝕜) {b x : ℝ}
    (hA : ContinuousOn A (Icc 0 b)) (hB : ContinuousOn B (Icc 0 b))
    (hP : ContinuousOn P (Icc 0 b)) (hQ : ContinuousOn Q (Icc 0 b)) (hx : x ∈ Icc 0 b) :
    HasDerivWithinAt (radonRightTop A B P Q W₀)
      (A x * radonRightTop A B P Q W₀ x + Q x * radonRightBot A B P Q W₀ x) (Icc 0 b) x :=
  (hasDerivWithinAt_toRows₁ (hasDerivWithinAt_radonRightMat W₀ hA hB hP hQ hx)).congr_deriv
    (by rw [radonRightMat_mul_eq, Matrix.toRows₁_fromRows])

/-- Pointwise `HasDerivWithinAt` on `[0, b]` for `radonRightBot`. -/
theorem hasDerivWithinAt_radonRightBot_of_continuousOn (W₀ : Matrix n m 𝕜) {b x : ℝ}
    (hA : ContinuousOn A (Icc 0 b)) (hB : ContinuousOn B (Icc 0 b))
    (hP : ContinuousOn P (Icc 0 b)) (hQ : ContinuousOn Q (Icc 0 b)) (hx : x ∈ Icc 0 b) :
    HasDerivWithinAt (radonRightBot A B P Q W₀)
      (P x * radonRightTop A B P Q W₀ x + B x * radonRightBot A B P Q W₀ x) (Icc 0 b) x :=
  (hasDerivWithinAt_toRows₂ (hasDerivWithinAt_radonRightMat W₀ hA hB hP hQ hx)).congr_deriv
    (by rw [radonRightMat_mul_eq, Matrix.toRows₂_fromRows])

/-- Pointwise `HasDerivWithinAt` on `[0, b]` for `radonLeftFst`. -/
theorem hasDerivWithinAt_radonLeftFst_of_continuousOn (W₀ : Matrix n m 𝕜) {b x : ℝ}
    (hA : ContinuousOn A (Icc 0 b)) (hB : ContinuousOn B (Icc 0 b))
    (hP : ContinuousOn P (Icc 0 b)) (hQ : ContinuousOn Q (Icc 0 b)) (hx : x ∈ Icc 0 b) :
    HasDerivWithinAt (radonLeftFst A B P Q W₀)
      (radonLeftSnd A B P Q W₀ x * Q x - radonLeftFst A B P Q W₀ x * B x) (Icc 0 b) x :=
  (hasDerivWithinAt_toCols₁ (hasDerivWithinAt_radonLeftMat W₀ hA hB hP hQ hx)).congr_deriv
    (by rw [radonLeftMat_mul_eq, Matrix.toCols₁_fromCols])

/-- Pointwise `HasDerivWithinAt` on `[0, b]` for `radonLeftSnd`. -/
theorem hasDerivWithinAt_radonLeftSnd_of_continuousOn (W₀ : Matrix n m 𝕜) {b x : ℝ}
    (hA : ContinuousOn A (Icc 0 b)) (hB : ContinuousOn B (Icc 0 b))
    (hP : ContinuousOn P (Icc 0 b)) (hQ : ContinuousOn Q (Icc 0 b)) (hx : x ∈ Icc 0 b) :
    HasDerivWithinAt (radonLeftSnd A B P Q W₀)
      (radonLeftFst A B P Q W₀ x * P x - radonLeftSnd A B P Q W₀ x * A x) (Icc 0 b) x :=
  (hasDerivWithinAt_toCols₂ (hasDerivWithinAt_radonLeftMat W₀ hA hB hP hQ hx)).congr_deriv
    (by rw [radonLeftMat_mul_eq, Matrix.toCols₂_fromCols])

end RadonReg

end DualPairs

end RadonBlocks

/-! ### Matrix Riccati solution predicates -/

section RiccatiPredicates

variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [RCLike 𝕜]

/-- Carathéodory solution predicate on `[0, x₀]` for `W' + W P W + W B - A W - Q = 0`. -/
@[expose] def IsMatrixRiccatiSolOn (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W : ℝ → Matrix n m 𝕜) (x₀ : ℝ) : Prop :=
  0 ≤ x₀ ∧ AbsolutelyContinuousOnInterval W 0 x₀ ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 x₀),
      HasDerivAt W (A t * W t - W t * B t - W t * P t * W t + Q t) t

/-- Definitional unfolding of `Matrix.IsMatrixRiccatiSolOn`. -/
theorem isMatrixRiccatiSolOn_def (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W : ℝ → Matrix n m 𝕜) (x₀ : ℝ) :
    IsMatrixRiccatiSolOn A B P Q W x₀ = (0 ≤ x₀ ∧ AbsolutelyContinuousOnInterval W 0 x₀ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 x₀),
        HasDerivAt W (A t * W t - W t * B t - W t * P t * W t + Q t) t) := rfl

@[grind =]
theorem isMatrixRiccatiSolOn_iff (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W : ℝ → Matrix n m 𝕜) (x₀ : ℝ) :
    IsMatrixRiccatiSolOn A B P Q W x₀ ↔ 0 ≤ x₀ ∧ AbsolutelyContinuousOnInterval W 0 x₀ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 x₀),
        HasDerivAt W (A t * W t - W t * B t - W t * P t * W t + Q t) t := Iff.rfl

/-- Classical `C¹` solution predicate on `[0, x₀]` for `W' + W P W + W B - A W - Q = 0`. -/
@[expose] def IsClassicalMatrixRiccatiSolOn (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W : ℝ → Matrix n m 𝕜) (x₀ : ℝ) : Prop :=
  0 ≤ x₀ ∧ ∀ t ∈ Icc 0 x₀,
    HasDerivWithinAt W (A t * W t - W t * B t - W t * P t * W t + Q t) (Icc 0 x₀) t

/-- Definitional unfolding of `Matrix.IsClassicalMatrixRiccatiSolOn`. -/
theorem isClassicalMatrixRiccatiSolOn_def (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W : ℝ → Matrix n m 𝕜) (x₀ : ℝ) :
    IsClassicalMatrixRiccatiSolOn A B P Q W x₀ = (0 ≤ x₀ ∧ ∀ t ∈ Icc 0 x₀,
      HasDerivWithinAt W (A t * W t - W t * B t - W t * P t * W t + Q t) (Icc 0 x₀) t) := rfl

@[grind =]
theorem isClassicalMatrixRiccatiSolOn_iff (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜) (W : ℝ → Matrix n m 𝕜) (x₀ : ℝ) :
    IsClassicalMatrixRiccatiSolOn A B P Q W x₀ ↔ 0 ≤ x₀ ∧ ∀ t ∈ Icc 0 x₀,
      HasDerivWithinAt W (A t * W t - W t * B t - W t * P t * W t + Q t) (Icc 0 x₀) t := Iff.rfl

private lemma isBoundedIntegrableOn_riccatiRHS {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} {W : ℝ → Matrix n m 𝕜} {x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 x₀) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 x₀)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 x₀) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 x₀)
    (hW : ContinuousOn W (Icc 0 x₀)) :
    PeanoBaker.IsBoundedIntegrableOn
        (fun t ↦ A t * W t - W t * B t - W t * P t * W t + Q t) 0 x₀ := by
  have hWb := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hA.le hW
  have h := (((isBoundedIntegrableOn_matrix_mul hA hWb).add
    (isBoundedIntegrableOn_matrix_mul hWb hB).neg).add
    (isBoundedIntegrableOn_matrix_mul (isBoundedIntegrableOn_matrix_mul hWb hP) hWb).neg).add hQ
  simpa only [Pi.add_def, Pi.neg_def, sub_eq_add_neg] using h

/-- Volterra integral characterization of Carathéodory matrix Riccati solutions on `[0, x₀]`. -/
theorem isMatrixRiccatiSolOn_iff_eq_add_intervalIntegral {A : ℝ → Matrix n n 𝕜}
    {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜}
    {W : ℝ → Matrix n m 𝕜} {x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 x₀) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 x₀)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 x₀) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 x₀) :
    IsMatrixRiccatiSolOn A B P Q W x₀ ↔ ContinuousOn W (Icc 0 x₀) ∧ ∀ t ∈ Icc 0 x₀,
      W t = W 0 + ∫ s in (0 : ℝ)..t, (A s * W s - W s * B s - W s * P s * W s + Q s) := by
  constructor
  · rintro ⟨hx₀, hW_ac, hW_deriv⟩
    have hW_cont : ContinuousOn W (Icc 0 x₀) :=
      hW_ac.continuousOn'.mono (uIcc_of_le hx₀).symm.subset
    refine ⟨hW_cont, ?_⟩
    exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := W) hx₀ (isBoundedIntegrableOn_riccatiRHS hA hB hP hQ hW_cont).integrableOn).mp
      ⟨hW_ac, hW_deriv⟩
  · rintro ⟨hW_cont, hW_int⟩
    have hp := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := W) hA.le (isBoundedIntegrableOn_riccatiRHS hA hB hP hQ hW_cont).integrableOn).mpr hW_int
    exact ⟨hA.le, hp.1, hp.2⟩

/-- Continuity of a classical Riccati solution on `[0, x₀]`. -/
theorem IsClassicalMatrixRiccatiSolOn.continuousOn {A : ℝ → Matrix n n 𝕜}
    {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜}
    {W : ℝ → Matrix n m 𝕜} {x₀ : ℝ} (hW : IsClassicalMatrixRiccatiSolOn A B P Q W x₀) :
    ContinuousOn W (Icc 0 x₀) := fun t ht ↦ (hW.2 t ht).continuousWithinAt

/-- Every classical solution on `[0, x₀]` with bounded integrable coefficients is Carathéodory. -/
theorem IsClassicalMatrixRiccatiSolOn.isMatrixRiccatiSolOn {A : ℝ → Matrix n n 𝕜}
    {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜}
    {W : ℝ → Matrix n m 𝕜} {x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 x₀) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 x₀)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 x₀) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 x₀)
    (hW : IsClassicalMatrixRiccatiSolOn A B P Q W x₀) : IsMatrixRiccatiSolOn A B P Q W x₀ := by
  have hW_cont := hW.continuousOn
  have hrhs := isBoundedIntegrableOn_riccatiRHS hA hB hP hQ hW_cont
  refine (isMatrixRiccatiSolOn_iff_eq_add_intervalIntegral hA hB hP hQ).mpr ⟨hW_cont, fun t ht ↦ ?_⟩
  have hd : ∀ s ∈ Ioo 0 t, HasDerivAt W (A s * W s - W s * B s - W s * P s * W s + Q s) s :=
    fun s hs ↦ (hW.2 s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hW_cont.mono (Icc_subset_Icc_right ht.2)) hd
    (hrhs.intervalIntegrable_of_mem (left_mem_Icc.mpr hA.le) ht)]
  abel

/-- When `A, B, P, Q` are continuous on `[0, x₀]`, every Carathéodory solution is classical `C¹`. -/
theorem IsMatrixRiccatiSolOn.isClassicalMatrixRiccatiSolOn_of_continuousOn
    {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix m n 𝕜}
    {Q : ℝ → Matrix n m 𝕜} {W : ℝ → Matrix n m 𝕜} {x₀ : ℝ}
    (hA : ContinuousOn A (Icc 0 x₀)) (hB : ContinuousOn B (Icc 0 x₀))
    (hP : ContinuousOn P (Icc 0 x₀)) (hQ : ContinuousOn Q (Icc 0 x₀))
    (hW : IsMatrixRiccatiSolOn A B P Q W x₀) : IsClassicalMatrixRiccatiSolOn A B P Q W x₀ := by
  have hx₀ := hW.1
  obtain ⟨hW_cont, hW_int⟩ := (isMatrixRiccatiSolOn_iff_eq_add_intervalIntegral
    (PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀ hA)
    (PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀ hB)
    (PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀ hP)
    (PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀ hQ)).mp hW
  have hrhs_cont : ContinuousOn
      (fun s ↦ A s * W s - W s * B s - W s * P s * W s + Q s) (Icc 0 x₀) :=
    (((continuousOn_matrix_mul hA hW_cont).sub (continuousOn_matrix_mul hW_cont hB)).sub
      (continuousOn_matrix_mul (continuousOn_matrix_mul hW_cont hP) hW_cont)).add hQ
  refine ⟨hx₀, fun t ht ↦ ?_⟩
  exact ((hasDerivWithinAt_primitive_Icc hrhs_cont ht).const_add (W 0)).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun s hs ↦ hW_int s hs) (hW_int t ht)

/-- **Zero-forcing dichotomy (a.e. form)**: for `0 ≤ x₀`, `0` solves the Riccati equation on
`[0, x₀]` iff `Q = 0` almost everywhere on `[0, x₀]`. -/
theorem isMatrixRiccatiSolOn_zero_iff_ae_zero {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    IsMatrixRiccatiSolOn A B P Q 0 x₀ ↔ Q =ᵐ[volume.restrict (Icc 0 x₀)] 0 := by
  rw [isMatrixRiccatiSolOn_iff]
  have h0_ac : AbsolutelyContinuousOnInterval (0 : ℝ → Matrix n m 𝕜) 0 x₀ :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  have h0d : ∀ t : ℝ, HasDerivAt (0 : ℝ → Matrix n m 𝕜) 0 t := fun t ↦
    hasDerivAt_iff_tendsto.mpr (by simp)
  constructor
  · rintro ⟨_, _, hd⟩; filter_upwards [hd] with t ht
    simpa only [Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_add] using
      ht.unique (h0d t)
  · intro hQ0; refine ⟨hx₀, h0_ac, ?_⟩; filter_upwards [hQ0] with t ht
    simpa only [Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_add, ht] using
      h0d t

/-- **Zero-forcing dichotomy (continuous form)**: for `0 < x₀` and continuous `Q`, `0` solves
the Riccati equation on `[0, x₀]` iff `EqOn Q 0 (Icc 0 x₀)`. -/
theorem isMatrixRiccatiSolOn_zero_iff_eqOn_zero {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hQ : ContinuousOn Q (Icc 0 x₀)) :
    IsMatrixRiccatiSolOn A B P Q 0 x₀ ↔ EqOn Q 0 (Icc 0 x₀) := by
  rw [isMatrixRiccatiSolOn_zero_iff_ae_zero hx₀.le]
  exact ⟨fun hae ↦ Measure.eqOn_Icc_of_ae_eq volume hx₀.ne hae hQ continuousOn_const,
    fun heq ↦ ae_restrict_of_forall_mem measurableSet_Icc heq⟩

end RiccatiPredicates

/-! ### Compatibility, trace-determinant link, local existence, and full Radon equivalence -/

section RadonEquivalence

variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [RCLike 𝕜]

private lemma radonBlockLeft_mul_skewRadonJ {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} (t : ℝ) :
    radonBlockLeft A B P Q t * skewRadonJ m n 𝕜 +
      skewRadonJ m n 𝕜 * radonBlockRight A B P Q t = 0 := by
  simp [radonBlockLeft_def, radonBlockRight_def, skewRadonJ, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add]

private lemma dyson_radonBlockLeft_mul_skewRadonJ {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} {b x : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b)
    (hx : x ∈ Icc 0 b) :
    TauCeti.dysonSeries (radonBlockLeft A B P Q) x * skewRadonJ m n 𝕜 *
      TauCeti.dysonSeriesLeft (radonBlockRight A B P Q) x = skewRadonJ m n 𝕜 := by
  have hm := isBoundedIntegrableOn_radonBlockRight hA hB hP hQ
  have hn := isBoundedIntegrableOn_radonBlockLeft hA hB hP hQ
  let H : ℝ → Matrix (m ⊕ n) (n ⊕ m) 𝕜 := fun s ↦
    TauCeti.dysonSeries (radonBlockLeft A B P Q) s * skewRadonJ m n 𝕜 *
      TauCeti.dysonSeriesLeft (radonBlockRight A B P Q) s
  have hH_ac : AbsolutelyContinuousOnInterval H 0 b :=
    ac_matrix_mul (ac_matrix_mul (PeanoBaker.absolutelyContinuousOnInterval_dysonSeries hn)
      ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval))
      (PeanoBaker.absolutelyContinuousOnInterval_dysonSeriesLeft hm)
  have hH_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 b), HasDerivAt H 0 s := by
    filter_upwards [PeanoBaker.ae_hasDerivAt_dysonSeries_of_isBoundedIntegrableOn hn,
      PeanoBaker.ae_hasDerivAt_dysonSeriesLeft_of_isBoundedIntegrableOn hm] with s hF hE
    have hFJ : HasDerivAt (fun r ↦ TauCeti.dysonSeries (radonBlockLeft A B P Q) r *
        skewRadonJ m n 𝕜)
        (TauCeti.dysonSeries (radonBlockLeft A B P Q) s * radonBlockLeft A B P Q s *
          skewRadonJ m n 𝕜) s := by
      simpa only [Matrix.mul_zero, add_zero] using
        hasDerivAt_matrix_mul hF (hasDerivAt_const s (skewRadonJ m n 𝕜))
    refine (hasDerivAt_matrix_mul hFJ hE).congr_deriv ?_
    calc TauCeti.dysonSeries (radonBlockLeft A B P Q) s * radonBlockLeft A B P Q s *
          skewRadonJ m n 𝕜 * TauCeti.dysonSeriesLeft (radonBlockRight A B P Q) s +
        TauCeti.dysonSeries (radonBlockLeft A B P Q) s * skewRadonJ m n 𝕜 *
          (radonBlockRight A B P Q s * TauCeti.dysonSeriesLeft (radonBlockRight A B P Q) s)
      _ = TauCeti.dysonSeries (radonBlockLeft A B P Q) s *
          (radonBlockLeft A B P Q s * skewRadonJ m n 𝕜 +
            skewRadonJ m n 𝕜 * radonBlockRight A B P Q s) *
          TauCeti.dysonSeriesLeft (radonBlockRight A B P Q) s := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [radonBlockLeft_mul_skewRadonJ s, Matrix.mul_zero, Matrix.zero_mul]
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := H) hA.le (integrableOn_zero (μ := volume))).mp ⟨hH_ac, hH_deriv⟩ x hx
  simpa only [H, TauCeti.dysonSeries_zero, TauCeti.dysonSeriesLeft_zero, Matrix.one_mul,
    Matrix.mul_one, intervalIntegral.integral_zero, add_zero] using heq

private lemma fromCols_radonLeft_mul_dysonRight {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜) {b x : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b)
    (hx : x ∈ Icc 0 b) :
    Matrix.fromCols (radonLeftSnd A B P Q W₀ x) (-radonLeftFst A B P Q W₀ x) *
      TauCeti.dysonSeriesLeft (radonBlockRight A B P Q) x =
      Matrix.fromCols (1 : Matrix n n 𝕜) (-W₀) := by
  have hcols := congrArg (fun M ↦ Matrix.fromCols W₀ (1 : Matrix n n 𝕜) * M)
    (dyson_radonBlockLeft_mul_skewRadonJ hA hB hP hQ hx)
  have h1 : Matrix.fromCols W₀ (1 : Matrix n n 𝕜) *
      (TauCeti.dysonSeries (radonBlockLeft A B P Q) x * skewRadonJ m n 𝕜 *
        TauCeti.dysonSeriesLeft (radonBlockRight A B P Q) x) =
      Matrix.fromCols (radonLeftSnd A B P Q W₀ x) (-radonLeftFst A B P Q W₀ x) *
        TauCeti.dysonSeriesLeft (radonBlockRight A B P Q) x := by
    calc Matrix.fromCols W₀ (1 : Matrix n n 𝕜) *
          (TauCeti.dysonSeries (radonBlockLeft A B P Q) x * skewRadonJ m n 𝕜 *
            TauCeti.dysonSeriesLeft (radonBlockRight A B P Q) x)
      _ = Matrix.fromCols (radonLeftFst A B P Q W₀ x) (radonLeftSnd A B P Q W₀ x) *
            skewRadonJ m n 𝕜 * TauCeti.dysonSeriesLeft (radonBlockRight A B P Q) x := by
          simp only [fromCols_radonLeftFst_radonLeftSnd, radonLeftMat_def, Matrix.mul_assoc]
      _ = Matrix.fromCols (radonLeftSnd A B P Q W₀ x) (-radonLeftFst A B P Q W₀ x) *
            TauCeti.dysonSeriesLeft (radonBlockRight A B P Q) x := by
          rw [skewRadonJ, Matrix.fromCols_mul_fromBlocks]; simp
  have h2 : Matrix.fromCols W₀ (1 : Matrix n n 𝕜) * skewRadonJ m n 𝕜 =
      Matrix.fromCols (1 : Matrix n n 𝕜) (-W₀) := by
    rw [skewRadonJ, Matrix.fromCols_mul_fromBlocks]; simp
  rwa [h1, h2] at hcols

/-- **Algebraic compatibility**: `U₂(x) * W₁(x) - U₁(x) * W₂(x) = 0` for all `x ∈ [0, b]`. -/
theorem radon_compatibility {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜) {b x : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b)
    (hx : x ∈ Icc 0 b) :
    radonLeftSnd A B P Q W₀ x * radonRightTop A B P Q W₀ x -
      radonLeftFst A B P Q W₀ x * radonRightBot A B P Q W₀ x = 0 := by
  have h := congrArg (· * Matrix.fromRows W₀ (1 : Matrix m m 𝕜))
    (fromCols_radonLeft_mul_dysonRight W₀ hA hB hP hQ hx)
  rw [Matrix.mul_assoc, ← radonRightMat_def, ← fromRows_radonRightTop_radonRightBot,
    Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows] at h
  simpa [sub_eq_add_neg, add_comm] using h

/-- **Trace-determinant identity**:
`(radonLeftSnd ... x).det = exp (-∫ (tr A + tr B)) * (radonRightBot ... x).det`. -/
theorem det_radonLeftSnd_eq {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜) {b x : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b)
    (hx : x ∈ Icc 0 b) :
    (radonLeftSnd A B P Q W₀ x).det =
      NormedSpace.exp (-∫ t in (0 : ℝ)..x, ((A t).trace + (B t).trace)) *
        (radonRightBot A B P Q W₀ x).det := by
  have hm := isBoundedIntegrableOn_radonBlockRight hA hB hP hQ
  have hrow := fromCols_radonLeft_mul_dysonRight W₀ hA hB hP hQ hx
  set Φ := TauCeti.dysonSeriesLeft (radonBlockRight A B P Q) x
  let L : Matrix (n ⊕ m) (n ⊕ m) 𝕜 :=
    Matrix.fromBlocks (radonLeftSnd A B P Q W₀ x) (-radonLeftFst A B P Q W₀ x) 0 1
  let R : Matrix (n ⊕ m) (n ⊕ m) 𝕜 := Matrix.fromBlocks 1 W₀ 0 1
  have hLΦ : L * Φ = Matrix.fromBlocks (1 : Matrix n n 𝕜) (-W₀) Φ.toBlocks₂₁ Φ.toBlocks₂₂ := by
    have hbot : Matrix.fromCols (0 : Matrix m n 𝕜) (1 : Matrix m m 𝕜) * Φ =
        Matrix.fromCols Φ.toBlocks₂₁ Φ.toBlocks₂₂ := by
      rw [← Matrix.fromBlocks_toBlocks Φ, Matrix.fromCols_mul_fromBlocks]; simp
    have hL_eq : L = Matrix.fromRows
        (Matrix.fromCols (radonLeftSnd A B P Q W₀ x) (-radonLeftFst A B P Q W₀ x))
        (Matrix.fromCols 0 (1 : Matrix m m 𝕜)) := by simp [L]
    rw [hL_eq, Matrix.fromRows_mul, hrow, hbot, Matrix.fromRows_fromCols_eq_fromBlocks]
  have hbotR : Φ.toBlocks₂₁ * W₀ + Φ.toBlocks₂₂ = radonRightBot A B P Q W₀ x := by
    have h : (Φ * Matrix.fromRows W₀ (1 : Matrix m m 𝕜)).toRows₂ =
        radonRightBot A B P Q W₀ x := rfl
    rw [← Matrix.fromBlocks_toBlocks Φ, Matrix.fromBlocks_mul_fromRows, Matrix.toRows₂_fromRows,
      Matrix.mul_one] at h
    exact h
  have hLΦR : L * Φ * R =
      Matrix.fromBlocks (1 : Matrix n n 𝕜) 0 Φ.toBlocks₂₁ (radonRightBot A B P Q W₀ x) := by
    rw [hLΦ]; simp [R, Matrix.fromBlocks_multiply, hbotR]
  have hdet_eq := congrArg Matrix.det hLΦR
  rw [Matrix.det_mul, Matrix.det_mul, show L.det = (radonLeftSnd A B P Q W₀ x).det by simp [L],
    show R.det = 1 by simp [R], mul_one, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    one_mul] at hdet_eq
  have hdetΦ : Φ.det = NormedSpace.exp (∫ t in (0 : ℝ)..x, ((A t).trace + (B t).trace)) := by
    refine (Matrix.det_dysonSeriesLeft_of_isBoundedIntegrableOn hm hx).trans
      (congrArg NormedSpace.exp (intervalIntegral.integral_congr fun t _ ↦ ?_))
    simp [radonBlockRight_def, Matrix.trace, Fintype.sum_sum_type]
  rw [hdetΦ] at hdet_eq
  set τ : 𝕜 := ∫ t in (0 : ℝ)..x, ((A t).trace + (B t).trace)
  calc (radonLeftSnd A B P Q W₀ x).det
    _ = ((radonLeftSnd A B P Q W₀ x).det * NormedSpace.exp τ) * NormedSpace.exp (-τ) := by
        rw [mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.all τ (-τ)), add_neg_cancel,
          NormedSpace.exp_zero, mul_one]
    _ = NormedSpace.exp (-τ) * (radonRightBot A B P Q W₀ x).det := by rw [hdet_eq, mul_comm]

/-- Invertibility equivalence of `radonLeftSnd` and `radonRightBot` at `x ∈ [0, b]`. -/
theorem isUnit_radonLeftSnd_iff_isUnit_radonRightBot {A : ℝ → Matrix n n 𝕜}
    {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜}
    (W₀ : Matrix n m 𝕜) {b x : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b)
    (hx : x ∈ Icc 0 b) :
    IsUnit (radonLeftSnd A B P Q W₀ x) ↔ IsUnit (radonRightBot A B P Q W₀ x) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    det_radonLeftSnd_eq W₀ hA hB hP hQ hx]
  exact IsUnit.mul_iff.trans (and_iff_right (NormedSpace.isUnit_exp _))

/-- Equality `W₁(x) * W₂(x)⁻¹ = U₂(x)⁻¹ * U₁(x)` whenever `W₂(x)` is invertible. -/
theorem radonRight_eq_radonLeft {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜) {b x : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b)
    (hx : x ∈ Icc 0 b) (hW₂ : IsUnit (radonRightBot A B P Q W₀ x)) :
    radonRightTop A B P Q W₀ x * (radonRightBot A B P Q W₀ x)⁻¹ =
      (radonLeftSnd A B P Q W₀ x)⁻¹ * radonLeftFst A B P Q W₀ x := by
  have hU₂ := (isUnit_radonLeftSnd_iff_isUnit_radonRightBot W₀ hA hB hP hQ hx).mpr hW₂
  have hdetU := (Matrix.isUnit_iff_isUnit_det _).mp hU₂
  have hdetW := (Matrix.isUnit_iff_isUnit_det _).mp hW₂
  have hcomp := sub_eq_zero.mp (radon_compatibility W₀ hA hB hP hQ hx)
  have h1 := congrArg (fun M ↦ (radonLeftSnd A B P Q W₀ x)⁻¹ * M *
    (radonRightBot A B P Q W₀ x)⁻¹) hcomp
  simpa only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hdetU,
    Matrix.mul_nonsing_inv_cancel_right _ _ hdetW] using h1

/-- **Local invertibility**: for `0 < b`, there exists `δ ∈ (0, b]` with `radonRightBot`
invertible on `[0, δ]`. -/
theorem exists_pos_isUnit_radonRightBot {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜) {b : ℝ} (hb : 0 < b)
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    ∃ δ ∈ Ioc 0 b, ∀ x ∈ Icc 0 δ, IsUnit (radonRightBot A B P Q W₀ x) := by
  have hdet_cont : ContinuousOn (fun x ↦ (radonRightBot A B P Q W₀ x).det) (Icc 0 b) := by
    have hcont_det : Continuous (Matrix.det : Matrix m m 𝕜 → 𝕜) := by
      rw [Matrix.linftyOpTopologicalSpace_eq m m 𝕜]; exact continuous_id.matrix_det
    exact hcont_det.comp_continuousOn (continuousOn_radonRightBot W₀ hA hB hP hQ)
  have hev := (hdet_cont 0 ⟨le_rfl, hb.le⟩).eventually_ne
    (by simp : (radonRightBot A B P Q W₀ 0).det ≠ 0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨min b (ε / 2), ⟨lt_min hb (half_pos hε), min_le_left _ _⟩, fun x hx ↦ ?_⟩
  have hdist : dist x 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact (hx.2.trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  have hxb : x ∈ Icc 0 b := ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (hball hdist hxb))

/-- Local Lipschitz continuity of matrix inversion on `{M : Matrix m m 𝕜 | IsUnit M}`. -/
theorem locallyLipschitzOn_isUnit_inv :
    LocallyLipschitzOn {M : Matrix m m 𝕜 | IsUnit M} Inv.inv := by
  intro M hM
  have hinv_eq : (Inv.inv : Matrix m m 𝕜 → Matrix m m 𝕜) = Ring.inverse :=
    funext Matrix.nonsing_inv_eq_ringInverse
  obtain ⟨K, U, hU, hLip⟩ := (hasStrictFDerivAt_ringInverse (𝕜 := ℝ) hM.unit).exists_lipschitzOnWith
  exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hinv_eq ▸ hLip⟩

/-- Derivative along a curve at a unit matrix:
`HasDerivAt (fun s ↦ (X s)⁻¹) (-(X t)⁻¹ * X' * (X t)⁻¹) t`. -/
theorem hasDerivAt_matrix_inv_of_hasDerivAt {X : ℝ → Matrix m m 𝕜} {X' : Matrix m m 𝕜} {t : ℝ}
    (hX : HasDerivAt X X' t) (hXt : IsUnit (X t)) :
    HasDerivAt (fun s ↦ (X s)⁻¹) (-(X t)⁻¹ * X' * (X t)⁻¹) t := by
  have hinv_eq : (Inv.inv : Matrix m m 𝕜 → Matrix m m 𝕜) = Ring.inverse :=
    funext Matrix.nonsing_inv_eq_ringInverse
  have hd := (hasFDerivAt_ringInverse (𝕜 := ℝ) hXt.unit).comp_hasDerivAt t hX
  rw [← hinv_eq] at hd
  refine hd.congr_deriv ?_
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, IsUnit.unit_spec,
    Matrix.coe_units_inv, neg_mul]

/-- **Sufficiency for Radon equivalence**: invertibility of `radonRightBot` on `[0, x₀]`
(`x₀ ∈ [0, b]`) yields a Carathéodory solution `W₁ * W₂⁻¹` with initial value `W₀`. -/
theorem isMatrixRiccatiSolOn_radonQuotient {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜) {b x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b)
    (hx₀ : x₀ ∈ Icc 0 b) (hunit : ∀ x ∈ Icc 0 x₀, IsUnit (radonRightBot A B P Q W₀ x)) :
    (radonRightTop A B P Q W₀ 0 * (radonRightBot A B P Q W₀ 0)⁻¹ = W₀) ∧
      IsMatrixRiccatiSolOn A B P Q
        (fun x ↦ radonRightTop A B P Q W₀ x * (radonRightBot A B P Q W₀ x)⁻¹) x₀ := by
  refine ⟨by simp, hx₀.1, ?_, ?_⟩
  · have hsub : uIcc 0 x₀ ⊆ uIcc 0 b := by
      rw [uIcc_of_le hx₀.1, uIcc_of_le hA.le]; exact Icc_subset_Icc_right hx₀.2
    exact ac_matrix_mul ((absolutelyContinuousOnInterval_radonRightTop W₀ hA hB hP hQ).mono hsub)
      (locallyLipschitzOn_isUnit_inv.comp_absolutelyContinuousOnInterval
        (fun x hx ↦ hunit x (uIcc_of_le hx₀.1 ▸ hx))
        ((absolutelyContinuousOnInterval_radonRightBot W₀ hA hB hP hQ).mono hsub))
  · have hsub_icc : Icc 0 x₀ ⊆ Icc 0 b := Icc_subset_Icc_right hx₀.2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc
        (ae_hasDerivAt_radonRightTop W₀ hA hB hP hQ),
      ae_restrict_of_ae_restrict_of_subset hsub_icc
        (ae_hasDerivAt_radonRightBot W₀ hA hB hP hQ),
      ae_restrict_mem measurableSet_Icc] with x hx1 hx2 hx
    have hdetW := (Matrix.isUnit_iff_isUnit_det _).mp (hunit x hx)
    refine (hasDerivAt_matrix_mul hx1 (hasDerivAt_matrix_inv_of_hasDerivAt hx2
      (hunit x hx))).congr_deriv ?_
    set W₁ := radonRightTop A B P Q W₀ x
    set W₂ := radonRightBot A B P Q W₀ x
    have hcancel : W₁ * (-(W₂⁻¹) * (P x * W₁ + B x * W₂) * W₂⁻¹) =
        -(W₁ * W₂⁻¹ * (P x * W₁ + B x * W₂) * W₂⁻¹) := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    rw [hcancel]
    calc (A x * W₁ + Q x * W₂) * W₂⁻¹ + -(W₁ * W₂⁻¹ * (P x * W₁ + B x * W₂) * W₂⁻¹)
      _ = A x * (W₁ * W₂⁻¹) + Q x * (W₂ * W₂⁻¹) -
            (W₁ * W₂⁻¹) * P x * (W₁ * W₂⁻¹) - (W₁ * W₂⁻¹) * B x * (W₂ * W₂⁻¹) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, sub_eq_add_neg]; abel
      _ = A x * (W₁ * W₂⁻¹) - (W₁ * W₂⁻¹) * B x - (W₁ * W₂⁻¹) * P x * (W₁ * W₂⁻¹) + Q x := by
          rw [Matrix.mul_nonsing_inv _ hdetW, Matrix.mul_one, Matrix.mul_one]; abel

/-- Classical `C¹` regularity of the Radon quotient for continuous `A, B, P, Q` on `[0, x₀]`. -/
theorem isClassicalMatrixRiccatiSolOn_radonQuotient {A : ℝ → Matrix n n 𝕜}
    {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜)
    {b x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b)
    (hx₀ : x₀ ∈ Icc 0 b) (hunit : ∀ x ∈ Icc 0 x₀, IsUnit (radonRightBot A B P Q W₀ x))
    (hAc : ContinuousOn A (Icc 0 x₀)) (hBc : ContinuousOn B (Icc 0 x₀))
    (hPc : ContinuousOn P (Icc 0 x₀)) (hQc : ContinuousOn Q (Icc 0 x₀)) :
    IsClassicalMatrixRiccatiSolOn A B P Q
      (fun x ↦ radonRightTop A B P Q W₀ x * (radonRightBot A B P Q W₀ x)⁻¹) x₀ :=
  (isMatrixRiccatiSolOn_radonQuotient W₀ hA hB hP hQ hx₀ hunit).2
    |>.isClassicalMatrixRiccatiSolOn_of_continuousOn hAc hBc hPc hQc

private lemma riccati_radon_lift {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} {W : ℝ → Matrix n m 𝕜}
    (W₀ : Matrix n m 𝕜) {b x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b)
    (hx₀ : x₀ ∈ Icc 0 b) (hW0 : W 0 = W₀) (hW : IsMatrixRiccatiSolOn A B P Q W x₀) :
    let K : ℝ → Matrix m m 𝕜 := fun s ↦ P s * W s + B s
    PeanoBaker.IsBoundedIntegrableOn K 0 x₀ ∧
      EqOn (fun x ↦ Matrix.fromRows (W x * TauCeti.dysonSeriesLeft K x)
          (TauCeti.dysonSeriesLeft K x))
        (radonRightMat A B P Q W₀) (Icc 0 x₀) := by
  have hsub_icc : Icc 0 x₀ ⊆ Icc 0 b := Icc_subset_Icc_right hx₀.2
  have hW_cont : ContinuousOn W (Icc 0 x₀) :=
    hW.2.1.continuousOn'.mono (uIcc_of_le hx₀.1).symm.subset
  have hWb := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀.1 hW_cont
  let K : ℝ → Matrix m m 𝕜 := fun s ↦ P s * W s + B s
  have hK : PeanoBaker.IsBoundedIntegrableOn K 0 x₀ :=
    (isBoundedIntegrableOn_matrix_mul (hP.mono_Icc hx₀.1 hsub_icc) hWb).add
      (hB.mono_Icc hx₀.1 hsub_icc)
  refine ⟨hK, ?_⟩
  let W₂' := TauCeti.dysonSeriesLeft K
  let W₁' : ℝ → Matrix n m 𝕜 := fun x ↦ W x * W₂' x
  let Z' : ℝ → Matrix (n ⊕ m) m 𝕜 := fun x ↦ Matrix.fromRows (W₁' x) (W₂' x)
  have hZ'_ac : AbsolutelyContinuousOnInterval Z' 0 x₀ :=
    ac_fromRows
      (ac_matrix_mul hW.2.1 (PeanoBaker.absolutelyContinuousOnInterval_dysonSeriesLeft hK))
      (PeanoBaker.absolutelyContinuousOnInterval_dysonSeriesLeft hK)
  have hZ'_0 : Z' 0 = Matrix.fromRows W₀ (1 : Matrix m m 𝕜) := by
    ext (i | i) j <;> simp [Z', W₁', W₂', hW0]
  have hZ'_deriv : ∀ᵐ x ∂volume.restrict (Icc 0 x₀),
      HasDerivAt Z' (radonBlockRight A B P Q x * Z' x + 0) x := by
    filter_upwards [hW.2.2, PeanoBaker.ae_hasDerivAt_dysonSeriesLeft_of_isBoundedIntegrableOn hK]
      with x hxW hxW₂
    have hxW₁ : HasDerivAt W₁' (A x * W₁' x + Q x * W₂' x) x := by
      refine (hasDerivAt_matrix_mul hxW hxW₂).congr_deriv ?_
      simp only [W₁', W₂', K, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    have hxW₂' : HasDerivAt W₂' (P x * W₁' x + B x * W₂' x) x := by
      refine hxW₂.congr_deriv ?_; simp only [W₁', W₂', K, Matrix.add_mul, Matrix.mul_assoc]
    refine (hasDerivAt_fromRows hxW₁ hxW₂').congr_deriv ?_
    change Matrix.fromRows (A x * W₁' x + Q x * W₂' x) (P x * W₁' x + B x * W₂' x) = _
    rw [radonBlockRight_def, Matrix.fromBlocks_mul_fromRows, add_zero]
  have hm := isBoundedIntegrableOn_radonBlockRight (hA.mono_Icc hx₀.1 hsub_icc)
    (hB.mono_Icc hx₀.1 hsub_icc) (hP.mono_Icc hx₀.1 hsub_icc) (hQ.mono_Icc hx₀.1 hsub_icc)
  have hZ'_sol := (Matrix.ac_ae_hasDerivAt_linearLeft_iff (F := 0) (U := Z')
    (C := Matrix.fromRows W₀ (1 : Matrix m m 𝕜)) hm (integrableOn_zero (μ := volume))).mp
    ⟨hZ'_ac, hZ'_0, hZ'_deriv⟩
  intro x hx
  have hsol_x := hZ'_sol hx
  simpa only [Matrix.linearLeftSol_def, Pi.zero_apply, Matrix.mul_zero,
    intervalIntegral.integral_zero, add_zero, radonRightMat_def] using hsol_x

/-- **Necessity and uniqueness for Radon equivalence**: any Carathéodory solution `W` on
`[0, x₀]` with `W 0 = W₀` forces `radonRightBot` to be invertible on `[0, x₀]` and equals both
Radon quotients. -/
theorem eqOn_radonQuotient_of_isMatrixRiccatiSolOn {A : ℝ → Matrix n n 𝕜}
    {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜}
    {W : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜) {b x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b)
    (hx₀ : x₀ ∈ Icc 0 b) (hW0 : W 0 = W₀) (hW : IsMatrixRiccatiSolOn A B P Q W x₀) :
    (∀ x ∈ Icc 0 x₀, IsUnit (radonRightBot A B P Q W₀ x)) ∧
      (∀ x ∈ Icc 0 x₀, W x = radonRightTop A B P Q W₀ x * (radonRightBot A B P Q W₀ x)⁻¹) ∧
      (∀ x ∈ Icc 0 x₀, W x = (radonLeftSnd A B P Q W₀ x)⁻¹ * radonLeftFst A B P Q W₀ x) := by
  obtain ⟨hK, hZ_eq⟩ := riccati_radon_lift W₀ hA hB hP hQ hx₀ hW0 hW
  have hW₁_eq : ∀ x ∈ Icc 0 x₀, W x * TauCeti.dysonSeriesLeft (fun s ↦ P s * W s + B s) x =
      radonRightTop A B P Q W₀ x := fun x hx ↦ by
    simpa only [Matrix.toRows₁_fromRows, radonRightTop_def] using
      congrArg Matrix.toRows₁ (hZ_eq hx)
  have hW₂_eq : ∀ x ∈ Icc 0 x₀, TauCeti.dysonSeriesLeft (fun s ↦ P s * W s + B s) x =
      radonRightBot A B P Q W₀ x := fun x hx ↦ by
    simpa only [Matrix.toRows₂_fromRows, radonRightBot_def] using
      congrArg Matrix.toRows₂ (hZ_eq hx)
  have hunit : ∀ x ∈ Icc 0 x₀, IsUnit (radonRightBot A B P Q W₀ x) := fun x hx ↦ by
    rw [← hW₂_eq x hx]; exact PeanoBaker.isUnit_dysonSeriesLeft_of_isBoundedIntegrableOn hK hx
  have hquot : ∀ x ∈ Icc 0 x₀,
      W x = radonRightTop A B P Q W₀ x * (radonRightBot A B P Q W₀ x)⁻¹ := fun x hx ↦ by
    have hdetW := (Matrix.isUnit_iff_isUnit_det _).mp (hunit x hx)
    rw [← hW₁_eq x hx, ← hW₂_eq x hx]
    exact (Matrix.mul_nonsing_inv_cancel_right _ _ (by rwa [hW₂_eq x hx])).symm
  refine ⟨hunit, hquot, fun x hx ↦ ?_⟩
  rw [hquot x hx,
    radonRight_eq_radonLeft W₀ hA hB hP hQ (Icc_subset_Icc_right hx₀.2 hx) (hunit x hx)]

/-- **Full Radon equivalence**: on `[0, x₀]` (`x₀ ∈ [0, b]`), the Riccati problem with
`W 0 = W₀` has a Carathéodory solution iff `radonRightBot ... x` is invertible on `[0, x₀]`. -/
theorem exists_isMatrixRiccatiSolOn_iff_forall_isUnit {A : ℝ → Matrix n n 𝕜}
    {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜}
    (W₀ : Matrix n m 𝕜) {b x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b)
    (hx₀ : x₀ ∈ Icc 0 b) :
    (∃ W : ℝ → Matrix n m 𝕜, W 0 = W₀ ∧ IsMatrixRiccatiSolOn A B P Q W x₀) ↔
      ∀ x ∈ Icc 0 x₀, IsUnit (radonRightBot A B P Q W₀ x) :=
  ⟨fun ⟨_, hW0, hW⟩ ↦ (eqOn_radonQuotient_of_isMatrixRiccatiSolOn W₀ hA hB hP hQ hx₀ hW0 hW).1,
    fun hunit ↦ ⟨_, (isMatrixRiccatiSolOn_radonQuotient W₀ hA hB hP hQ hx₀ hunit).1,
      (isMatrixRiccatiSolOn_radonQuotient W₀ hA hB hP hQ hx₀ hunit).2⟩⟩

end RadonEquivalence

/-! ### Unification Bridges to `PaperLib.Analysis.ODE.MatrixRiccati` -/

section ClassicalODEBridge

/-- **Classical Riccati unification over `[RCLike 𝕜]`**: `Matrix.IsClassicalMatrixRiccatiSolOn`
on `[0, x₀]` coincides with `0 ≤ x₀ ∧ ODE.IsMatrixRiccatiSolOnOver B P Q A W (Icc 0 x₀)`. -/
theorem isClassicalMatrixRiccatiSolOn_iff_odeOver {n m 𝕜 : Type*}
    [Fintype n] [Fintype m] [RCLike 𝕜]
    (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Q : ℝ → Matrix n m 𝕜)
    (W : ℝ → Matrix n m 𝕜) (x₀ : ℝ) :
    IsClassicalMatrixRiccatiSolOn A B P Q W x₀ ↔
      0 ≤ x₀ ∧ ODE.IsMatrixRiccatiSolOnOver B P Q A W (Icc 0 x₀) := by
  constructor
  · rintro ⟨hx₀, hW⟩
    refine ⟨hx₀, fun t ht ↦ ?_⟩
    have hd : HasDerivWithinAt W
        (Q t + A t * W t - W t * B t - W t * P t * W t) (Icc 0 x₀) t :=
      (hW t ht).congr_deriv (by simp only [sub_eq_add_neg]; abel)
    convert hd
    exact (Matrix.linftyOpTopologicalSpace_eq n m 𝕜).symm
  · rintro ⟨hx₀, hW⟩
    refine ⟨hx₀, fun t ht ↦ ?_⟩
    have hd : HasDerivWithinAt W
        (A t * W t - W t * B t - W t * P t * W t + Q t) (Icc 0 x₀) t := by
      convert hW t ht using 1
      · exact Matrix.linftyOpTopologicalSpace_eq n m 𝕜
      · simp only [sub_eq_add_neg]; abel
    exact hd

/-- **Classical Riccati unification over `ℝ`**: `Matrix.IsClassicalMatrixRiccatiSolOn` on
`[0, x₀]` coincides with `0 ≤ x₀ ∧ ODE.IsMatrixRiccatiSolOn B P Q A W (Icc 0 x₀)`. -/
theorem isClassicalMatrixRiccatiSolOn_iff_ode {n m : Type*} [Fintype n] [Fintype m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix m m ℝ)
    (P : ℝ → Matrix m n ℝ) (Q : ℝ → Matrix n m ℝ)
    (W : ℝ → Matrix n m ℝ) (x₀ : ℝ) :
    IsClassicalMatrixRiccatiSolOn A B P Q W x₀ ↔
      0 ≤ x₀ ∧ ODE.IsMatrixRiccatiSolOn B P Q A W (Icc 0 x₀) :=
  isClassicalMatrixRiccatiSolOn_iff_odeOver A B P Q W x₀

/-- **Carathéodory–classical–`ODE` unification over `[RCLike 𝕜]`**: when `A, B, P, Q` are
continuous on `[0, x₀]` (`0 ≤ x₀`), Carathéodory solutions `Matrix.IsMatrixRiccatiSolOn` coincide
with `ODE.IsMatrixRiccatiSolOnOver B P Q A W (Icc 0 x₀)`. -/
theorem isMatrixRiccatiSolOn_iff_odeOver_of_continuousOn {n m 𝕜 : Type*}
    [Fintype n] [Fintype m] [RCLike 𝕜]
    {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜}
    {W : ℝ → Matrix n m 𝕜} {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hA : ContinuousOn A (Icc 0 x₀)) (hB : ContinuousOn B (Icc 0 x₀))
    (hP : ContinuousOn P (Icc 0 x₀)) (hQ : ContinuousOn Q (Icc 0 x₀)) :
    IsMatrixRiccatiSolOn A B P Q W x₀ ↔ ODE.IsMatrixRiccatiSolOnOver B P Q A W (Icc 0 x₀) := by
  refine ⟨fun hW ↦ (isClassicalMatrixRiccatiSolOn_iff_odeOver A B P Q W x₀).mp
      (hW.isClassicalMatrixRiccatiSolOn_of_continuousOn hA hB hP hQ) |>.2,
    fun hW ↦ ((isClassicalMatrixRiccatiSolOn_iff_odeOver A B P Q W x₀).mpr
      ⟨hx₀, hW⟩).isMatrixRiccatiSolOn
      (PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀ hA)
      (PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀ hB)
      (PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀ hP)
      (PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀ hQ)⟩

/-- **Carathéodory–classical–`ODE` unification over `ℝ`**: when `A, B, P, Q` are continuous on
`[0, x₀]` (`0 ≤ x₀`), `Matrix.IsMatrixRiccatiSolOn A B P Q W x₀` holds if and only if
`ODE.IsMatrixRiccatiSolOn B P Q A W (Icc 0 x₀)`. -/
theorem isMatrixRiccatiSolOn_iff_ode_of_continuousOn {n m : Type*} [Fintype n] [Fintype m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix m m ℝ}
    {P : ℝ → Matrix m n ℝ} {Q : ℝ → Matrix n m ℝ}
    {W : ℝ → Matrix n m ℝ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hA : ContinuousOn A (Icc 0 x₀)) (hB : ContinuousOn B (Icc 0 x₀))
    (hP : ContinuousOn P (Icc 0 x₀)) (hQ : ContinuousOn Q (Icc 0 x₀)) :
    IsMatrixRiccatiSolOn A B P Q W x₀ ↔ ODE.IsMatrixRiccatiSolOn B P Q A W (Icc 0 x₀) :=
  isMatrixRiccatiSolOn_iff_odeOver_of_continuousOn hx₀ hA hB hP hQ

/-- **Radon linear system bridge**: for continuous real coefficients `A, B, P, Q` on `[0, x₀]`,
`(radonRightBot A B P Q W₀, radonRightTop A B P Q W₀)` solves `ODE.IsRadonLinearSolOn B P Q A`
on `Icc 0 x₀`. -/
theorem isRadonLinearSolOn_radonRight_of_continuousOn {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix m m ℝ}
    {P : ℝ → Matrix m n ℝ} {Q : ℝ → Matrix n m ℝ}
    (W₀ : Matrix n m ℝ) {x₀ : ℝ}
    (hA : ContinuousOn A (Icc 0 x₀)) (hB : ContinuousOn B (Icc 0 x₀))
    (hP : ContinuousOn P (Icc 0 x₀)) (hQ : ContinuousOn Q (Icc 0 x₀)) :
    ODE.IsRadonLinearSolOn B P Q A (radonRightBot A B P Q W₀) (radonRightTop A B P Q W₀)
      (Icc 0 x₀) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hd := (hasDerivWithinAt_radonRightBot_of_continuousOn W₀ hA hB hP hQ ht).congr_deriv
      (add_comm _ _)
    convert hd
    exact (Matrix.linftyOpTopologicalSpace_eq m m ℝ).symm
  · have hd := (hasDerivWithinAt_radonRightTop_of_continuousOn W₀ hA hB hP hQ ht).congr_deriv
      (add_comm _ _)
    convert hd
    exact (Matrix.linftyOpTopologicalSpace_eq n m ℝ).symm

end ClassicalODEBridge

end Matrix

end
