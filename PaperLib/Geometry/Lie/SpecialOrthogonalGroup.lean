module

public import PaperLib.Geometry.Euclidean.CayleyTransform
public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Smooth Lie Group Structure on Real Special Orthogonal Groups

This module equips `Matrix.specialOrthogonalGroup n ℝ` over any finite index type `n` with an
explicit smooth ($C^\infty$) real Lie group structure modeled on
`EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2))` via left-translated orthogonal Cayley charts,
with respect to Mathlib's canonical product topology on matrices, scoped under
`Matrix.SpecialOrthogonalGroup.CayleyManifold`. It proves universal $C^k$ smoothness criteria for
maps into $\mathrm{SO}(n)$, shows that `Subtype.val` is a smooth immersion with tangent range
$P\mathfrak{so}(n)$, and records concrete low-dimensional degeneracy ($\mathrm{SO}(1)$) versus
three-dimensional non-commutativity ($\mathrm{SO}(3)$) witnesses.

## Main declarations

* `Matrix.contDiff_adjugate`, `Matrix.contDiffOn_inv_of_det_ne_zero`,
  `Matrix.contDiffOn_orthCayleyInv`, `Matrix.contDiffOn_orthCayley`,
  `Matrix.hasFDerivAt_orthCayley_zero`: $C^r$ smoothness of `Matrix.adjugate`, matrix inversion,
  `Matrix.orthCayleyInv`, and `Matrix.orthCayley`, and $D(\mathrm{Cay})_0 = -2\,\mathrm{id}$.
* `Matrix.skewAdjointEuclideanLinearEquiv`, `Matrix.specialOrthogonalChart`,
  `Matrix.SpecialOrthogonalGroup.CayleyManifold.instChartedSpaceSpecialOrthogonalGroup`,
  `Matrix.SpecialOrthogonalGroup.CayleyManifold.instIsManifoldSpecialOrthogonalGroup`,
  `Matrix.SpecialOrthogonalGroup.CayleyManifold.instLieGroupSpecialOrthogonalGroup`: Euclidean
  coordinates on $\mathfrak{so}(n)$, left-translated Cayley charts, and scoped smooth real Lie
  group instances on $\mathrm{SO}(n)$.
* `Matrix.contMDiff_subtypeVal`, `Matrix.contMDiffWithinAt_specialOrthogonalGroup_iff`,
  `Matrix.contMDiffAt_specialOrthogonalGroup_iff`, `Matrix.contMDiffOn_specialOrthogonalGroup_iff`,
  `Matrix.contMDiff_specialOrthogonalGroup_iff`, `Matrix.injective_mfderiv_subtypeVal`,
  `Matrix.isImmersion_subtypeVal`, `Matrix.range_mvfderiv_subtypeVal_specialOrthogonalGroup`:
  universal smoothness, smooth immersion, and tangent space $P\mathfrak{so}(n)$.
* `Matrix.subsingleton_specialOrthogonalGroup`,
  `Matrix.subsingleton_specialOrthogonalGroup_fin_one`,
  `Matrix.exists_mul_ne_mul_specialOrthogonalGroup_fin_three`: low-dimensional degeneracy vs.
  three-dimensional non-commutativity witnesses.

## References

* Albert Chern, Sadashige Ishida, *Area formula for spherical polygons via prequantization*,
  arXiv:2303.14555 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set WithLp
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Smoothness of Matrix Inversion and the Orthogonal Cayley Maps -/

namespace Matrix

section MatrixContDiffHelpers

open scoped Matrix.Norms.Elementwise

variable {n : Type*} [Fintype n]

private lemma contDiff_entry (i j : n) {r : ℕ∞ω} :
    ContDiff ℝ r (fun X : Matrix n n ℝ ↦ X i j) :=
  (contDiff_apply ℝ (fun _ : n ↦ ℝ) j).comp (contDiff_apply ℝ (fun _ : n ↦ n → ℝ) i)

private lemma contDiff_matrix_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {F : E → Matrix n n ℝ} (hF : ∀ i j, ContDiff ℝ r (fun x ↦ F x i j)) :
    ContDiff ℝ r F :=
  contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hF i j

private lemma contDiffOn_matrix_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {s : Set E} {F : E → Matrix n n ℝ}
    (hF : ∀ i j, ContDiffOn ℝ r (fun x ↦ F x i j) s) : ContDiffOn ℝ r F s :=
  contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ hF i j

private lemma contDiff_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {F G : E → Matrix n n ℝ} (hF : ContDiff ℝ r F) (hG : ContDiff ℝ r G) :
    ContDiff ℝ r (fun x ↦ F x * G x) :=
  contDiff_matrix_of_entries fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ ↦ ((contDiff_entry i k).comp hF).mul ((contDiff_entry k j).comp hG)

private lemma contDiffOn_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {s : Set E} {F G : E → Matrix n n ℝ}
    (hF : ContDiffOn ℝ r F s) (hG : ContDiffOn ℝ r G s) :
    ContDiffOn ℝ r (fun x ↦ F x * G x) s :=
  contDiffOn_matrix_of_entries fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun k _ ↦
      ((contDiff_entry i k).contDiffOn.comp hF (mapsTo_univ _ _)).mul
        ((contDiff_entry k j).contDiffOn.comp hG (mapsTo_univ _ _))

private lemma norm_mul_le_card_mul_norm (B C : Matrix n n ℝ) :
    ‖B * C‖ ≤ Fintype.card n * ‖B‖ * ‖C‖ := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j ↦ ?_
  rw [Matrix.mul_apply]
  calc ‖∑ k : n, B i k * C k j‖
      ≤ ∑ k : n, ‖B i k * C k j‖ := norm_sum_le _ _
    _ = ∑ k : n, ‖B i k‖ * ‖C k j‖ := by simp_rw [norm_mul]
    _ ≤ ∑ _k : n, ‖B‖ * ‖C‖ := Finset.sum_le_sum fun k _ ↦
        mul_le_mul (Matrix.norm_apply_le_norm B) (Matrix.norm_apply_le_norm C)
          (norm_nonneg _) (norm_nonneg _)
    _ = Fintype.card n * ‖B‖ * ‖C‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end MatrixContDiffHelpers

section CayleySmoothness

open scoped Matrix.Norms.Elementwise

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The adjugate map `Matrix.adjugate : Matrix n n ℝ → Matrix n n ℝ` is $C^r$ for every
regularity $r \in \mathbb{N} \cup \{\infty, \omega\}$. -/
theorem contDiff_adjugate {r : ℕ∞ω} :
    ContDiff ℝ r (Matrix.adjugate : Matrix n n ℝ → Matrix n n ℝ) :=
  contDiff_matrix_of_entries fun i j ↦ by
    simp_rw [Matrix.adjugate_apply]
    refine ContDiff.matrix_det fun a b ↦ ?_
    by_cases haj : a = j
    · subst haj; simp only [Matrix.updateRow_self]; exact contDiff_const
    · simp only [Matrix.updateRow_ne haj]; exact contDiff_entry a b

/-- Matrix inversion `X ↦ X⁻¹` is $C^r$ on `{X : Matrix n n ℝ | X.det ≠ 0}` for every $r$. -/
theorem contDiffOn_inv_of_det_ne_zero {r : ℕ∞ω} :
    ContDiffOn ℝ r (Inv.inv : Matrix n n ℝ → Matrix n n ℝ) {X : Matrix n n ℝ | X.det ≠ 0} := by
  have hdet : ContDiff ℝ r (Matrix.det : Matrix n n ℝ → ℝ) :=
    ContDiff.matrix_det fun i j ↦ contDiff_entry i j
  refine ((hdet.contDiffOn.inv fun _ hX ↦ hX).fun_smul contDiff_adjugate.contDiffOn).congr
    fun X _ ↦ ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rfl

/-- `Matrix.orthCayleyInv` is $C^r$ on `{X : Matrix n n ℝ | (1 + X).det ≠ 0}` for every $r$. -/
theorem contDiffOn_orthCayleyInv {r : ℕ∞ω} :
    ContDiffOn ℝ r (orthCayleyInv : Matrix n n ℝ → Matrix n n ℝ)
      {X : Matrix n n ℝ | (1 + X).det ≠ 0} := by
  have h1add : ContDiffOn ℝ r (fun X : Matrix n n ℝ ↦ (1 + X)⁻¹) {X | (1 + X).det ≠ 0} :=
    contDiffOn_inv_of_det_ne_zero.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hX ↦ hX
  exact (contDiffOn_matrix_mul (contDiff_const.sub contDiff_id).contDiffOn h1add).congr
    fun X _ ↦ orthCayleyInv_def X

/-- `Matrix.orthCayley` is $C^r$ on `skewAdjoint (Matrix n n ℝ)` for every $r$. -/
theorem contDiffOn_orthCayley {r : ℕ∞ω} :
    ContDiffOn ℝ r (orthCayley : Matrix n n ℝ → Matrix n n ℝ)
      (skewAdjoint (Matrix n n ℝ) : Set (Matrix n n ℝ)) :=
  (contDiffOn_orthCayleyInv.congr fun X _ ↦ (orthCayleyInv_eq_orthCayley X).symm).mono
    fun _ hX ↦ det_one_add_ne_zero_of_mem_skewAdjoint hX

/-- `Matrix.orthCayley` has Fréchet derivative $(-2)\,\mathrm{id}$ at
$0 \in \mathrm{Mat}_{n \times n}(\mathbb{R})$. -/
theorem hasFDerivAt_orthCayley_zero :
    HasFDerivAt (orthCayley : Matrix n n ℝ → Matrix n n ℝ)
      ((-2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix n n ℝ)) 0 := by
  have h :
      let _ : TopologicalSpace (Matrix n n ℝ) :=
        Matrix.normedAddCommGroup.toUniformSpace.toTopologicalSpace
      HasFDerivAt (orthCayley : Matrix n n ℝ → Matrix n n ℝ)
        ((-2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix n n ℝ)) 0 := by
    let _ : TopologicalSpace (Matrix n n ℝ) :=
      Matrix.normedAddCommGroup.toUniformSpace.toTopologicalSpace
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    have hopen : IsOpen {X : Matrix n n ℝ | (1 + X).det ≠ 0} :=
      isOpen_ne_fun (Continuous.matrix_det (continuous_const.add continuous_id)) continuous_const
    have hmem0 : (0 : Matrix n n ℝ) ∈ {X : Matrix n n ℝ | (1 + X).det ≠ 0} := by simp
    have hcont : ContinuousAt (fun H : Matrix n n ℝ ↦ (1 + H)⁻¹) 0 :=
      ((contDiffOn_inv_of_det_ne_zero (r := 0)).continuousOn.comp
        (continuous_const.add continuous_id).continuousOn fun _ hX ↦ hX).continuousAt
        (hopen.mem_nhds hmem0)
    have htend : Filter.Tendsto
        (fun H : Matrix n n ℝ ↦ (2 : ℝ) * Fintype.card n * ‖1 - (1 + H)⁻¹‖) (𝓝 0) (𝓝 0) := by
      have h0 : (2 : ℝ) * Fintype.card n *
          ‖(1 : Matrix n n ℝ) - (1 + (0 : Matrix n n ℝ))⁻¹‖ = 0 := by simp
      rw [← h0]
      exact (continuous_const.mul (continuous_norm.comp
        (continuous_const.sub continuous_id))).continuousAt.tendsto.comp hcont
    intro c hc
    filter_upwards [hopen.mem_nhds hmem0, htend.eventually (ge_mem_nhds hc)] with H hH hle
    have hd : IsUnit (1 + H).det := isUnit_iff_ne_zero.mpr hH
    have hrem : orthCayley (0 + H) - orthCayley 0 -
        ((-2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix n n ℝ)) H =
        ((2 : ℝ) • H) * (1 - (1 + H)⁻¹) := by
      rw [zero_add, orthCayley_zero, orthCayley_def]
      simp only [smul_apply, ContinuousLinearMap.id_apply]
      rw [neg_smul (2 : ℝ) H, sub_neg_eq_add]
      calc (1 - H) * (1 + H)⁻¹ - 1 + (2 : ℝ) • H
          = (1 - H) * (1 + H)⁻¹ - (1 + H) * (1 + H)⁻¹ + (2 : ℝ) • H := by
              rw [Matrix.mul_nonsing_inv _ hd]
        _ = ((1 - H) - (1 + H)) * (1 + H)⁻¹ + (2 : ℝ) • H := by rw [← Matrix.sub_mul]
        _ = (-((2 : ℝ) • H)) * (1 + H)⁻¹ + ((2 : ℝ) • H) * 1 := by
              have hsub : (1 : Matrix n n ℝ) - H - (1 + H) = -((2 : ℝ) • H) := by
                ext i j; simp; ring
              rw [hsub, Matrix.mul_one]
        _ = ((2 : ℝ) • H) * (1 - (1 + H)⁻¹) := by
              rw [Matrix.neg_mul, Matrix.mul_sub, sub_eq_add_neg, add_comm]
    rw [hrem]
    calc ‖((2 : ℝ) • H) * (1 - (1 + H)⁻¹)‖
        ≤ Fintype.card n * ‖(2 : ℝ) • H‖ * ‖1 - (1 + H)⁻¹‖ := norm_mul_le_card_mul_norm _ _
      _ = ((2 : ℝ) * Fintype.card n * ‖1 - (1 + H)⁻¹‖) * ‖H‖ := by
          rw [norm_smul, Real.norm_ofNat]; ring
      _ ≤ c * ‖H‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg H)
  exact h

end CayleySmoothness

/-! ### 2. Euclidean Coordinates for $\mathfrak{so}(n)$, Cayley Charts, and Lie Group Structure -/

section SkewAdjointEuclidean

variable {n : Type*} [Fintype n]

variable (n) in
/-- Canonical $\mathbb{R}$-linear isomorphism identifying `skewAdjoint (Matrix n n ℝ)` for any
finite index type `n` with `EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2))`. -/
noncomputable def skewAdjointEuclideanLinearEquiv :
    skewAdjoint (Matrix n n ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2)) := by
  let d := Fintype.card n
  let eFin : n ≃ Fin d := Fintype.equivFin n
  let eSkew : skewAdjoint (Matrix n n ℝ) ≃ₗ[ℝ] skewAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
    { toFun := fun A ↦ ⟨Matrix.reindex eFin eFin A.val, by
        rw [mem_skewAdjoint_matrix_iff]; ext i j
        simpa [Matrix.transpose_apply] using
          congrFun₂ (mem_skewAdjoint_matrix_iff.mp A.property) (eFin.symm i) (eFin.symm j)⟩
      invFun := fun B ↦ ⟨Matrix.reindex eFin.symm eFin.symm B.val, by
        rw [mem_skewAdjoint_matrix_iff]; ext i j
        simpa [Matrix.transpose_apply] using
          congrFun₂ (mem_skewAdjoint_matrix_iff.mp B.property) (eFin i) (eFin j)⟩
      left_inv := fun A ↦ Subtype.ext <| by simp
      right_inv := fun B ↦ Subtype.ext <| by simp
      map_add' := fun A B ↦ Subtype.ext <| by ext i j; simp
      map_smul' := fun c A ↦ Subtype.ext <| by ext i j; simp }
  have hcard : Fintype.card {p : Fin d × Fin d // p.1 < p.2} = d.choose 2 := by
    rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]
  let eIdx : {p : Fin d × Fin d // p.1 < p.2} ≃ Fin (d.choose 2) :=
    Fintype.equivOfCardEq (by simp [hcard])
  exact eSkew.trans <| (skewStrictUpperLinearEquiv (Fin d)).trans <|
    (LinearEquiv.funCongrLeft ℝ ℝ eIdx.symm).trans
      (WithLp.linearEquiv 2 ℝ (Fin (d.choose 2) → ℝ)).symm

variable (n) in
/-- Bijective linear characterization of `Matrix.skewAdjointEuclideanLinearEquiv`. -/
theorem skewAdjointEuclideanLinearEquiv_def (A : skewAdjoint (Matrix n n ℝ)) :
    (skewAdjointEuclideanLinearEquiv n).symm (skewAdjointEuclideanLinearEquiv n A) = A :=
  (skewAdjointEuclideanLinearEquiv n).symm_apply_apply A

section SkewAdjointCLM

open scoped Matrix.Norms.Elementwise

private noncomputable def skewEmbedCLM :
    EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2)) →L[ℝ] Matrix n n ℝ :=
  ((skewAdjoint.submodule ℝ (Matrix n n ℝ)).subtype.comp
    (skewAdjointEuclideanLinearEquiv n).symm.toLinearMap).toContinuousLinearMap

private noncomputable def skewProjCLM :
    Matrix n n ℝ →L[ℝ] EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2)) :=
  ((skewAdjointEuclideanLinearEquiv n).toLinearMap.comp (skewAdjointPart ℝ)).toContinuousLinearMap

private lemma skewEmbedCLM_apply (u : EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2))) :
    skewEmbedCLM (n := n) u = ((skewAdjointEuclideanLinearEquiv n).symm u : Matrix n n ℝ) := rfl

private lemma skewEmbedCLM_mem (u : EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2))) :
    skewEmbedCLM (n := n) u ∈ skewAdjoint (Matrix n n ℝ) :=
  ((skewAdjointEuclideanLinearEquiv n).symm u).property

private lemma skewProjCLM_of_mem {A : Matrix n n ℝ} (hA : A ∈ skewAdjoint (Matrix n n ℝ)) :
    skewProjCLM (n := n) A = skewAdjointEuclideanLinearEquiv n ⟨A, hA⟩ := by
  change skewAdjointEuclideanLinearEquiv n (skewAdjointPart ℝ A) = _
  congr 1; ext i j; simp [skewAdjointPart_apply_coe, skewAdjoint.mem_iff.mp hA]; ring

end SkewAdjointCLM

end SkewAdjointEuclidean

section MatrixElementwiseManifoldBridge

open scoped Matrix.Norms.Elementwise

namespace SpecialOrthogonalGroup.CayleyManifold

/-- Scoped `ChartedSpace` bridge identifying the topology induced by `Matrix.Norms.Elementwise`
with Mathlib's canonical product topology `instTopologicalSpaceMatrix` without overriding
`TopologicalSpace (Matrix m n α)`. -/
@[instance_reducible]
noncomputable scoped instance instChartedSpaceMatrixElementwise (m n α : Type*)
    [Fintype m] [Fintype n] [NormedAddCommGroup α] :
    @ChartedSpace (Matrix m n α)
      ((@Matrix.normedAddCommGroup m n α _ _ _).toUniformSpace.toTopologicalSpace)
      (Matrix m n α)
      instTopologicalSpaceMatrix :=
  @chartedSpaceSelf (Matrix m n α) instTopologicalSpaceMatrix

/-- Scoped `IsManifold` bridge for `Matrix.Norms.Elementwise` paired with
`instTopologicalSpaceMatrix`. -/
noncomputable scoped instance instIsManifoldMatrixElementwise (m n α : Type*)
    [Fintype m] [Fintype n] [NormedAddCommGroup α] [NormedSpace ℝ α] (r : ℕ∞ω) :
    @IsManifold ℝ _ (Matrix m n α) _ _ (Matrix m n α)
      ((@Matrix.normedAddCommGroup m n α _ _ _).toUniformSpace.toTopologicalSpace)
      (modelWithCornersSelf ℝ (Matrix m n α)) r (Matrix m n α) instTopologicalSpaceMatrix
      (instChartedSpaceMatrixElementwise m n α) := by
  refine @isManifold_of_contDiffOn ℝ _ (Matrix m n α) _ _ (Matrix m n α) _
    (modelWithCornersSelf ℝ (Matrix m n α)) r (Matrix m n α) instTopologicalSpaceMatrix
    (instChartedSpaceMatrixElementwise m n α) ?_
  rintro _ _ rfl rfl
  exact contDiffOn_id

end SpecialOrthogonalGroup.CayleyManifold

end MatrixElementwiseManifoldBridge

section LieGroupStructure

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma coe_inv_specialOrthogonalGroup (P : specialOrthogonalGroup n ℝ) :
    ((P⁻¹ : specialOrthogonalGroup n ℝ) : Matrix n n ℝ) = (P : Matrix n n ℝ)ᵀ := by
  change star (P : Matrix n n ℝ) = (P : Matrix n n ℝ)ᵀ
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- For every index type `n`, `(1 : Matrix n n ℝ) + 1` is a unit with inverse `2⁻¹ • 1`. -/
theorem isUnit_one_add_one_matrix : IsUnit ((1 : Matrix n n ℝ) + 1) := by
  refine isUnit_iff_exists_inv.mpr ⟨(2⁻¹ : ℝ) • (1 : Matrix n n ℝ), ?_⟩
  ext i j; by_cases h : i = j
  · subst h; simp; norm_num
  · simp [h]

/-- The left-translated Cayley partial homeomorphism centered at `P : specialOrthogonalGroup n ℝ`,
mapping `{Q | IsUnit (1 + (P⁻¹).1 * Q.1)}` onto
`EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2))` with `P ↦ 0`. -/
noncomputable def specialOrthogonalChart (P : specialOrthogonalGroup n ℝ) :
    OpenPartialHomeomorph (specialOrthogonalGroup n ℝ)
      (EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2))) where
  toFun Q := skewAdjointEuclideanLinearEquiv n
    (skewAdjointPart ℝ (orthCayleyInv ((P⁻¹ : specialOrthogonalGroup n ℝ).val * Q.val)))
  invFun u := P * ⟨orthCayley ((skewAdjointEuclideanLinearEquiv n).symm u).val,
    orthCayley_mem_specialOrthogonalGroup ((skewAdjointEuclideanLinearEquiv n).symm u).property⟩
  source := {Q : specialOrthogonalGroup n ℝ |
    IsUnit (1 + (P⁻¹ : specialOrthogonalGroup n ℝ).val * Q.val)}
  target := Set.univ
  map_source' _ _ := mem_univ _
  map_target' u _ := by
    have hmul : (P⁻¹ : specialOrthogonalGroup n ℝ).val *
        (P * ⟨orthCayley ((skewAdjointEuclideanLinearEquiv n).symm u).val,
          orthCayley_mem_specialOrthogonalGroup
              ((skewAdjointEuclideanLinearEquiv n).symm u).property⟩ :
            specialOrthogonalGroup n ℝ).val =
        orthCayley ((skewAdjointEuclideanLinearEquiv n).symm u).val := by
      change ((P⁻¹ * (P * ⟨orthCayley ((skewAdjointEuclideanLinearEquiv n).symm u).val, _⟩) :
        specialOrthogonalGroup n ℝ) : Matrix n n ℝ) = _
      rw [inv_mul_cancel_left]
    change IsUnit (1 + (P⁻¹ : specialOrthogonalGroup n ℝ).val * _)
    rw [hmul]
    exact isUnit_one_add_orthCayley
      (isUnit_one_add_of_mem_skewAdjoint ((skewAdjointEuclideanLinearEquiv n).symm u).property)
  left_inv' Q hQ := by
    have horth : (P⁻¹ : specialOrthogonalGroup n ℝ).val * Q.val ∈ orthogonalGroup n ℝ :=
      (mem_specialOrthogonalGroup_iff.mp (P⁻¹ * Q).property).1
    have hskew : orthCayleyInv ((P⁻¹ : specialOrthogonalGroup n ℝ).val * Q.val) ∈
        skewAdjoint (Matrix n n ℝ) := orthCayleyInv_mem_skewAdjoint horth hQ
    have hpart : skewAdjointPart ℝ (orthCayleyInv
        ((P⁻¹ : specialOrthogonalGroup n ℝ).val * Q.val)) =
        ⟨orthCayleyInv ((P⁻¹ : specialOrthogonalGroup n ℝ).val * Q.val), hskew⟩ := by
      ext i j; simp [skewAdjointPart_apply_coe, skewAdjoint.mem_iff.mp hskew]; ring
    apply Subtype.ext
    change P.val * orthCayley ((skewAdjointEuclideanLinearEquiv n).symm
      (skewAdjointEuclideanLinearEquiv n
        (skewAdjointPart ℝ (orthCayleyInv
            ((P⁻¹ : specialOrthogonalGroup n ℝ).val * Q.val))))).val = Q.val
    rw [hpart, LinearEquiv.symm_apply_apply, orthCayley_orthCayleyInv hQ]
    exact congrArg Subtype.val (mul_inv_cancel_left P Q)
  right_inv' u _ := by
    let A := (skewAdjointEuclideanLinearEquiv n).symm u
    have hmul : (P⁻¹ : specialOrthogonalGroup n ℝ).val *
        (P * ⟨orthCayley A.val, orthCayley_mem_specialOrthogonalGroup A.property⟩ :
          specialOrthogonalGroup n ℝ).val = orthCayley A.val := by
      change ((P⁻¹ * (P * ⟨orthCayley A.val, _⟩) : specialOrthogonalGroup n ℝ) : Matrix n n ℝ) = _
      rw [inv_mul_cancel_left]
    have hpart : skewAdjointPart ℝ A.val = A := by
      ext i j; simp [skewAdjointPart_apply_coe, skewAdjoint.mem_iff.mp A.property]; ring
    change skewAdjointEuclideanLinearEquiv n
      (skewAdjointPart ℝ (orthCayleyInv ((P⁻¹ : specialOrthogonalGroup n ℝ).val * _))) = u
    rw [hmul, orthCayleyInv_orthCayley (isUnit_one_add_of_mem_skewAdjoint A.property), hpart]
    exact (skewAdjointEuclideanLinearEquiv n).apply_symm_apply u
  open_source := by
    have heq : {Q : specialOrthogonalGroup n ℝ |
        IsUnit (1 + (P⁻¹ : specialOrthogonalGroup n ℝ).val * Q.val)} =
        {Q : specialOrthogonalGroup n ℝ |
          (1 + (P⁻¹ : specialOrthogonalGroup n ℝ).val * Q.val).det ≠ 0} := by
      ext Q; simp [Matrix.isUnit_iff_isUnit_det]
    rw [heq]
    exact isOpen_ne_fun
      (Continuous.matrix_det (continuous_const.add (continuous_const.mul continuous_subtypeVal)))
      continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hmul : ContinuousOn (fun Q : specialOrthogonalGroup n ℝ ↦
        (P⁻¹ : specialOrthogonalGroup n ℝ).val * Q.val)
        {Q : specialOrthogonalGroup n ℝ |
          IsUnit (1 + (P⁻¹ : specialOrthogonalGroup n ℝ).val * Q.val)} :=
      (continuous_const.mul continuous_subtypeVal).continuousOn
    have hcay : ContinuousOn (orthCayleyInv : Matrix n n ℝ → Matrix n n ℝ)
        {X : Matrix n n ℝ | (1 + X).det ≠ 0} :=
      open scoped Matrix.Norms.Elementwise in (contDiffOn_orthCayleyInv (r := 0)).continuousOn
    have hlin : Continuous (fun X : Matrix n n ℝ ↦
        skewAdjointEuclideanLinearEquiv n (skewAdjointPart ℝ X)) :=
      open scoped Matrix.Norms.Elementwise in
      ((skewAdjointEuclideanLinearEquiv n).toLinearMap.comp
        (skewAdjointPart ℝ)).toContinuousLinearMap.continuous
    exact hlin.comp_continuousOn <|
      hcay.comp hmul fun _ hQ ↦ ((Matrix.isUnit_iff_isUnit_det _).mp hQ).ne_zero
  continuousOn_invFun := by
    have hincl : Continuous (fun u : EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2)) ↦
        ((skewAdjointEuclideanLinearEquiv n).symm u : Matrix n n ℝ)) :=
      open scoped Matrix.Norms.Elementwise in
      ((skewAdjoint.submodule ℝ (Matrix n n ℝ)).subtype.comp
        (skewAdjointEuclideanLinearEquiv n).symm.toLinearMap).toContinuousLinearMap.continuous
    have hcay : ContinuousOn (orthCayley : Matrix n n ℝ → Matrix n n ℝ)
        (skewAdjoint (Matrix n n ℝ) : Set (Matrix n n ℝ)) :=
      open scoped Matrix.Norms.Elementwise in (contDiffOn_orthCayley (r := 0)).continuousOn
    have hmat : Continuous (fun u : EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2)) ↦
        P.val * orthCayley ((skewAdjointEuclideanLinearEquiv n).symm u).val) :=
      continuous_const.mul <| hcay.comp_continuous hincl fun u ↦
        ((skewAdjointEuclideanLinearEquiv n).symm u).property
    exact (Continuous.subtype_mk hmat _).continuousOn

/-- Definitional characterization of `Matrix.specialOrthogonalChart`. -/
theorem specialOrthogonalChart_def (P Q : specialOrthogonalGroup n ℝ) :
    specialOrthogonalChart P Q =
      skewAdjointEuclideanLinearEquiv n
        (skewAdjointPart ℝ (orthCayleyInv ((P⁻¹ : specialOrthogonalGroup n ℝ).val * Q.val))) :=
  rfl

/-- The source of `Matrix.specialOrthogonalChart P` is `{Q | IsUnit (1 + (P⁻¹).1 * Q.1)}`. -/
@[simp, grind =]
theorem specialOrthogonalChart_source (P : specialOrthogonalGroup n ℝ) :
    (specialOrthogonalChart P).source =
      {Q : specialOrthogonalGroup n ℝ |
        IsUnit (1 + (P⁻¹ : specialOrthogonalGroup n ℝ).val * Q.val)} :=
  rfl

/-- The target of `Matrix.specialOrthogonalChart P` is `Set.univ`. -/
@[simp, grind =]
theorem specialOrthogonalChart_target (P : specialOrthogonalGroup n ℝ) :
    (specialOrthogonalChart P).target = Set.univ :=
  rfl

/-- Every left-translated Cayley chart maps its base rotation `P` to `0`. -/
@[simp, grind =]
theorem specialOrthogonalChart_apply_self (P : specialOrthogonalGroup n ℝ) :
    specialOrthogonalChart P P = 0 := by
  have hmul : (P⁻¹ : specialOrthogonalGroup n ℝ).val * P.val = 1 :=
    congrArg Subtype.val (inv_mul_cancel P)
  rw [specialOrthogonalChart_def, hmul, orthCayleyInv_one, map_zero, map_zero]

/-- On `specialOrthogonalChart P`'s source, the chart agrees with `orthCayleyInv (P⁻¹ * Q)` read
in Euclidean coordinates. -/
theorem specialOrthogonalChart_apply_of_mem_source {P Q : specialOrthogonalGroup n ℝ}
    (hQ : Q ∈ (specialOrthogonalChart P).source) :
    specialOrthogonalChart P Q =
      skewAdjointEuclideanLinearEquiv n
        ⟨orthCayleyInv ((P⁻¹ : specialOrthogonalGroup n ℝ).val * Q.val),
          orthCayleyInv_mem_skewAdjoint ((mem_specialOrthogonalGroup_iff.mp
              (P⁻¹ * Q).property).1) hQ⟩ :=
  skewProjCLM_of_mem
    (orthCayleyInv_mem_skewAdjoint ((mem_specialOrthogonalGroup_iff.mp (P⁻¹ * Q).property).1) hQ)

/-- The inverse of `specialOrthogonalChart P` sends `u` to `P * orthCayley (σ⁻¹ u)` in ambient
matrix coordinates. -/
@[simp, grind =]
theorem coe_specialOrthogonalChart_symm_apply (P : specialOrthogonalGroup n ℝ)
    (u : EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2))) :
    (((specialOrthogonalChart P).symm u : specialOrthogonalGroup n ℝ) : Matrix n n ℝ) =
      P.val * orthCayley ((skewAdjointEuclideanLinearEquiv n).symm u).val :=
  rfl

private lemma contDiff_coe_specialOrthogonalChart_symm (P : specialOrthogonalGroup n ℝ)
    {r : ℕ∞ω} :
    open scoped Matrix.Norms.Elementwise in
    ContDiff ℝ r (fun u : EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2)) ↦
      (((specialOrthogonalChart P).symm u : specialOrthogonalGroup n ℝ) : Matrix n n ℝ)) := by
  open scoped Matrix.Norms.Elementwise in
  have hcay : ContDiff ℝ r (fun u : EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2)) ↦
      orthCayley (skewEmbedCLM (n := n) u)) := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_orthCayley (r := r)).comp (skewEmbedCLM (n := n)).contDiff.contDiffOn
      fun u _ ↦ skewEmbedCLM_mem u
  exact contDiff_matrix_mul (F := fun _ ↦ (P : Matrix n n ℝ)) contDiff_const hcay

namespace SpecialOrthogonalGroup.CayleyManifold

/-- Charted space structure on `Matrix.specialOrthogonalGroup n ℝ` modeled on
`EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2))` via left-translated Cayley charts,
respecting Mathlib's product topology on matrices. -/
noncomputable scoped instance instChartedSpaceSpecialOrthogonalGroup :
    ChartedSpace (EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2)))
      (specialOrthogonalGroup n ℝ) where
  atlas := {f | ∃ P : specialOrthogonalGroup n ℝ, f = specialOrthogonalChart P}
  chartAt P := specialOrthogonalChart P
  mem_chart_source P := by
    rw [specialOrthogonalChart_source]
    change IsUnit (1 + ((P⁻¹ * P : specialOrthogonalGroup n ℝ) : Matrix n n ℝ))
    rw [inv_mul_cancel, OneMemClass.coe_one]
    exact isUnit_one_add_one_matrix
  chart_mem_atlas P := ⟨P, rfl⟩

/-- Smooth boundaryless manifold structure on `Matrix.specialOrthogonalGroup n ℝ` modeled on
`𝓡 ((Fintype.card n).choose 2)`. -/
scoped instance instIsManifoldSpecialOrthogonalGroup :
    IsManifold (𝓡 ((Fintype.card n).choose 2)) ∞ (specialOrthogonalGroup n ℝ) := by
  refine isManifold_of_contDiffOn (𝓡 ((Fintype.card n).choose 2)) ∞
    (specialOrthogonalGroup n ℝ) ?_
  rintro _ _ ⟨P, rfl⟩ ⟨P', rfl⟩
  open scoped Matrix.Norms.Elementwise in
  let F : EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2)) → Matrix n n ℝ :=
    fun u ↦ (P'⁻¹ : specialOrthogonalGroup n ℝ).val *
      (((specialOrthogonalChart P).symm u : specialOrthogonalGroup n ℝ) : Matrix n n ℝ)
  open scoped Matrix.Norms.Elementwise in
  have hF : ContDiff ℝ ∞ F :=
    contDiff_matrix_mul contDiff_const (contDiff_coe_specialOrthogonalChart_symm P)
  open scoped Matrix.Norms.Elementwise in
  have hG : ContDiffOn ℝ ∞ (fun X : Matrix n n ℝ ↦ skewProjCLM (n := n) (orthCayleyInv X))
      {X : Matrix n n ℝ | (1 + X).det ≠ 0} :=
    (skewProjCLM (n := n)).contDiff.comp_contDiffOn contDiffOn_orthCayleyInv
  refine (hG.comp hF.contDiffOn ?_).congr fun u _ ↦ rfl
  intro u hu
  simp only [OpenPartialHomeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.symm_toPartialEquiv,
    PartialEquiv.trans_source, PartialEquiv.symm_source, specialOrthogonalChart_target,
    specialOrthogonalChart_source, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, inter_univ, univ_inter, preimage_id_eq, id_eq] at hu
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

end SpecialOrthogonalGroup.CayleyManifold

section CayleyUniversal

open scoped SpecialOrthogonalGroup.CayleyManifold

private lemma chartAt_specialOrthogonalGroup (P : specialOrthogonalGroup n ℝ) :
    chartAt (EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2))) P = specialOrthogonalChart P :=
  rfl

/-! ### 3. Universal Smoothness, Smooth Lie Group Laws, Immersion, and Tangent Spaces -/

section AmbientMatrixManifold

open scoped Matrix.Norms.Elementwise

/-- The canonical matrix inclusion `Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ`
is $C^k$ for every $k \le \infty$. -/
theorem contMDiff_subtypeVal {k : ℕ∞ω} (hk : k ≤ ∞) :
    ContMDiff (𝓡 ((Fintype.card n).choose 2)) 𝓘(ℝ, Matrix n n ℝ) k
      (Subtype.val : specialOrthogonalGroup n ℝ → Matrix n n ℝ) := by
  let _ : IsManifold (𝓡 ((Fintype.card n).choose 2)) k (specialOrthogonalGroup n ℝ) :=
    IsManifold.of_le hk
  exact contMDiff_iff.mpr ⟨continuous_subtypeVal,
    fun P _ ↦ (contDiff_coe_specialOrthogonalChart_symm P (r := k)).contDiffOn⟩

section UniversalSmoothness

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] {k : ℕ∞ω}

/-- Universal smoothness criterion within a set at a point: for $k \le \infty$, a map
`f : M → specialOrthogonalGroup n ℝ` is $C^k$ within `s` at `x` if and only if its ambient matrix
map `y ↦ (f y : Matrix n n ℝ)` is $C^k$ within `s` at `x`. -/
theorem contMDiffWithinAt_specialOrthogonalGroup_iff (hk : k ≤ ∞)
    {f : M → specialOrthogonalGroup n ℝ} {s : Set M} {x : M} :
    ContMDiffWithinAt IM (𝓡 ((Fintype.card n).choose 2)) k f s x ↔
      ContMDiffWithinAt IM 𝓘(ℝ, Matrix n n ℝ) k (fun y ↦ (f y : Matrix n n ℝ)) s x := by
  refine ⟨fun hf ↦ (contMDiff_subtypeVal hk).contMDiffAt.comp_contMDiffWithinAt x hf, fun hf ↦ ?_⟩
  rw [contMDiffWithinAt_iff_target]
  refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr hf.continuousWithinAt, ?_⟩
  set P := f x
  let G : Matrix n n ℝ → EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2)) :=
    fun X ↦ skewProjCLM (n := n) (orthCayleyInv ((P⁻¹ : specialOrthogonalGroup n ℝ).val * X))
  have hopen : IsOpen {X : Matrix n n ℝ |
      (1 + (P⁻¹ : specialOrthogonalGroup n ℝ).val * X).det ≠ 0} :=
    isOpen_ne_fun
      (Continuous.matrix_det (continuous_const.add (continuous_const.mul continuous_id)))
      continuous_const
  have hmemP : (P : Matrix n n ℝ) ∈
      {X : Matrix n n ℝ | (1 + (P⁻¹ : specialOrthogonalGroup n ℝ).val * X).det ≠ 0} := by
    have hmul : (P⁻¹ : specialOrthogonalGroup n ℝ).val * P.val = 1 :=
      congrArg Subtype.val (inv_mul_cancel P)
    change (1 + (P⁻¹ : specialOrthogonalGroup n ℝ).val * P.val).det ≠ 0
    rw [hmul]; exact ((Matrix.isUnit_iff_isUnit_det _).mp isUnit_one_add_one_matrix).ne_zero
  have hGon : ContDiffOn ℝ k G
      {X : Matrix n n ℝ | (1 + (P⁻¹ : specialOrthogonalGroup n ℝ).val * X).det ≠ 0} :=
    (skewProjCLM (n := n)).contDiff.comp_contDiffOn <| contDiffOn_orthCayleyInv.comp
      (contDiff_matrix_mul contDiff_const contDiff_id).contDiffOn fun _ hX ↦ hX
  exact ((hGon.contDiffAt (hopen.mem_nhds hmemP)).contMDiffAt).comp_contMDiffWithinAt
    (f := fun y ↦ (f y : Matrix n n ℝ)) x hf

/-- Pointwise universal smoothness criterion for maps into `Matrix.specialOrthogonalGroup n ℝ`. -/
theorem contMDiffAt_specialOrthogonalGroup_iff (hk : k ≤ ∞)
    {f : M → specialOrthogonalGroup n ℝ} {x : M} :
    ContMDiffAt IM (𝓡 ((Fintype.card n).choose 2)) k f x ↔
      ContMDiffAt IM 𝓘(ℝ, Matrix n n ℝ) k (fun y ↦ (f y : Matrix n n ℝ)) x := by
  simp only [← contMDiffWithinAt_univ, contMDiffWithinAt_specialOrthogonalGroup_iff hk]

/-- Setwise universal smoothness criterion for maps into `Matrix.specialOrthogonalGroup n ℝ`. -/
theorem contMDiffOn_specialOrthogonalGroup_iff (hk : k ≤ ∞)
    {f : M → specialOrthogonalGroup n ℝ} {s : Set M} :
    ContMDiffOn IM (𝓡 ((Fintype.card n).choose 2)) k f s ↔
      ContMDiffOn IM 𝓘(ℝ, Matrix n n ℝ) k (fun y ↦ (f y : Matrix n n ℝ)) s :=
  forall₂_congr fun _ _ ↦ contMDiffWithinAt_specialOrthogonalGroup_iff hk

/-- Global universal smoothness criterion for maps into `Matrix.specialOrthogonalGroup n ℝ`. -/
theorem contMDiff_specialOrthogonalGroup_iff (hk : k ≤ ∞)
    {f : M → specialOrthogonalGroup n ℝ} :
    ContMDiff IM (𝓡 ((Fintype.card n).choose 2)) k f ↔
      ContMDiff IM 𝓘(ℝ, Matrix n n ℝ) k (fun y ↦ (f y : Matrix n n ℝ)) :=
  forall_congr' fun _ ↦ contMDiffAt_specialOrthogonalGroup_iff hk

end UniversalSmoothness

end AmbientMatrixManifold

end CayleyUniversal

section LieGroupProofHelpers

open scoped SpecialOrthogonalGroup.CayleyManifold Matrix.Norms.Elementwise

private lemma lieGroup_contMDiff_mul :
    ContMDiff ((𝓡 ((Fintype.card n).choose 2)).prod (𝓡 ((Fintype.card n).choose 2)))
      (𝓡 ((Fintype.card n).choose 2)) ∞
      (fun p : specialOrthogonalGroup n ℝ × specialOrthogonalGroup n ℝ ↦ p.1 * p.2) := by
  rw [contMDiff_specialOrthogonalGroup_iff le_rfl]
  exact (contDiff_matrix_mul contDiff_fst contDiff_snd).contMDiff.comp
    (((contMDiff_subtypeVal (n := n) le_rfl).comp contMDiff_fst).prodMk_space
      ((contMDiff_subtypeVal (n := n) le_rfl).comp contMDiff_snd))

private lemma lieGroup_contMDiff_inv :
    ContMDiff (𝓡 ((Fintype.card n).choose 2)) (𝓡 ((Fintype.card n).choose 2)) ∞
      (fun Q : specialOrthogonalGroup n ℝ ↦ Q⁻¹) := by
  rw [contMDiff_specialOrthogonalGroup_iff le_rfl]
  have hinv : (fun Q : specialOrthogonalGroup n ℝ ↦ ((Q⁻¹ : specialOrthogonalGroup n ℝ) :
      Matrix n n ℝ)) = Matrix.transpose ∘ Subtype.val := funext coe_inv_specialOrthogonalGroup
  rw [hinv]
  exact (contDiff_matrix_of_entries (n := n) fun i j ↦
    contDiff_entry j i).contMDiff.comp (contMDiff_subtypeVal (n := n) le_rfl)

end LieGroupProofHelpers

namespace SpecialOrthogonalGroup.CayleyManifold

open scoped SpecialOrthogonalGroup.CayleyManifold

/-- Smooth real Lie group structure on `Matrix.specialOrthogonalGroup n ℝ` modeled on
`𝓡 ((Fintype.card n).choose 2)`. -/
scoped instance instLieGroupSpecialOrthogonalGroup :
    LieGroup (𝓡 ((Fintype.card n).choose 2)) ∞ (specialOrthogonalGroup n ℝ) where
  contMDiff_mul := lieGroup_contMDiff_mul
  contMDiff_inv := lieGroup_contMDiff_inv

end SpecialOrthogonalGroup.CayleyManifold

end LieGroupStructure

section LieGroupTangent

open scoped SpecialOrthogonalGroup.CayleyManifold Matrix.Norms.Elementwise

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma hasFDerivAt_coe_specialOrthogonalChart_symm_zero (P : specialOrthogonalGroup n ℝ) :
    HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2)) ↦
        (((specialOrthogonalChart P).symm u : specialOrthogonalGroup n ℝ) : Matrix n n ℝ))
      (((LinearMap.mulLeft ℝ (P : Matrix n n ℝ)).toContinuousLinearMap).comp
        (((-2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix n n ℝ)).comp (skewEmbedCLM (n := n)))) 0 := by
  let L : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (LinearMap.mulLeft ℝ (P : Matrix n n ℝ)).toContinuousLinearMap
  have h0 : skewEmbedCLM (n := n) 0 = 0 := map_zero _
  have h := hasFDerivAt_orthCayley_zero (n := n)
  rw [← h0] at h
  exact L.hasFDerivAt.comp 0 (h.comp 0 (skewEmbedCLM (n := n)).hasFDerivAt)

private lemma mvfderiv_subtypeVal_specialOrthogonalGroup_apply (P : specialOrthogonalGroup n ℝ)
    (v : TangentSpace (𝓡 ((Fintype.card n).choose 2)) P) :
    mvfderiv (𝓡 ((Fintype.card n).choose 2))
      (Subtype.val : specialOrthogonalGroup n ℝ → Matrix n n ℝ) P v =
      (-2 : ℝ) • ((P : Matrix n n ℝ) *
        ((skewAdjointEuclideanLinearEquiv n).symm v : Matrix n n ℝ)) := by
  have hmd : MDifferentiableAt (𝓡 ((Fintype.card n).choose 2)) 𝓘(ℝ, Matrix n n ℝ)
      (Subtype.val : specialOrthogonalGroup n ℝ → Matrix n n ℝ) P :=
    (contMDiff_subtypeVal (by simp : (1 : ℕ∞ω) ≤ ∞) P).mdifferentiableAt one_ne_zero
  have hext : extChartAt (𝓡 ((Fintype.card n).choose 2)) P P = 0 := by
    simp [extChartAt, chartAt_specialOrthogonalGroup]
  have hw : writtenInExtChartAt (𝓡 ((Fintype.card n).choose 2)) 𝓘(ℝ, Matrix n n ℝ) P
      (Subtype.val : specialOrthogonalGroup n ℝ → Matrix n n ℝ) =
      fun u : EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2)) ↦
        (((specialOrthogonalChart P).symm u : specialOrthogonalGroup n ℝ) : Matrix n n ℝ) := by
    ext u i j
    dsimp [writtenInExtChartAt, extChartAt, chartAt_specialOrthogonalGroup,
      chartAt, ChartedSpace.chartAt,
      SpecialOrthogonalGroup.CayleyManifold.instChartedSpaceMatrixElementwise, chartedSpaceSelf]
  have hmv : mvfderiv (𝓡 ((Fintype.card n).choose 2))
      (Subtype.val : specialOrthogonalGroup n ℝ → Matrix n n ℝ) P v =
      fderiv ℝ (writtenInExtChartAt (𝓡 ((Fintype.card n).choose 2)) 𝓘(ℝ, Matrix n n ℝ) P
        (Subtype.val : specialOrthogonalGroup n ℝ → Matrix n n ℝ)) 0 v := by
    have h := DFunLike.congr_fun hmd.mvfderiv v
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ, hext] at h
    exact h
  have hfd : fderiv ℝ (writtenInExtChartAt (𝓡 ((Fintype.card n).choose 2)) 𝓘(ℝ, Matrix n n ℝ) P
      (Subtype.val : specialOrthogonalGroup n ℝ → Matrix n n ℝ)) 0 =
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2)) ↦
        (((specialOrthogonalChart P).symm u : specialOrthogonalGroup n ℝ) : Matrix n n ℝ)) 0 :=
    congrArg (fun g ↦ fderiv ℝ g 0) hw
  let vE : EuclideanSpace ℝ (Fin ((Fintype.card n).choose 2)) := v
  have hv := hmv.trans (DFunLike.congr_fun
    (hfd.trans (hasFDerivAt_coe_specialOrthogonalChart_symm_zero P).fderiv) vE)
  change mvfderiv (𝓡 ((Fintype.card n).choose 2))
    (Subtype.val : specialOrthogonalGroup n ℝ → Matrix n n ℝ) P v =
    (P : Matrix n n ℝ) * ((-2 : ℝ) • ((skewAdjointEuclideanLinearEquiv n).symm vE :
      Matrix n n ℝ)) at hv
  exact hv.trans (Matrix.mul_smul (P : Matrix n n ℝ) (-2 : ℝ)
    ((skewAdjointEuclideanLinearEquiv n).symm vE).val)

/-- The ambient differential `mvfderiv` of `Subtype.val : specialOrthogonalGroup n ℝ → Matrix n n ℝ`
is injective at every `P`. -/
theorem injective_mvfderiv_subtypeVal_specialOrthogonalGroup (P : specialOrthogonalGroup n ℝ) :
    Injective (mvfderiv (𝓡 ((Fintype.card n).choose 2))
      (Subtype.val : specialOrthogonalGroup n ℝ → Matrix n n ℝ) P) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  rw [mvfderiv_subtypeVal_specialOrthogonalGroup_apply] at hv
  have hmul : (P : Matrix n n ℝ) *
      ((skewAdjointEuclideanLinearEquiv n).symm v : Matrix n n ℝ) = 0 :=
    (smul_eq_zero.mp hv).resolve_left (by norm_num)
  have hskew0 : ((skewAdjointEuclideanLinearEquiv n).symm v : Matrix n n ℝ) = 0 := by
    have h1 := congrArg ((P⁻¹ : specialOrthogonalGroup n ℝ).val * ·) hmul
    have hP : (P⁻¹ : specialOrthogonalGroup n ℝ).val * P.val = 1 :=
      congrArg Subtype.val (inv_mul_cancel P)
    simpa [← Matrix.mul_assoc, hP] using h1
  exact (skewAdjointEuclideanLinearEquiv n).symm.injective
    ((Subtype.ext hskew0).trans (map_zero _).symm)

/-- The manifold differential `mfderiv` of `Subtype.val : specialOrthogonalGroup n ℝ → Matrix n n ℝ`
is injective at every `P`. -/
theorem injective_mfderiv_subtypeVal (P : specialOrthogonalGroup n ℝ) :
    Injective (mfderiv (𝓡 ((Fintype.card n).choose 2)) 𝓘(ℝ, Matrix n n ℝ)
      (Subtype.val : specialOrthogonalGroup n ℝ → Matrix n n ℝ) P) :=
  fun _ _ huv ↦ injective_mvfderiv_subtypeVal_specialOrthogonalGroup P
    (congrArg (NormedSpace.fromTangentSpace (P : Matrix n n ℝ)) huv)

/-- The canonical matrix inclusion `Subtype.val : specialOrthogonalGroup n ℝ → Matrix n n ℝ` is a
smooth ($C^\infty$) immersion. -/
theorem isImmersion_subtypeVal :
    Manifold.IsImmersion (𝓡 ((Fintype.card n).choose 2)) 𝓘(ℝ, Matrix n n ℝ) ∞
      (Subtype.val : specialOrthogonalGroup n ℝ → Matrix n n ℝ) :=
  (contMDiff_subtypeVal le_rfl).isImmersion_of_injective_mfderiv (by simp)
    injective_mfderiv_subtypeVal

/-- At every `P : Matrix.specialOrthogonalGroup n ℝ`, the image of `mvfderiv` of the matrix
inclusion equals the left-translated skew-symmetric subspace $P\,\mathfrak{so}(n)$. -/
theorem range_mvfderiv_subtypeVal_specialOrthogonalGroup (P : specialOrthogonalGroup n ℝ) :
    LinearMap.range ((mvfderiv (𝓡 ((Fintype.card n).choose 2))
      (Subtype.val : specialOrthogonalGroup n ℝ → Matrix n n ℝ) P).toLinearMap) =
      Submodule.map (LinearMap.mulLeft ℝ (P : Matrix n n ℝ))
        (skewAdjoint.submodule ℝ (Matrix n n ℝ)) := by
  ext X
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_map]
  constructor
  · rintro ⟨v, rfl⟩
    rw [mvfderiv_subtypeVal_specialOrthogonalGroup_apply]
    refine ⟨(-2 : ℝ) • ((skewAdjointEuclideanLinearEquiv n).symm v : Matrix n n ℝ),
      (skewAdjoint.submodule ℝ (Matrix n n ℝ)).smul_mem (-2 : ℝ)
        ((skewAdjointEuclideanLinearEquiv n).symm v).property, ?_⟩
    simp [LinearMap.mulLeft_apply]
  · rintro ⟨W, hW, rfl⟩
    have hW' : (-2⁻¹ : ℝ) • W ∈ skewAdjoint (Matrix n n ℝ) :=
      (skewAdjoint.submodule ℝ (Matrix n n ℝ)).smul_mem (-2⁻¹ : ℝ) hW
    let u : TangentSpace (𝓡 ((Fintype.card n).choose 2)) P :=
      skewAdjointEuclideanLinearEquiv n ⟨(-2⁻¹ : ℝ) • W, hW'⟩
    refine ⟨u, ?_⟩
    rw [mvfderiv_subtypeVal_specialOrthogonalGroup_apply]
    change (-2 : ℝ) • ((P : Matrix n n ℝ) *
      ((skewAdjointEuclideanLinearEquiv n).symm
        (skewAdjointEuclideanLinearEquiv n ⟨(-2⁻¹ : ℝ) • W, hW'⟩) : Matrix n n ℝ)) = _
    rw [LinearEquiv.symm_apply_apply]
    simp only [LinearMap.mulLeft_apply, Matrix.mul_smul, smul_smul]
    norm_num

end LieGroupTangent

/-! ### 4. Concrete Witnesses: Degenerate $\mathrm{SO}(1)$ vs. Non-Abelian $\mathrm{SO}(3)$ -/

/-- When the index type `n` has at most one element, `Matrix.specialOrthogonalGroup n ℝ` is a
subsingleton. -/
theorem subsingleton_specialOrthogonalGroup {n : Type*} [Subsingleton n] [Fintype n]
    [DecidableEq n] : Subsingleton (specialOrthogonalGroup n ℝ) := by
  refine ⟨fun P Q ↦ Subtype.ext ?_⟩
  ext i j
  let u : Unique n := { default := i, uniq := fun x ↦ Subsingleton.elim x i }
  have hdetP : P.val.det = 1 := (mem_specialOrthogonalGroup_iff.mp P.property).2
  have hdetQ : Q.val.det = 1 := (mem_specialOrthogonalGroup_iff.mp Q.property).2
  rw [Matrix.det_unique] at hdetP hdetQ
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  exact hdetP.trans hdetQ.symm

/-- `Matrix.specialOrthogonalGroup (Fin 1) ℝ` is a subsingleton ($\mathrm{SO}(1) = \{I\}$). -/
theorem subsingleton_specialOrthogonalGroup_fin_one :
    Subsingleton (specialOrthogonalGroup (Fin 1) ℝ) :=
  subsingleton_specialOrthogonalGroup

/-- `Matrix.specialOrthogonalGroup (Fin 3) ℝ` is non-commutative: quarter-turn rotations about
distinct coordinate axes do not commute. -/
theorem exists_mul_ne_mul_specialOrthogonalGroup_fin_three :
    ∃ A B : specialOrthogonalGroup (Fin 3) ℝ, A * B ≠ B * A := by
  let Rx_mat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]]
  let Rz_mat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]
  have hRx : Rx_mat ∈ specialOrthogonalGroup (Fin 3) ℝ := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
    refine ⟨?_, by simp [Rx_mat, Matrix.det_fin_three]⟩
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Rx_mat]
  have hRz : Rz_mat ∈ specialOrthogonalGroup (Fin 3) ℝ := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
    refine ⟨?_, by simp [Rz_mat, Matrix.det_fin_three]⟩
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Rz_mat]
  refine ⟨⟨Rx_mat, hRx⟩, ⟨Rz_mat, hRz⟩, fun hcomm ↦ ?_⟩
  have h02 := congrFun₂ (congrArg Subtype.val hcomm) 0 2
  change (Rx_mat * Rz_mat) 0 2 = (Rz_mat * Rx_mat) 0 2 at h02
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at h02
  simp [Rx_mat, Rz_mat] at h02

end Matrix
