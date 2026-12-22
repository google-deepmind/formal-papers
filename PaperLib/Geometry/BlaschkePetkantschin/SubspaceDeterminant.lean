module

public import PaperLib.Geometry.BlaschkePetkantschin.Grassmannian
public import PaperLib.Geometry.BlaschkePetkantschin.SpecialFunctions

import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.MatrixNormal.PDF
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Determinant

/-!
# Subspace Determinants, Projection Jacobians, and Grassmannian Moments

Basis-free Euclidean subspace determinant `EuclideanSpace.subspaceDet` ($[L, M]_E$), complementary
orthogonal projection Jacobian (`projOrthMap`), Hug–Schneider–Schuster Grassmannian power-moment
formula (`integral_subspaceDet_rpow`, `integral_subspaceDet_one`), and Auneau–Jensen spherical
subspace-projection integral formula (`setLIntegral_sphere_norm_starProjection`).

## Main declarations

- `EuclideanSpace.subspaceDet`, `EuclideanSpace.subspaceDet_orthogonal`,
  `EuclideanSpace.subspaceDet_comm`, `EuclideanSpace.subspaceDet_sup_of_le_orthogonal`,
  `EuclideanSpace.continuous_subspaceDet_grassmannian`
- `EuclideanSpace.projOrthMap`, `EuclideanSpace.volume_image_projOrthMap`,
  `EuclideanSpace.lintegral_projOrth_complementary`,
  `EuclideanSpace.integral_projOrth_complementary`
- `EuclideanSpace.lintegral_subspaceDet_rpow`, `EuclideanSpace.integral_subspaceDet_rpow`,
  `EuclideanSpace.integral_subspaceDet_one`
- `EuclideanSpace.setLIntegral_sphere_norm_starProjection_sq`,
  `EuclideanSpace.setLIntegral_sphere_norm_starProjection`

## References

* Emil Dare, Markus Kiderlen, Christoph Thäle, *A Blaschke–Petkantschin formula for linear and
  affine subspaces with application to intersection probabilities*, arXiv:2404.14253 (2024)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory Metric Module Set Topology ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix ProbabilityTheory

namespace EuclideanSpace

/-! ### 1. Basis-Free Universe-Polymorphic Subspace Determinant -/

section SubspaceDeterminant
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma map_orthogonal_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (U : E ≃ₗᵢ[ℝ] F) (W : Submodule ℝ E) :
    (W.map U.toLinearMap)ᗮ = Wᗮ.map U.toLinearMap := by
  ext y; simp only [Submodule.mem_orthogonal, Submodule.mem_map]
  refine ⟨fun hy ↦ ⟨U.symm y, fun w hw ↦ ?_, U.apply_symm_apply y⟩, ?_⟩
  · rw [← U.inner_map_map w (U.symm y), U.apply_symm_apply]; exact hy (U w) ⟨w, hw, rfl⟩
  · rintro ⟨x, hx, rfl⟩ _ ⟨w, hw, rfl⟩
    change ⟪U w, U x⟫_ℝ = 0; rw [U.inner_map_map]; exact hx w hw

private def submoduleMapLinearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (U : E ≃ₗᵢ[ℝ] F) (W : Submodule ℝ E) : W ≃ₗᵢ[ℝ] W.map U.toLinearMap :=
  ⟨LinearEquiv.submoduleMap U.toLinearEquiv W, fun x ↦ U.norm_map (x : E)⟩

private def comapSubtypeLinearIsometryEquiv {A K : Submodule ℝ E} (hA : A ≤ K) :
    A.comap K.subtype ≃ₗᵢ[ℝ] A :=
  { toFun := fun x ↦ ⟨(x : K), x.property⟩, invFun :=
      fun y ↦ ⟨⟨(y : E), hA y.property⟩, y.property⟩,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, norm_map' := fun _ ↦ rfl }
variable [FiniteDimensional ℝ E]
private lemma starProjection_congr {W₁ W₂ : Submodule ℝ E} (h : W₁ = W₂) :
    W₁.starProjection = W₂.starProjection := by subst h; rfl

private def rawSubspaceEndo (L M : Submodule ℝ E) : L →ₗ[ℝ] L :=
  L.orthogonalProjectionOnto.toLinearMap ∘ₗ Mᗮ.starProjection.toLinearMap ∘ₗ L.subtype

private abbrev rawProjMap (L M : Submodule ℝ E) : L →ₗ[ℝ] E :=
  Mᗮ.starProjection.toLinearMap ∘ₗ L.subtype

private def rawSubspaceDet (L M : Submodule ℝ E) : ℝ :=
  Real.sqrt (LinearMap.det (rawSubspaceEndo L M))

private lemma adjoint_rawProjMap (L M : Submodule ℝ E) : (rawProjMap L M).adjoint =
    L.orthogonalProjectionOnto.toLinearMap ∘ₗ Mᗮ.starProjection.toLinearMap := by
  refine LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_; rw [LinearMap.adjoint_inner_right]
  change ⟪Mᗮ.starProjection (x : E), y⟫_ℝ =
    ⟪x, L.orthogonalProjectionOnto (Mᗮ.starProjection y)⟫_ℝ
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact Submodule.starProjection_isSymmetric Mᗮ (x : E) y

private lemma rawSubspaceEndo_eq_adjoint_comp (L M : Submodule ℝ E) :
    rawSubspaceEndo L M = (rawProjMap L M).adjoint ∘ₗ rawProjMap L M := by
  rw [adjoint_rawProjMap]; refine LinearMap.ext fun x ↦ ?_
  change L.orthogonalProjectionOnto (Mᗮ.starProjection (x : E)) =
    L.orthogonalProjectionOnto (Mᗮ.starProjection (Mᗮ.starProjection (x : E)))
  rw [Submodule.starProjection_eq_self_iff.mpr (Mᗮ.starProjection_apply_mem (x : E))]

private lemma rawSubspaceDet_eq_normDet (L M : Submodule ℝ E) :
    rawSubspaceDet L M = (rawProjMap L M).normDet := by
  rw [rawSubspaceDet, rawSubspaceEndo_eq_adjoint_comp, ← (rawProjMap L M).normDet_sq]
  simp [Real.sqrt_sq (rawProjMap L M).normDet_nonneg]

private lemma rawSubspaceDet_nonneg (L M : Submodule ℝ E) : 0 ≤ rawSubspaceDet L M := by
  rw [rawSubspaceDet_eq_normDet]; exact LinearMap.normDet_nonneg _

private lemma rawSubspaceDet_sq_eq_det_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L M : Submodule ℝ E) (b : OrthonormalBasis ι ℝ L) : rawSubspaceDet L M ^ 2 =
      (Matrix.of fun i j : ι ↦
        ⟪Mᗮ.starProjection (b i : E), Mᗮ.starProjection (b j : E)⟫_ℝ).det := by
  rw [rawSubspaceDet_eq_normDet]
  simpa only [RCLike.ofReal_real_eq_id, id_eq, Matrix.gram, rawProjMap, LinearMap.comp_apply,
    Submodule.coe_subtype, ContinuousLinearMap.coe_coe] using
    (rawProjMap L M).normDet_sq_eq_det_gram b

private lemma inner_starProjection_orthogonal (M : Submodule ℝ E) (x y : E) :
    ⟪Mᗮ.starProjection x, Mᗮ.starProjection y⟫_ℝ = ⟪x, y⟫_ℝ - ⟪M.starProjection x, y⟫_ℝ := by
  refine (Submodule.starProjection_isSymmetric Mᗮ (Mᗮ.starProjection x) y).symm.trans ?_
  rw [ContinuousLinearMap.coe_coe,
    Submodule.starProjection_eq_self_iff.mpr (Mᗮ.starProjection_apply_mem x)]
  simp [Submodule.starProjection_orthogonal, inner_sub_left]

private lemma gram_starProjection_orthogonal_eq_one_sub {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {L M : Submodule ℝ E} (bL : OrthonormalBasis ι ℝ L) (bM : OrthonormalBasis κ ℝ M) :
    (Matrix.of fun i j : ι ↦ ⟪Mᗮ.starProjection (bL i : E), Mᗮ.starProjection (bL j : E)⟫_ℝ) =
      1 - (Matrix.of fun (i : ι) (r : κ) ↦ ⟪(bL i : E), (bM r : E)⟫_ℝ) *
        (Matrix.of fun (i : ι) (r : κ) ↦ ⟪(bL i : E), (bM r : E)⟫_ℝ)ᵀ := by
  ext i j
  have hbL : ⟪(bL i : E), (bL j : E)⟫_ℝ = if i = j then 1 else 0 := by
    simpa using orthonormal_iff_ite.mp bL.orthonormal i j
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [inner_starProjection_orthogonal, hbL, ← Submodule.coe_orthogonalProjectionOnto_apply,
    bM.orthogonalProjectionOnto_apply_eq_sum, Submodule.coe_sum, sum_inner]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, real_inner_smul_left, real_inner_comm (bM r : E) (bL i : E),
    real_inner_comm (bM r : E) (bL j : E)]

private lemma rawSubspaceDet_comm (L M : Submodule ℝ E) :
    rawSubspaceDet L M = rawSubspaceDet M L := by
  let bL := stdOrthonormalBasis ℝ L; let bM := stdOrthonormalBasis ℝ M
  let A := Matrix.of fun i r ↦ ⟪(bL i : E), (bM r : E)⟫_ℝ
  have hAt : (Matrix.of fun r i ↦ ⟪(bM r : E), (bL i : E)⟫_ℝ) = Aᵀ := by
    ext r i; simp [A, real_inner_comm]
  refine (sq_eq_sq₀ (rawSubspaceDet_nonneg L M) (rawSubspaceDet_nonneg M L)).mp ?_
  rw [rawSubspaceDet_sq_eq_det_gram L M bL, gram_starProjection_orthogonal_eq_one_sub bL bM,
    rawSubspaceDet_sq_eq_det_gram M L bM, gram_starProjection_orthogonal_eq_one_sub bM bL, hAt,
    Matrix.transpose_transpose, Matrix.det_one_sub_mul_comm]

private lemma normDet_orthogonalProjectionOnto_comp_subtype (A B : Submodule ℝ E) :
    (B.orthogonalProjectionOnto.toLinearMap ∘ₗ A.subtype).normDet = rawSubspaceDet A Bᗮ := by
  have hmem (x : A) : rawProjMap A Bᗮ x ∈ B := by
    change Bᗮᗮ.starProjection (x : E) ∈ B
    rw [starProjection_congr (Submodule.orthogonal_orthogonal B)]
    exact B.starProjection_apply_mem (x : E)
  have hcod : B.orthogonalProjectionOnto.toLinearMap ∘ₗ A.subtype =
      (rawProjMap A Bᗮ).codRestrict B hmem := LinearMap.ext fun x ↦ Subtype.ext <| by
    change (B.orthogonalProjectionOnto (x : E) : E) = Bᗮᗮ.starProjection (x : E)
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      starProjection_congr (Submodule.orthogonal_orthogonal B)]
  rw [rawSubspaceDet_eq_normDet, hcod, LinearMap.normDet_codRestrict]

private lemma rawSubspaceDet_orthogonal_of_finrank_add_eq {L M : Submodule ℝ E}
    (hdim : finrank ℝ L + finrank ℝ M = finrank ℝ E) :
    rawSubspaceDet Lᗮ Mᗮ = rawSubspaceDet L M := by
  let f : L →ₗ[ℝ] Mᗮ := Mᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ L.subtype
  have hf_adj : f.adjoint = L.orthogonalProjectionOnto.toLinearMap ∘ₗ Mᗮ.subtype := by
    refine LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_; rw [LinearMap.adjoint_inner_right]
    change ⟪Mᗮ.orthogonalProjectionOnto (x : E), y⟫_ℝ = ⟪x, L.orthogonalProjectionOnto (y : E)⟫_ℝ
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hLM : finrank ℝ L = finrank ℝ Mᗮ := by
    have := Submodule.finrank_add_finrank_orthogonal M; omega
  let bL := stdOrthonormalBasis ℝ L
  let bM := (stdOrthonormalBasis ℝ Mᗮ).reindex (finCongr hLM.symm)
  have heq : f.normDet = f.adjoint.normDet := by
    rw [f.normDet_eq_norm_det_toMatrix bL bM, f.adjoint.normDet_eq_norm_det_toMatrix bM bL,
      LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose, RCLike.star_def, conj_trivial]
  rw [rawSubspaceDet_comm Lᗮ Mᗮ, ← normDet_orthogonalProjectionOnto_comp_subtype Mᗮ L, ← hf_adj,
    ← heq, normDet_orthogonalProjectionOnto_comp_subtype L Mᗮ, Submodule.orthogonal_orthogonal]

/-- Basis-free Euclidean subspace determinant $[L, M]_E$ of subspaces $L, M \subseteq E$. -/
def subspaceDet (L M : Submodule ℝ E) : ℝ := if finrank ℝ L + finrank ℝ M ≤ finrank ℝ E then
    Real.sqrt (LinearMap.det (L.orthogonalProjectionOnto.toLinearMap ∘ₗ
      Mᗮ.starProjection.toLinearMap ∘ₗ L.subtype))
  else Real.sqrt (LinearMap.det
      (Lᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ Mᗮᗮ.starProjection.toLinearMap ∘ₗ Lᗮ.subtype))

/-- Definitional unfolding of `EuclideanSpace.subspaceDet`. -/
theorem subspaceDet_def (L M : Submodule ℝ E) : subspaceDet L M =
    if finrank ℝ L + finrank ℝ M ≤ finrank ℝ E then Real.sqrt (LinearMap.det
      (L.orthogonalProjectionOnto.toLinearMap ∘ₗ Mᗮ.starProjection.toLinearMap ∘ₗ L.subtype))
    else Real.sqrt (LinearMap.det (Lᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ
      Mᗮᗮ.starProjection.toLinearMap ∘ₗ Lᗮ.subtype)) := by rfl

private lemma subspaceDet_eq_ite_raw (L M : Submodule ℝ E) : subspaceDet L M =
    if finrank ℝ L + finrank ℝ M ≤ finrank ℝ E then rawSubspaceDet L M else
      rawSubspaceDet Lᗮ Mᗮ := rfl

/-- Low-dimension formula for `subspaceDet L M` when $\dim L + \dim M \le \dim E$. -/
theorem subspaceDet_eq_of_le {L M : Submodule ℝ E} (h : finrank ℝ L + finrank ℝ M ≤ finrank ℝ E) :
    subspaceDet L M = Real.sqrt (LinearMap.det (L.orthogonalProjectionOnto.toLinearMap ∘ₗ
      Mᗮ.starProjection.toLinearMap ∘ₗ L.subtype)) := by rw [subspaceDet_def, ite_eq_left h]

/-- Orthonormal-basis Gram determinant formula for `subspaceDet L M ^ 2`. -/
theorem subspaceDet_sq_eq_det_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {L M : Submodule ℝ E}
    (h : finrank ℝ L + finrank ℝ M ≤ finrank ℝ E) (b : OrthonormalBasis ι ℝ L) :
    subspaceDet L M ^ 2 = (Matrix.of fun i j : ι ↦
      ⟪Mᗮ.starProjection (b i : E), Mᗮ.starProjection (b j : E)⟫_ℝ).det := by
  rw [subspaceDet_eq_ite_raw, ite_eq_left h]; exact rawSubspaceDet_sq_eq_det_gram L M b

/-- Cross-inner-product determinant formula `subspaceDet L M ^ 2 = (1 - A * Aᵀ).det`. -/
theorem subspaceDet_sq_eq_det_one_sub_mul_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {L M : Submodule ℝ E} (h : finrank ℝ L + finrank ℝ M ≤ finrank ℝ E)
    (bL : OrthonormalBasis ι ℝ L) (bM : OrthonormalBasis κ ℝ M) : subspaceDet L M ^ 2 =
      (1 - (Matrix.of fun (i : ι) (r : κ) ↦ ⟪(bL i : E), (bM r : E)⟫_ℝ) *
        (Matrix.of fun (i : ι) (r : κ) ↦ ⟪(bL i : E), (bM r : E)⟫_ℝ)ᵀ).det := by
  rw [subspaceDet_sq_eq_det_gram h bL, gram_starProjection_orthogonal_eq_one_sub bL bM]

/-- Unconditional orthogonal-complement duality `[Lᗮ, Mᗮ]_E = [L, M]_E` across all dimensions. -/
@[simp, grind =] theorem subspaceDet_orthogonal (L M : Submodule ℝ E) :
    subspaceDet Lᗮ Mᗮ = subspaceDet L M := by
  have hL := Submodule.finrank_add_finrank_orthogonal L
  have hM := Submodule.finrank_add_finrank_orthogonal M
  rw [subspaceDet_eq_ite_raw, subspaceDet_eq_ite_raw, Submodule.orthogonal_orthogonal,
    Submodule.orthogonal_orthogonal]
  rcases lt_trichotomy (finrank ℝ L + finrank ℝ M) (finrank ℝ E) with hlt | heq | hgt
  · rw [ite_eq_right (by omega), ite_eq_left hlt.le]
  · rw [ite_eq_left (by omega), ite_eq_left heq.le]
    exact rawSubspaceDet_orthogonal_of_finrank_add_eq heq
  · rw [ite_eq_left (by omega), ite_eq_right (not_le.mpr hgt)]

/-- High-dimension formula for `subspaceDet L M` when $\dim E \le \dim L + \dim M$. -/
theorem subspaceDet_eq_of_ge {L M : Submodule ℝ E} (h : finrank ℝ E ≤ finrank ℝ L + finrank ℝ M) :
    subspaceDet L M = Real.sqrt (LinearMap.det (Lᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ
      M.starProjection.toLinearMap ∘ₗ Lᗮ.subtype)) := by
  have hL := Submodule.finrank_add_finrank_orthogonal L
  have hM := Submodule.finrank_add_finrank_orthogonal M
  rw [← subspaceDet_orthogonal, subspaceDet_eq_of_le (by omega),
    starProjection_congr (Submodule.orthogonal_orthogonal M)]

/-- Symmetry `[L, M]_E = [M, L]_E` of the Euclidean subspace determinant. -/
theorem subspaceDet_comm (L M : Submodule ℝ E) : subspaceDet L M = subspaceDet M L := by
  rw [subspaceDet_eq_ite_raw, subspaceDet_eq_ite_raw, add_comm (finrank ℝ M)]
  split_ifs <;> exact rawSubspaceDet_comm _ _

/-- Left trivial-subspace identity `subspaceDet ⊥ M = 1`. -/
@[simp, grind =] theorem subspaceDet_bot_left (M : Submodule ℝ E) : subspaceDet ⊥ M = 1 := by
  rw [subspaceDet_eq_ite_raw, ite_eq_left (by simpa using Submodule.finrank_le M),
    rawSubspaceDet_eq_normDet]; exact LinearMap.normDet_of_subsingleton _

/-- Right trivial-subspace identity `subspaceDet L ⊥ = 1`. -/
@[simp, grind =] theorem subspaceDet_bot_right (L : Submodule ℝ E) : subspaceDet L ⊥ = 1 := by
  rw [subspaceDet_comm, subspaceDet_bot_left]

/-- Left full-space identity `subspaceDet ⊤ M = 1`. -/
@[simp, grind =] theorem subspaceDet_top_left (M : Submodule ℝ E) : subspaceDet ⊤ M = 1 := by
  rw [← subspaceDet_orthogonal, Submodule.top_orthogonal_eq_bot, subspaceDet_bot_left]

/-- Right full-space identity `subspaceDet L ⊤ = 1`. -/
@[simp, grind =] theorem subspaceDet_top_right (L : Submodule ℝ E) : subspaceDet L ⊤ = 1 := by
  rw [subspaceDet_comm, subspaceDet_top_left]

/-- Nonnegativity `0 ≤ subspaceDet L M` for all subspaces `L, M`. -/
theorem subspaceDet_nonneg (L M : Submodule ℝ E) : 0 ≤ subspaceDet L M := by
  rw [subspaceDet_eq_ite_raw]; split_ifs <;> exact rawSubspaceDet_nonneg _ _

/-- Contraction bound `subspaceDet L M ≤ 1` for all subspaces `L, M`. -/
theorem subspaceDet_le_one (L M : Submodule ℝ E) : subspaceDet L M ≤ 1 := by
  suffices hraw : ∀ A B : Submodule ℝ E, rawSubspaceDet A B ≤ 1 by
    rw [subspaceDet_eq_ite_raw]; split_ifs <;> exact hraw _ _
  intro A B; let bA := stdOrthonormalBasis ℝ A; let bB := stdOrthonormalBasis ℝ B
  let M_AB := Matrix.of fun i r ↦ ⟪(bA i : E), (bB r : E)⟫_ℝ
  have hG : (1 - M_AB * M_ABᵀ).PosSemidef := by
    rw [← gram_starProjection_orthogonal_eq_one_sub bA bB]; exact Matrix.posSemidef_gram ℝ _
  have hAAt : (M_AB * M_ABᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose M_AB
  have hle := hG.det_le_det_add hAAt; rw [sub_add_cancel, Matrix.det_one] at hle
  have hsq : rawSubspaceDet A B ^ 2 ≤ 1 := by
    rwa [rawSubspaceDet_sq_eq_det_gram A B bA, gram_starProjection_orthogonal_eq_one_sub bA bB]
  nlinarith [rawSubspaceDet_nonneg A B]

/-- Invariance of `subspaceDet` under any linear isometry equivalence `U : E ≃ₗᵢ[ℝ] F`. -/
@[simp, grind =] theorem subspaceDet_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (U : E ≃ₗᵢ[ℝ] F) (L M : Submodule ℝ E) :
    subspaceDet (L.map U.toLinearMap) (M.map U.toLinearMap) = subspaceDet L M := by
  suffices hraw : ∀ A B : Submodule ℝ E,
      rawSubspaceDet (A.map U.toLinearMap) (B.map U.toLinearMap) = rawSubspaceDet A B by
    rw [subspaceDet_eq_ite_raw, subspaceDet_eq_ite_raw,
      LinearEquiv.finrank_map_eq U.toLinearEquiv L, LinearEquiv.finrank_map_eq U.toLinearEquiv M,
      U.toLinearEquiv.finrank_eq.symm]; split_ifs
    · exact hraw L M
    · rw [map_orthogonal_linearIsometryEquiv, map_orthogonal_linearIsometryEquiv]
      exact hraw Lᗮ Mᗮ
  intro A B; let bA := stdOrthonormalBasis ℝ A; let bB := stdOrthonormalBasis ℝ B
  let bUA := bA.map (submoduleMapLinearIsometryEquiv U A)
  let bUB := bB.map (submoduleMapLinearIsometryEquiv U B)
  have hmat : (Matrix.of fun i r ↦ ⟪(bUA i : F), (bUB r : F)⟫_ℝ) =
      Matrix.of fun i r ↦ ⟪(bA i : E), (bB r : E)⟫_ℝ :=
    Matrix.ext fun i r ↦ U.inner_map_map (bA i : E) (bB r : E)
  refine (sq_eq_sq₀ (rawSubspaceDet_nonneg _ _) (rawSubspaceDet_nonneg _ _)).mp ?_
  rw [rawSubspaceDet_sq_eq_det_gram _ _ bUA, gram_starProjection_orthogonal_eq_one_sub bUA bUB,
    rawSubspaceDet_sq_eq_det_gram _ _ bA, gram_starProjection_orthogonal_eq_one_sub bA bB, hmat]

/-- Intrinsic subspace restriction for `A, B ≤ K` (`finrank A + finrank B ≤ finrank K`). -/
theorem subspaceDet_of_le {A B K : Submodule ℝ E} (hA : A ≤ K) (hB : B ≤ K)
    (hdim : finrank ℝ A + finrank ℝ B ≤ finrank ℝ K) :
    subspaceDet A B = subspaceDet (A.comap K.subtype) (B.comap K.subtype) := by
  let eA := comapSubtypeLinearIsometryEquiv hA; let eB := comapSubtypeLinearIsometryEquiv hB
  have hdimK : finrank ℝ (A.comap K.subtype) + finrank ℝ (B.comap K.subtype) ≤ finrank ℝ K := by
    rwa [eA.toLinearEquiv.finrank_eq, eB.toLinearEquiv.finrank_eq]
  let bA₁ := stdOrthonormalBasis ℝ (A.comap K.subtype)
  let bB₁ := stdOrthonormalBasis ℝ (B.comap K.subtype)
  refine (sq_eq_sq₀ (subspaceDet_nonneg _ _) (subspaceDet_nonneg _ _)).mp ?_
  rw [subspaceDet_sq_eq_det_one_sub_mul_transpose (hdim.trans (Submodule.finrank_le K))
      (bA₁.map eA) (bB₁.map eB), subspaceDet_sq_eq_det_one_sub_mul_transpose hdimK bA₁ bB₁]; rfl

/-- Orthogonal direct-sum cancellation for `L', M' ≤ L₀ᗮ` with
`finrank L₀ᗮ ≤ finrank L' + finrank M'`. -/
theorem subspaceDet_sup_of_le_orthogonal {L₀ L' M' : Submodule ℝ E} (hL' : L' ≤ L₀ᗮ)
    (hM' : M' ≤ L₀ᗮ) (hdim : finrank ℝ L₀ᗮ ≤ finrank ℝ L' + finrank ℝ M') :
    subspaceDet (L₀ ⊔ L') (L₀ ⊔ M') =
      subspaceDet (L'.comap L₀ᗮ.subtype) (M'.comap L₀ᗮ.subtype) := by
  have hcomap : ∀ {W : Submodule ℝ E}, W ≤ L₀ᗮ →
      ((L₀ ⊔ W)ᗮ).comap L₀ᗮ.subtype = (W.comap L₀ᗮ.subtype)ᗮ := fun {W} hW ↦ by
    ext y; simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_orthogonal,
      Submodule.mem_sup]
    refine ⟨fun hy z hz ↦ hy (z : E) ⟨0, L₀.zero_mem, (z : E), hz, zero_add _⟩, ?_⟩
    rintro hy _ ⟨u, hu, w, hw, rfl⟩
    have hw_orth : ⟪w, (y : E)⟫_ℝ = 0 := hy ⟨w, hW hw⟩ hw
    rw [inner_add_left, (Submodule.mem_orthogonal L₀ (y : E)).mp y.property u hu, hw_orth, add_zero]
  have hrank : ∀ {W : Submodule ℝ E}, W ≤ L₀ᗮ →
      finrank ℝ (L₀ ⊔ W)ᗮ = finrank ℝ L₀ᗮ - finrank ℝ W := fun {W} hW ↦ by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq L₀ W
    rw [(L₀.orthogonal_disjoint.mono_right hW).eq_bot, finrank_bot, add_zero] at hsup
    have := Submodule.finrank_add_finrank_orthogonal (L₀ ⊔ W)
    have := Submodule.finrank_add_finrank_orthogonal L₀; omega
  rw [← subspaceDet_orthogonal (L₀ ⊔ L') (L₀ ⊔ M'), subspaceDet_of_le
    (Submodule.orthogonal_le le_sup_left) (Submodule.orthogonal_le le_sup_left)
    (by rw [hrank hL', hrank hM']; omega), hcomap hL', hcomap hM', subspaceDet_orthogonal]

/-- Low-dimension vanishing criterion: `subspaceDet L M = 0 ↔ L ⊓ M ≠ ⊥`. -/
theorem subspaceDet_eq_zero_iff_of_le {L M : Submodule ℝ E}
    (h : finrank ℝ L + finrank ℝ M ≤ finrank ℝ E) : subspaceDet L M = 0 ↔ L ⊓ M ≠ ⊥ := by
  have hker (x : L) : x ∈ LinearMap.ker (rawProjMap L M) ↔ (x : E) ∈ M := by
    rw [LinearMap.mem_ker]; change Mᗮ.starProjection (x : E) = 0 ↔ (x : E) ∈ M
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  rw [subspaceDet_eq_ite_raw, ite_eq_left h, rawSubspaceDet_eq_normDet,
    LinearMap.normDet_eq_zero_iff_ker_ne_bot, ne_eq, ne_eq, Submodule.eq_bot_iff,
    Submodule.eq_bot_iff]
  exact not_congr ⟨fun hk x hx ↦ congrArg Subtype.val (hk ⟨x, hx.1⟩ ((hker _).mpr hx.2)),
    fun hi x hx ↦ Subtype.ext (hi x.val ⟨x.property, (hker x).mp hx⟩)⟩

/-- Low-dimension positivity criterion: `0 < subspaceDet L M ↔ Disjoint L M`. -/
theorem subspaceDet_pos_iff_of_le {L M : Submodule ℝ E}
    (h : finrank ℝ L + finrank ℝ M ≤ finrank ℝ E) : 0 < subspaceDet L M ↔ Disjoint L M := by
  rw [lt_iff_le_and_ne, and_iff_right (subspaceDet_nonneg L M), ne_comm, ne_eq,
    subspaceDet_eq_zero_iff_of_le h, not_not, ← disjoint_iff]

/-- High-dimension vanishing criterion: `subspaceDet L M = 0 ↔ L ⊔ M ≠ ⊤`. -/
theorem subspaceDet_eq_zero_iff_of_ge {L M : Submodule ℝ E}
    (h : finrank ℝ E ≤ finrank ℝ L + finrank ℝ M) : subspaceDet L M = 0 ↔ L ⊔ M ≠ ⊤ := by
  have hL := Submodule.finrank_add_finrank_orthogonal L
  have hM := Submodule.finrank_add_finrank_orthogonal M
  have hsup_orth : (L ⊔ M)ᗮ = Lᗮ ⊓ Mᗮ := by
    ext x; simp only [Submodule.mem_orthogonal, Submodule.mem_inf, Submodule.mem_sup]
    refine ⟨fun hx ↦ ⟨fun y hy ↦ hx y ⟨y, hy, 0, M.zero_mem, add_zero y⟩,
      fun z hz ↦ hx z ⟨0, L.zero_mem, z, hz, zero_add z⟩⟩, ?_⟩
    rintro ⟨hLx, hMx⟩ _ ⟨y, hy, z, hz, rfl⟩; rw [inner_add_left, hLx y hy, hMx z hz, add_zero]
  rw [← subspaceDet_orthogonal, subspaceDet_eq_zero_iff_of_le (by omega), ← hsup_orth,
    ne_eq, ne_eq]
  refine not_congr ⟨fun hbot ↦ ?_, fun htop ↦ by rw [htop, Submodule.top_orthogonal_eq_bot]⟩
  rw [← Submodule.orthogonal_orthogonal (L ⊔ M), hbot, Submodule.bot_orthogonal_eq_top]

/-- High-dimension positivity criterion: `0 < subspaceDet L M ↔ Codisjoint L M`. -/
theorem subspaceDet_pos_iff_of_ge {L M : Submodule ℝ E}
    (h : finrank ℝ E ≤ finrank ℝ L + finrank ℝ M) : 0 < subspaceDet L M ↔ Codisjoint L M := by
  rw [lt_iff_le_and_ne, and_iff_right (subspaceDet_nonneg L M), ne_comm, ne_eq,
    subspaceDet_eq_zero_iff_of_ge h, not_not, ← codisjoint_iff]

/-- Unit-line formula: for `‖u‖ = 1` and `finrank M < finrank E`,
`subspaceDet (ℝ ∙ u) M = ‖Mᗮ.starProjection u‖`. -/
theorem subspaceDet_span_singleton {u : E} (hu : ‖u‖ = 1) {M : Submodule ℝ E}
    (hM : finrank ℝ M < finrank ℝ E) : subspaceDet (ℝ ∙ u) M = ‖Mᗮ.starProjection u‖ := by
  have hrank : finrank ℝ (ℝ ∙ u) = 1 :=
    finrank_span_singleton (norm_ne_zero_iff.mp (hu ▸ one_ne_zero))
  let v : Fin 1 → (ℝ ∙ u) := fun _ ↦ ⟨u, Submodule.mem_span_singleton_self u⟩
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j; rw [Subsingleton.elim i j, ite_eq_left rfl]
    change ⟪u, u⟫_ℝ = 1; rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := (Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin, hrank])).ge
  let b : OrthonormalBasis (Fin 1) ℝ (ℝ ∙ u) := OrthonormalBasis.mk hv_orth hv_span
  refine (sq_eq_sq₀ (subspaceDet_nonneg _ _) (norm_nonneg _)).mp ?_
  rw [subspaceDet_sq_eq_det_gram (by omega) b, Matrix.det_unique]
  simp only [Matrix.of_apply, b, OrthonormalBasis.coe_mk, v, real_inner_self_eq_norm_sq]
end SubspaceDeterminant

section GrassmannianContinuity
/-- $\mathrm{O}(n)$-invariance of `subspaceDet` on bundled Grassmannian subspaces. -/
@[grind =] theorem subspaceDet_orthAct {n p q : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (L : Grassmannian n p) (M : Grassmannian n q) :
    subspaceDet (Grassmannian.orthAct Q L).toSubmodule (Grassmannian.orthAct Q M).toSubmodule =
      subspaceDet L.toSubmodule M.toSubmodule := by
  rw [Grassmannian.toSubmodule_orthAct, Grassmannian.toSubmodule_orthAct,
    subspaceDet_map_linearIsometryEquiv]

/-- $\mathrm{SO}(n)$-invariance of `subspaceDet` on bundled Grassmannian subspaces. -/
@[grind =] theorem subspaceDet_rotAct {n p q : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (L : Grassmannian n p) (M : Grassmannian n q) :
    subspaceDet (Grassmannian.rotAct g L).toSubmodule (Grassmannian.rotAct g M).toSubmodule =
      subspaceDet L.toSubmodule M.toSubmodule := by
  rw [Grassmannian.rotAct_def, Grassmannian.rotAct_def, subspaceDet_orthAct]

private lemma continuous_subspaceDet_grassmannian_of_le (n p q : ℕ) (hp : p ≤ n) (hq : q ≤ n)
    (hpq : p + q ≤ n) : Continuous fun x : Grassmannian n p × Grassmannian n q ↦
      subspaceDet x.1.toSubmodule x.2.toSubmodule := by
  let L₀ := Grassmannian.stdCoord n p hp; let M₀ := Grassmannian.stdCoord n q hq
  let Φ : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ →
    Grassmannian n p × Grassmannian n q :=
    fun g ↦ (Grassmannian.orthAct g.1 L₀, Grassmannian.orthAct g.2 M₀)
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΦ_surj : Function.Surjective Φ := fun x ↦
    let ⟨Q₁, hQ₁⟩ := Grassmannian.exists_orthAct_eq L₀ x.1
    let ⟨Q₂, hQ₂⟩ := Grassmannian.exists_orthAct_eq M₀ x.2; ⟨(Q₁, Q₂), Prod.ext hQ₁ hQ₂⟩
  rw [(hΦ_cont.isClosedMap.isQuotientMap hΦ_cont hΦ_surj).continuous_iff]
  let b₀ := stdOrthonormalBasis ℝ L₀.toSubmodule
  let P_perp : Grassmannian n q → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun M ↦ (Grassmannian.orthComplEquiv hq M).starProjection
  have hP_cont : Continuous P_perp := (Grassmannian.continuous_starProjection n (n - q)).comp
    (Grassmannian.orthComplEquiv hq).continuous
  have hcomp : ((fun x : Grassmannian n p × Grassmannian n q ↦
      subspaceDet x.1.toSubmodule x.2.toSubmodule) ∘ Φ) = fun g ↦ Real.sqrt (Matrix.of fun i j ↦
      ⟪P_perp (Grassmannian.orthAct g.2 M₀)
        ((orthToLinearIsometryEquiv g.1).toContinuousLinearMap (b₀ i).val),
        P_perp (Grassmannian.orthAct g.2 M₀)
          ((orthToLinearIsometryEquiv g.1).toContinuousLinearMap (b₀ j).val)⟫_ℝ).det := by
    funext g; let U₁ := orthToLinearIsometryEquiv g.1
    let b₁ := b₀.map (submoduleMapLinearIsometryEquiv U₁ L₀.toSubmodule)
    have hdim : finrank ℝ (L₀.toSubmodule.map U₁.toLinearMap) +
        finrank ℝ (Grassmannian.orthAct g.2 M₀).toSubmodule ≤
        finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      simpa [LinearEquiv.finrank_map_eq, finrank_euclideanSpace_fin] using hpq
    rw [Function.comp_apply]; dsimp only [Φ]
    rw [Grassmannian.toSubmodule_orthAct g.1 L₀, ← Real.sqrt_sq (subspaceDet_nonneg _ _),
      subspaceDet_sq_eq_det_gram hdim b₁]; congr 2
  rw [hcomp]; refine Continuous.sqrt (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_))
  have hvec (k) : Continuous fun g : Matrix.orthogonalGroup (Fin n) ℝ ×
      Matrix.orthogonalGroup (Fin n) ℝ ↦ P_perp (Grassmannian.orthAct g.2 M₀)
      ((orthToLinearIsometryEquiv g.1).toContinuousLinearMap (b₀ k).val) :=
    (hP_cont.comp ((Grassmannian.continuous_orthAct n q).comp
      (continuous_snd.prodMk continuous_const))).clm_apply
      (((continuous_orthToLinearIsometryEquiv n).comp continuous_fst).clm_apply continuous_const)
  exact (hvec i).inner (hvec j)

/-- Joint continuity of `(L, M) ↦ subspaceDet L.toSubmodule M.toSubmodule`. -/
@[continuity, fun_prop] theorem continuous_subspaceDet_grassmannian (n p q : ℕ) :
    Continuous fun x : Grassmannian n p × Grassmannian n q ↦
      subspaceDet x.1.toSubmodule x.2.toSubmodule := by
  by_cases hpq_le : p ≤ n ∧ q ≤ n
  · rcases hpq_le with ⟨hp, hq⟩; rcases le_or_gt (p + q) n with hpq | hpq
    · exact continuous_subspaceDet_grassmannian_of_le n p q hp hq hpq
    · refine ((continuous_subspaceDet_grassmannian_of_le n (n - p) (n - q)
          (Nat.sub_le n p) (Nat.sub_le n q) (by omega)).comp
        ((Grassmannian.orthComplEquiv hp).continuous.prodMap
          (Grassmannian.orthComplEquiv hq).continuous)).congr fun x ↦ ?_
      dsimp only [Function.comp_apply, Prod.map]
      rw [Grassmannian.toSubmodule_orthComplEquiv, Grassmannian.toSubmodule_orthComplEquiv,
        subspaceDet_orthogonal]
  · have : Subsingleton (Grassmannian n p × Grassmannian n q) :=
      ⟨fun a _ ↦ False.elim (hpq_le ⟨a.1.le_dim, a.2.le_dim⟩)⟩
    let _ := Subsingleton.discreteTopology (α := Grassmannian n p × Grassmannian n q)
    exact continuous_of_discreteTopology

/-- Joint Borel measurability of `(L, M) ↦ subspaceDet L.toSubmodule M.toSubmodule`. -/
@[fun_prop] theorem measurable_subspaceDet_grassmannian (n p q : ℕ) :
    Measurable fun x : Grassmannian n p × Grassmannian n q ↦
      subspaceDet x.1.toSubmodule x.2.toSubmodule :=
  (continuous_subspaceDet_grassmannian n p q).measurable
end GrassmannianContinuity

/-! ### 2. Complementary Orthogonal Projection Jacobian Formula -/

section ProjectionJacobian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- Restricted orthogonal projection $\pi_{M \to L^\perp} \colon M \to L^\perp$. -/
def projOrthMap (L M : Submodule ℝ E) : M →ₗ[ℝ] Lᗮ :=
  Lᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ M.subtype

/-- Definitional unfolding of `EuclideanSpace.projOrthMap`. -/
theorem projOrthMap_def (L M : Submodule ℝ E) :
    projOrthMap L M = Lᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ M.subtype := by rfl

/-- Coercion of `projOrthMap L M x` to `E` equals `Lᗮ.starProjection x`. -/
@[simp, grind =] theorem coe_projOrthMap_apply (L M : Submodule ℝ E) (x : M) :
    (projOrthMap L M x : E) = Lᗮ.starProjection (x : E) :=
  Submodule.coe_orthogonalProjectionOnto_apply Lᗮ (x : E)

private lemma normDet_projOrthMap {L M : Submodule ℝ E}
    (hdim : finrank ℝ L + finrank ℝ M = finrank ℝ E) :
    (projOrthMap L M).normDet = subspaceDet M L := by
  rw [projOrthMap_def, normDet_orthogonalProjectionOnto_comp_subtype,
    Submodule.orthogonal_orthogonal, subspaceDet_eq_ite_raw, ite_eq_left (by omega)]

/-- When $\dim L + \dim M = \dim E$ and `Disjoint L M`, `projOrthMap L M` is bijective. -/
theorem bijective_projOrthMap {L M : Submodule ℝ E}
    (hdim : finrank ℝ L + finrank ℝ M = finrank ℝ E) (hdisj : Disjoint L M) :
    Function.Bijective (projOrthMap L M) := by
  have hrank : finrank ℝ M = finrank ℝ Lᗮ := by
    have := Submodule.finrank_add_finrank_orthogonal L; omega
  have hpos : 0 < (projOrthMap L M).normDet := by
    rw [normDet_projOrthMap hdim, subspaceDet_pos_iff_of_le (by omega)]; exact hdisj.symm
  have hinj := ((projOrthMap L M).normDet_ne_zero_tfae.out 1 5).mp hpos.ne'
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj⟩

section Measure
variable [MeasurableSpace E] [BorelSpace E]
/-- Unconditional volume scaling `volume (projOrthMap L M '' s) = ofReal [M, L] * volume s`. -/
theorem volume_image_projOrthMap {L M : Submodule ℝ E}
    (hdim : finrank ℝ L + finrank ℝ M = finrank ℝ E) (s : Set M) :
    volume (projOrthMap L M '' s) = ENNReal.ofReal (subspaceDet M L) * volume s := by
  have hrank : finrank ℝ Lᗮ = finrank ℝ M := by
    have := Submodule.finrank_add_finrank_orthogonal L; omega
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Lᗮ), hrank,
    (projOrthMap L M).euclideanHausdorffMeasure_image_eq_normDet_mul_volume,
    normDet_projOrthMap hdim]

private lemma volume_eq_subspaceDet_smul_map_projOrthMap {L M : Submodule ℝ E}
    (hdim : finrank ℝ L + finrank ℝ M = finrank ℝ E) (hdisj : Disjoint L M) :
    (volume : Measure Lᗮ) =
      ENNReal.ofReal (subspaceDet M L) • (volume : Measure M).map (projOrthMap L M) := by
  have hrank : finrank ℝ M = finrank ℝ Lᗮ := by
    have := Submodule.finrank_add_finrank_orthogonal L; omega
  let e : M ≃ₗᵢ[ℝ] Lᗮ := (stdOrthonormalBasis ℝ M).equiv
    ((stdOrthonormalBasis ℝ Lᗮ).reindex (finCongr hrank.symm)) (Equiv.refl _)
  let S : Lᗮ →ₗ[ℝ] Lᗮ := projOrthMap L M ∘ₗ e.symm.toLinearIsometry.toLinearMap
  have hdet_abs : |LinearMap.det S| = subspaceDet M L := by
    rw [← LinearMap.normDet_eq_abs_det, LinearMap.normDet_comp_of_finrank_eq _ _ hrank.symm,
      e.symm.toLinearIsometry.normDet_eq_one, mul_one, normDet_projOrthMap hdim]
  have hpos : 0 < subspaceDet M L := (subspaceDet_pos_iff_of_le (by omega)).mpr hdisj.symm
  have hdet_ne : LinearMap.det S ≠ 0 := fun h0 ↦ hpos.ne (by rw [← hdet_abs, h0, abs_zero])
  have hfactor : (projOrthMap L M : M → Lᗮ) = S ∘ e := by funext x; simp [S]
  rw [hfactor, ← Measure.map_map S.continuous_of_finiteDimensional.measurable
      e.continuous.measurable, e.measurePreserving.map_eq,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet_ne, abs_inv, hdet_abs, smul_smul,
    ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_smul]

/-- Complementary orthogonal projection Jacobian formula (`lintegral` form). -/
theorem lintegral_projOrth_complementary {L M : Submodule ℝ E}
    (hdim : finrank ℝ L + finrank ℝ M = finrank ℝ E) (hdisj : Disjoint L M)
    {f : Lᗮ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ y : Lᗮ, f y ∂volume =
      ENNReal.ofReal (subspaceDet M L) * ∫⁻ x : M, f (projOrthMap L M x) ∂volume := by
  conv_lhs => rw [volume_eq_subspaceDet_smul_map_projOrthMap hdim hdisj]
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_map hf (projOrthMap L M).continuous_of_finiteDimensional.measurable]

/-- Complementary orthogonal projection Jacobian formula (Bochner `integral` form). -/
theorem integral_projOrth_complementary {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L M : Submodule ℝ E} (hdim : finrank ℝ L + finrank ℝ M = finrank ℝ E)
    (hdisj : Disjoint L M) (g : Lᗮ → V) :
    ∫ y : Lᗮ, g y ∂volume = subspaceDet M L • ∫ x : M, g (projOrthMap L M x) ∂volume := by
  let φ : M ≃L[ℝ] Lᗮ := (LinearEquiv.ofBijective (projOrthMap L M)
    (bijective_projOrthMap hdim hdisj)).toContinuousLinearEquiv
  conv_lhs => rw [volume_eq_subspaceDet_smul_map_projOrthMap hdim hdisj]
  rw [integral_smul_measure, ENNReal.toReal_ofReal (subspaceDet_nonneg M L),
    show (projOrthMap L M : M → Lᗮ) = φ.toHomeomorph from rfl,
    φ.toHomeomorph.measurableEmbedding.integral_map]
end Measure
end ProjectionJacobian

/-! ### 3. Hug–Schneider–Schuster Grassmannian Power-Moment Formula -/

section PowerMoment
open TauCeti.Probability
private def rowsOfMatrix {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ) (r : Fin d) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (G r)

private lemma coe_wishartGram_rowsOfMatrix {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ) :
    (wishartGram (rowsOfMatrix G) : Matrix (Fin m) (Fin m) ℝ) = Gᵀ * G := by
  ext i j; rw [coe_wishartGram]
  simp [rowsOfMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]

private lemma measurable_wishartGram_rowsOfMatrix (d m : ℕ) :
    Measurable fun G : Matrix (Fin d) (Fin m) ℝ ↦ wishartGram (rowsOfMatrix G) :=
  (continuous_induced_rng.2 <| (continuous_id.matrix_transpose.matrix_mul continuous_id).congr
    fun G ↦ (coe_wishartGram_rowsOfMatrix G).symm).measurable

private lemma map_wishartGram_stdGaussianMatrixMeasure {d m : ℕ} (hm : m ≤ d) :
    (stdGaussianMatrixMeasure d m).map (fun G ↦ wishartGram (rowsOfMatrix G)) =
      nonsingularWishartMeasure (d : ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let μ₁ : Measure ℝ := gaussianReal 0 1
  let P : Measure (Fin d → Fin m → ℝ) := Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ μ₁
  have mp := (TauCeti.measurePreserving_piCurry (fun _ : Fin d ↦ fun _ : Fin m ↦ μ₁)).comp
    (measurePreserving_piCongrLeft (fun _ : (Σ _ : Fin d, Fin m) ↦ μ₁)
      (Equiv.sigmaEquivProd (Fin d) (Fin m)).symm)
  have hmeas_of : Measurable (Matrix.of : (Fin d → Fin m → ℝ) → Matrix (Fin d) (Fin m) ℝ) := by
    rw [Matrix.measurable_iff]
    intro i j
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hP_map : P.map Matrix.of = stdGaussianMatrixMeasure d m := by
    dsimp only [P]; rw [← mp.map_eq, Measure.map_map hmeas_of mp.measurable,
      stdGaussianMatrixMeasure_def]
    refine congrArg (Measure.map · _) (funext fun f ↦ Matrix.ext fun i j ↦ ?_)
    simp only [Function.comp_apply, Matrix.of_apply, MeasurableEquiv.coe_piCurry, Sigma.curry]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : (Σ _ : Fin d, Fin m) ↦ ℝ)
      (Equiv.sigmaEquivProd (Fin d) (Fin m)).symm f ⟨i, j⟩
  let X : Fin d → (Fin d → Fin m → ℝ) → EuclideanSpace ℝ (Fin m) := fun r ω ↦ WithLp.toLp 2 (ω r)
  have htoLp : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.measurable
  have hX : ∀ r : Fin d,
      HasLaw (X r) (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) P := fun r ↦ by
    refine ⟨(htoLp.comp (measurable_pi_apply r)).aemeasurable, ?_⟩
    change P.map (WithLp.toLp 2 ∘ Function.eval r) = _
    rw [← Measure.map_map htoLp (measurable_pi_apply r),
      (measurePreserving_eval (fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ μ₁) r).map_eq,
      map_pi_eq_stdGaussian, multivariateGaussian_zero_one]
  rw [← hP_map, Measure.map_map (measurable_wishartGram_rowsOfMatrix d m) hmeas_of]
  exact (hasLaw_wishartGram_gaussian_nonsingularWishartMeasure (Matrix.PosDef.one (n := Fin m)) hm
    hX (iIndepFun_pi fun _ ↦ htoLp.aemeasurable)).map_eq

private lemma det_transpose_mul_self_nonneg {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ) :
    0 ≤ (Gᵀ * G).det := by
  have hpsd : (Gᵀ * G).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self G
  exact hpsd.det_nonneg

private lemma lintegral_det_gram_rpow_stdGaussianMatrixMeasure {d m : ℕ} (hm1 : 1 ≤ m)
    (hm : m ≤ d) {α : ℝ} (hα : 0 ≤ α) :
    ∫⁻ G : Matrix (Fin d) (Fin m) ℝ, ENNReal.ofReal ((Gᵀ * G).det ^ (α / 2))
        ∂stdGaussianMatrixMeasure d m = ENNReal.ofReal (2 ^ ((m : ℝ) * (α / 2)) *
          ∏ i : Fin m, Real.Gamma (((d : ℝ) - i + α) / 2) / Real.Gamma (((d : ℝ) - i) / 2)) := by
  have hd_lt : (m : ℝ) - 1 < (d : ℝ) := by exact_mod_cast Nat.sub_one_lt_of_le hm1 hm
  have hq : -(((d : ℝ) - (m : ℝ) + 1) / 2) < α / 2 := by
    linarith [sub_nonneg.mpr (Nat.cast_le.mpr hm : (m : ℝ) ≤ d)]
  have hW_int := (integrable_rpow_det_nonsingularWishartMeasure_iff (by omega)
    (Matrix.PosDef.one (n := Fin m)) hd_lt (α / 2)).mpr hq
  have hdet_meas : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
      (A : Matrix (Fin m) (Fin m) ℝ).det ^ (α / 2) :=
    continuous_subtypeVal.matrix_det.measurable.pow_const (α / 2)
  have hG_int : Integrable (fun G : Matrix (Fin d) (Fin m) ℝ ↦ (Gᵀ * G).det ^ (α / 2))
      (stdGaussianMatrixMeasure d m) := by
    rw [← map_wishartGram_stdGaussianMatrixMeasure hm] at hW_int
    simpa only [Function.comp_def, coe_wishartGram_rowsOfMatrix] using
      (integrable_map_measure hdet_meas.aestronglyMeasurable
        (measurable_wishartGram_rowsOfMatrix d m).aemeasurable).mp hW_int
  rw [← ofReal_integral_eq_lintegral_ofReal hG_int (Filter.Eventually.of_forall
    fun G ↦ Real.rpow_nonneg (det_transpose_mul_self_nonneg G) _)]; congr 1
  have hint := integral_rpow_det_nonsingularWishartMeasure (Matrix.PosDef.one (n := Fin m))
    hd_lt hq
  rw [← map_wishartGram_stdGaussianMatrixMeasure (d := d) (m := m) hm,
    integral_map (measurable_wishartGram_rowsOfMatrix d m).aemeasurable
      hdet_meas.aestronglyMeasurable] at hint
  simp only [coe_wishartGram_rowsOfMatrix, Matrix.det_one, Real.one_rpow, mul_one] at hint
  rw [hint, mul_div_assoc, TauCeti.multivariateGamma_div_multivariateGamma]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 2 <;> ring

private lemma map_submatrix_stdGaussianMatrixMeasure {n k m : ℕ} (hk : k ≤ n) :
    (stdGaussianMatrixMeasure n m).map (fun G ↦ G.submatrix (Fin.castLE hk) id) =
      stdGaussianMatrixMeasure k m := by
  have hMN (d : ℕ) : stdGaussianMatrixMeasure d m =
      matrixNormalMeasure (0 : Matrix (Fin d) (Fin m) ℝ) 1 1 := by
    rw [stdGaussianMatrixMeasure_eq_withDensity, matrixNormalMeasure_eq_withDensity 0
      (Matrix.PosDef.one (n := Fin d)) (Matrix.PosDef.one (n := Fin m))]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
    rw [congrFun (matrixNormalPDF_eq_ofReal (0 : Matrix (Fin d) (Fin m) ℝ) 1 1) G]; dsimp only
    rw [matrixNormalPDFReal_of_posDef 0 G (Matrix.PosDef.one (n := Fin d))
      (Matrix.PosDef.one (n := Fin m))]
    simp only [inv_one, Matrix.one_mul, sub_zero, Matrix.mul_one, Matrix.det_one, Real.one_rpow,
      mul_one, Fintype.card_fin, Nat.cast_mul]
    congr 5
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  let A : Matrix (Fin k) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hk) id
  have hAG : (fun G : Matrix (Fin n) (Fin m) ℝ ↦ G.submatrix (Fin.castLE hk) id) =
      fun G ↦ A * G * (1 : Matrix (Fin m) (Fin m) ℝ) + 0 := by
    funext G; ext i j; simp [A, Matrix.mul_apply, Matrix.one_apply]
  rw [hMN n, hMN k, hAG, map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one
    Matrix.PosSemidef.one A 1 0, show A * (1 : Matrix (Fin n) (Fin n) ℝ) * Aᵀ =
      (1 : Matrix (Fin k) (Fin k) ℝ) by
      rw [Matrix.mul_one]; ext i₁ i₂; simp [A, Matrix.mul_apply, Matrix.one_apply]]; simp

private def colSpanGrassmannian (n m : ℕ) (hm : m ≤ n) (G : Matrix (Fin n) (Fin m) ℝ) :
    Grassmannian n m :=
  (Grassmannian.measurableEquivProjectionGrassmannian n m).symm (rangeProjOrStd n m hm G)

private lemma measurable_colSpanGrassmannian (n m : ℕ) (hm : m ≤ n) :
    Measurable (colSpanGrassmannian n m hm) :=
  (Grassmannian.measurableEquivProjectionGrassmannian n m).symm.measurable.comp
    (measurable_rangeProjOrStd n m hm)

private lemma measurable_det_gram_rpow {d m : ℕ} (β : ℝ) :
    Measurable fun G : Matrix (Fin d) (Fin m) ℝ ↦ ENNReal.ofReal ((Gᵀ * G).det ^ β) :=
  ((continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det.measurable.pow_const
    β).ennreal_ofReal

private lemma weighted_stdGaussian_map_colSpan {n m : ℕ} (hm : m ≤ n) {α c : ℝ} (hc_pos : 0 < c)
    (hc_eq : ∫⁻ G : Matrix (Fin n) (Fin m) ℝ, ENNReal.ofReal ((Gᵀ * G).det ^ (α / 2))
        ∂stdGaussianMatrixMeasure n m = ENNReal.ofReal c) :
    ((stdGaussianMatrixMeasure n m).withDensity
        fun G ↦ ENNReal.ofReal c⁻¹ * ENNReal.ofReal ((Gᵀ * G).det ^ (α / 2))).map
      (colSpanGrassmannian n m hm) = Grassmannian.probMeasure n m hm := by
  let w : Matrix (Fin n) (Fin m) ℝ → ℝ≥0∞ :=
    fun G ↦ ENNReal.ofReal c⁻¹ * ENNReal.ofReal ((Gᵀ * G).det ^ (α / 2))
  have hw_meas : Measurable w := measurable_const.mul (measurable_det_gram_rpow _)
  let μ_G := (stdGaussianMatrixMeasure n m).withDensity w
  have : IsProbabilityMeasure μ_G := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_const_mul _ (measurable_det_gram_rpow _), hc_eq,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
      ENNReal.ofReal_one]⟩
  have hcol_meas := measurable_colSpanGrassmannian n m hm
  have : IsProbabilityMeasure (μ_G.map (colSpanGrassmannian n m hm)) :=
    (Measure.isProbabilityMeasure_map_iff hcol_meas.aemeasurable).2 inferInstance
  refine Grassmannian.eq_probMeasure_of_orthInvariant hm _ fun Q ↦ ?_
  have hmul_m : Measurable fun G : Matrix (Fin n) (Fin m) ℝ ↦
      (Q : Matrix (Fin n) (Fin n) ℝ) * G := (continuous_const.matrix_mul continuous_id).measurable
  have hw_orth (G : Matrix (Fin n) (Fin m) ℝ) : w ((Q : Matrix (Fin n) (Fin n) ℝ) * G) = w G := by
    have hQTQ := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 Q.property
    simp only [w, Matrix.transpose_mul, ← Matrix.mul_assoc,
      show Gᵀ * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = Gᵀ by
        rw [Matrix.mul_assoc, hQTQ, Matrix.mul_one]]
  have hμG_inv : μ_G.map (fun G ↦ (Q : Matrix (Fin n) (Fin n) ℝ) * G) = μ_G :=
    Measure.ext fun s hs ↦ by
      rw [Measure.map_apply hmul_m hs, withDensity_apply _ (hmul_m hs), withDensity_apply _ hs]
      conv_rhs => rw [← (measurePreserving_mul_stdGaussianMatrixMeasure n m Q).map_eq]
      exact (setLIntegral_congr_fun (hmul_m hs) fun G _ ↦ (hw_orth G).symm).trans
        (setLIntegral_map hs hw_meas hmul_m).symm
  have hae_rank : ∀ᵐ G ∂μ_G, Grassmannian.orthAct Q (colSpanGrassmannian n m hm G) =
      colSpanGrassmannian n m hm ((Q : Matrix (Fin n) (Fin n) ℝ) * G) :=
    withDensity_absolutelyContinuous _ _
      ((ae_finrank_range_stdGaussianMatrixMeasure n m hm).mono fun G hrank ↦
        (Grassmannian.measurableEquivProjectionGrassmannian n m).injective <| by
          rw [Grassmannian.coe_measurableEquivProjectionGrassmannian,
            Grassmannian.toProjectionGrassmannian_orthAct]; dsimp only [colSpanGrassmannian]
          rw [← Grassmannian.coe_measurableEquivProjectionGrassmannian,
            MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply,
            rangeProjOrStd_mul_of_finrank_eq hm Q hrank])
  exact ((Measure.map_map (by fun_prop) hcol_meas).trans (Measure.map_congr hae_rank)).trans
    ((Measure.map_map hcol_meas hmul_m).symm.trans (by rw [hμG_inv]))

private lemma det_submatrix_gram_eq_mul_subspaceDet_sq {n k m : ℕ} (hk : k ≤ n) (hmk : m ≤ k)
    {G : Matrix (Fin n) (Fin m) ℝ}
    (hrank : finrank ℝ
      (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)) = m) :
    ((G.submatrix (Fin.castLE hk) id)ᵀ * G.submatrix (Fin.castLE hk) id).det =
      (Gᵀ * G).det * subspaceDet (colSpanGrassmannian n m (hmk.trans hk) G).toSubmodule
        (Grassmannian.stdCoord n k hk).toSubmoduleᗮ ^ 2 := by
  let e_n := (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap
  let W := LinearMap.range (e_n ∘ₗ G.mulVecLin)
  let T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (e_n ∘ₗ G.mulVecLin) ∘ₗ (EuclideanSpace.equiv (Fin m) ℝ).toLinearMap
  let T₀ := T.codRestrict W fun x ↦
    LinearMap.mem_range.mpr ⟨(EuclideanSpace.equiv (Fin m) ℝ) x, rfl⟩
  let b_m : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) := EuclideanSpace.basisFun _ ℝ
  have hT_apply (j : Fin m) (r : Fin n) : (T (b_m j)).ofLp r = G r j := by
    simp [T, e_n, b_m, Matrix.mulVec, dotProduct]
  have hGT : (Gᵀ * G).det = T₀.normDet ^ 2 := by
    rw [show T₀.normDet = T.normDet from LinearMap.normDet_codRestrict _]
    have h := (T.normDet_sq_eq_det_gram b_m).symm
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h; refine Eq.trans ?_ h; congr 1; ext i j
    simp [Matrix.gram, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hT_apply,
      Matrix.mul_apply, mul_comm]
  let E_k := (Grassmannian.stdCoord n k hk).toSubmodule
  have hEk_proj : (rawProjMap W E_kᗮ ∘ₗ T₀) = E_k.starProjection.toLinearMap ∘ₗ T := by
    refine LinearMap.ext fun x ↦ ?_; change E_kᗮᗮ.starProjection (T x) = E_k.starProjection (T x)
    rw [starProjection_congr (Submodule.orthogonal_orthogonal E_k)]
  have hGtop : ((G.submatrix (Fin.castLE hk) id)ᵀ * G.submatrix (Fin.castLE hk) id).det =
      (E_k.starProjection.toLinearMap ∘ₗ T).normDet ^ 2 := by
    have h := ((E_k.starProjection.toLinearMap ∘ₗ T).normDet_sq_eq_det_gram b_m).symm
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h; refine Eq.trans ?_ h; congr 1; ext i j
    have hproj (j : Fin m) (r : Fin n) :
        (E_k.starProjection (T (b_m j))).ofLp r = if (r : ℕ) < k then G r j else 0 := by
      rw [show E_k.starProjection = (stdCoordProj n k hk).val from (coe_stdCoordProj n k hk).symm,
        stdCoordProj_apply_ofLp, hT_apply]
    simp only [Matrix.of_apply, Matrix.gram, id_eq, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, hproj, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
    let emb : Fin k ↪ Fin n := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩; symm
    refine (Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)
      fun r _ hr ↦ ?_).symm.trans ?_
    · simp [show ¬ (r : ℕ) < k from fun hlt ↦
        hr (Finset.mem_map.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)]
    · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun r _ ↦ by simp [emb, r.isLt, mul_comm]
  have hcol : (colSpanGrassmannian n m (hmk.trans hk) G).toSubmodule = W := by
    change LinearMap.range (rangeProjOrStd n m (hmk.trans hk) G).val.toLinearMap = W
    rw [coe_rangeProjOrStd_of_finrank_eq (hmk.trans hk) hrank]
    exact Submodule.range_starProjection W
  have hdimW : finrank ℝ W + finrank ℝ E_kᗮ ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hEk := Submodule.finrank_add_finrank_orthogonal E_k
    rw [finrank_euclideanSpace_fin, (Grassmannian.stdCoord n k hk).finrank_eq] at hEk
    rw [finrank_euclideanSpace_fin, hrank]; omega
  rw [hGtop, ← hEk_proj,
    LinearMap.normDet_comp_of_finrank_eq _ _ (by rw [finrank_euclideanSpace_fin, hrank]),
    mul_pow, ← hGT, hcol, subspaceDet_eq_ite_raw, ite_eq_left hdimW, rawSubspaceDet_eq_normDet,
    mul_comm]

/-- Hug–Schneider–Schuster Grassmannian power-moment formula (`lintegral` form). -/
theorem lintegral_subspaceDet_rpow {n r k : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n) (hk1 : 1 ≤ k)
    (hk : k ≤ n) (hrk : n ≤ r + k) {α : ℝ} (hα : 0 ≤ α) (F : Grassmannian n r) :
    ∫⁻ L : Grassmannian n k, ENNReal.ofReal (subspaceDet F.toSubmodule L.toSubmodule ^ α)
        ∂Grassmannian.probMeasure n k hk = ENNReal.ofReal (∏ i ∈ Finset.range (n - r),
          Real.Gamma (((n : ℝ) - i) / 2) * Real.Gamma (((k : ℝ) - i + α) / 2) /
            (Real.Gamma (((n : ℝ) - i + α) / 2) * Real.Gamma (((k : ℝ) - i) / 2))) := by
  let _ := hr1; let _ := hk1; rcases eq_or_lt_of_le hr with rfl | hr_lt
  · have htop : F.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [F.finrank_eq, finrank_euclideanSpace_fin])
    rw [tsub_self, Finset.prod_range_zero]; simp only [htop, subspaceDet_top_left, Real.one_rpow,
      ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
  set m : ℕ := n - r; have hm1 : 1 ≤ m := by omega
  have hm : m ≤ n := Nat.sub_le n r; have hmk : m ≤ k := by omega
  let E_k := Grassmannian.stdCoord n k hk; let F_perp := Grassmannian.orthComplEquiv hr F
  have hmeas_L : Measurable fun L : Grassmannian n k ↦
      ENNReal.ofReal (subspaceDet F.toSubmodule L.toSubmodule ^ α) :=
    (((measurable_subspaceDet_grassmannian n r k).comp
      ((measurable_const (a := F)).prodMk measurable_id)).pow_const α).ennreal_ofReal
  have hmeas_M : Measurable fun M : Grassmannian n m ↦
      ENNReal.ofReal (subspaceDet M.toSubmodule E_k.toSubmoduleᗮ ^ α) :=
    (((measurable_subspaceDet_grassmannian n m (n - k)).comp
      (measurable_id.prodMk (measurable_const (a := Grassmannian.orthComplEquiv hk E_k)))).pow_const
        α).ennreal_ofReal
  have hact_m {q : ℕ} (L₀ : Grassmannian n q) :
      Measurable fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        Grassmannian.orthAct Q L₀ := by fun_prop
  rw [Grassmannian.probMeasure_eq_map_orthogonalHaarProbMeasure hk E_k,
    lintegral_map hmeas_L (hact_m E_k), ← lintegral_inv_eq_self (μ := orthogonalHaarProbMeasure n)
      (fun Q ↦ ENNReal.ofReal
        (subspaceDet F.toSubmodule (Grassmannian.orthAct Q E_k).toSubmodule ^ α))]
  trans ∫⁻ M : Grassmannian n m, ENNReal.ofReal (subspaceDet M.toSubmodule E_k.toSubmoduleᗮ ^ α)
    ∂Grassmannian.probMeasure n m hm
  · rw [Grassmannian.probMeasure_eq_map_orthogonalHaarProbMeasure hm F_perp,
      lintegral_map hmeas_M (hact_m F_perp)]; refine lintegral_congr fun Q ↦ ?_
    rw [← subspaceDet_orthAct Q F (Grassmannian.orthAct Q⁻¹ E_k), ← Grassmannian.orthAct_mul,
      mul_inv_cancel, Grassmannian.orthAct_one,
      ← subspaceDet_orthogonal (Grassmannian.orthAct Q F).toSubmodule E_k.toSubmodule,
      ← Grassmannian.toSubmodule_orthComplEquiv hr, Grassmannian.orthComplEquiv_orthAct]
  let c : ℝ := 2 ^ ((m : ℝ) * (α / 2)) *
    ∏ i : Fin m, Real.Gamma (((n : ℝ) - i + α) / 2) / Real.Gamma (((n : ℝ) - i) / 2)
  have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (Finset.prod_pos fun i _ ↦ by
      have hi : (i : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (i.isLt.trans_le hm)
      exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
  have hcol_sub_meas : Measurable fun a : Matrix (Fin n) (Fin m) ℝ ↦
      ENNReal.ofReal
        (subspaceDet (colSpanGrassmannian n m hm a).toSubmodule E_k.toSubmoduleᗮ ^ α) :=
    hmeas_M.comp (measurable_colSpanGrassmannian n m hm)
  have hw_meas : Measurable fun G : Matrix (Fin n) (Fin m) ℝ ↦
      ENNReal.ofReal c⁻¹ * ENNReal.ofReal ((Gᵀ * G).det ^ (α / 2)) :=
    measurable_const.mul (measurable_det_gram_rpow (α / 2))
  rw [← weighted_stdGaussian_map_colSpan hm hc_pos
      (lintegral_det_gram_rpow_stdGaussianMatrixMeasure hm1 hm hα),
    lintegral_map hmeas_M (measurable_colSpanGrassmannian n m hm),
    lintegral_withDensity_eq_lintegral_mul _ hw_meas hcol_sub_meas]
  dsimp only [Pi.mul_apply]
  have hae_ident : ∀ᵐ G ∂stdGaussianMatrixMeasure n m,
      (ENNReal.ofReal c⁻¹ * ENNReal.ofReal ((Gᵀ * G).det ^ (α / 2))) * ENNReal.ofReal
        (subspaceDet (colSpanGrassmannian n m hm G).toSubmodule E_k.toSubmoduleᗮ ^ α) =
      ENNReal.ofReal c⁻¹ * ENNReal.ofReal
        (((G.submatrix (Fin.castLE hk) id)ᵀ * G.submatrix (Fin.castLE hk) id).det ^ (α / 2)) :=
    (ae_finrank_range_stdGaussianMatrixMeasure n m hm).mono fun G hrank ↦ by
      have hnn := det_transpose_mul_self_nonneg G
      have hsub := subspaceDet_nonneg (colSpanGrassmannian n m hm G).toSubmodule E_k.toSubmoduleᗮ
      rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hnn _),
        det_submatrix_gram_eq_mul_subspaceDet_sq hk hmk hrank,
        Real.mul_rpow hnn (sq_nonneg _), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hsub, show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring]
  have hsub_meas : Measurable fun G : Matrix (Fin n) (Fin m) ℝ ↦
      G.submatrix (Fin.castLE hk) id := by
    rw [Matrix.measurable_iff]; intro i j; exact Matrix.measurable_apply
  have hcomp_meas : Measurable fun G : Matrix (Fin n) (Fin m) ℝ ↦
      ENNReal.ofReal
        (((G.submatrix (Fin.castLE hk) id)ᵀ * G.submatrix (Fin.castLE hk) id).det ^ (α / 2)) :=
    (measurable_det_gram_rpow (α / 2)).comp hsub_meas
  rw [lintegral_congr_ae hae_ident,
    lintegral_const_mul _ hcomp_meas,
    ← lintegral_map (measurable_det_gram_rpow _) hsub_meas,
    map_submatrix_stdGaussianMatrixMeasure hk,
    lintegral_det_gram_rpow_stdGaussianMatrixMeasure hm1 hmk hα,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]; congr 1
  have h2 : (2 : ℝ) ^ ((m : ℝ) * (α / 2)) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  dsimp only [c]; rw [mul_inv, mul_comm (2 ^ ((m : ℝ) * (α / 2)))⁻¹, mul_assoc,
    inv_mul_cancel_left₀ h2, inv_mul_eq_div, ← Finset.prod_div_distrib,
    Finset.prod_fin_eq_prod_range]; refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [dite_eq_left (Finset.mem_range.mp hi)]; dsimp only
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- Hug–Schneider–Schuster Grassmannian power-moment formula (Bochner `integral` form). -/
theorem integral_subspaceDet_rpow {n r k : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n) (hk1 : 1 ≤ k)
    (hk : k ≤ n) (hrk : n ≤ r + k) {α : ℝ} (hα : 0 ≤ α) (F : Grassmannian n r) :
    ∫ L : Grassmannian n k, subspaceDet F.toSubmodule L.toSubmodule ^ α
        ∂Grassmannian.probMeasure n k hk = ∏ i ∈ Finset.range (n - r),
          Real.Gamma (((n : ℝ) - i) / 2) * Real.Gamma (((k : ℝ) - i + α) / 2) /
            (Real.Gamma (((n : ℝ) - i + α) / 2) * Real.Gamma (((k : ℝ) - i) / 2)) := by
  have hmeas : Measurable fun L : Grassmannian n k ↦
      subspaceDet F.toSubmodule L.toSubmodule ^ α :=
    ((measurable_subspaceDet_grassmannian n r k).comp
      ((measurable_const (a := F)).prodMk measurable_id)).pow_const α
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.range (n - r),
      Real.Gamma (((n : ℝ) - i) / 2) * Real.Gamma (((k : ℝ) - i + α) / 2) /
        (Real.Gamma (((n : ℝ) - i + α) / 2) * Real.Gamma (((k : ℝ) - i) / 2)) :=
    Finset.prod_nonneg fun i hi ↦ by
      have hi_lt := Finset.mem_range.mp hi
      have hin : (i : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
      have hik : (i : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (by omega)
      exact div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos (by linarith)).le) (mul_nonneg
        (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le)
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (subspaceDet_nonneg _ _) _)
      hmeas.aestronglyMeasurable,
    lintegral_subspaceDet_rpow hr1 hr hk1 hk hrk hα F, ENNReal.toReal_ofReal hprod_nn]

private lemma prod_gamma_half_div_succ {N m : ℕ} (hm : m ≤ N) :
    (∏ i ∈ Finset.range m, Real.Gamma (((N : ℝ) - i) / 2) / Real.Gamma (((N : ℝ) - i + 1) / 2)) =
      Real.Gamma (((N - m + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((N + 1 : ℕ) : ℝ) / 2) := by
  induction m with
  | zero =>
    rw [Finset.prod_range_zero, Nat.sub_zero,
      div_self (Real.Gamma_pos_of_pos (by positivity)).ne']
  | succ m ih =>
    rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hm), Nat.cast_add,
      Nat.cast_sub (Nat.le_of_succ_le hm), Nat.cast_one, show N - (m + 1) + 1 = N - m by omega,
      Nat.cast_sub (Nat.le_of_succ_le hm), div_mul_div_cancel₀'
        (Real.Gamma_pos_of_pos (by linarith [show (m : ℝ) < N from Nat.cast_lt.mpr hm])).ne']

/-- First-moment Grassmannian sphere-area formula (`α = 1` specialization). -/
theorem integral_subspaceDet_one {n r k : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n) (hk1 : 1 ≤ k)
    (hk : k ≤ n) (hrk : n ≤ r + k) (F : Grassmannian n r) :
    ∫ L : Grassmannian n k, subspaceDet F.toSubmodule L.toSubmodule
        ∂Grassmannian.probMeasure n k hk =
      sphereArea (n + 1) * sphereArea (r + k - n + 1) /
        (sphereArea (r + 1) * sphereArea (k + 1)) := by
  have h1 := integral_subspaceDet_rpow hr1 hr hk1 hk hrk zero_le_one F
  simp only [Real.rpow_one] at h1
  have hcongr (i : ℕ) :
      Real.Gamma (((n : ℝ) - i) / 2) * Real.Gamma (((k : ℝ) - i + 1) / 2) /
        (Real.Gamma (((n : ℝ) - i + 1) / 2) * Real.Gamma (((k : ℝ) - i) / 2)) =
      (Real.Gamma (((n : ℝ) - i) / 2) / Real.Gamma (((n : ℝ) - i + 1) / 2)) /
        (Real.Gamma (((k : ℝ) - i) / 2) / Real.Gamma (((k : ℝ) - i + 1) / 2)) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  rw [h1]; simp_rw [hcongr]
  rw [Finset.prod_div_distrib, prod_gamma_half_div_succ (Nat.sub_le n r),
    prod_gamma_half_div_succ (by omega), show n - (n - r) + 1 = r + 1 by omega,
    show k - (n - r) + 1 = r + k - n + 1 by omega]; simp only [sphereArea_def]
  have hG_ne (s : ℕ) : Real.Gamma (((s + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi_ne (s : ℕ) : Real.pi ^ (((s + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpi : Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) * Real.pi ^ (((r + k - n + 1 : ℕ) : ℝ) / 2) =
      Real.pi ^ (((r + 1 : ℕ) : ℝ) / 2) * Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]; congr 1
    linarith [show ((n + 1 : ℕ) : ℝ) + ((r + k - n + 1 : ℕ) : ℝ) =
      ((r + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) by
      exact_mod_cast (show (n + 1) + (r + k - n + 1) = (r + 1) + (k + 1) by omega)]
  rw [eq_div_of_mul_eq (hpi_ne _) hpi]; field_simp [hG_ne, hpi_ne]
end PowerMoment

/-! ### 4. Auneau–Jensen Spherical Subspace-Projection Integral Formula -/

section SphericalProjection
open TauCeti.Probability
/-- Auneau–Jensen spherical subspace-projection formula (`t = z^2` beta-kernel form). -/
theorem setLIntegral_sphere_norm_starProjection_sq {d p : ℕ} (hd : 2 ≤ d) (hp1 : 1 ≤ p)
    (hpd : p < d) {B : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hB : finrank ℝ B = p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u in sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g ‖B.starProjection u‖ ∂μHE[d - 1] =
      ENNReal.ofReal ((1 / 2 : ℝ) * sphereArea p * sphereArea (d - p)) *
        ∫⁻ t in Ioo (0 : ℝ) 1, g (Real.sqrt t) *
          ENNReal.ofReal (t ^ ((p : ℝ) / 2 - 1) * (1 - t) ^ (((d - p : ℕ) : ℝ) / 2 - 1)) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  have htoSphere : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere =
      ENNReal.ofReal (sphereArea d) • uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    rw [uniformSphereMeasure_def, smul_smul, toSphere_volume_univ_euclideanSpace (by omega),
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sphereArea_pos (by omega))).ne'
        ENNReal.ofReal_ne_top, one_smul]
  rw [← (show finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 by rw [finrank_euclideanSpace_fin]),
    TauCeti.euclideanHausdorffMeasure_restrict_sphere,
    lintegral_map (f := fun u ↦ g ‖B.starProjection u‖) (by fun_prop) measurable_subtypeVal,
    htoSphere, lintegral_smul_measure, smul_eq_mul]
  let E_p := (Grassmannian.stdCoord d p hpd.le).toSubmodule
  obtain ⟨Q, hQ⟩ := Grassmannian.exists_orthAct_eq (Grassmannian.stdCoord d p hpd.le) ⟨B, hB⟩
  let U := orthToLinearIsometryEquiv Q
  have hnorm_U (x : EuclideanSpace ℝ (Fin d)) :
      ‖B.starProjection (U x)‖ = ‖E_p.starProjection x‖ := by
    have hcoe := congrArg Subtype.val
      (Grassmannian.toProjectionGrassmannian_orthAct Q (Grassmannian.stdCoord d p hpd.le))
    rw [hQ] at hcoe; have hstar : B.starProjection (U x) = U (E_p.starProjection x) := by
      change (⟨B, hB⟩ : Grassmannian d p).starProjection (U x) = _
      rw [← Grassmannian.coe_toProjectionGrassmannian, hcoe]
      change U (E_p.starProjection (U.symm (U x))) = U (E_p.starProjection x)
      rw [U.symm_apply_apply]
    rw [hstar, U.norm_map]
  let φU : S → S := Subtype.map U fun x hx ↦ by
    rw [mem_sphere_zero_iff_norm] at hx ⊢; rw [U.norm_map, hx]
  have hgB : Measurable fun u : S ↦ g ‖B.starProjection u.val‖ :=
    hg.comp (continuous_norm.comp
      (B.starProjection.continuous.comp continuous_subtypeVal)).measurable
  have hφU_meas : Measurable φU :=
    ((U.continuous.comp continuous_subtypeVal).subtype_mk _).measurable
  have h2 : (∫⁻ u : S, g ‖B.starProjection u.val‖
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      ∫⁻ u : S, g ‖E_p.starProjection u.val‖ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    conv_lhs => rw [← U.map_uniformSphereMeasure]
    change ∫⁻ u : S, g ‖B.starProjection u.val‖
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map φU = _
    rw [lintegral_map hgB hφU_meas]
    exact lintegral_congr fun u ↦ by simp [φU, hnorm_U]
  let s : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < p
  have hs_card : s.card = p := by
    have heq : s = Finset.univ.map ⟨Fin.castLE hpd.le, Fin.castLE_injective hpd.le⟩ := by
      ext i; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  have hsc_card : sᶜ.card = d - p := by rw [Finset.card_compl, Fintype.card_fin, hs_card]
  have hEp_norm (u : S) : ‖E_p.starProjection u.val‖ = Real.sqrt (∑ i ∈ s, (u.val.ofLp i) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; congr 1
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show E_p.starProjection = (stdCoordProj d p hpd.le).val from
      (coe_stdCoordProj d p hpd.le).symm, stdCoordProj_apply_ofLp]
    split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
  have hsum_meas : Measurable fun u : S ↦ ∑ i ∈ s, (u.val.ofLp i) ^ 2 := Finset.measurable_sum s
    fun i _ ↦ ((EuclideanSpace.proj i).continuous.comp
      continuous_subtypeVal).measurable.pow_const 2
  have hbeta := map_sum_sq_uniformSphereMeasure (ι := Fin d)
    (Finset.card_pos.mp (hs_card.symm ▸ hp1) : s.Nonempty)
    (Finset.card_pos.mp (hsc_card.symm ▸ Nat.sub_pos_of_lt hpd) : sᶜ.Nonempty)
  rw [hs_card, hsc_card] at hbeta; let α : ℝ := (p : ℝ) / 2; let β : ℝ := ((d - p : ℕ) : ℝ) / 2
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hp1) zero_lt_two
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hpd)) zero_lt_two
  have hB_pos : 0 < beta α β := beta_pos hα_pos hβ_pos
  have hpdf_m : Measurable (betaPDF α β) := by
    unfold betaPDF betaPDFReal; exact ENNReal.measurable_ofReal.comp (Measurable.ite
      measurableSet_Ioo ((measurable_const.mul (measurable_id.pow_const _)).mul
        ((measurable_const.sub measurable_id).pow_const _)) measurable_const)
  rw [h2]; simp_rw [hEp_norm]; rw [← lintegral_map (f := fun t ↦ g (Real.sqrt t)) (by fun_prop)
      hsum_meas, hbeta, betaMeasure_eq_withDensity_restrict_Ioo,
    lintegral_withDensity_eq_lintegral_mul _ hpdf_m (by fun_prop)]; dsimp only [Pi.mul_apply]
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun t ↦ ENNReal.ofReal (beta α β)⁻¹ *
      (g (Real.sqrt t) * ENNReal.ofReal (t ^ (α - 1) * (1 - t) ^ (β - 1)))) (fun t ht ↦ by
        simp only [betaPDF, betaPDFReal, ite_eq_left (show 0 < t ∧ t < 1 from ht), one_div]
        rw [mul_assoc, ENNReal.ofReal_mul (inv_nonneg.mpr hB_pos.le), mul_assoc,
          mul_comm _ (g (Real.sqrt t))]),
    lintegral_const_mul _ (by fun_prop), ← mul_assoc, ← ENNReal.ofReal_mul (sphereArea_nonneg d)]
  have hb := beta_half_natCast (m := p) (k := d - p) hp1 (Nat.sub_pos_of_lt hpd)
  rw [show p + (d - p) = d by omega] at hb; congr 2
  change sphereArea d * (beta ((p : ℝ) / 2) (((d - p : ℕ) : ℝ) / 2))⁻¹ = _; rw [hb]
  field_simp [sphereArea_ne_zero (by omega : 0 < d), sphereArea_ne_zero hp1,
    sphereArea_ne_zero (Nat.sub_pos_of_lt hpd)]

/-- Auneau–Jensen spherical subspace-projection formula (`z` radial form). -/
theorem setLIntegral_sphere_norm_starProjection {d p : ℕ} (hd : 2 ≤ d) (hp1 : 1 ≤ p)
    (hpd : p < d) {B : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hB : finrank ℝ B = p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u in sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g ‖B.starProjection u‖ ∂μHE[d - 1] =
      ENNReal.ofReal (sphereArea p * sphereArea (d - p)) * ∫⁻ z in Ioo (0 : ℝ) 1,
        g z * ENNReal.ofReal (z ^ (p - 1) * (1 - z ^ 2) ^ (((d - p : ℕ) : ℝ) / 2 - 1)) := by
  rw [setLIntegral_sphere_norm_starProjection_sq hd hp1 hpd hB hg]
  let f : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator fun t ↦ g (Real.sqrt t) *
    ENNReal.ofReal (t ^ ((p : ℝ) / 2 - 1) * (1 - t) ^ (((d - p : ℕ) : ℝ) / 2 - 1))
  have hmap_eq := congrArg (fun μ : Measure ℝ ↦ μ univ)
    (TauCeti.MeasureTheory.map_sq_withDensity_restrict_Ioi f)
  rw [Measure.map_apply (continuous_pow 2).measurable MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, setLIntegral_indicator measurableSet_Ioo, inter_comm, Ioi_inter_Ioo,
    max_self] at hmap_eq
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := (Ioo (0 : ℝ) 1).indicator fun z ↦
      ENNReal.ofReal 2 * (g z * ENNReal.ofReal
        (z ^ (p - 1) * (1 - z ^ 2) ^ (((d - p : ℕ) : ℝ) / 2 - 1)))) (fun z hz ↦ by
        have hz_pos : 0 < z := hz
        have hmem_iff : z ^ 2 ∈ Ioo (0 : ℝ) 1 ↔ z ∈ Ioo (0 : ℝ) 1 := by
          simp only [mem_Ioo, sq_pos_iff.mpr hz_pos.ne', true_and, hz_pos]
          exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
        by_cases hz1 : z ∈ Ioo (0 : ℝ) 1
        · simp only [f, indicator_of_mem (hmem_iff.mpr hz1), indicator_of_mem hz1,
            Real.sqrt_sq hz_pos.le]
          have hpow : z * (z ^ 2) ^ ((p : ℝ) / 2 - 1) = z ^ (p - 1) := by
            calc z * (z ^ 2) ^ ((p : ℝ) / 2 - 1)
                = z ^ (1 : ℝ) * z ^ ((2 : ℝ) * ((p : ℝ) / 2 - 1)) := by
                  rw [Real.rpow_one, ← Real.rpow_natCast z 2, ← Real.rpow_mul hz_pos.le]
                  push_cast; rfl
              _ = z ^ (p - 1) := by
                  rw [← Real.rpow_add hz_pos, ← Real.rpow_natCast z (p - 1)]
                  congr 1; rw [Nat.cast_sub hp1]; push_cast; ring
          rw [mul_left_comm (ENNReal.ofReal (2 * z)), ← ENNReal.ofReal_mul (by positivity),
            ← mul_assoc, mul_assoc 2, hpow, mul_assoc, ENNReal.ofReal_mul zero_le_two,
            mul_left_comm]
        · simp [f, indicator_of_notMem (mt hmem_iff.mp hz1), indicator_of_notMem hz1]),
    setLIntegral_indicator measurableSet_Ioo, inter_comm, Ioi_inter_Ioo, max_self,
    lintegral_const_mul _ (by fun_prop)] at hmap_eq
  rw [← hmap_eq, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity)
    (sphereArea_nonneg p)) (sphereArea_nonneg (d - p)))]; congr 2; ring

/-- Bundled `Grassmannian d p` form of `setLIntegral_sphere_norm_starProjection_sq`. -/
theorem setLIntegral_sphere_norm_grassmannian_starProjection_sq {d p : ℕ} (hd : 2 ≤ d)
    (hp1 : 1 ≤ p) (hpd : p < d) (B : Grassmannian d p) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u in sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g ‖B.starProjection u‖ ∂μHE[d - 1] =
      ENNReal.ofReal ((1 / 2 : ℝ) * sphereArea p * sphereArea (d - p)) *
        ∫⁻ t in Ioo (0 : ℝ) 1, g (Real.sqrt t) *
          ENNReal.ofReal (t ^ ((p : ℝ) / 2 - 1) * (1 - t) ^ (((d - p : ℕ) : ℝ) / 2 - 1)) :=
  setLIntegral_sphere_norm_starProjection_sq hd hp1 hpd B.finrank_eq hg

/-- Bundled `Grassmannian d p` form of `setLIntegral_sphere_norm_starProjection`. -/
theorem setLIntegral_sphere_norm_grassmannian_starProjection {d p : ℕ} (hd : 2 ≤ d)
    (hp1 : 1 ≤ p) (hpd : p < d) (B : Grassmannian d p) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u in sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g ‖B.starProjection u‖ ∂μHE[d - 1] =
      ENNReal.ofReal (sphereArea p * sphereArea (d - p)) * ∫⁻ z in Ioo (0 : ℝ) 1,
        g z * ENNReal.ofReal (z ^ (p - 1) * (1 - z ^ 2) ^ (((d - p : ℕ) : ℝ) / 2 - 1)) :=
  setLIntegral_sphere_norm_starProjection hd hp1 hpd B.finrank_eq hg
end SphericalProjection

end EuclideanSpace
end
