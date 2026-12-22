/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Grassmannian.ChordalMetric
public import PaperLib.Topology.Grassmannian.Homogeneous
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Analytic Manifold Structure and Projector Riemannian Metric on Finite Grassmannians

This module equips `TauCeti.finiteGrassmannian 𝕜 r N` with its canonical analytic manifold structure
(modelled on `Fin r → Fin (N - r) → 𝕜` via permuted coordinate graph charts), proves that the
orthogonal projector embedding `projectorEuclidean` and `(1 / √2)`-rescaled embedding
`scaledProjectorEuclidean` are analytic (`C^ω`) immersions into `EuclideanSpace ℝ (Fin N × Fin N)`,
and constructs the Boumal §9.16 Riemannian metric `grassmannianMetric r N` together with geodesic
completeness and a concrete `Gr(1, 2)` witness.

## Main declarations

* `TauCeti.finiteGrassmannian.instChartedSpace`,
  `TauCeti.finiteGrassmannian.instIsManifold`,
  `TauCeti.finiteGrassmannian.instIsManifoldReal`:
  analytic `C^ω` manifold structure on `finiteGrassmannian 𝕜 r N` via permuted graph charts.
* `Grassmannian.opToFrobeniusEquiv`,
  `TauCeti.finiteGrassmannian.projectorEuclidean`,
  `TauCeti.finiteGrassmannian.scaledProjectorEuclidean`,
  `TauCeti.finiteGrassmannian.contMDiff_projectorEuclidean`,
  `TauCeti.finiteGrassmannian.contMDiff_starProjectionMap`,
  `TauCeti.finiteGrassmannian.injective_mvfderiv_projectorEuclidean`:
  smooth orthogonal-projector immersion into `EuclideanSpace ℝ (Fin N × Fin N)`.
* `TauCeti.finiteGrassmannian.grassmannianMetric`,
  `TauCeti.finiteGrassmannian.grassmannianMetric_inner`,
  `TauCeti.finiteGrassmannian.grassmannianMetric_inner_eq_half_projector`,
  `Grassmannian.isGeodesicallyCompleteAt_grassmannian`,
  `Grassmannian.expDomain_grassmannian_eq_univ`:
  Boumal §9.16 `(1/2) tr(dP₁ dP₂)` Riemannian metric on `Gr(r, N)`, geodesic completeness,
  and `Gr(1, 2)` nontriviality witness.

## References

* Jeremy Coulson, Alberto Padoan, Cyrus Mostajeran, *Geometrically robust least squares through
  manifold optimization*, arXiv:2511.03644 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Function Manifold Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti

noncomputable section

namespace TauCeti.finiteGrassmannian

/-! ### 1. Analytic Manifold Structure on Finite Grassmannians -/

section MatrixHomeomorph

/-- Canonical homeomorphism between `Matrix (Fin r) (Fin q) 𝕜` and `Fin r → Fin q → 𝕜`. -/
private def matrixHomeomorph (𝕜 : Type*) [TopologicalSpace 𝕜] (r q : ℕ) :
    Matrix (Fin r) (Fin q) 𝕜 ≃ₜ (Fin r → Fin q → 𝕜) where
  toFun A i j := A i j
  invFun f := Matrix.of f
  left_inv _ := by ext i j; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

@[simp]
private theorem matrixHomeomorph_apply {𝕜 : Type*} [TopologicalSpace 𝕜] (r q : ℕ)
    (A : Matrix (Fin r) (Fin q) 𝕜) :
    matrixHomeomorph 𝕜 r q A = fun i j ↦ A i j := rfl

@[simp]
private theorem matrixHomeomorph_symm_apply {𝕜 : Type*} [TopologicalSpace 𝕜] (r q : ℕ)
    (f : Fin r → Fin q → 𝕜) :
    (matrixHomeomorph 𝕜 r q).symm f = Matrix.of f := rfl

end MatrixHomeomorph

section ManifoldAtlas

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {r N : ℕ}

/-- Coordinate reindexing equivalence `(Fin (r + (N - r)) → 𝕜) ≃L[𝕜] (Fin N → 𝕜)` for `r ≤ N`. -/
private def ambientCongrEquiv (h : r ≤ N) :
    (Fin (r + (N - r)) → 𝕜) ≃L[𝕜] (Fin N → 𝕜) :=
  ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ : Fin N ↦ 𝕜) (finCongr (Nat.add_sub_of_le h))

@[simp]
private theorem ambientCongrEquiv_apply (h : r ≤ N) (v : Fin (r + (N - r)) → 𝕜) (j : Fin N) :
    ambientCongrEquiv h v j = v ((finCongr (Nat.add_sub_of_le h)).symm j) := by
  simpa [ambientCongrEquiv, ContinuousLinearEquiv.piCongrLeft] using
    Equiv.piCongrLeft_apply (fun _ : Fin N ↦ 𝕜) (finCongr (Nat.add_sub_of_le h)) v j

@[simp]
private theorem ambientCongrEquiv_symm_apply (h : r ≤ N) (v : Fin N → 𝕜) (m : Fin (r + (N - r))) :
    (ambientCongrEquiv h).symm v m = v (finCongr (Nat.add_sub_of_le h) m) := by
  have h0 := (ambientCongrEquiv_apply h ((ambientCongrEquiv h).symm v)
    (finCongr (Nat.add_sub_of_le h) m)).symm
  simp only [ContinuousLinearEquiv.apply_symm_apply, Equiv.symm_apply_apply] at h0
  exact h0

/-- Canonical homeomorphism `finiteGrassmannian 𝕜 r (r + (N - r)) ≃ₜ finiteGrassmannian 𝕜 r N`
for `r ≤ N`. -/
def ambientCongrHomeomorph (h : r ≤ N) :
    finiteGrassmannian 𝕜 r (r + (N - r)) ≃ₜ finiteGrassmannian 𝕜 r N :=
  mapHomeomorph (ambientCongrEquiv h)

/-- Permuted graph coordinate chart on `TauCeti.finiteGrassmannian 𝕜 r N` for `r ≤ N`. -/
def graphChartAt (h : r ≤ N) (σ : Equiv.Perm (Fin (r + (N - r)))) :
    OpenPartialHomeomorph (finiteGrassmannian 𝕜 r N) (Fin r → Fin (N - r) → 𝕜) :=
  (ambientCongrHomeomorph h).symm.transOpenPartialHomeomorph
    ((permGraphChart σ).transHomeomorph (matrixHomeomorph 𝕜 r (N - r)))

/-- Domain of `graphChartAt h σ` as the image of `Set.range (permGraph σ)`. -/
@[simp]
theorem graphChartAt_source (h : r ≤ N) (σ : Equiv.Perm (Fin (r + (N - r)))) :
    (graphChartAt (𝕜 := 𝕜) h σ).source =
      (ambientCongrHomeomorph h) '' Set.range (permGraph (𝕜 := 𝕜) σ) := by
  ext V
  simp only [graphChartAt, Homeomorph.transOpenPartialHomeomorph_source,
    OpenPartialHomeomorph.transHomeomorph_source, permGraphChart_source, Set.mem_preimage,
    Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨permGraph σ A, ⟨A, rfl⟩, ?_⟩
    rw [hA, Homeomorph.apply_symm_apply]
  · rintro ⟨W, ⟨A, rfl⟩, hW⟩
    exact ⟨A, by rw [← hW, Homeomorph.symm_apply_apply]⟩

/-- Target of `graphChartAt h σ` is the entire model space `Set.univ`. -/
@[simp]
theorem graphChartAt_target (h : r ≤ N) (σ : Equiv.Perm (Fin (r + (N - r)))) :
    (graphChartAt (𝕜 := 𝕜) h σ).target = Set.univ := by
  simp [graphChartAt]

/-- Evaluation of `(graphChartAt h σ).symm` via `permGraph`. -/
@[simp]
theorem graphChartAt_symm_apply (h : r ≤ N) (σ : Equiv.Perm (Fin (r + (N - r))))
    (A : Fin r → Fin (N - r) → 𝕜) :
    (graphChartAt (𝕜 := 𝕜) h σ).symm A =
      ambientCongrHomeomorph h (permGraph σ (Matrix.of A)) := by
  simp [graphChartAt]

private theorem symm_ambientCongrHomeomorph_frameSpan (h : r ≤ N)
    (f : finiteFullRankFrame 𝕜 r N) :
    (ambientCongrHomeomorph (𝕜 := 𝕜) h).symm (frameSpan f) =
      frameSpan (finiteFullRankFrame.map (ambientCongrEquiv h).symm.toLinearMap
        (ambientCongrEquiv h).symm.injective f) := by
  apply (ambientCongrHomeomorph (𝕜 := 𝕜) h).injective
  rw [Homeomorph.apply_symm_apply, ambientCongrHomeomorph, mapHomeomorph_apply, frameSpan_map]
  apply Subtype.ext
  rw [coe_map, coe_map, ← Submodule.map_comp]
  have hid : ((ambientCongrEquiv (𝕜 := 𝕜) h).toLinearMap.comp
      (ambientCongrEquiv (𝕜 := 𝕜) h).symm.toLinearMap) = LinearMap.id := by
    ext v j
    simp
  rw [hid, Submodule.map_id]

/-- Membership of `frameSpan f` in the domain of `graphChartAt h σ`, characterized by the
invertibility of the `σ`-selected `r × r` minor of `f`. -/
theorem frameSpan_mem_graphChartAt_source_iff (h : r ≤ N)
    (σ : Equiv.Perm (Fin (r + (N - r)))) (f : finiteFullRankFrame 𝕜 r N) :
    frameSpan f ∈ (graphChartAt (𝕜 := 𝕜) h σ).source ↔
      IsUnit (Matrix.of fun i j : Fin r ↦
        f.val i (finCongr (Nat.add_sub_of_le h) (σ (Fin.castAdd (N - r) j)))) := by
  let f' : finiteFullRankFrame 𝕜 r (r + (N - r)) :=
    finiteFullRankFrame.map (ambientCongrEquiv h).symm.toLinearMap
      (ambientCongrEquiv h).symm.injective f
  have hspan : (ambientCongrHomeomorph (𝕜 := 𝕜) h).symm (frameSpan f) = frameSpan f' :=
    symm_ambientCongrHomeomorph_frameSpan h f
  rw [graphChartAt_source, (ambientCongrHomeomorph (𝕜 := 𝕜) h).image_eq_preimage_symm,
    Set.mem_preimage, hspan, frameSpan_mem_range_permGraph_iff]
  have hmat : (Matrix.of fun i j ↦ f'.val i (σ (Fin.castAdd (N - r) j))) =
      Matrix.of fun i j ↦ f.val i (finCongr (Nat.add_sub_of_le h) (σ (Fin.castAdd (N - r) j))) := by
    ext i j
    simp [f']
  rw [hmat]

/-- Explicit coordinate formula for `graphChartAt h σ (frameSpan f)` on a representing frame `f`.
-/
theorem graphChartAt_frameSpan (h : r ≤ N)
    (σ : Equiv.Perm (Fin (r + (N - r)))) (f : finiteFullRankFrame 𝕜 r N)
    (hf : IsUnit (Matrix.of fun i j : Fin r ↦
      f.val i (finCongr (Nat.add_sub_of_le h) (σ (Fin.castAdd (N - r) j))))) :
    graphChartAt (𝕜 := 𝕜) h σ (frameSpan f) =
      fun i k ↦
        ((Matrix.of fun a j : Fin r ↦
            f.val a (finCongr (Nat.add_sub_of_le h) (σ (Fin.castAdd (N - r) j))))⁻¹ *
          (Matrix.of fun a b ↦
            f.val a (finCongr (Nat.add_sub_of_le h) (σ (Fin.natAdd r b))))) i k := by
  let f' : finiteFullRankFrame 𝕜 r (r + (N - r)) :=
    finiteFullRankFrame.map (ambientCongrEquiv h).symm.toLinearMap
      (ambientCongrEquiv h).symm.injective f
  have hspan : (ambientCongrHomeomorph (𝕜 := 𝕜) h).symm (frameSpan f) = frameSpan f' :=
    symm_ambientCongrHomeomorph_frameSpan h f
  have hf' : IsUnit (Matrix.of fun i j ↦ f'.val i (σ (Fin.castAdd (N - r) j))) := by
    have hmat : (Matrix.of fun i j ↦ f'.val i (σ (Fin.castAdd (N - r) j))) =
        Matrix.of fun i j ↦ f.val i (finCongr (Nat.add_sub_of_le h) (σ (Fin.castAdd (N - r) j))) :=
      by ext i j; simp [f']
    rwa [hmat]
  simp only [graphChartAt, Homeomorph.transOpenPartialHomeomorph_apply,
    OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply, hspan,
    permGraphChart_frameSpan σ f' hf', matrixHomeomorph_apply]
  ext i k
  have hB : (Matrix.of fun a j ↦ f'.val a (σ (Fin.castAdd (N - r) j))) =
      Matrix.of fun a j ↦ f.val a (finCongr (Nat.add_sub_of_le h) (σ (Fin.castAdd (N - r) j))) := by
    ext a j; simp [f']
  have hC : (Matrix.of fun a b ↦ f'.val a (σ (Fin.natAdd r b))) =
      Matrix.of fun a b ↦ f.val a (finCongr (Nat.add_sub_of_le h) (σ (Fin.natAdd r b))) := by
    ext a b; simp [f']
  rw [hB, hC]

private def permGraphFrame (σ : Equiv.Perm (Fin (r + (N - r))))
    (A : Fin r → Fin (N - r) → 𝕜) : finiteFullRankFrame 𝕜 r (r + (N - r)) :=
  finiteFullRankFrame.map (permLinearEquiv 𝕜 σ).toLinearMap (permLinearEquiv 𝕜 σ).injective
    (graphFrame (Matrix.of A))

private theorem frameSpan_permGraphFrame (σ : Equiv.Perm (Fin (r + (N - r))))
    (A : Fin r → Fin (N - r) → 𝕜) :
    frameSpan (permGraphFrame σ A) = permGraph σ (Matrix.of A) := by
  rw [permGraphFrame, frameSpan_perm, frameSpan_graphFrame, permGraph_def]

private theorem mem_graphChartAt_source_choosePerm (h : r ≤ N)
    (V : finiteGrassmannian 𝕜 r N) :
    V ∈ (graphChartAt (𝕜 := 𝕜) h
      (Classical.choose
        (exists_permGraph_eq ((ambientCongrHomeomorph (𝕜 := 𝕜) h).symm V)))).source := by
  rw [graphChartAt_source]
  obtain ⟨A, hA⟩ :=
    Classical.choose_spec (exists_permGraph_eq ((ambientCongrHomeomorph (𝕜 := 𝕜) h).symm V))
  exact ⟨(ambientCongrHomeomorph (𝕜 := 𝕜) h).symm V, ⟨A, hA⟩, Homeomorph.apply_symm_apply _ V⟩

/-- Standard atlas of permuted graph coordinate charts on `TauCeti.finiteGrassmannian 𝕜 r N`. -/
instance instChartedSpace :
    ChartedSpace (Fin r → Fin (N - r) → 𝕜) (finiteGrassmannian 𝕜 r N) where
  atlas := if h : r ≤ N then Set.range (graphChartAt (𝕜 := 𝕜) h) else ∅
  chartAt V :=
    if h : r ≤ N then
      graphChartAt h
        (Classical.choose (exists_permGraph_eq ((ambientCongrHomeomorph (𝕜 := 𝕜) h).symm V)))
    else (isEmpty_of_lt (lt_of_not_ge h)).elim V
  mem_chart_source V := by
    by_cases h : r ≤ N
    · simp only [h, ↓reduceDIte]
      exact mem_graphChartAt_source_choosePerm h V
    · exact (isEmpty_of_lt (lt_of_not_ge h)).elim V
  chart_mem_atlas V := by
    by_cases h : r ≤ N
    · simp only [h, ↓reduceDIte]
      exact Set.mem_range_self _
    · exact (isEmpty_of_lt (lt_of_not_ge h)).elim V

/-- Membership characterization for the Grassmannian atlas when `r ≤ N`. -/
theorem mem_atlas_iff (h : r ≤ N)
    (e : OpenPartialHomeomorph (finiteGrassmannian 𝕜 r N) (Fin r → Fin (N - r) → 𝕜)) :
    e ∈ atlas (Fin r → Fin (N - r) → 𝕜) (finiteGrassmannian 𝕜 r N) ↔
      ∃ σ : Equiv.Perm (Fin (r + (N - r))), graphChartAt h σ = e := by
  change e ∈ (if h' : r ≤ N then Set.range (graphChartAt (𝕜 := 𝕜) h') else ∅) ↔ _
  simp only [h, ↓reduceDIte]
  rfl

/-- Every permuted graph chart belongs to the Grassmannian atlas when `r ≤ N`. -/
theorem graphChartAt_mem_atlas (h : r ≤ N) (σ : Equiv.Perm (Fin (r + (N - r)))) :
    graphChartAt h σ ∈ atlas (Fin r → Fin (N - r) → 𝕜) (finiteGrassmannian 𝕜 r N) :=
  (mem_atlas_iff h _).2 ⟨σ, rfl⟩

private theorem contDiff_permGraphFrame_entry (σ : Equiv.Perm (Fin (r + (N - r))))
    (i : Fin r) (m : Fin (r + (N - r))) :
    ContDiff 𝕜 ω (fun A : Fin r → Fin (N - r) → 𝕜 ↦ (permGraphFrame σ A).val i m) := by
  have hval : (fun A : Fin r → Fin (N - r) → 𝕜 ↦ (permGraphFrame σ A).val i m) =
      fun A ↦ (graphFrame (Matrix.of A)).val i (σ.symm m) := by
    ext A
    simp [permGraphFrame, permLinearEquiv_apply]
  rw [hval]
  refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) (σ.symm m)
  · simp only [graphFrame_castAdd]
    exact contDiff_const
  · simp only [graphFrame_natAdd]
    exact (contDiff_apply 𝕜 _ k).comp (contDiff_apply 𝕜 _ i)

/-- The transition maps between permuted coordinate graph charts are analytic (`C^ω`). -/
theorem contDiffOn_graphChartAt_symm_trans (h : r ≤ N)
    (σ τ : Equiv.Perm (Fin (r + (N - r)))) (m : ℕ∞ω) :
    ContDiffOn 𝕜 m ((graphChartAt (𝕜 := 𝕜) h σ).symm.trans (graphChartAt (𝕜 := 𝕜) h τ))
      ((graphChartAt (𝕜 := 𝕜) h σ).symm.trans (graphChartAt (𝕜 := 𝕜) h τ)).source := by
  let B (A : Fin r → Fin (N - r) → 𝕜) : Matrix (Fin r) (Fin r) 𝕜 :=
    Matrix.of fun i j ↦ (permGraphFrame σ A).val i (τ (Fin.castAdd (N - r) j))
  let C (A : Fin r → Fin (N - r) → 𝕜) : Matrix (Fin r) (Fin (N - r)) 𝕜 :=
    Matrix.of fun i k ↦ (permGraphFrame σ A).val i (τ (Fin.natAdd r k))
  have hB_smooth : ∀ i j, ContDiff 𝕜 m (fun A ↦ B A i j) := fun i j ↦
    (contDiff_permGraphFrame_entry σ i _).of_le le_top
  have hC_smooth : ∀ i k, ContDiff 𝕜 m (fun A ↦ C A i k) := fun i k ↦
    (contDiff_permGraphFrame_entry σ i _).of_le le_top
  have hB_det_smooth : ContDiff 𝕜 m (fun A ↦ (B A).det) := ContDiff.matrix_det hB_smooth
  have hB_adj_smooth : ∀ i j, ContDiff 𝕜 m (fun A ↦ (B A).adjugate i j) := by
    intro i j
    have hupd : ∀ a b, ContDiff 𝕜 m
        (fun A ↦ (B A).updateRow j (Pi.single i (1 : 𝕜)) a b) := fun a b ↦ by
      by_cases ha : a = j
      · subst ha; simpa [Matrix.updateRow_self] using contDiff_const
      · simpa [Matrix.updateRow_ne ha] using hB_smooth a b
    simpa [Matrix.adjugate_apply] using ContDiff.matrix_det hupd
  have hsrc : ∀ A ∈
      ((graphChartAt (𝕜 := 𝕜) h σ).symm.trans (graphChartAt (𝕜 := 𝕜) h τ)).source,
      IsUnit (B A) := by
    intro A hA
    have hA2 : (graphChartAt (𝕜 := 𝕜) h σ).symm A ∈ (graphChartAt (𝕜 := 𝕜) h τ).source := hA.2
    rw [graphChartAt_symm_apply, graphChartAt_source] at hA2
    obtain ⟨W, hW, hW_eq⟩ := hA2
    have hW_eq' : permGraph σ (Matrix.of A) = W :=
      (ambientCongrHomeomorph h).injective hW_eq.symm
    rw [← hW_eq', ← frameSpan_permGraphFrame σ A] at hW
    exact (frameSpan_mem_range_permGraph_iff τ (permGraphFrame σ A)).1 hW
  have hdet_ne : ∀ A ∈
      ((graphChartAt (𝕜 := 𝕜) h σ).symm.trans (graphChartAt (𝕜 := 𝕜) h τ)).source,
      (B A).det ≠ 0 := fun A hA ↦
    isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (hsrc A hA))
  have heq : Set.EqOn
      ((graphChartAt (𝕜 := 𝕜) h σ).symm.trans (graphChartAt (𝕜 := 𝕜) h τ))
      (fun A i k ↦ ∑ j : Fin r, (B A).det⁻¹ * (B A).adjugate i j * C A j k)
      ((graphChartAt (𝕜 := 𝕜) h σ).symm.trans (graphChartAt (𝕜 := 𝕜) h τ)).source := by
    intro A hA
    have hchart : (graphChartAt (𝕜 := 𝕜) h τ) ((graphChartAt (𝕜 := 𝕜) h σ).symm A) =
        matrixHomeomorph 𝕜 r (N - r) (permGraphChart τ (permGraph σ (Matrix.of A))) := by
      simp [graphChartAt]
    rw [OpenPartialHomeomorph.trans_apply, hchart, ← frameSpan_permGraphFrame σ A,
      permGraphChart_frameSpan τ (permGraphFrame σ A) (hsrc A hA)]
    ext i k
    simp only [matrixHomeomorph_apply, Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_apply, smul_eq_mul, B, C, mul_assoc]
  refine ContDiffOn.congr ?_ heq
  refine contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun k ↦ ?_
  refine ContDiffOn.sum fun j _ ↦ ?_
  exact ((hB_det_smooth.contDiffOn.inv hdet_ne).mul (hB_adj_smooth i j).contDiffOn).mul
    (hC_smooth j k).contDiffOn

/-- `TauCeti.finiteGrassmannian 𝕜 r N` is a `C^m` manifold (analytic for `m = ω`) modelled on
`Fin r → Fin (N - r) → 𝕜`. -/
instance instIsManifold (m : ℕ∞ω) :
    IsManifold 𝓘(𝕜, Fin r → Fin (N - r) → 𝕜) m (finiteGrassmannian 𝕜 r N) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  by_cases h : r ≤ N
  · obtain ⟨σ, rfl⟩ := (mem_atlas_iff h e).1 he
    obtain ⟨τ, rfl⟩ := (mem_atlas_iff h e').1 he'
    simpa using contDiffOn_graphChartAt_symm_trans h σ τ m
  · have : e ∈ (∅ : Set _) := by
      change e ∈ (if h' : r ≤ N then Set.range (graphChartAt (𝕜 := 𝕜) h') else ∅) at he
      simp [h] at he
    exact False.elim this

/-- Over a normed `ℝ`-algebra `𝕜`, `TauCeti.finiteGrassmannian 𝕜 r N` is also a real `C^m`
manifold on `Fin r → Fin (N - r) → 𝕜`. -/
instance instIsManifoldReal [NormedAlgebra ℝ 𝕜] (m : ℕ∞ω) :
    IsManifold 𝓘(ℝ, Fin r → Fin (N - r) → 𝕜) m (finiteGrassmannian 𝕜 r N) :=
  (instIsManifold m).restrictScalars ℝ

/-- Every permuted graph chart is `C^m` on its domain. -/
theorem contMDiffOn_graphChartAt (h : r ≤ N) (σ : Equiv.Perm (Fin (r + (N - r)))) (m : ℕ∞ω) :
    ContMDiffOn 𝓘(𝕜, Fin r → Fin (N - r) → 𝕜) 𝓘(𝕜, Fin r → Fin (N - r) → 𝕜) m
      (graphChartAt (𝕜 := 𝕜) h σ) (graphChartAt (𝕜 := 𝕜) h σ).source := by
  simpa using contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (n := m) (graphChartAt_mem_atlas (𝕜 := 𝕜) h σ))

/-- The inverse `(graphChartAt h σ).symm : (Fin r → Fin (N - r) → 𝕜) → Gr(r, N)` is `C^m`. -/
theorem contMDiff_graphChartAt_symm (h : r ≤ N) (σ : Equiv.Perm (Fin (r + (N - r))))
    (m : ℕ∞ω) :
    ContMDiff 𝓘(𝕜, Fin r → Fin (N - r) → 𝕜) 𝓘(𝕜, Fin r → Fin (N - r) → 𝕜) m
      (graphChartAt (𝕜 := 𝕜) h σ).symm := by
  rw [← contMDiffOn_univ, ← graphChartAt_target (𝕜 := 𝕜) h σ]
  exact contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (n := m) (graphChartAt_mem_atlas (𝕜 := 𝕜) h σ))

end ManifoldAtlas

end TauCeti.finiteGrassmannian

/-! ### 2. Smooth Projector Embedding and Boumal Riemannian Metric -/

namespace Grassmannian

open TauCeti TauCeti.finiteGrassmannian

private theorem inner_basisFun_apply (N : ℕ) (i : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (EuclideanSpace.basisFun (Fin N) ℝ i) x = x.ofLp i := by
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- Continuous linear equivalence identifying `End(ℝ^N)` with `EuclideanSpace ℝ (Fin N × Fin N)`
via matrix entries in the standard orthonormal basis (carrying the Frobenius inner product). -/
def opToFrobeniusEquiv (N : ℕ) :
    (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin N × Fin N) :=
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun T ↦ WithLp.toLp 2 fun p : Fin N × Fin N ↦ ⟪e p.1, T (e p.2)⟫_ℝ
      map_add' := fun T₁ T₂ ↦ by ext p; simp [inner_add_right]
      map_smul' := fun c T ↦ by ext p; simp [inner_smul_right]
      invFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j ↦ M.ofLp (i, j))
      left_inv := fun T ↦ by
        ext x i
        change (Matrix.toEuclideanCLM (𝕜 := ℝ)
            (Matrix.of fun a b ↦ ⟪e a, T (e b)⟫_ℝ) x).ofLp i = (T x).ofLp i
        rw [Matrix.toEuclideanCLM_apply_apply]
        have hx : x = ∑ j : Fin N, x.ofLp j • e j := by
          ext k
          simp [e, EuclideanSpace.basisFun_apply, Pi.single_apply]
        conv_rhs => rw [hx]
        rw [map_sum, ← inner_basisFun_apply N i, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, inner_smul_right, mul_comm]
        rfl
      right_inv := fun M ↦ by
        ext p
        change ⟪e p.1, Matrix.toEuclideanCLM (𝕜 := ℝ)
            (Matrix.of fun a b ↦ M.ofLp (a, b)) (e p.2)⟫_ℝ = M.ofLp p
        rw [inner_basisFun_apply, Matrix.toEuclideanCLM_apply_apply]
        simp [e, EuclideanSpace.basisFun_apply, PiLp.single_apply] }

/-- Coordinate evaluation of `opToFrobeniusEquiv N T` in the standard orthonormal basis. -/
@[simp]
theorem opToFrobeniusEquiv_apply (N : ℕ)
    (T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) (p : Fin N × Fin N) :
    (opToFrobeniusEquiv N T).ofLp p =
      ⟪EuclideanSpace.basisFun (Fin N) ℝ p.1,
        T (EuclideanSpace.basisFun (Fin N) ℝ p.2)⟫_ℝ := by
  rfl

/-- Evaluation of `(opToFrobeniusEquiv N).symm` via `Matrix.toEuclideanCLM`. -/
@[simp]
theorem opToFrobeniusEquiv_symm_apply (N : ℕ) (M : EuclideanSpace ℝ (Fin N × Fin N)) :
    (opToFrobeniusEquiv N).symm M =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j ↦ M.ofLp (i, j)) := by
  rfl

/-- Applying `opToFrobeniusEquiv` to `Matrix.toEuclideanCLM M` recovers the entries of `M`. -/
theorem opToFrobeniusEquiv_toEuclideanCLM (N : ℕ) (M : Matrix (Fin N) (Fin N) ℝ) :
    opToFrobeniusEquiv N (Matrix.toEuclideanCLM (𝕜 := ℝ) M) =
      WithLp.toLp 2 (fun p : Fin N × Fin N ↦ M p.1 p.2) := by
  ext p
  rw [opToFrobeniusEquiv_apply, inner_basisFun_apply, Matrix.toEuclideanCLM_apply_apply]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- `opToFrobeniusEquiv` preserves the squared Frobenius norm. -/
theorem norm_sq_opToFrobeniusEquiv (N : ℕ)
    (T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    ‖opToFrobeniusEquiv N T‖ ^ 2 =
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)) T.toLinearMap ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq e e,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [opToFrobeniusEquiv_apply, Real.norm_eq_abs, sq_abs]
  simp [e]

end Grassmannian

namespace TauCeti.finiteGrassmannian

open Grassmannian

section ProjectorEmbedding

/-- Smooth orthogonal-projector embedding of `TauCeti.finiteGrassmannian ℝ r N` into
`EuclideanSpace ℝ (Fin N × Fin N)` via standard-basis matrix entries of `starProjectionMap V`. -/
def projectorEuclidean {r N : ℕ} (V : finiteGrassmannian ℝ r N) :
    EuclideanSpace ℝ (Fin N × Fin N) :=
  opToFrobeniusEquiv N (starProjectionMap V)

/-- Unfolding identity for `projectorEuclidean`. -/
theorem projectorEuclidean_def {r N : ℕ} (V : finiteGrassmannian ℝ r N) :
    projectorEuclidean V = opToFrobeniusEquiv N (starProjectionMap V) := by
  rfl

/-- Standard-basis entry formula for `projectorEuclidean V`. -/
@[simp]
theorem projectorEuclidean_apply {r N : ℕ} (V : finiteGrassmannian ℝ r N) (p : Fin N × Fin N) :
    (projectorEuclidean V).ofLp p =
      ⟪EuclideanSpace.basisFun (Fin N) ℝ p.1,
        starProjectionMap V (EuclideanSpace.basisFun (Fin N) ℝ p.2)⟫_ℝ := by
  rfl

/-- Squared Euclidean distance under `projectorEuclidean` equals `2 * chordalDist ^ 2`. -/
theorem sq_norm_sub_projectorEuclidean {r N : ℕ} (V W : finiteGrassmannian ℝ r N) :
    ‖projectorEuclidean V - projectorEuclidean W‖ ^ 2 = 2 * chordalDist V W ^ 2 := by
  rw [projectorEuclidean_def, projectorEuclidean_def, ← map_sub, norm_sq_opToFrobeniusEquiv,
    sq_chordalDist_eq_half_sq_frobenius_starProjectionMap]
  push_cast
  linarith

/-- Euclidean distance under `projectorEuclidean` equals `√2 * chordalDist`. -/
theorem norm_sub_projectorEuclidean {r N : ℕ} (V W : finiteGrassmannian ℝ r N) :
    ‖projectorEuclidean V - projectorEuclidean W‖ = √2 * chordalDist V W := by
  refine (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (chordalDist_nonneg V W))).1 ?_
  rw [sq_norm_sub_projectorEuclidean, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `projectorEuclidean` is injective on `TauCeti.finiteGrassmannian ℝ r N`. -/
theorem projectorEuclidean_injective {r N : ℕ} :
    Function.Injective (projectorEuclidean (r := r) (N := N)) := fun _ _ h ↦
  starProjectionMap_injective ((opToFrobeniusEquiv _).injective h)

/-- `projectorEuclidean` is continuous on `TauCeti.finiteGrassmannian ℝ r N`. -/
@[fun_prop]
theorem continuous_projectorEuclidean {r N : ℕ} :
    Continuous (projectorEuclidean (r := r) (N := N)) :=
  (opToFrobeniusEquiv N).continuous.comp continuous_starProjectionMap

private noncomputable def permChartMatrix {r N : ℕ} (h : r ≤ N)
    (σ : Equiv.Perm (Fin (r + (N - r)))) (A : Fin r → Fin (N - r) → ℝ) :
    Matrix (Fin N) (Fin r) ℝ :=
  Matrix.of fun j i ↦ (permGraphFrame σ A).val i ((finCongr (Nat.add_sub_of_le h)).symm j)

private theorem permChartMatrix_col_eq {r N : ℕ} (h : r ≤ N)
    (σ : Equiv.Perm (Fin (r + (N - r)))) (A : Fin r → Fin (N - r) → ℝ) (i : Fin r) :
    WithLp.toLp 2 ((permChartMatrix h σ A).col i) =
      WithLp.toLp 2 (ambientCongrEquiv h ((permGraphFrame σ A).val i)) := by
  ext j
  simp [permChartMatrix, Matrix.col_apply, ambientCongrEquiv_apply]

private theorem span_permChartMatrix_cols {r N : ℕ} (h : r ≤ N)
    (σ : Equiv.Perm (Fin (r + (N - r)))) (A : Fin r → Fin (N - r) → ℝ) :
    Submodule.span ℝ (Set.range fun i : Fin r ↦ WithLp.toLp 2 ((permChartMatrix h σ A).col i)) =
      ((graphChartAt (𝕜 := ℝ) h σ).symm A).toEuclidean := by
  have heq : Set.range (fun i : Fin r ↦ WithLp.toLp 2 ((permChartMatrix h σ A).col i)) =
      Set.range (fun i : Fin r ↦
        WithLp.toLp 2 (ambientCongrEquiv h ((permGraphFrame σ A).val i))) := by
    ext x
    simp [permChartMatrix_col_eq]
  rw [heq]
  ext x
  rw [mem_toEuclidean, graphChartAt_symm_apply, ambientCongrHomeomorph, mapHomeomorph_apply,
    coe_map, ← frameSpan_permGraphFrame σ A, coe_frameSpan, Submodule.mem_map]
  simp only [Submodule.mem_span_range_iff_exists_fun, ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨∑ i : Fin r, c i • (permGraphFrame σ A).val i, ⟨c, rfl⟩, ?_⟩
    rw [map_sum]
    have hc' := congrArg WithLp.ofLp hc
    simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, map_smul] using hc'
  · rintro ⟨_, ⟨c, rfl⟩, hx⟩
    refine ⟨c, ?_⟩
    apply (WithLp.ofLp_injective 2)
    simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, map_sum, map_smul] using hx

private theorem linearIndependent_permChartMatrix_cols {r N : ℕ} (h : r ≤ N)
    (σ : Equiv.Perm (Fin (r + (N - r)))) (A : Fin r → Fin (N - r) → ℝ) :
    LinearIndependent ℝ (fun i : Fin r ↦ WithLp.toLp 2 ((permChartMatrix h σ A).col i)) := by
  have hfn : (fun i : Fin r ↦ WithLp.toLp 2 ((permChartMatrix h σ A).col i)) =
      (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap ∘
        (ambientCongrEquiv h).toLinearMap ∘ (permGraphFrame σ A).val := by
    ext i j
    simp [permChartMatrix, Matrix.col_apply, ambientCongrEquiv_apply]
  rw [hfn]
  exact ((permGraphFrame σ A).property.map' (ambientCongrEquiv h).toLinearMap
    (LinearEquiv.ker (ambientCongrEquiv h).toLinearEquiv)).map'
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap
    (LinearEquiv.ker _)

private theorem gram_permChartMatrix_posDef {r N : ℕ} (h : r ≤ N)
    (σ : Equiv.Perm (Fin (r + (N - r)))) (A : Fin r → Fin (N - r) → ℝ) :
    ((permChartMatrix h σ A)ᵀ * permChartMatrix h σ A).PosDef := by
  set X := permChartMatrix h σ A
  have hsymm : (Xᵀ * X).IsSymm := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ((Matrix.isHermitian_iff_isSymm).mpr hsymm)
    fun c hc ↦ ?_
  have hvec : (∑ i : Fin r, c i • WithLp.toLp 2 (X.col i) : EuclideanSpace ℝ (Fin N)) ≠ 0 := by
    intro hzero
    have hfin := linearIndependent_iff.1 (linearIndependent_permChartMatrix_cols h σ A)
      (Finsupp.onFinset Finset.univ c (fun _ _ ↦ Finset.mem_univ _))
      (by simpa [Finsupp.linearCombination_apply] using hzero)
    exact hc (funext fun i ↦ by simpa using DFunLike.congr_fun hfin i)
  have hdot : star c ⬝ᵥ (Xᵀ * X) *ᵥ c =
      ‖∑ i : Fin r, c i • WithLp.toLp 2 (X.col i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, star_trivial, ← Matrix.mulVec_mulVec c Xᵀ X,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hl : (X *ᵥ c) =
        (∑ i : Fin r, c i • WithLp.toLp 2 (X.col i)).ofLp := by
      ext j
      rw [Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.col_apply, mul_comm]
    simp only [hl, dotProduct, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  rw [hdot]
  exact sq_pos_of_pos (norm_pos_iff.mpr hvec)

private theorem starProjectionMap_graphChartAt_symm {r N : ℕ} (h : r ≤ N)
    (σ : Equiv.Perm (Fin (r + (N - r)))) (A : Fin r → Fin (N - r) → ℝ) :
    starProjectionMap ((graphChartAt (𝕜 := ℝ) h σ).symm A) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (permChartMatrix h σ A * ((permChartMatrix h σ A)ᵀ * permChartMatrix h σ A)⁻¹ *
          (permChartMatrix h σ A)ᵀ) := by
  set X := permChartMatrix h σ A
  set G := Xᵀ * X
  have hG_pos : G.PosDef := gram_permChartMatrix_posDef h σ A
  ext x j
  set y : EuclideanSpace ℝ (Fin N) := Matrix.toEuclideanCLM (𝕜 := ℝ) (X * G⁻¹ * Xᵀ) x
  have hy_mem : y ∈ ((graphChartAt (𝕜 := ℝ) h σ).symm A).toEuclidean := by
    rw [← span_permChartMatrix_cols h σ A, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨G⁻¹ *ᵥ (Xᵀ *ᵥ x.ofLp), ?_⟩
    ext k
    have hyk : y.ofLp k = (X *ᵥ (G⁻¹ *ᵥ (Xᵀ *ᵥ x.ofLp))) k := by
      change ((X * G⁻¹ * Xᵀ) *ᵥ x.ofLp) k = _
      rw [Matrix.mul_assoc X G⁻¹ Xᵀ]
      simp [Matrix.mulVec_mulVec]
    rw [hyk, WithLp.ofLp_sum, Finset.sum_apply]
    simp [X, Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
  have hy_orth : x - y ∈ (((graphChartAt (𝕜 := ℝ) h σ).symm A).toEuclidean)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    rw [← span_permChartMatrix_cols h σ A, Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨c, rfl⟩ := hz
    have hcols : ∀ i : Fin r, inner ℝ (WithLp.toLp 2 (X.col i)) (x - y) = 0 := fun i ↦ by
      have hXy : Xᵀ *ᵥ y.ofLp = Xᵀ *ᵥ x.ofLp := by
        have hy_def : y.ofLp = (X * G⁻¹ * Xᵀ) *ᵥ x.ofLp := rfl
        rw [hy_def, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc Xᵀ (X * G⁻¹) Xᵀ, ← Matrix.mul_assoc Xᵀ X G⁻¹]
        change (G * G⁻¹ * Xᵀ) *ᵥ x.ofLp = Xᵀ *ᵥ x.ofLp
        rw [Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.2 hG_pos.det_pos.ne'), Matrix.one_mul]
      have hi := congrFun hXy i
      rw [PiLp.inner_apply]
      have hsum : (∑ k : Fin N, (x - y).ofLp k * (X.col i) k) =
          (Xᵀ *ᵥ x.ofLp) i - (Xᵀ *ᵥ y.ofLp) i := by
        simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
        simp only [mul_sub, Finset.sum_sub_distrib]
      have hsum' : (∑ k : Fin N, (x - y).ofLp k * (WithLp.toLp 2 (X.col i)).ofLp k) = 0 := by
        rw [show (∑ k : Fin N, (x - y).ofLp k * (WithLp.toLp 2 (X.col i)).ofLp k) =
            ∑ k : Fin N, (x - y).ofLp k * (X.col i) k from rfl, hsum, hi, sub_self]
      simpa [RCLike.inner_apply, conj_trivial] using hsum'
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_left, conj_trivial, hcols i, mul_zero]
  have hproj : ((graphChartAt (𝕜 := ℝ) h σ).symm A).toEuclidean.starProjection x = y := by
    have hxsplit : x = y + (x - y) := by abel
    conv_lhs => rw [hxsplit]
    rw [map_add, (Submodule.starProjection_eq_self_iff).2 hy_mem,
      (Submodule.starProjection_apply_eq_zero_iff _).2 hy_orth, add_zero]
  rw [starProjectionMap_def]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp j) hproj

private theorem contDiff_projectorEuclidean_chart {r N : ℕ} (h : r ≤ N)
    (σ : Equiv.Perm (Fin (r + (N - r)))) :
    ContDiff ℝ ω
      (fun A : Fin r → Fin (N - r) → ℝ ↦
        projectorEuclidean ((graphChartAt (𝕜 := ℝ) h σ).symm A)) := by
  let X := permChartMatrix h σ
  let G (A : Fin r → Fin (N - r) → ℝ) : Matrix (Fin r) (Fin r) ℝ := (X A)ᵀ * X A
  have hX_smooth : ∀ j i, ContDiff ℝ ω (fun A ↦ X A j i) := fun j i ↦ by
    simpa [X, permChartMatrix] using contDiff_permGraphFrame_entry σ i _
  have hG_smooth : ∀ i j, ContDiff ℝ ω (fun A ↦ G A i j) := fun i j ↦ by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiff.sum fun k _ ↦ (hX_smooth k i).mul (hX_smooth k j)
  have hG_det_smooth : ContDiff ℝ ω (fun A ↦ (G A).det) := ContDiff.matrix_det hG_smooth
  have hG_det_ne : ∀ A ∈ (Set.univ : Set (Fin r → Fin (N - r) → ℝ)), (G A).det ≠ 0 :=
    fun A _ ↦ (gram_permChartMatrix_posDef h σ A).det_pos.ne'
  have hG_adj_smooth : ∀ i j, ContDiff ℝ ω (fun A ↦ (G A).adjugate i j) := fun i j ↦ by
    have hupd : ∀ a b, ContDiff ℝ ω
        (fun A ↦ (G A).updateRow j (Pi.single i (1 : ℝ)) a b) := fun a b ↦ by
      by_cases ha : a = j
      · subst ha; simpa [Matrix.updateRow_self] using contDiff_const
      · simpa [Matrix.updateRow_ne ha] using hG_smooth a b
    simpa [Matrix.adjugate_apply] using ContDiff.matrix_det hupd
  have hGinv_smooth : ∀ i j, ContDiff ℝ ω (fun A ↦ (G A)⁻¹ i j) := fun i j ↦ by
    have hcongr : (fun A ↦ (G A)⁻¹ i j) =
        fun A ↦ (G A).det⁻¹ * (G A).adjugate i j := by
      ext A
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hcongr, ← contDiffOn_univ]
    exact (hG_det_smooth.contDiffOn.inv hG_det_ne).mul (hG_adj_smooth i j).contDiffOn
  have heq : (fun A : Fin r → Fin (N - r) → ℝ ↦
        projectorEuclidean ((graphChartAt (𝕜 := ℝ) h σ).symm A)) =
      fun A ↦ WithLp.toLp 2 (fun p : Fin N × Fin N ↦
        (X A * (G A)⁻¹ * (X A)ᵀ) p.1 p.2) := by
    ext A p
    rw [projectorEuclidean_def, starProjectionMap_graphChartAt_symm h σ A,
      opToFrobeniusEquiv_toEuclideanCLM]
  rw [heq]
  have hL : ContDiff ℝ ω
      (WithLp.linearEquiv 2 ℝ (Fin N × Fin N → ℝ)).symm.toContinuousLinearMap :=
    ContinuousLinearMap.contDiff _
  refine hL.comp (contDiff_pi.2 fun p ↦ ?_)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiff.sum fun b _ ↦ (ContDiff.sum fun a _ ↦
    (hX_smooth p.1 a).mul (hGinv_smooth a b)).mul (hX_smooth p.2 b)

/-- `projectorEuclidean` is analytic (`C^ω`) on `TauCeti.finiteGrassmannian ℝ r N`. -/
theorem contMDiff_projectorEuclidean {r N : ℕ} :
    ContMDiff 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N × Fin N)) ω
      (projectorEuclidean (r := r) (N := N)) := by
  intro V
  have h : r ≤ N := nonempty_iff_le.1 ⟨V⟩
  let σ := Classical.choose (exists_permGraph_eq ((ambientCongrHomeomorph (𝕜 := ℝ) h).symm V))
  have hV : V ∈ (graphChartAt (𝕜 := ℝ) h σ).source :=
    mem_graphChartAt_source_choosePerm h V
  have hcomp : ContMDiffOn 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N × Fin N)) ω
      ((fun A ↦ projectorEuclidean ((graphChartAt (𝕜 := ℝ) h σ).symm A)) ∘
        graphChartAt (𝕜 := ℝ) h σ)
      (graphChartAt (𝕜 := ℝ) h σ).source :=
    (contDiff_projectorEuclidean_chart h σ).contMDiff.comp_contMDiffOn
      (contMDiffOn_graphChartAt h σ ω)
  have heq : Set.EqOn
      (projectorEuclidean (r := r) (N := N))
      ((fun A ↦ projectorEuclidean ((graphChartAt (𝕜 := ℝ) h σ).symm A)) ∘
        graphChartAt (𝕜 := ℝ) h σ)
      (graphChartAt (𝕜 := ℝ) h σ).source := fun W hW ↦ by
    simp only [Function.comp_apply, (graphChartAt (𝕜 := ℝ) h σ).left_inv hW]
  exact (hcomp.congr heq).contMDiffAt ((graphChartAt (𝕜 := ℝ) h σ).open_source.mem_nhds hV)

/-- `starProjectionMap` is analytic (`C^ω`) on `TauCeti.finiteGrassmannian ℝ r N`. -/
theorem contMDiff_starProjectionMap {r N : ℕ} :
    ContMDiff 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ω
      (starProjectionMap (𝕜 := ℝ) (r := r) (N := N)) := by
  have heq : (starProjectionMap (𝕜 := ℝ) (r := r) (N := N)) =
      (opToFrobeniusEquiv N).symm ∘ projectorEuclidean := by
    ext V x i
    simp [projectorEuclidean_def]
  rw [heq]
  exact (opToFrobeniusEquiv N).symm.contDiff.contMDiff.comp contMDiff_projectorEuclidean

/-- `projectorEuclidean` is an immersion: its manifold differential is everywhere injective. -/
theorem injective_mvfderiv_projectorEuclidean {r N : ℕ} (V : finiteGrassmannian ℝ r N) :
    Function.Injective
      (mvfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) (projectorEuclidean (r := r) (N := N)) V) := by
  have h : r ≤ N := nonempty_iff_le.1 ⟨V⟩
  let σ := Classical.choose (exists_permGraph_eq ((ambientCongrHomeomorph (𝕜 := ℝ) h).symm V))
  have hV : V ∈ (graphChartAt (𝕜 := ℝ) h σ).source :=
    mem_graphChartAt_source_choosePerm h V
  set φ : (Fin r → Fin (N - r) → ℝ) → EuclideanSpace ℝ (Fin N × Fin N) :=
    fun B ↦ projectorEuclidean ((graphChartAt (𝕜 := ℝ) h σ).symm B)
  set A : Fin r → Fin (N - r) → ℝ := graphChartAt (𝕜 := ℝ) h σ V
  have hφ_cd : ContDiff ℝ ω φ := contDiff_projectorEuclidean_chart h σ
  have hφ_diff : MDifferentiableAt 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin N × Fin N)) φ A :=
    ((hφ_cd.differentiable (by simp)).differentiableAt).mdifferentiableAt
  have hchart_loc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
      𝓘(ℝ, Fin r → Fin (N - r) → ℝ) ω (graphChartAt (𝕜 := ℝ) h σ) V :=
    (graphChartAt (𝕜 := ℝ) h σ).isLocalDiffeomorphAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (graphChartAt_mem_atlas h σ)) hV
  have hcomp_eq : (φ ∘ graphChartAt (𝕜 := ℝ) h σ) =ᶠ[𝓝 V] projectorEuclidean := by
    filter_upwards [(graphChartAt (𝕜 := ℝ) h σ).open_source.mem_nhds hV] with W hW
    simp only [Function.comp_apply, φ, (graphChartAt (𝕜 := ℝ) h σ).left_inv hW]
  have hchart_diff : MDifferentiableAt 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
      𝓘(ℝ, Fin r → Fin (N - r) → ℝ) (graphChartAt (𝕜 := ℝ) h σ) V :=
    hchart_loc.mdifferentiableAt (by simp)
  have hderiv_comp :
      mvfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) (projectorEuclidean (r := r) (N := N)) V =
        (mvfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) φ A).comp
          (mfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
            (graphChartAt (𝕜 := ℝ) h σ) V) := by
    rw [Filter.EventuallyEq.mvfderiv_eq hcomp_eq.symm]
    exact mvfderiv_comp V hφ_diff hchart_diff
  intro v w hvw
  set H : Fin r → Fin (N - r) → ℝ :=
    NormedSpace.fromTangentSpace (𝕜 := ℝ) A
      (mfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        (graphChartAt (𝕜 := ℝ) h σ) V (v - w))
  have hdiff_H : fderiv ℝ φ A H = 0 := by
    have h0 : mvfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        (projectorEuclidean (r := r) (N := N)) V (v - w) = 0 := by
      rw [map_sub, hvw, sub_self]
    rw [hderiv_comp, ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv] at h0
    exact h0
  let P : (Fin r → Fin (N - r) → ℝ) →
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun B ↦ starProjectionMap ((graphChartAt (𝕜 := ℝ) h σ).symm B)
  have hcompP : P = (opToFrobeniusEquiv N).symm ∘ φ := by
    ext B x i
    simp [P, φ, projectorEuclidean_def]
  have hP_hasFDeriv : HasFDerivAt P ((opToFrobeniusEquiv N).symm.toContinuousLinearMap.comp
      (fderiv ℝ φ A)) A := by
    rw [hcompP]
    exact ((opToFrobeniusEquiv N).symm.hasFDerivAt).comp A
      ((hφ_cd.differentiable (by simp)).differentiableAt.hasFDerivAt)
  have hH_zero : H = 0 := by
    ext i k
    let u : (Fin r → Fin (N - r) → ℝ) → EuclideanSpace ℝ (Fin N) :=
      fun B ↦ WithLp.toLp 2 ((permChartMatrix h σ B).col i)
    let colFn (B : Fin r → Fin (N - r) → ℝ) (q : Fin (r + (N - r))) : ℝ :=
      if hq : (q : ℕ) < r then 0 else B i ⟨(q : ℕ) - r, by omega⟩
    have hadd_cases : ∀ (q : Fin (r + (N - r))) (B₁ B₂ : Fin r → Fin (N - r) → ℝ),
        colFn (B₁ + B₂) q = colFn B₁ q + colFn B₂ q := by
      intro q B₁ B₂
      by_cases hq : (q : ℕ) < r <;> simp [colFn, hq]
    have hsmul_cases : ∀ (q : Fin (r + (N - r))) (c : ℝ) (B : Fin r → Fin (N - r) → ℝ),
        colFn (c • B) q = c * colFn B q := by
      intro q c B
      by_cases hq : (q : ℕ) < r <;> simp [colFn, hq]
    let L : (Fin r → Fin (N - r) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toContinuousLinearMap.comp
        ((ambientCongrEquiv h).toContinuousLinearMap.comp
          (LinearMap.toContinuousLinearMap
            { toFun := fun B m ↦ colFn B (σ.symm m)
              map_add' := fun B₁ B₂ ↦ funext fun m ↦ hadd_cases (σ.symm m) B₁ B₂
              map_smul' := fun c B ↦ funext fun m ↦ hsmul_cases (σ.symm m) c B }))
    have hL_apply : ∀ B (j : Fin N),
        (L B).ofLp j = colFn B (σ.symm ((finCongr (Nat.add_sub_of_le h)).symm j)) :=
      fun _ _ ↦ rfl
    have hpf : ∀ (B : Fin r → Fin (N - r) → ℝ) (i' : Fin r) (m : Fin (r + (N - r))),
        (permGraphFrame σ B).val i' m = (graphFrame (Matrix.of B)).val i' (σ.symm m) :=
      fun _ _ _ ↦ by simp [permGraphFrame, permLinearEquiv_apply]
    have hgf : ∀ (q : Fin (r + (N - r))) (B : Fin r → Fin (N - r) → ℝ),
        (graphFrame (Matrix.of B)).val i q =
          (graphFrame (0 : Matrix (Fin r) (Fin (N - r)) ℝ)).val i q + colFn B q := by
      intro q B
      by_cases hq : (q : ℕ) < r
      · have hqr : q = Fin.castAdd (N - r) ⟨q, hq⟩ := Fin.ext rfl
        rw [hqr, graphFrame_castAdd, graphFrame_castAdd]
        simp [colFn, hq]
      · have hqr : q = Fin.natAdd r ⟨(q : ℕ) - r, by omega⟩ := Fin.ext (by simp; omega)
        rw [hqr, graphFrame_natAdd, graphFrame_natAdd]
        simp [colFn]
    have hu_eq : ∀ B, u B = u 0 + L B := fun B ↦ by
      ext j
      simp only [u, permChartMatrix, Matrix.col_apply, Matrix.of_apply, WithLp.ofLp_add,
        Pi.add_apply]
      rw [hpf B i, hpf 0 i, hL_apply]
      exact hgf _ B
    have hu_deriv : HasFDerivAt u L A := by
      have heq' : u = fun B ↦ u 0 + L B := funext hu_eq
      rw [heq']
      simpa [Pi.add_def, zero_add] using (hasFDerivAt_const (u 0) A).add L.hasFDerivAt
    have hPu : ∀ B, P B (u B) = u B := fun B ↦ by
      have hu_mem : u B ∈ ((graphChartAt (𝕜 := ℝ) h σ).symm B).toEuclidean := by
        rw [← span_permChartMatrix_cols h σ B]
        exact Submodule.subset_span ⟨i, rfl⟩
      simp only [P, starProjectionMap_def]
      exact (Submodule.starProjection_eq_self_iff).2 hu_mem
    have hLHS := hP_hasFDeriv.clm_apply hu_deriv
    have hPA_L : P A (L H) = L H := by
      have hfd := (hLHS.unique (hu_deriv.congr_of_eventuallyEq (Eventually.of_forall hPu)))
      have hH := DFunLike.congr_fun hfd H
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        hdiff_H, map_zero, zero_apply, add_zero] at hH
      exact hH
    have hLH_mem : L H ∈ ((graphChartAt (𝕜 := ℝ) h σ).symm A).toEuclidean := by
      have hPA_L' :
          ((graphChartAt (𝕜 := ℝ) h σ).symm A).toEuclidean.starProjection (L H) = L H := by
        simpa [P, starProjectionMap_def] using hPA_L
      exact (Submodule.starProjection_eq_self_iff).1 hPA_L'
    rw [← span_permChartMatrix_cols h σ A, Submodule.mem_span_range_iff_exists_fun] at hLH_mem
    obtain ⟨c, hc⟩ := hLH_mem
    have hc_zero : ∀ l : Fin r, c l = 0 := fun l ↦ by
      let idx : Fin N := finCongr (Nat.add_sub_of_le h) (σ (Fin.castAdd (N - r) l))
      have hL_idx : (L H).ofLp idx = 0 := by
        rw [hL_apply]
        simp [idx, colFn]
      have hc_idx : (∑ m : Fin r, c m • WithLp.toLp 2 ((permChartMatrix h σ A).col m)).ofLp idx =
          c l := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        have hcol : ∀ m : Fin r,
            (WithLp.toLp 2 ((permChartMatrix h σ A).col m)).ofLp idx =
              if m = l then 1 else 0 := fun m ↦ by
          simp only [idx, permChartMatrix, Matrix.col_apply, Matrix.of_apply]
          rw [hpf A m]
          simp [graphFrame_castAdd, Pi.single_apply, eq_comm]
        have hterm : ∀ m : Fin r,
            (c m • WithLp.toLp 2 ((permChartMatrix h σ A).col m)).ofLp idx =
              if m = l then c m else 0 := fun m ↦ by
          rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hcol m]
          split_ifs <;> ring
        simp [hterm]
      have hcongr := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp idx) hc
      linarith
    have hLH_zero : L H = 0 := by
      rw [← hc]
      simp [hc_zero]
    let idx' : Fin N := finCongr (Nat.add_sub_of_le h) (σ (Fin.natAdd r k))
    have hcongr' := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp idx') hLH_zero
    rw [hL_apply] at hcongr'
    simpa [idx', colFn] using hcongr'
  have hmv : mfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
      (graphChartAt (𝕜 := ℝ) h σ) V (v - w) = 0 :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) A).injective (by rw [map_zero]; exact hH_zero)
  have hcoe := DFunLike.congr_fun
    (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hchart_loc (by simp)) (v - w)
  rw [ContinuousLinearEquiv.coe_coe] at hcoe
  have hvw_sub : v - w = 0 :=
    (hchart_loc.mfderivToContinuousLinearEquiv (by simp)).injective
      (hcoe.trans (hmv.trans (map_zero _).symm))
  exact sub_eq_zero.mp hvw_sub

/-- Rescaled orthogonal-projector embedding `(1 / √2) • projectorEuclidean` into
`EuclideanSpace ℝ (Fin N × Fin N)`, realizing the Boumal §9.16 `(1/2)` projector metric and
making `chordalDist` equal to the Euclidean norm difference. -/
def scaledProjectorEuclidean {r N : ℕ} (V : finiteGrassmannian ℝ r N) :
    EuclideanSpace ℝ (Fin N × Fin N) :=
  (1 / √2 : ℝ) • projectorEuclidean V

/-- Unfolding identity for `scaledProjectorEuclidean`. -/
theorem scaledProjectorEuclidean_def {r N : ℕ} (V : finiteGrassmannian ℝ r N) :
    scaledProjectorEuclidean V = (1 / √2 : ℝ) • projectorEuclidean V := by
  rfl

/-- Squared Euclidean distance under `scaledProjectorEuclidean` equals `chordalDist ^ 2`. -/
theorem sq_norm_sub_scaledProjectorEuclidean {r N : ℕ} (V W : finiteGrassmannian ℝ r N) :
    ‖scaledProjectorEuclidean V - scaledProjectorEuclidean W‖ ^ 2 = chordalDist V W ^ 2 := by
  rw [scaledProjectorEuclidean_def, scaledProjectorEuclidean_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_norm_sub_projectorEuclidean]
  ring

/-- Euclidean distance under `scaledProjectorEuclidean` equals `chordalDist`. -/
theorem norm_sub_scaledProjectorEuclidean {r N : ℕ} (V W : finiteGrassmannian ℝ r N) :
    ‖scaledProjectorEuclidean V - scaledProjectorEuclidean W‖ = chordalDist V W := by
  refine (sq_eq_sq₀ (norm_nonneg _) (chordalDist_nonneg V W)).1 ?_
  exact sq_norm_sub_scaledProjectorEuclidean V W

/-- `scaledProjectorEuclidean` is analytic (`C^ω`) on `TauCeti.finiteGrassmannian ℝ r N`. -/
theorem contMDiff_scaledProjectorEuclidean {r N : ℕ} :
    ContMDiff 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N × Fin N)) ω
      (scaledProjectorEuclidean (r := r) (N := N)) := by
  have hlin : ContDiff ℝ ω
      (fun x : EuclideanSpace ℝ (Fin N × Fin N) ↦ (1 / √2 : ℝ) • x) :=
    ((1 / √2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N × Fin N))).contDiff
  exact hlin.contMDiff.comp (contMDiff_projectorEuclidean (r := r) (N := N))

private theorem mvfderiv_scaledProjectorEuclidean {r N : ℕ} (V : finiteGrassmannian ℝ r N) :
    mvfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) (scaledProjectorEuclidean (r := r) (N := N)) V =
      (1 / √2 : ℝ) •
        mvfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) (projectorEuclidean (r := r) (N := N)) V := by
  have heq : (scaledProjectorEuclidean (r := r) (N := N)) =
      (1 / √2 : ℝ) • (projectorEuclidean (r := r) (N := N)) := rfl
  rw [heq]
  exact TauCeti.mvfderiv_const_smul_field (projectorEuclidean (r := r) (N := N)) V (1 / √2 : ℝ)

/-- `scaledProjectorEuclidean` is an immersion on `TauCeti.finiteGrassmannian ℝ r N`. -/
theorem injective_mvfderiv_scaledProjectorEuclidean {r N : ℕ} (V : finiteGrassmannian ℝ r N) :
    Function.Injective
      (mvfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) (scaledProjectorEuclidean (r := r) (N := N)) V) := by
  rw [mvfderiv_scaledProjectorEuclidean V]
  intro v w hvw
  have hne : (1 / √2 : ℝ) ≠ 0 := by positivity
  exact injective_mvfderiv_projectorEuclidean V (smul_right_injective _ hne hvw)

end ProjectorEmbedding

/-! ### 3. Boumal §9.16 Riemannian Metric, Geodesic Completeness, and `Gr(1, 2)` Witness -/

section GrassmannianMetric

/-- The canonical Boumal §9.16 `C^∞` Riemannian metric on `TauCeti.finiteGrassmannian ℝ r N`,
induced by `(1 / √2) • projectorEuclidean` so `g_V(v, w) = (1/2) tr(dP_V(v)^⊤ dP_V(w))`. -/
def grassmannianMetric (r N : ℕ) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) ∞
      (Fin r → Fin (N - r) → ℝ)
      (fun V : finiteGrassmannian ℝ r N ↦
        TangentSpace 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) V) :=
  TauCeti.inducedRiemannianMetric
    (scaledProjectorEuclidean (r := r) (N := N))
    (contMDiff_scaledProjectorEuclidean.of_le le_top)
    injective_mvfderiv_scaledProjectorEuclidean

/-- Inner product of `grassmannianMetric` via `scaledProjectorEuclidean`. -/
theorem grassmannianMetric_inner {r N : ℕ} (V : finiteGrassmannian ℝ r N)
    (v w : TangentSpace 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) V) :
    (grassmannianMetric r N).inner V v w =
      inner ℝ
        (mvfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) (scaledProjectorEuclidean (r := r) (N := N)) V v)
        (mvfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
          (scaledProjectorEuclidean (r := r) (N := N)) V w) :=
  TauCeti.inducedRiemannianMetric_inner _ _ _ V v w

/-- Boumal §9.16 formula: `(grassmannianMetric r N).inner V v w = (1/2) ⟪dP_V v, dP_V w⟫_F`. -/
theorem grassmannianMetric_inner_eq_half_projector {r N : ℕ} (V : finiteGrassmannian ℝ r N)
    (v w : TangentSpace 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) V) :
    (grassmannianMetric r N).inner V v w =
      (1 / 2 : ℝ) *
        inner ℝ
          (mvfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) (projectorEuclidean (r := r) (N := N)) V v)
          (mvfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) (projectorEuclidean (r := r) (N := N)) V w) := by
  rw [grassmannianMetric_inner, mvfderiv_scaledProjectorEuclidean V, smul_apply, smul_apply,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc, one_div]
  have hsq : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hsq]

end GrassmannianMetric

end TauCeti.finiteGrassmannian

namespace Grassmannian

open TauCeti TauCeti.finiteGrassmannian

/-- `TauCeti.WithMetric (grassmannianMetric r N)` is Hausdorff (`T2Space`). -/
instance instT2SpaceWithMetricGrassmannian (r N : ℕ) :
    T2Space (TauCeti.WithMetric (grassmannianMetric r N)) :=
  (TauCeti.WithMetric.homeomorph (grassmannianMetric r N)).isEmbedding.t2Space

/-- `TauCeti.WithMetric (grassmannianMetric r N)` is geodesically complete at every point. -/
theorem isGeodesicallyCompleteAt_grassmannian {r N : ℕ}
    (V : TauCeti.WithMetric (grassmannianMetric r N)) :
    TauCeti.Manifold.IsGeodesicallyCompleteAt 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
      (TauCeti.WithMetric (grassmannianMetric r N)) V :=
  TauCeti.Manifold.isGeodesicallyCompleteAt_of_compactSpace V

/-- The exponential map of `TauCeti.WithMetric (grassmannianMetric r N)` is defined globally on
every tangent space (`expDomain = univ`). -/
theorem expDomain_grassmannian_eq_univ {r N : ℕ}
    (V : TauCeti.WithMetric (grassmannianMetric r N)) :
    TauCeti.Manifold.expDomain 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
      (TauCeti.WithMetric (grassmannianMetric r N)) V = Set.univ :=
  TauCeti.Manifold.expDomain_eq_univ_of_compactSpace V

/-- `Gr(1, 2)` with `grassmannianMetric 1 2` is nontrivial and supports positive-norm tangent
vectors. -/
theorem exists_withMetric_grassmannian_one_two_witness :
    Nontrivial (TauCeti.WithMetric (grassmannianMetric 1 2)) ∧
      ∃ (V : TauCeti.WithMetric (grassmannianMetric 1 2))
        (v : TangentSpace 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) V),
        v ≠ 0 ∧ 0 < inner ℝ v v := by
  let V₀ : finiteGrassmannian ℝ 1 2 := basePlane ℝ (by decide : 1 ≤ 2)
  let V₁ : finiteGrassmannian ℝ 1 2 :=
    ofUnitVec (EuclideanSpace.single (1 : Fin 2) 1) (by simp)
  have hne : TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) V₀ ≠
      TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) V₁ := by
    intro h
    have h1 : V₀ = V₁ := (TauCeti.WithMetric.toWithMetric_inj (grassmannianMetric 1 2)).1 h
    have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ V₁.toEuclidean := by
      rw [toEuclidean_ofUnitVec]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [← h1] at hmem
    have h0 := (mem_basePlane_iff (by decide : 1 ≤ 2) _).1 ((mem_toEuclidean).1 hmem) 1 (by decide)
    simp at h0
  refine ⟨⟨⟨TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) V₀,
    TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) V₁, hne⟩⟩,
    TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) V₀,
    (tangentSpaceCastModel 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
      (TauCeti.WithMetric.toWithMetric (grassmannianMetric 1 2) V₀)).symm (fun _ _ ↦ 1),
    ?_, ?_⟩
  · intro hv
    have := congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) _) hv
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero] at this
    exact one_ne_zero (congrFun (congrFun this 0) 0)
  · exact real_inner_self_pos.2 fun hv ↦ by
      have := congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) _) hv
      simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero] at this
      exact one_ne_zero (congrFun (congrFun this 0) 0)

end Grassmannian

