/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Polytope.Diamond
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Polytope Fourier Divergence Identity

This module establishes the divergence theorem for the Fourier transform of the indicator of a
full-dimensional convex polytope in a finite-dimensional real inner product space `E`, proved under
standard Lean axioms: for a convex polytope `P ⊆ E` with `(interior P).Nonempty` in dimension
`d = Module.finrank ℝ E`, outward unit facet normals `u F`, and any `ξ v : E`,
`-(2πi ⟪ξ, v⟫) * ∫_P exp(-2πi ⟪ξ, x⟫) dμHE[d] =`
`∑ F ∈ Convex.facetsFinset P, ⟪u F, v⟫ * ∫_F exp(-2πi ⟪ξ, x⟫) dμHE[d - 1]`.

## Main definitions

* `PaperLib.Convex.facetUnitNormal`: the unique outward unit normal vector of a polytope facet,
  with norm `PaperLib.Convex.facetUnitNormal_norm`, normal-cone membership
  `PaperLib.Convex.facetUnitNormal_mem_normalCone`, supporting-face identity
  `PaperLib.Convex.facetUnitNormal_supportFaceSet`, and uniqueness
  `PaperLib.Convex.eq_facetUnitNormal`.

## Main results

* `PaperLib.Convex.polytope_fourier_divergence`,
  `PaperLib.Convex.polytope_fourier_divergence_subtype`: Fourier divergence identity for convex
  polytopes.

## References

* L. C. Evans and R. F. Gariepy, *Measure theory and fine properties of functions*, 2nd edition,
  Textbooks in Mathematics, CRC Press, Boca Raton, FL, 2025, Chapters 2 and 4,
  doi:10.1201/9781003583004, ISBN 978-1-032-94644-3, zbl:1569.28001.
* L. Hörmander, *The analysis of linear partial differential operators. I: Distribution theory and
  Fourier analysis*, Classics in Mathematics, Springer, Berlin, 2003, Chapter VII,
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.
* R. Schneider, *Convex bodies: the Brunn-Minkowski theory*, 2nd expanded edition, Encyclopedia of
  Mathematics and its Applications 151, Cambridge University Press, Cambridge, 2014,
  Sections 2.4 and 5.4, doi:10.1017/CBO9781139003858, ISBN 978-1-107-60101-7, zbl:1287.52001.
* Michael Borinsky, Zeno Capatti, Eric Laenen, Alexandre Salas-Bernárdez, *Flow-oriented
  perturbation theory*, arXiv:2210.05532 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Convex

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise InnerProductSpace RealInnerProductSpace

/-! ### 1. Canonical Outward Unit Normals -/

section CanonicalFacetNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The unique outward unit normal vector of a facet `F` of a convex polytope `P` with nonempty
interior. -/
noncomputable def facetUnitNormal {P F : Set E} (hP : _root_.Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : _root_.Convex.IsFacet P F) : E :=
  (hP.existsUnique_unit_normal_of_isFacet hPint hF).choose

/-- `facetUnitNormal hP hPint hF` has unit norm. -/
theorem facetUnitNormal_norm {P F : Set E} (hP : _root_.Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : _root_.Convex.IsFacet P F) :
    ‖facetUnitNormal hP hPint hF‖ = 1 :=
  (hP.existsUnique_unit_normal_of_isFacet hPint hF).choose_spec.1.1

/-- `facetUnitNormal hP hPint hF` belongs to the normal cone of `P` at `F`. -/
theorem facetUnitNormal_mem_normalCone {P F : Set E} (hP : _root_.Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : _root_.Convex.IsFacet P F) :
    facetUnitNormal hP hPint hF ∈ _root_.Convex.normalCone P F :=
  (hP.existsUnique_unit_normal_of_isFacet hPint hF).choose_spec.1.2

/-- Every facet `F` of `P` is the supporting face of `P` in direction
`facetUnitNormal hP hPint hF`. -/
theorem facetUnitNormal_supportFaceSet {P F : Set E} (hP : _root_.Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : _root_.Convex.IsFacet P F) :
    F = _root_.Convex.supportFaceSet P (facetUnitNormal hP hPint hF) :=
  (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF
    (facetUnitNormal_norm hP hPint hF) (facetUnitNormal_mem_normalCone hP hPint hF)).1

/-- Any unit vector in `normalCone P F` equals `facetUnitNormal hP hPint hF`. -/
theorem eq_facetUnitNormal {P F : Set E} (hP : _root_.Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : _root_.Convex.IsFacet P F)
    {w : E} (hw_norm : ‖w‖ = 1) (hw_mem : w ∈ _root_.Convex.normalCone P F) :
    w = facetUnitNormal hP hPint hF :=
  (hP.existsUnique_unit_normal_of_isFacet hPint hF).choose_spec.2 w ⟨hw_norm, hw_mem⟩

end CanonicalFacetNormal

/-! ### 2. Rank-One Determinant and Hyperplane-to-Hyperplane Jacobian -/

section HyperplaneJacobian

private lemma linearMap_det_id_add_smulRight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (a b : E) :
    LinearMap.det (LinearMap.id + (innerSL ℝ a).toLinearMap.smulRight b) = 1 + ⟪b, a⟫_ℝ := by
  classical
  by_cases ha : a = 0
  · subst ha
    have h0 : (innerSL ℝ (0 : E)).toLinearMap.smulRight b = 0 := by
      ext x; simp
    simp
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let e₀ : E := ‖a‖⁻¹ • a
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_cancel₀ ha_pos.ne']
  let U : Submodule ℝ E := (ℝ ∙ a)ᗮ
  have hdim_sum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ a)
  rw [finrank_span_singleton ha] at hdim_sum
  let bU : OrthonormalBasis (Fin (Module.finrank ℝ U)) ℝ U := stdOrthonormalBasis ℝ U
  let n := Module.finrank ℝ U
  let f : Fin (n + 1) → E := Fin.cons e₀ (fun i : Fin n ↦ (bU i : E))
  have hf_orth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [f, he₀_norm]
      | succ j =>
        simp only [f, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j).symm, ↓reduceIte]
        have hja : ⟪(bU j : E), a⟫_ℝ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bU j).property
        have hja' : ⟪a, (bU j : E)⟫_ℝ = 0 := by rwa [real_inner_comm]
        simp [e₀, real_inner_smul_left, hja']
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [f, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
        have hia : ⟪(bU i : E), a⟫_ℝ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bU i).property
        simp [e₀, real_inner_smul_right, hia]
      | succ j =>
        simp only [f, Fin.cons_succ, Fin.succ_inj]
        exact (orthonormal_iff_ite.mp bU.orthonormal) i j
  let bas : Module.Basis (Fin (n + 1)) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank hf_orth.linearIndependent
      (by rw [Fintype.card_fin]; dsimp [n, U]; omega)
  let b_onb : OrthonormalBasis (Fin (n + 1)) ℝ E :=
    bas.toOrthonormalBasis (by simpa [bas] using hf_orth)
  have hb_apply (i : Fin (n + 1)) : b_onb i = f i := by
    rw [Module.Basis.coe_toOrthonormalBasis]
    simp [bas]
  let T : E →ₗ[ℝ] E := LinearMap.id + (innerSL ℝ a).toLinearMap.smulRight b
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    LinearMap.toMatrix b_onb.toBasis b_onb.toBasis T
  have hT_succ (j : Fin n) : T (b_onb j.succ) = b_onb j.succ := by
    have hja : ⟪a, (bU j : E)⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bU j).property
    simp [T, hb_apply, f, LinearMap.smulRight_apply, hja]
  have hM_low : M.IsLowerTriangular := by
    intro i j hij
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact False.elim (Fin.not_lt_zero i hij)
    · dsimp only [M]
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        b_onb.repr_apply_apply, OrthonormalBasis.coe_toBasis, hT_succ j',
        OrthonormalBasis.inner_eq_ite]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hij)
  have hM_zero : M 0 0 = 1 + ⟪b, a⟫_ℝ := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      b_onb.repr_apply_apply, OrthonormalBasis.coe_toBasis, hb_apply 0]
    simp only [f, Fin.cons_zero, T, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    rw [inner_add_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow, real_inner_smul_right]
    have he₀a : ⟪a, e₀⟫_ℝ = ‖a‖ := by
      dsimp only [e₀]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ ha_pos.ne', one_mul]
    have he₀b : ⟪e₀, b⟫_ℝ = ‖a‖⁻¹ * ⟪b, a⟫_ℝ := by
      dsimp only [e₀]
      rw [real_inner_smul_left, real_inner_comm a b]
    rw [he₀a, he₀b]
    field_simp [ha_pos.ne']
  have hM_succ (j : Fin n) : M j.succ j.succ = 1 := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      b_onb.repr_apply_apply, OrthonormalBasis.coe_toBasis, hT_succ j,
      OrthonormalBasis.inner_eq_ite]
    simp
  rw [← LinearMap.det_toMatrix b_onb.toBasis T]
  change M.det = 1 + ⟪b, a⟫_ℝ
  rw [Matrix.det_of_isLowerTriangular M hM_low, Fin.prod_univ_succ, hM_zero]
  simp [hM_succ]

private noncomputable def orthoProjCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (hv : ‖v‖ = 1) : E →L[ℝ] (ℝ ∙ v)ᗮ :=
  (ContinuousLinearMap.fst ℝ (ℝ ∙ v)ᗮ ℝ).comp
    (TauCeti.orthogonalLineEquiv v hv).symm.toContinuousLinearMap

private lemma orthoProjCLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (hv : ‖v‖ = 1) (x : E) :
    (orthoProjCLM v hv x : E) = x - ⟪v, x⟫_ℝ • v :=
  TauCeti.orthogonalLineEquiv_symm_fst v hv x

private lemma orthoProjCLM_add_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (hv : ‖v‖ = 1) (y : (ℝ ∙ v)ᗮ) (t : ℝ) :
    orthoProjCLM v hv ((y : E) + t • v) = y := by
  change ((TauCeti.orthogonalLineEquiv v hv).symm ((y : E) + t • v)).1 = y
  rw [← TauCeti.orthogonalLineEquiv_apply v hv y t, ContinuousLinearEquiv.symm_apply_apply]

private lemma lift_orthoProjCLM_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ ≠ 0) (c : ℝ) (z : (ℝ ∙ u)ᗮ) :
    (orthoProjCLM v hv (c • u + (z : E)) : E) +
      ((c - ⟪(orthoProjCLM v hv (c • u + (z : E)) : E), u⟫_ℝ) / ⟪v, u⟫_ℝ) • v =
      c • u + (z : E) := by
  have hzu : ⟪(z : E), u⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
  have hproj := orthoProjCLM_apply v hv (c • u + (z : E))
  have hinner : ⟪c • u + (z : E) - ⟪v, c • u + (z : E)⟫_ℝ • v, u⟫_ℝ =
      c - ⟪v, c • u + (z : E)⟫_ℝ * ⟪v, u⟫_ℝ := by
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, hzu]
    ring
  rw [hproj, hinner]
  have hvu : ⟪v, u⟫_ℝ ≠ 0 := by rwa [real_inner_comm]
  have hfrac : (c - (c - ⟪v, c • u + (z : E)⟫_ℝ * ⟪v, u⟫_ℝ)) / ⟪v, u⟫_ℝ =
      ⟪v, c • u + (z : E)⟫_ℝ := by
    field_simp [hvu]
    ring
  rw [hfrac]
  module

private lemma hyperplane_proj_measure_scale {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ ≠ 0) (c : ℝ) :
    let U := (ℝ ∙ u)ᗮ
    let W := (ℝ ∙ v)ᗮ
    let A : U → W := fun z ↦ orthoProjCLM v hv (c • u + (z : E))
    (volume : Measure W) = ENNReal.ofReal |⟪u, v⟫_ℝ| • ((volume : Measure U).map A) := by
  intro U W A
  let ΦU := TauCeti.orthogonalLineEquiv u hu
  let ΦW := TauCeti.orthogonalLineEquiv v hv
  have hΦU_mp : MeasurePreserving ΦU (volume.prod volume) volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv u hu
  have hΦW_mp : MeasurePreserving ΦW (volume.prod volume) volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv v hv
  let A₁ : E →ₗ[ℝ] E := LinearMap.id + (innerSL ℝ u).toLinearMap.smulRight (v - u)
  let A₂ : E →ₗ[ℝ] E :=
    LinearMap.id + (innerSL ℝ ((⟪u, v⟫_ℝ)⁻¹ • u - v)).toLinearMap.smulRight v
  let R : E →ₗ[ℝ] E := A₂.comp A₁
  have hR_det : LinearMap.det R = ⟪u, v⟫_ℝ := by
    dsimp only [R]
    rw [LinearMap.det_comp]
    have hd1 : LinearMap.det A₁ = ⟪u, v⟫_ℝ := by
      rw [linearMap_det_id_add_smulRight]
      simp [inner_sub_left, hu, real_inner_comm v u]
    have hd2 : LinearMap.det A₂ = 1 := by
      have hvu : ⟪v, u⟫_ℝ ≠ 0 := by rwa [real_inner_comm]
      rw [linearMap_det_id_add_smulRight, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hv, one_pow, real_inner_comm v u, inv_mul_cancel₀ hvu]
      ring
    rw [hd1, hd2, one_mul]
  have hR_apply (z : U) (s : ℝ) :
      R (ΦU (z, s)) = ΦW (orthoProjCLM v hv (z : E), s) := by
    have hzu : ⟪u, (z : E)⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
    have hA1 : A₁ (ΦU (z, s)) = (z : E) + s • v := by
      simp only [A₁, ΦU, TauCeti.orthogonalLineEquiv_apply, LinearMap.add_apply,
        LinearMap.id_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, hzu]
      module
    have hinner_u : ⟪u, (z : E) + s • v⟫_ℝ = s * ⟪u, v⟫_ℝ := by
      simp [inner_add_right, real_inner_smul_right, hzu]
    have hinner_v : ⟪v, (z : E) + s • v⟫_ℝ = ⟪v, (z : E)⟫_ℝ + s := by
      simp [inner_add_right, real_inner_smul_right, hv]
    have hcoeff : ⟪(⟪u, v⟫_ℝ)⁻¹ • u - v, (z : E) + s • v⟫_ℝ = -⟪v, (z : E)⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, hinner_u, hinner_v]
      field_simp [huv]
      ring
    calc R (ΦU (z, s))
        = A₂ ((z : E) + s • v) := congrArg A₂ hA1
      _ = ((z : E) + s • v) + (-⟪v, (z : E)⟫_ℝ) • v := by
          simp only [A₂, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
            ContinuousLinearMap.coe_coe, innerSL_apply_apply, hcoeff]
      _ = ((z : E) - ⟪v, (z : E)⟫_ℝ • v) + s • v := by module
      _ = ΦW (orthoProjCLM v hv (z : E), s) := by
          rw [TauCeti.orthogonalLineEquiv_apply, orthoProjCLM_apply]
  let T : U →L[ℝ] W := (orthoProjCLM v hv).comp U.subtypeL
  have hA_eq : A = fun z : U ↦ T z + orthoProjCLM v hv (c • u) := funext fun z ↦ by
    dsimp only [A, T]
    rw [map_add, add_comm]
    rfl
  have hA_cont : Continuous A := by rw [hA_eq]; fun_prop
  have hT_meas (S : Set U) : volume (T '' S) = ENNReal.ofReal |⟪u, v⟫_ℝ| * volume S := by
    have hprod_W : volume ((T '' S) ×ˢ (Icc (0 : ℝ) 1)) = volume (T '' S) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, mul_one]
    have hprod_U : volume (S ×ˢ (Icc (0 : ℝ) 1)) = volume S := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, mul_one]
    have himg_eq : (ΦW : W × ℝ → E) '' ((T '' S) ×ˢ Icc (0 : ℝ) 1) =
        R '' ((ΦU : U × ℝ → E) '' (S ×ˢ Icc (0 : ℝ) 1)) := by
      ext x
      simp only [Set.mem_image, Set.mem_prod, Prod.exists]
      constructor
      · rintro ⟨w, t, ⟨⟨z, hzS, rfl⟩, ht⟩, rfl⟩
        exact ⟨ΦU (z, t), ⟨z, t, ⟨hzS, ht⟩, rfl⟩, hR_apply z t⟩
      · rintro ⟨y, ⟨z, t, ⟨hzS, ht⟩, rfl⟩, rfl⟩
        exact ⟨T z, t, ⟨⟨z, hzS, rfl⟩, ht⟩, (hR_apply z t).symm⟩
    have h1 : volume ((ΦW : W × ℝ → E) '' ((T '' S) ×ˢ Icc (0 : ℝ) 1)) = volume (T '' S) := by
      rw [← hΦW_mp.map_eq]
      change (Measure.map (⇑ΦW.toHomeomorph) (volume.prod volume))
          (⇑ΦW.toHomeomorph '' ((T '' S) ×ˢ Icc (0 : ℝ) 1)) = volume (T '' S)
      rw [ΦW.toHomeomorph.measurableEmbedding.map_apply,
        ΦW.toHomeomorph.injective.preimage_image, ← Measure.volume_eq_prod]
      exact hprod_W
    have h2 : volume (R '' ((ΦU : U × ℝ → E) '' (S ×ˢ Icc (0 : ℝ) 1))) =
        ENNReal.ofReal |⟪u, v⟫_ℝ| * volume S := by
      rw [Measure.addHaar_image_linearMap volume R, hR_det, ← hΦU_mp.map_eq]
      change ENNReal.ofReal |⟪u, v⟫_ℝ| *
          (Measure.map (⇑ΦU.toHomeomorph) (volume.prod volume))
            (⇑ΦU.toHomeomorph '' (S ×ˢ Icc (0 : ℝ) 1)) = _
      rw [ΦU.toHomeomorph.measurableEmbedding.map_apply,
        ΦU.toHomeomorph.injective.preimage_image, ← Measure.volume_eq_prod, hprod_U]
    rw [← h1, himg_eq, h2]
  let lift : W → U := fun y ↦ ⟨((y : E) + ((c - ⟪(y : E), u⟫_ℝ) / ⟪v, u⟫_ℝ) • v) - c • u, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
    have hvu : ⟪v, u⟫_ℝ ≠ 0 := by rwa [real_inner_comm]
    field_simp [hvu]
    ring⟩
  have hA_left (z : U) : lift (A z) = z := by
    ext
    change ((A z : E) + ((c - ⟪(A z : E), u⟫_ℝ) / ⟪v, u⟫_ℝ) • v) - c • u = (z : E)
    dsimp only [A]
    rw [lift_orthoProjCLM_eq hu hv huv c z]
    module
  have hA_right (y : W) : A (lift y) = y := by
    dsimp only [A, lift]
    rw [add_sub_cancel]
    exact orthoProjCLM_add_smul v hv y _
  ext s hs
  rw [smul_apply, smul_eq_mul, Measure.map_apply hA_cont.measurable hs]
  have hA_pre : T '' (A ⁻¹' s) = ((-orthoProjCLM v hv (c • u)) +ᵥ s) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨A z, hz, ?_⟩
      rw [hA_eq]
      dsimp only
      abel
    · rintro ⟨w, hw, rfl⟩
      refine ⟨lift w, by rwa [hA_right], ?_⟩
      have h1 : T (lift w) + orthoProjCLM v hv (c • u) = w := by
        have hw' := hA_right w
        rwa [hA_eq] at hw'
      calc T (lift w)
          = T (lift w) + orthoProjCLM v hv (c • u) - orthoProjCLM v hv (c • u) := by abel
        _ = w - orthoProjCLM v hv (c • u) := by rw [h1]
        _ = -orthoProjCLM v hv (c • u) + w := by abel
  have hvol_trans : volume ((-orthoProjCLM v hv (c • u)) +ᵥ s) = volume s :=
    measure_vadd volume (-orthoProjCLM v hv (c • u)) s
  rw [← hvol_trans, ← hA_pre, hT_meas (A ⁻¹' s)]

private lemma facet_proj_integral_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ ≠ 0) (c : ℝ)
    {F : Set E} (hF_cpt : IsCompact F) (hF_sub : F ⊆ {x : E | ⟪x, u⟫_ℝ = c})
    (g : E → ℂ) :
    ((|⟪u, v⟫_ℝ| : ℝ) : ℂ) * ∫ x in F, g x ∂μHE[Module.finrank ℝ E - 1] =
      ∫ y in orthoProjCLM v hv '' F,
        g ((y : E) + ((c - ⟪(y : E), u⟫_ℝ) / ⟪v, u⟫_ℝ) • v) ∂(volume : Measure (ℝ ∙ v)ᗮ) := by
  let U := (ℝ ∙ u)ᗮ
  let W := (ℝ ∙ v)ᗮ
  let ι : U → E := fun z ↦ c • u + (z : E)
  let A : U → W := fun z ↦ orthoProjCLM v hv (ι z)
  let lift : W → E := fun y ↦ (y : E) + ((c - ⟪(y : E), u⟫_ℝ) / ⟪v, u⟫_ℝ) • v
  have hι_emb : IsClosedEmbedding ι := (TauCeti.isometry_smul_add_coe c).isClosedEmbedding
  have hA_cont : Continuous A :=
    (orthoProjCLM v hv).continuous.comp (continuous_const.add continuous_subtypeVal)
  have hι_range : Set.range ι = {x : E | ⟪x, u⟫_ℝ = c} := by
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq, ι]
    constructor
    · rintro ⟨z, rfl⟩
      have hzu : ⟪(z : E), u⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
      simp [inner_add_left, real_inner_smul_left, hu, hzu]
    · intro hx
      refine ⟨⟨x - c • u, ?_⟩, by simp⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, hx,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
      ring
  have hF_meas : MeasurableSet F := hF_cpt.isClosed.measurableSet
  have hF_inter : F ∩ {x : E | ⟪x, u⟫_ℝ = c} = F := Set.inter_eq_left.mpr hF_sub
  have hμF : (μHE[Module.finrank ℝ E - 1] : Measure E).restrict F =
      ((volume : Measure U).restrict (ι ⁻¹' F)).map ι := by
    have hr1 : (μHE[Module.finrank ℝ E - 1] : Measure E).restrict F =
        ((μHE[Module.finrank ℝ E - 1] : Measure E).restrict {x : E | ⟪x, u⟫_ℝ = c}).restrict F := by
      rw [Measure.restrict_restrict hF_meas, hF_inter]
    rw [hr1, TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hu c,
      Measure.restrict_map hι_emb.continuous.measurable hF_meas]
  have hLHS : ∫ x in F, g x ∂μHE[Module.finrank ℝ E - 1] =
      ∫ z in ι ⁻¹' F, g (ι z) ∂(volume : Measure U) := by
    rw [hμF, hι_emb.measurableEmbedding.integral_map]
  have hW_scale := hyperplane_proj_measure_scale hu hv huv c
  let e : U ≃ₜ W :=
    { toFun := A
      invFun := fun y ↦ ⟨lift y - c • u, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left]
        dsimp only [lift]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu]
        have hvu : ⟪v, u⟫_ℝ ≠ 0 := by rwa [real_inner_comm]
        field_simp [hvu]
        ring⟩
      left_inv := fun z ↦ by
        ext
        change lift (A z) - c • u = (z : E)
        dsimp only [lift, A, ι]
        rw [lift_orthoProjCLM_eq hu hv huv c z]
        module
      right_inv := fun y ↦ by
        change orthoProjCLM v hv (c • u + (lift y - c • u)) = y
        rw [add_sub_cancel]
        exact orthoProjCLM_add_smul v hv y _
      continuous_toFun := hA_cont
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.sub ?_ continuous_const) _
        have hcont_lift : Continuous lift := by
          dsimp only [lift]
          fun_prop
        exact hcont_lift }
  have himg_eq : orthoProjCLM v hv '' F = e '' (ι ⁻¹' F) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hxF, rfl⟩
      obtain ⟨z, rfl⟩ := hι_range.symm ▸ hF_sub hxF
      exact ⟨z, hxF, rfl⟩
    · rintro ⟨z, hzF, rfl⟩
      exact ⟨ι z, hzF, rfl⟩
  have hpre_eq : e ⁻¹' (e '' (ι ⁻¹' F)) = ι ⁻¹' F := e.preimage_image _
  have hproj_meas : MeasurableSet (orthoProjCLM v hv '' F) :=
    (hF_cpt.image (orthoProjCLM v hv).continuous).isClosed.measurableSet
  have hRHS : ∫ y in orthoProjCLM v hv '' F, g (lift y) ∂(volume : Measure W) =
      ((|⟪u, v⟫_ℝ| : ℝ) : ℂ) * ∫ z in ι ⁻¹' F, g (ι z) ∂(volume : Measure U) := by
    have hrest : (volume : Measure W).restrict (orthoProjCLM v hv '' F) =
        ENNReal.ofReal |⟪u, v⟫_ℝ| •
          (((volume : Measure U).restrict (ι ⁻¹' F)).map e) := by
      have he_eq : (e : U → W) = fun z : U ↦ orthoProjCLM v hv (c • u + (z : E)) := rfl
      rw [hW_scale, ← he_eq, Measure.restrict_smul,
        Measure.restrict_map e.continuous.measurable hproj_meas, himg_eq, hpre_eq]
    rw [hrest, integral_smul_measure, e.measurableEmbedding.integral_map]
    simp only [ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul]
    congr 1
    refine setIntegral_congr_fun (hι_emb.isCompact_preimage hF_cpt).isClosed.measurableSet ?_
    intro z _
    change g (lift (A z)) = g (ι z)
    dsimp only [lift, A, ι]
    rw [lift_orthoProjCLM_eq hu hv huv c z]
  rw [hLHS, hRHS]

end HyperplaneJacobian

/-! ### 3. Polytope Fourier Divergence Identity -/

section DivergenceTheorem

private lemma compact_convex_eq_Icc {s : Set ℝ} (hcpt : IsCompact s) (hconv : Convex ℝ s)
    (hne : s.Nonempty) : s = Icc (sInf s) (sSup s) := by
  have hsInf : sInf s ∈ s := hcpt.sInf_mem hne
  have hsSup : sSup s ∈ s := hcpt.sSup_mem hne
  refine Subset.antisymm (fun x hx ↦ ⟨csInf_le hcpt.bddBelow hx, le_csSup hcpt.bddAbove hx⟩) ?_
  exact hconv.ordConnected.out hsInf hsSup

private lemma mul_intervalIntegral_exp_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ v y : E) (a b : ℝ) :
    -(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) *
        ∫ t in a..b, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, y + t • v⟫_ℝ : ℂ)) =
      Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, y + b • v⟫_ℝ : ℂ)) -
        Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, y + a • v⟫_ℝ : ℂ)) := by
  let c₀ : ℂ := -(2 * (Real.pi : ℂ) * Complex.I) * (⟪ξ, y⟫_ℝ : ℂ)
  let c₁ : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫_ℝ : ℂ))
  let g : ℝ → ℂ := fun t ↦ Complex.exp (c₀ + c₁ * (t : ℂ))
  have hg_eq (t : ℝ) :
      Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, y + t • v⟫_ℝ : ℂ)) = g t := by
    dsimp only [g, c₀, c₁]
    congr 1
    rw [inner_add_right, real_inner_smul_right]
    push_cast
    ring
  simp_rw [hg_eq]
  rw [← intervalIntegral.integral_const_mul]
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt g (c₁ * g t) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ c₀ + c₁ * (r : ℂ)) c₁ t := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul c₁).const_add c₀
    simpa [g, mul_comm] using hlin.cexp
  have hint : IntervalIntegrable (fun t : ℝ ↦ c₁ * g t) volume a b :=
    (Continuous.mul continuous_const (by fun_prop)).intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma proper_affineSubspace_volume_eq_zero {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (A : AffineSubspace ℝ W) (hdim : Module.finrank ℝ A.direction < Module.finrank ℝ W) :
    volume (A : Set W) = 0 := by
  rcases (A : Set W).eq_empty_or_nonempty with h | hne
  · rw [h, measure_empty]
  · rw [(A.convex).addHaar_eq_zero_iff_interior_eq_empty]
    by_contra hint
    obtain ⟨p, hp⟩ := Set.ne_empty_iff_nonempty.mp hint
    have htop : affineSpan ℝ (A : Set W) = ⊤ :=
      eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top ⟨p, hp⟩).symm.le.trans
        (affineSpan_mono ℝ interior_subset))
    have hdir : A.direction = ⊤ := by
      rw [← A.affineSpan_coe, htop, AffineSubspace.direction_top]
    rw [hdir, finrank_top] at hdim
    omega

private lemma vectorSpan_eq_top_of_interior_nonempty' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} (hPint : (interior P).Nonempty) :
    vectorSpan ℝ P = ⊤ := by
  rw [← direction_affineSpan]
  have htop : affineSpan ℝ P = ⊤ :=
    eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top hPint).symm.le.trans
      (affineSpan_mono ℝ interior_subset))
  rw [htop, AffineSubspace.direction_top]

private lemma exists_null_badSet_of_facets {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    {v : E} (hv : ‖v‖ = 1) :
    ∃ B : Set (ℝ ∙ v)ᗮ, MeasurableSet B ∧ volume B = 0 ∧
      ∀ F : Set E, _root_.Convex.IsFacet P F →
        ∀ x ∈ intrinsicFrontier ℝ F, orthoProjCLM v hv x ∈ B := by
  classical
  have hcov_all (F : Set E) (hF : _root_.Convex.IsFacet P F) :
      ∃ S : Finset (AffineSubspace ℝ E),
        intrinsicFrontier ℝ F ⊆ ⋃ A ∈ S, (A : Set E) ∧
          ∀ A ∈ S, Module.finrank ℝ A.direction < Module.finrank ℝ (ℝ ∙ v)ᗮ := by
    have hFcp : _root_.Convex.IsCompactPolyhedron F :=
      _root_.Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
        ⟨hF.nonempty, hP.of_isFace hF.isFace⟩
    obtain ⟨S, hS_sub, hS_dim⟩ := hFcp.isConvexPolyhedron.exists_finite_intrinsicFrontier_cover
    have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv
    have hdimW : Module.finrank ℝ (ℝ ∙ v)ᗮ + 1 = Module.finrank ℝ E := by
      have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
      rwa [finrank_span_singleton hv_ne, add_comm] at h
    have hdimF : Module.finrank ℝ (affineSpan ℝ F).direction + 1 = Module.finrank ℝ E := by
      rw [direction_affineSpan, hF.finrank_vectorSpan,
        vectorSpan_eq_top_of_interior_nonempty' hPint, finrank_top]
    refine ⟨S, hS_sub, fun A hA ↦ ?_⟩
    have hlt := hS_dim A hA
    omega
  have hcov_imp (F : Set E) :
      ∃ S : Finset (AffineSubspace ℝ E), _root_.Convex.IsFacet P F →
        intrinsicFrontier ℝ F ⊆ ⋃ A ∈ S, (A : Set E) ∧
          ∀ A ∈ S, Module.finrank ℝ A.direction < Module.finrank ℝ (ℝ ∙ v)ᗮ := by
    by_cases hF : _root_.Convex.IsFacet P F
    · obtain ⟨S, hS_sub, hS_dim⟩ := hcov_all F hF
      exact ⟨S, fun _ ↦ ⟨hS_sub, hS_dim⟩⟩
    · exact ⟨∅, fun hF' ↦ absurd hF' hF⟩
  choose S hS using hcov_imp
  let B : Set (ℝ ∙ v)ᗮ :=
    ⋃ F ∈ _root_.Convex.facetsFinset P,
      ⋃ A ∈ S F, ((A.map (orthoProjCLM v hv).toAffineMap) : Set (ℝ ∙ v)ᗮ)
  have hB_meas : MeasurableSet B := by
    refine Finset.measurableSet_biUnion (_root_.Convex.facetsFinset P) fun F _ ↦
      Finset.measurableSet_biUnion (S F) fun A _ ↦ ?_
    let A' := A.map (orthoProjCLM v hv).toAffineMap
    rcases (A' : Set (ℝ ∙ v)ᗮ).eq_empty_or_nonempty with hempty | ⟨p, hp⟩
    · rw [hempty]; exact MeasurableSet.empty
    · have hcl : IsClosed (A' : Set (ℝ ∙ v)ᗮ) := by
        rw [show (A' : Set (ℝ ∙ v)ᗮ) = p +ᵥ (A'.direction : Set (ℝ ∙ v)ᗮ) by
          ext y
          simp only [Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe]
          constructor
          · intro hy
            exact ⟨y - p, AffineSubspace.vsub_mem_direction hy hp, by abel⟩
          · rintro ⟨w, hw, rfl⟩
            rw [add_comm, ← vadd_eq_add]
            exact AffineSubspace.vadd_mem_of_mem_direction hw hp]
        exact (Submodule.isClosed_of_finiteDimensional A'.direction).vadd p
      exact hcl.measurableSet
  have hB_null : volume B = 0 := by
    dsimp only [B]
    simp only [← Finset.mem_coe]
    rw [measure_biUnion_null_iff (_root_.Convex.facetsFinset P).countable_toSet]
    intro F hF
    rw [measure_biUnion_null_iff (S F).countable_toSet]
    intro A hA
    have hF_fac : _root_.Convex.IsFacet P F := (_root_.Convex.mem_facetsFinset_iff hP).mp hF
    have hA_dim := (hS F hF_fac).2 A hA
    refine proper_affineSubspace_volume_eq_zero _ ?_
    rw [AffineSubspace.map_direction]
    exact (Submodule.finrank_map_le _ _).trans_lt hA_dim
  refine ⟨B, hB_meas, hB_null, fun F hF x hx ↦ ?_⟩
  have hx' : x ∈ ⋃ A ∈ S F, (A : Set E) := (hS F hF).1 hx
  obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp hx'
  refine Set.mem_iUnion₂.mpr ⟨F, (_root_.Convex.mem_facetsFinset_iff hP).mpr hF,
    Set.mem_iUnion₂.mpr ⟨A, hA, ?_⟩⟩
  exact ⟨x, hxA, rfl⟩

private lemma eq_of_isFacet_subset_isFacet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P F₁ F₂ : Set E} (hP : _root_.Convex.IsPolytope P)
    (hF₁ : _root_.Convex.IsFacet P F₁) (hF₂ : _root_.Convex.IsFacet P F₂)
    (hsub : F₁ ⊆ F₂) : F₁ = F₂ := by
  by_contra hne
  have hdisj : Disjoint (intrinsicInterior ℝ F₁) (intrinsicInterior ℝ F₂) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hexp : IsExposed ℝ F₂ F₁ := by
      simpa [Set.inter_eq_left.mpr hsub] using hF₁.isFace.inter_of_subset hF₂.isFace.subset
    exact hne (hexp.eq_of_mem_intrinsicInterior (intrinsicInterior_subset hx1) hx2)
  have hlt := TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior
    (hF₁.isFace.convex hP.convex) hF₁.nonempty hsub hdisj
  have h1 := hF₁.finrank_vectorSpan
  have h2 := hF₂.finrank_vectorSpan
  omega

private lemma eventually_mem_polytope_iff_of_mem_intrinsicInterior_facet {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : _root_.Convex.IsFacet P F) {u : E} (hu_norm : ‖u‖ = 1)
    (hu_mem : u ∈ _root_.Convex.normalCone P F) {x : E} (hx : x ∈ intrinsicInterior ℝ F) :
    ∀ᶠ z in 𝓝 x, z ∈ P ↔ ⟪z, u⟫_ℝ ≤ ⟪x, u⟫_ℝ := by
  obtain ⟨u₀, c₀, hu₀_prop, hP_rep⟩ := hP.eq_iInter_facet_halfspace hPint
  let Fsub : {G : Set E // _root_.Convex.IsFacet P G} := ⟨F, hF⟩
  have hu₀_eq : u₀ Fsub = u :=
    (eq_facetUnitNormal hP hPint hF (hu₀_prop Fsub).1 (hu₀_prop Fsub).2.1).trans
      (eq_facetUnitNormal hP hPint hF hu_norm hu_mem).symm
  have hxF : x ∈ F := intrinsicInterior_subset hx
  have hc₀_eq : c₀ Fsub = ⟪x, u⟫_ℝ := by
    rw [← hu₀_eq]
    exact ((hu₀_prop Fsub).2.2.2 x hxF).symm
  have hlt_other : ∀ G : {G : Set E // _root_.Convex.IsFacet P G},
      G.val ≠ F → ⟪x, u₀ G⟫_ℝ < c₀ G := by
    intro G hGF
    have hxP : x ∈ P := hF.isFace.subset hxF
    have hle : ⟪x, u₀ G⟫_ℝ ≤ c₀ G := by
      rw [hP_rep] at hxP
      exact Set.mem_iInter.mp hxP G
    refine lt_of_le_of_ne hle fun heq ↦ hGF ?_
    have hxG : x ∈ G.val := by
      rw [(hu₀_prop G).2.2.1, _root_.Convex.mem_supportFaceSet_iff]
      refine ⟨hxP, fun y hyP ↦ ?_⟩
      rw [hP_rep] at hyP
      exact (Set.mem_iInter.mp hyP G).trans_eq heq.symm
    have hmin : F = _root_.Convex.minimalFace P x :=
      (_root_.Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hF.isFace hxP).mpr hx
    have hFG : F ⊆ G.val := hmin ▸ _root_.Convex.minimalFace_subset G.property.isFace hxG
    exact (eq_of_isFacet_subset_isFacet hP hF G.property hFG).symm
  have : Finite {G : Set E // _root_.Convex.IsFacet P G} := hP.finite_facets.to_subtype
  have hev : ∀ᶠ z in 𝓝 x, ∀ G : {G : Set E // _root_.Convex.IsFacet P G},
      G.val ≠ F → ⟪z, u₀ G⟫_ℝ < c₀ G :=
    Filter.eventually_all.mpr fun G ↦ Filter.eventually_all.mpr fun hGF ↦
      ((continuous_id.inner continuous_const).continuousAt).eventually_lt
        continuousAt_const (hlt_other G hGF)
  filter_upwards [hev] with z hz
  rw [hP_rep, Set.mem_iInter]
  constructor
  · intro h
    have hFmem := h Fsub
    rwa [hu₀_eq, hc₀_eq] at hFmem
  · intro hzu G
    by_cases hGF : G.val = F
    · have hGsub : G = Fsub := Subtype.ext hGF
      rw [hGsub, hu₀_eq, hc₀_eq]
      exact hzu
    · exact (hz G hGF).le

private lemma slice_isCompact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} (hP_cpt : IsCompact P) {v : E} (hv : ‖v‖ = 1) (y : (ℝ ∙ v)ᗮ) :
    IsCompact {t : ℝ | (y : E) + t • v ∈ P} := by
  obtain ⟨R, hR⟩ := hP_cpt.isBounded.subset_closedBall (0 : E)
  have hsub : {t : ℝ | (y : E) + t • v ∈ P} ⊆ closedBall (0 : ℝ) (R + ‖(y : E)‖) := by
    intro t ht
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have htR : ‖(y : E) + t • v‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR ht
    have hnorm : |t| = ‖t • v‖ := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
    calc |t| = ‖((y : E) + t • v) - (y : E)‖ := by rw [hnorm, add_sub_cancel_left]
      _ ≤ ‖(y : E) + t • v‖ + ‖(y : E)‖ := norm_sub_le _ _
      _ ≤ R + ‖(y : E)‖ := add_le_add htR le_rfl
  have hcl : IsClosed {t : ℝ | (y : E) + t • v ∈ P} :=
    hP_cpt.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  exact (isCompact_closedBall (0 : ℝ) (R + ‖(y : E)‖)).of_isClosed_subset hcl hsub

private lemma slice_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP_conv : Convex ℝ P) (v y : E) :
    Convex ℝ {t : ℝ | y + t • v ∈ P} := by
  let f : ℝ →ᵃ[ℝ] E := AffineMap.lineMap y (y + v)
  have hf_eq (t : ℝ) : f t = y + t • v := by
    simp only [f, AffineMap.lineMap_apply_module, smul_add]
    module
  have hpre : {t : ℝ | y + t • v ∈ P} = f ⁻¹' P := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hf_eq]
  rw [hpre]
  exact hP_conv.affine_preimage f

private lemma notMem_interior_of_sSup_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E} (hP_cpt : IsCompact P) {v : E} (hv : ‖v‖ = 1)
    (y : (ℝ ∙ v)ᗮ) :
    (y : E) + sSup {t : ℝ | (y : E) + t • v ∈ P} • v ∉ interior P := by
  intro hint
  let S : Set ℝ := {t : ℝ | (y : E) + t • v ∈ P}
  have hS_cpt : IsCompact S := slice_isCompact hP_cpt hv y
  have hcont : ContinuousAt (fun t : ℝ ↦ (y : E) + t • v) (sSup S) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hnhds : S ∈ 𝓝 (sSup S) := hcont.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hint)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hmem : sSup S + r / 2 ∈ S := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hle : sSup S + r / 2 ≤ sSup S := le_csSup hS_cpt.bddAbove hmem
  linarith

private lemma notMem_interior_of_sInf_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E} (hP_cpt : IsCompact P) {v : E} (hv : ‖v‖ = 1)
    (y : (ℝ ∙ v)ᗮ) :
    (y : E) + sInf {t : ℝ | (y : E) + t • v ∈ P} • v ∉ interior P := by
  intro hint
  let S : Set ℝ := {t : ℝ | (y : E) + t • v ∈ P}
  have hS_cpt : IsCompact S := slice_isCompact hP_cpt hv y
  have hcont : ContinuousAt (fun t : ℝ ↦ (y : E) + t • v) (sInf S) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hnhds : S ∈ 𝓝 (sInf S) := hcont.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hint)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hmem : sInf S - r / 2 ∈ S := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hle : sInf S ≤ sInf S - r / 2 := csInf_le hS_cpt.bddBelow hmem
  linarith

private lemma mem_interior_of_mem_intrinsicInterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} (hPint : (interior P).Nonempty)
    {x : E} (hx : x ∈ intrinsicInterior ℝ P) : x ∈ interior P := by
  have htop : affineSpan ℝ P = ⊤ :=
    eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top hPint).symm.le.trans
      (affineSpan_mono ℝ interior_subset))
  obtain ⟨z, hz, rfl⟩ := mem_intrinsicInterior.mp hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun w hw ↦ ?_⟩)
  have hwA : w ∈ affineSpan ℝ P := by rw [htop]; trivial
  exact hball (a := ⟨w, hwA⟩) (by simpa [Subtype.dist_eq] using hw)

private noncomputable def facetPlaneConst {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P F : Set E} (hF : _root_.Convex.IsFacet P F) (u : E) : ℝ :=
  ⟪hF.nonempty.some, u⟫_ℝ

private lemma subset_hyperplane_of_mem_normalCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P F : Set E} (hF : _root_.Convex.IsFacet P F)
    {u : E} (hu : u ∈ _root_.Convex.normalCone P F) :
    F ⊆ {x : E | ⟪x, u⟫_ℝ = facetPlaneConst hF u} := by
  intro x hx
  have hx₀ := hF.nonempty.some_mem
  have hsub := _root_.Convex.mem_normalCone_iff.mp hu
  have h1 := (_root_.Convex.mem_supportFaceSet_iff.mp (hsub hx)).2 _ (hF.isFace.subset hx₀)
  have h2 := (_root_.Convex.mem_supportFaceSet_iff.mp (hsub hx₀)).2 _ (hF.isFace.subset hx)
  exact le_antisymm h2 h1

private lemma isCompact_isFacet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P F : Set E} (hP : _root_.Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : _root_.Convex.IsFacet P F) : IsCompact F := by
  rw [facetUnitNormal_supportFaceSet hP hPint hF]
  exact _root_.Convex.isCompact_supportFaceSet hP.isCompact _

private lemma exists_facet_mem_intrinsicInterior_of_notMem_interior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    {v : E} (hv : ‖v‖ = 1) {B : Set (ℝ ∙ v)ᗮ}
    (hB : ∀ F : Set E, _root_.Convex.IsFacet P F →
      ∀ x ∈ intrinsicFrontier ℝ F, orthoProjCLM v hv x ∈ B)
    {x : E} (hxP : x ∈ P) (hx_nint : x ∉ interior P) (hxB : orthoProjCLM v hv x ∉ B) :
    ∃ F : Set E, _root_.Convex.IsFacet P F ∧ x ∈ intrinsicInterior ℝ F := by
  have hmin_face : _root_.Convex.IsFace P (_root_.Convex.minimalFace P x) :=
    _root_.Convex.isFace_minimalFace hP hxP
  have hmin_ne : _root_.Convex.minimalFace P x ≠ P := by
    intro heq
    have hx_ii : x ∈ intrinsicInterior ℝ P :=
      heq ▸ _root_.Convex.mem_intrinsicInterior_minimalFace hP hxP
    exact hx_nint (mem_interior_of_mem_intrinsicInterior hPint hx_ii)
  obtain ⟨F, hF, hmin_sub⟩ := _root_.Convex.exists_isFacet_superset hP hmin_face
    (_root_.Convex.minimalFace_nonempty P x) hmin_ne
  refine ⟨F, hF, ?_⟩
  have hxF : x ∈ F := hmin_sub (_root_.Convex.mem_minimalFace P x)
  have hF_cl : IsClosed F := (isCompact_isFacet hP hPint hF).isClosed
  have hF_ic : intrinsicClosure ℝ F = F :=
    (hF_cl.preimage continuous_subtypeVal).intrinsicClosure
  have hx_ic : x ∈ intrinsicClosure ℝ F := hF_ic.symm ▸ hxF
  rw [← intrinsicClosure_sdiff_intrinsicFrontier F]
  exact ⟨hx_ic, fun hfr ↦ hxB (hB F hF x hfr)⟩

private lemma mem_intrinsicInterior_facet_of_proj_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : _root_.Convex.IsFacet P F) {v : E} (hv : ‖v‖ = 1) {B : Set (ℝ ∙ v)ᗮ}
    (hB : ∀ G : Set E, _root_.Convex.IsFacet P G →
      ∀ x ∈ intrinsicFrontier ℝ G, orthoProjCLM v hv x ∈ B)
    {x : E} (hxF : x ∈ F) (hyB : orthoProjCLM v hv x ∉ B) :
    x ∈ intrinsicInterior ℝ F := by
  have hF_cl : IsClosed F := (isCompact_isFacet hP hPint hF).isClosed
  have hF_ic : intrinsicClosure ℝ F = F :=
    (hF_cl.preimage continuous_subtypeVal).intrinsicClosure
  rw [← intrinsicClosure_sdiff_intrinsicFrontier F, hF_ic]
  exact ⟨hxF, fun hfr ↦ hyB (hB F hF x hfr)⟩

private lemma inner_pos_of_sSup_mem_facet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : _root_.Convex.IsFacet P F) {v : E} (hv : ‖v‖ = 1)
    (y : (ℝ ∙ v)ᗮ)
    (hx : (y : E) + sSup {t : ℝ | (y : E) + t • v ∈ P} • v ∈ intrinsicInterior ℝ F) :
    0 < ⟪facetUnitNormal hP hPint hF, v⟫_ℝ := by
  let S : Set ℝ := {t : ℝ | (y : E) + t • v ∈ P}
  let b := sSup S
  let u := facetUnitNormal hP hPint hF
  have hS_cpt : IsCompact S := slice_isCompact hP.isCompact hv y
  have hev := eventually_mem_polytope_iff_of_mem_intrinsicInterior_facet hP hPint hF
    (facetUnitNormal_norm hP hPint hF) (facetUnitNormal_mem_normalCone hP hPint hF) hx
  have hcont : ContinuousAt (fun t : ℝ ↦ (y : E) + t • v) b :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually hev)
  have hnot : (y : E) + (b + r / 2) • v ∉ P := by
    intro hmem
    have hle : b + r / 2 ≤ b := le_csSup hS_cpt.bddAbove hmem
    linarith
  have hiff := hball (a := b + r / 2) (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    exact half_lt_self hr)
  have hgt : ⟪(y : E) + b • v, u⟫_ℝ < ⟪(y : E) + (b + r / 2) • v, u⟫_ℝ := by
    by_contra hle
    exact hnot (hiff.mpr (not_lt.mp hle))
  have hdiff : ⟪(y : E) + (b + r / 2) • v, u⟫_ℝ - ⟪(y : E) + b • v, u⟫_ℝ =
      (r / 2) * ⟪u, v⟫_ℝ := by
    simp only [inner_add_left, real_inner_smul_left, real_inner_comm v u]
    ring
  have hpos : 0 < (r / 2) * ⟪u, v⟫_ℝ := by linarith
  exact (mul_pos_iff_of_pos_left (half_pos hr)).mp hpos

private lemma inner_neg_of_sInf_mem_facet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : _root_.Convex.IsFacet P F) {v : E} (hv : ‖v‖ = 1)
    (y : (ℝ ∙ v)ᗮ)
    (hx : (y : E) + sInf {t : ℝ | (y : E) + t • v ∈ P} • v ∈ intrinsicInterior ℝ F) :
    ⟪facetUnitNormal hP hPint hF, v⟫_ℝ < 0 := by
  let S : Set ℝ := {t : ℝ | (y : E) + t • v ∈ P}
  let a := sInf S
  let u := facetUnitNormal hP hPint hF
  have hS_cpt : IsCompact S := slice_isCompact hP.isCompact hv y
  have hev := eventually_mem_polytope_iff_of_mem_intrinsicInterior_facet hP hPint hF
    (facetUnitNormal_norm hP hPint hF) (facetUnitNormal_mem_normalCone hP hPint hF) hx
  have hcont : ContinuousAt (fun t : ℝ ↦ (y : E) + t • v) a :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually hev)
  have hnot : (y : E) + (a - r / 2) • v ∉ P := by
    intro hmem
    have hle : a ≤ a - r / 2 := csInf_le hS_cpt.bddBelow hmem
    linarith
  have hiff := hball (a := a - r / 2) (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr)
  have hgt : ⟪(y : E) + a • v, u⟫_ℝ < ⟪(y : E) + (a - r / 2) • v, u⟫_ℝ := by
    by_contra hle
    exact hnot (hiff.mpr (not_lt.mp hle))
  have hdiff : ⟪(y : E) + (a - r / 2) • v, u⟫_ℝ - ⟪(y : E) + a • v, u⟫_ℝ =
      -(r / 2) * ⟪u, v⟫_ℝ := by
    simp only [inner_add_left, real_inner_smul_left, real_inner_comm v u]
    ring
  have hpos : 0 < -(r / 2) * ⟪u, v⟫_ℝ := by linarith
  nlinarith

private lemma eq_sSup_of_mem_intrinsicInterior_facet_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : _root_.Convex.IsFacet P F) {v : E} (hv : ‖v‖ = 1)
    (huv : 0 < ⟪facetUnitNormal hP hPint hF, v⟫_ℝ)
    (y : (ℝ ∙ v)ᗮ) {t₀ : ℝ}
    (hx : (y : E) + t₀ • v ∈ intrinsicInterior ℝ F) :
    t₀ = sSup {t : ℝ | (y : E) + t • v ∈ P} := by
  let S : Set ℝ := {t : ℝ | (y : E) + t • v ∈ P}
  have hS_cpt : IsCompact S := slice_isCompact hP.isCompact hv y
  have hS_conv : Convex ℝ S := slice_convex hP.convex v (y : E)
  have ht₀ : t₀ ∈ S := hF.isFace.subset (intrinsicInterior_subset hx)
  have hS_eq : S = Icc (sInf S) (sSup S) := compact_convex_eq_Icc hS_cpt hS_conv ⟨t₀, ht₀⟩
  have hle : t₀ ≤ sSup S := le_csSup hS_cpt.bddAbove ht₀
  refine le_antisymm hle ?_
  by_contra hlt
  have hlt' : t₀ < sSup S := not_le.mp hlt
  have hev := eventually_mem_polytope_iff_of_mem_intrinsicInterior_facet hP hPint hF
    (facetUnitNormal_norm hP hPint hF) (facetUnitNormal_mem_normalCone hP hPint hF) hx
  have hcont : ContinuousAt (fun t : ℝ ↦ (y : E) + t • v) t₀ :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually hev)
  let ε := min (r / 2) ((sSup S - t₀) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hr) (half_pos (sub_pos.mpr hlt'))
  have hε_lt_r : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hmem_Icc : t₀ + ε ∈ S := by
    rw [hS_eq]
    have ha : sInf S ≤ t₀ := csInf_le hS_cpt.bddBelow ht₀
    have hb : t₀ + ε ≤ sSup S := by
      have : ε ≤ (sSup S - t₀) / 2 := min_le_right _ _
      linarith
    exact ⟨by linarith, hb⟩
  have hiff := hball (a := t₀ + ε) (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
    exact hε_lt_r)
  have hle_inner := hiff.mp hmem_Icc
  have hdiff : ⟪(y : E) + (t₀ + ε) • v, facetUnitNormal hP hPint hF⟫_ℝ -
      ⟪(y : E) + t₀ • v, facetUnitNormal hP hPint hF⟫_ℝ =
      ε * ⟪facetUnitNormal hP hPint hF, v⟫_ℝ := by
    simp only [inner_add_left, real_inner_smul_left, real_inner_comm v]
    ring
  have hpos : 0 < ε * ⟪facetUnitNormal hP hPint hF, v⟫_ℝ := mul_pos hε_pos huv
  linarith

private lemma eq_sInf_of_mem_intrinsicInterior_facet_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : _root_.Convex.IsFacet P F) {v : E} (hv : ‖v‖ = 1)
    (huv : ⟪facetUnitNormal hP hPint hF, v⟫_ℝ < 0)
    (y : (ℝ ∙ v)ᗮ) {t₀ : ℝ}
    (hx : (y : E) + t₀ • v ∈ intrinsicInterior ℝ F) :
    t₀ = sInf {t : ℝ | (y : E) + t • v ∈ P} := by
  let S : Set ℝ := {t : ℝ | (y : E) + t • v ∈ P}
  have hS_cpt : IsCompact S := slice_isCompact hP.isCompact hv y
  have hS_conv : Convex ℝ S := slice_convex hP.convex v (y : E)
  have ht₀ : t₀ ∈ S := hF.isFace.subset (intrinsicInterior_subset hx)
  have hS_eq : S = Icc (sInf S) (sSup S) := compact_convex_eq_Icc hS_cpt hS_conv ⟨t₀, ht₀⟩
  have hge : sInf S ≤ t₀ := csInf_le hS_cpt.bddBelow ht₀
  refine le_antisymm ?_ hge
  by_contra hlt
  have hlt' : sInf S < t₀ := not_le.mp hlt
  have hev := eventually_mem_polytope_iff_of_mem_intrinsicInterior_facet hP hPint hF
    (facetUnitNormal_norm hP hPint hF) (facetUnitNormal_mem_normalCone hP hPint hF) hx
  have hcont : ContinuousAt (fun t : ℝ ↦ (y : E) + t • v) t₀ :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually hev)
  let ε := min (r / 2) ((t₀ - sInf S) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hr) (half_pos (sub_pos.mpr hlt'))
  have hε_lt_r : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hmem_Icc : t₀ - ε ∈ S := by
    rw [hS_eq]
    have hb : t₀ ≤ sSup S := le_csSup hS_cpt.bddAbove ht₀
    have ha : sInf S ≤ t₀ - ε := by
      have : ε ≤ (t₀ - sInf S) / 2 := min_le_right _ _
      linarith
    exact ⟨ha, by linarith⟩
  have hiff := hball (a := t₀ - ε) (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]
    exact hε_lt_r)
  have hle_inner := hiff.mp hmem_Icc
  have hdiff : ⟪(y : E) + (t₀ - ε) • v, facetUnitNormal hP hPint hF⟫_ℝ -
      ⟪(y : E) + t₀ • v, facetUnitNormal hP hPint hF⟫_ℝ =
      -ε * ⟪facetUnitNormal hP hPint hF, v⟫_ℝ := by
    simp only [inner_add_left, real_inner_smul_left, real_inner_comm v]
    ring
  have hpos : 0 < -ε * ⟪facetUnitNormal hP hPint hF, v⟫_ℝ := by nlinarith
  linarith

private lemma polytope_fourier_divergence_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (ξ : E) {v : E} (hv : ‖v‖ = 1) :
    -(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) *
        ∫ x in P, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
          ∂μHE[Module.finrank ℝ E] =
      ∑ F ∈ (_root_.Convex.facetsFinset P).attach,
        (⟪facetUnitNormal hP hPint
            ((_root_.Convex.mem_facetsFinset_iff hP).mp F.property), v⟫_ℝ : ℂ) *
          ∫ x in F.val, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
            ∂μHE[Module.finrank ℝ E - 1] := by
  classical
  let W := (ℝ ∙ v)ᗮ
  let g : E → ℂ := fun x ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  let Φ := TauCeti.orthogonalLineEquiv v hv
  have hΦ_mp : MeasurePreserving Φ (volume.prod volume) volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv v hv
  have hint_P : Integrable (P.indicator g) (volume : Measure E) :=
    (hg_cont.continuousOn.integrableOn_compact hP.isCompact).integrable_indicator
      hP.isCompact.isClosed.measurableSet
  have hint_prod : Integrable (fun p : W × ℝ ↦ P.indicator g (Φ p)) (volume.prod volume) :=
    hΦ_mp.integrable_comp_of_integrable hint_P
  have hΦ_me : MeasurableEmbedding Φ := Φ.toHomeomorph.measurableEmbedding
  have hLHS_fubini :
      ∫ x in P, g x ∂μHE[Module.finrank ℝ E] =
        ∫ y : W, (∫ t in {t : ℝ | (y : E) + t • v ∈ P}, g ((y : E) + t • v))
          ∂(volume : Measure W) := by
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
      ← integral_indicator hP.isCompact.isClosed.measurableSet, ← hΦ_mp.integral_comp hΦ_me,
      MeasureTheory.integral_prod _ hint_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hslice_meas : MeasurableSet {t : ℝ | (y : E) + t • v ∈ P} :=
      (slice_isCompact hP.isCompact hv y).isClosed.measurableSet
    dsimp only
    rw [← integral_indicator hslice_meas]
    congr 1
    ext t
    dsimp only [Φ]
    rw [TauCeti.orthogonalLineEquiv_apply]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hLHS_mul :
      -(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) *
          ∫ x in P, g x ∂μHE[Module.finrank ℝ E] =
        ∫ y : W, -(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) *
          (∫ t in {t : ℝ | (y : E) + t • v ∈ P}, g ((y : E) + t • v)) ∂(volume : Measure W) := by
    rw [hLHS_fubini, ← integral_const_mul]
  let uOf (F : {G : Set E // G ∈ _root_.Convex.facetsFinset P}) : E :=
    facetUnitNormal hP hPint ((_root_.Convex.mem_facetsFinset_iff hP).mp F.property)
  let cOf (F : {G : Set E // G ∈ _root_.Convex.facetsFinset P}) : ℝ :=
    facetPlaneConst ((_root_.Convex.mem_facetsFinset_iff hP).mp F.property) (uOf F)
  let liftOf (F : {G : Set E // G ∈ _root_.Convex.facetsFinset P}) (y : W) : E :=
    (y : E) + ((cOf F - ⟪(y : E), uOf F⟫_ℝ) / ⟪v, uOf F⟫_ℝ) • v
  let posTerm (F : {G : Set E // G ∈ _root_.Convex.facetsFinset P}) (y : W) : ℂ :=
    if 0 < ⟪uOf F, v⟫_ℝ then (orthoProjCLM v hv '' F.val).indicator (fun y ↦ g
        (liftOf F y)) y else 0
  let negTerm (F : {G : Set E // G ∈ _root_.Convex.facetsFinset P}) (y : W) : ℂ :=
    if ⟪uOf F, v⟫_ℝ < 0 then (orthoProjCLM v hv '' F.val).indicator (fun y ↦ g
        (liftOf F y)) y else 0
  have hterm_int (F : {G : Set E // G ∈ _root_.Convex.facetsFinset P}) :
      Integrable (fun y : W ↦ posTerm F y - negTerm F y) (volume : Measure W) := by
    have hF_fac : _root_.Convex.IsFacet P F.val :=
        (_root_.Convex.mem_facetsFinset_iff hP).mp F.property
    have hF_cpt : IsCompact F.val := isCompact_isFacet hP hPint hF_fac
    have himg_cpt : IsCompact (orthoProjCLM v hv '' F.val) :=
      hF_cpt.image (orthoProjCLM v hv).continuous
    have hcont_lift : Continuous (fun y : W ↦ g (liftOf F y)) := by
      dsimp only [liftOf]
      exact hg_cont.comp (continuous_subtypeVal.add
        ((Continuous.div_const
          (continuous_const.sub (continuous_subtypeVal.inner continuous_const)) _).smul
          continuous_const))
    have hind_int : Integrable ((orthoProjCLM v hv '' F.val).indicator (fun y ↦ g (liftOf F y)))
        (volume : Measure W) :=
      (hcont_lift.continuousOn.integrableOn_compact himg_cpt).integrable_indicator
        himg_cpt.isClosed.measurableSet
    have hp_int : Integrable (posTerm F) (volume : Measure W) := by
      dsimp only [posTerm]
      split_ifs
      · exact hind_int
      · exact integrable_zero W ℂ volume
    have hn_int : Integrable (negTerm F) (volume : Measure W) := by
      dsimp only [negTerm]
      split_ifs
      · exact hind_int
      · exact integrable_zero W ℂ volume
    exact hp_int.sub hn_int
  have hRHS_eq_int :
      ∑ F ∈ (_root_.Convex.facetsFinset P).attach,
          (⟪uOf F, v⟫_ℝ : ℂ) * ∫ x in F.val, g x ∂μHE[Module.finrank ℝ E - 1] =
        ∫ y : W, ∑ F ∈ (_root_.Convex.facetsFinset P).attach, (posTerm F y - negTerm F y)
          ∂(volume : Measure W) := by
    rw [MeasureTheory.integral_finsetSum _ (fun F _ ↦ hterm_int F)]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    have hF_fac : _root_.Convex.IsFacet P F.val :=
        (_root_.Convex.mem_facetsFinset_iff hP).mp F.property
    have hF_cpt : IsCompact F.val := isCompact_isFacet hP hPint hF_fac
    have hu_norm : ‖uOf F‖ = 1 := facetUnitNormal_norm hP hPint hF_fac
    have hu_mem : uOf F ∈ _root_.Convex.normalCone P F.val :=
      facetUnitNormal_mem_normalCone hP hPint hF_fac
    have hF_sub : F.val ⊆ {x : E | ⟪x, uOf F⟫_ℝ = cOf F} :=
      subset_hyperplane_of_mem_normalCone hF_fac hu_mem
    rcases lt_trichotomy ⟪uOf F, v⟫_ℝ 0 with hneg | hzero | hpos
    · have hp0 : posTerm F = 0 :=
        funext fun y ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hneg)
      have hn1 : negTerm F = (orthoProjCLM v hv '' F.val).indicator (fun y ↦ g (liftOf F y)) :=
        funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ absurd hneg h
      have hsub_eq : (fun y ↦ posTerm F y - negTerm F y) =
          fun y ↦ -((orthoProjCLM v hv '' F.val).indicator (fun y ↦ g (liftOf F y)) y) :=
        funext fun y ↦ by simp [hp0, hn1]
      rw [hsub_eq, integral_neg,
        integral_indicator (hF_cpt.image (orthoProjCLM v hv).continuous).isClosed.measurableSet,
        ← facet_proj_integral_eq hu_norm hv hneg.ne (cOf F) hF_cpt hF_sub g,
        abs_of_neg hneg]
      push_cast
      ring
    · have hp0 : posTerm F = 0 :=
        funext fun y ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)
      have hn0 : negTerm F = 0 :=
        funext fun y ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)
      have hsub_eq : (fun y ↦ posTerm F y - negTerm F y) = fun _ ↦ 0 :=
        funext fun y ↦ by simp [hp0, hn0]
      rw [hsub_eq, integral_zero, hzero]
      simp
    · have hp1 : posTerm F = (orthoProjCLM v hv '' F.val).indicator (fun y ↦ g (liftOf F y)) :=
        funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ absurd hpos h
      have hn0 : negTerm F = 0 :=
        funext fun y ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hpos)
      have hsub_eq : (fun y ↦ posTerm F y - negTerm F y) =
          fun y ↦ (orthoProjCLM v hv '' F.val).indicator (fun y ↦ g (liftOf F y)) y :=
        funext fun y ↦ by simp [hp1, hn0]
      rw [hsub_eq,
        integral_indicator (hF_cpt.image (orthoProjCLM v hv).continuous).isClosed.measurableSet,
        ← facet_proj_integral_eq hu_norm hv hpos.ne' (cOf F) hF_cpt hF_sub g,
        abs_of_pos hpos]
  rw [hLHS_mul, hRHS_eq_int]
  obtain ⟨B, hB_meas, hB_null, hB_prop⟩ := exists_null_badSet_of_facets hP hPint hv
  refine integral_congr_ae ?_
  have hae : ∀ᵐ y ∂(volume : Measure W), y ∉ B := by
    rw [ae_iff]
    simpa [not_not] using hB_null
  filter_upwards [hae] with y hyB
  have h_lift_eq (F : {G : Set E // G ∈ _root_.Convex.facetsFinset P}) (huv : ⟪uOf F, v⟫_ℝ ≠ 0)
      {x : E} (hxF : x ∈ F.val) (hx_proj : orthoProjCLM v hv x = y) :
      liftOf F y = x := by
    have hF_fac : _root_.Convex.IsFacet P F.val :=
        (_root_.Convex.mem_facetsFinset_iff hP).mp F.property
    have hu_mem : uOf F ∈ _root_.Convex.normalCone P F.val :=
      facetUnitNormal_mem_normalCone hP hPint hF_fac
    have hx_plane : ⟪x, uOf F⟫_ℝ = cOf F :=
      subset_hyperplane_of_mem_normalCone hF_fac hu_mem hxF
    have hx_decomp : x = (y : E) + ⟪v, x⟫_ℝ • v := by
      calc x = (x - ⟪v, x⟫_ℝ • v) + ⟪v, x⟫_ℝ • v := (sub_add_cancel _ _).symm
        _ = (orthoProjCLM v hv x : E) + ⟪v, x⟫_ℝ • v := by rw [orthoProjCLM_apply]
        _ = (y : E) + ⟪v, x⟫_ℝ • v := by rw [hx_proj]
    have hcoeff : (cOf F - ⟪(y : E), uOf F⟫_ℝ) / ⟪v, uOf F⟫_ℝ = ⟪v, x⟫_ℝ := by
      have hc : cOf F = ⟪(y : E), uOf F⟫_ℝ + ⟪v, x⟫_ℝ * ⟪v, uOf F⟫_ℝ := by
        calc cOf F = ⟪x, uOf F⟫_ℝ := hx_plane.symm
          _ = ⟪(y : E) + ⟪v, x⟫_ℝ • v, uOf F⟫_ℝ := by rw [← hx_decomp]
          _ = ⟪(y : E), uOf F⟫_ℝ + ⟪v, x⟫_ℝ * ⟪v, uOf F⟫_ℝ := by
            rw [inner_add_left, real_inner_smul_left]
      have hvu : ⟪v, uOf F⟫_ℝ ≠ 0 := by rwa [real_inner_comm]
      rw [hc]
      field_simp [hvu]
      ring
    dsimp only [liftOf]
    rw [hcoeff, ← hx_decomp]
  let S : Set ℝ := {t : ℝ | (y : E) + t • v ∈ P}
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · have hS_int : -(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) *
        ∫ t in S, g ((y : E) + t • v) = 0 := by
      rw [hS_empty, setIntegral_empty, mul_zero]
    have hsum_zero :
        ∑ F ∈ (_root_.Convex.facetsFinset P).attach, (posTerm F y - negTerm F y) = 0 := by
      refine Finset.sum_eq_zero fun F _ ↦ ?_
      have hy_not_img : y ∉ orthoProjCLM v hv '' F.val := by
        rintro ⟨x, hxF, hx_proj⟩
        have hF_fac : _root_.Convex.IsFacet P F.val :=
            (_root_.Convex.mem_facetsFinset_iff hP).mp F.property
        have hx_decomp : x = (y : E) + ⟪v, x⟫_ℝ • v := by
          calc x = (x - ⟪v, x⟫_ℝ • v) + ⟪v, x⟫_ℝ • v := (sub_add_cancel _ _).symm
            _ = (orthoProjCLM v hv x : E) + ⟪v, x⟫_ℝ • v := by rw [orthoProjCLM_apply]
            _ = (y : E) + ⟪v, x⟫_ℝ • v := by rw [hx_proj]
        have htS : ⟪v, x⟫_ℝ ∈ S := by
          change (y : E) + ⟪v, x⟫_ℝ • v ∈ P
          rw [← hx_decomp]
          exact hF_fac.isFace.subset hxF
        rw [hS_empty] at htS
        exact htS
      dsimp only [posTerm, negTerm]
      simp [Set.indicator_of_notMem hy_not_img]
    exact hS_int.trans hsum_zero.symm
  · have hS_cpt : IsCompact S := slice_isCompact hP.isCompact hv y
    have hS_conv : Convex ℝ S := slice_convex hP.convex v (y : E)
    have hS_eq : S = Icc (sInf S) (sSup S) := compact_convex_eq_Icc hS_cpt hS_conv hS_ne
    have hab : sInf S ≤ sSup S := csInf_le_csSup hS_ne hS_cpt.bddBelow hS_cpt.bddAbove
    have hLHS_y :
        -(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) *
            ∫ t in S, g ((y : E) + t • v) =
          g ((y : E) + sSup S • v) - g ((y : E) + sInf S • v) := by
      calc -(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) *
              ∫ t in S, g ((y : E) + t • v)
          = -(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) *
              ∫ t in sInf S..sSup S, g ((y : E) + t • v) := by
            congr 1
            conv_lhs => rw [hS_eq, integral_Icc_eq_integral_Ioc]
            rw [intervalIntegral.integral_of_le hab]
        _ = g ((y : E) + sSup S • v) - g ((y : E) + sInf S • v) :=
            mul_intervalIntegral_exp_inner_eq ξ v (y : E) (sInf S) (sSup S)
    let xb := (y : E) + sSup S • v
    let xa := (y : E) + sInf S • v
    have hxb_P : xb ∈ P := hS_cpt.sSup_mem hS_ne
    have hxa_P : xa ∈ P := hS_cpt.sInf_mem hS_ne
    have hxb_proj : orthoProjCLM v hv xb = y := orthoProjCLM_add_smul v hv y _
    have hxa_proj : orthoProjCLM v hv xa = y := orthoProjCLM_add_smul v hv y _
    obtain ⟨Fb, hFb_fac, hxb_ii⟩ := exists_facet_mem_intrinsicInterior_of_notMem_interior
      hP hPint hv hB_prop hxb_P (notMem_interior_of_sSup_line hP.isCompact hv y)
      (hxb_proj ▸ hyB)
    obtain ⟨Fa, hFa_fac, hxa_ii⟩ := exists_facet_mem_intrinsicInterior_of_notMem_interior
      hP hPint hv hB_prop hxa_P (notMem_interior_of_sInf_line hP.isCompact hv y)
      (hxa_proj ▸ hyB)
    let FbSub : {G : Set E // G ∈ _root_.Convex.facetsFinset P} :=
      ⟨Fb, (_root_.Convex.mem_facetsFinset_iff hP).mpr hFb_fac⟩
    let FaSub : {G : Set E // G ∈ _root_.Convex.facetsFinset P} :=
      ⟨Fa, (_root_.Convex.mem_facetsFinset_iff hP).mpr hFa_fac⟩
    have hFb_pos : 0 < ⟪uOf FbSub, v⟫_ℝ :=
      inner_pos_of_sSup_mem_facet hP hPint hFb_fac hv y hxb_ii
    have hFa_neg : ⟪uOf FaSub, v⟫_ℝ < 0 :=
      inner_neg_of_sInf_mem_facet hP hPint hFa_fac hv y hxa_ii
    have hpos_sum : ∑ F ∈ (_root_.Convex.facetsFinset P).attach, posTerm F y = g xb := by
      rw [Finset.sum_eq_single FbSub]
      · have hy_img : y ∈ orthoProjCLM v hv '' FbSub.val :=
          ⟨xb, intrinsicInterior_subset hxb_ii, hxb_proj⟩
        dsimp only [posTerm]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hFb_pos h), Set.indicator_of_mem hy_img,
          h_lift_eq FbSub hFb_pos.ne' (intrinsicInterior_subset hxb_ii) hxb_proj]
      · intro F _ hF_ne
        dsimp only [posTerm]
        split_ifs with huv_pos
        · refine Set.indicator_of_notMem ?_ _
          rintro ⟨x, hxF, hx_proj⟩
          apply hF_ne
          have hF_fac : _root_.Convex.IsFacet P F.val :=
            (_root_.Convex.mem_facetsFinset_iff hP).mp F.property
          have hx_ii : x ∈ intrinsicInterior ℝ F.val :=
            mem_intrinsicInterior_facet_of_proj_eq hP hPint hF_fac hv hB_prop hxF
              (hx_proj.symm ▸ hyB)
          have hx_decomp : x = (y : E) + ⟪v, x⟫_ℝ • v := by
            calc x = (x - ⟪v, x⟫_ℝ • v) + ⟪v, x⟫_ℝ • v := (sub_add_cancel _ _).symm
              _ = (orthoProjCLM v hv x : E) + ⟪v, x⟫_ℝ • v := by rw [orthoProjCLM_apply]
              _ = (y : E) + ⟪v, x⟫_ℝ • v := by rw [hx_proj]
          have ht_eq : ⟪v, x⟫_ℝ = sSup S :=
            eq_sSup_of_mem_intrinsicInterior_facet_pos hP hPint hF_fac hv huv_pos y
              (hx_decomp ▸ hx_ii)
          have hx_eq_xb : x = xb := by rw [hx_decomp, ht_eq]
          have hmin1 : F.val = _root_.Convex.minimalFace P x :=
            (_root_.Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hF_fac.isFace
              (hF_fac.isFace.subset hxF)).mpr hx_ii
          have hmin2 : FbSub.val = _root_.Convex.minimalFace P xb :=
            (_root_.Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hFb_fac.isFace hxb_P).mpr
              hxb_ii
          exact Subtype.ext (hmin1.trans (hx_eq_xb ▸ hmin2.symm))
        · rfl
      · intro hmem
        exact absurd (Finset.mem_attach _ FbSub) hmem
    have hneg_sum : ∑ F ∈ (_root_.Convex.facetsFinset P).attach, negTerm F y = g xa := by
      rw [Finset.sum_eq_single FaSub]
      · have hy_img : y ∈ orthoProjCLM v hv '' FaSub.val :=
          ⟨xa, intrinsicInterior_subset hxa_ii, hxa_proj⟩
        dsimp only [negTerm]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hFa_neg h), Set.indicator_of_mem hy_img,
          h_lift_eq FaSub hFa_neg.ne (intrinsicInterior_subset hxa_ii) hxa_proj]
      · intro F _ hF_ne
        dsimp only [negTerm]
        split_ifs with huv_neg
        · refine Set.indicator_of_notMem ?_ _
          rintro ⟨x, hxF, hx_proj⟩
          apply hF_ne
          have hF_fac : _root_.Convex.IsFacet P F.val :=
            (_root_.Convex.mem_facetsFinset_iff hP).mp F.property
          have hx_ii : x ∈ intrinsicInterior ℝ F.val :=
            mem_intrinsicInterior_facet_of_proj_eq hP hPint hF_fac hv hB_prop hxF
              (hx_proj.symm ▸ hyB)
          have hx_decomp : x = (y : E) + ⟪v, x⟫_ℝ • v := by
            calc x = (x - ⟪v, x⟫_ℝ • v) + ⟪v, x⟫_ℝ • v := (sub_add_cancel _ _).symm
              _ = (orthoProjCLM v hv x : E) + ⟪v, x⟫_ℝ • v := by rw [orthoProjCLM_apply]
              _ = (y : E) + ⟪v, x⟫_ℝ • v := by rw [hx_proj]
          have ht_eq : ⟪v, x⟫_ℝ = sInf S :=
            eq_sInf_of_mem_intrinsicInterior_facet_neg hP hPint hF_fac hv huv_neg y
              (hx_decomp ▸ hx_ii)
          have hx_eq_xa : x = xa := by rw [hx_decomp, ht_eq]
          have hmin1 : F.val = _root_.Convex.minimalFace P x :=
            (_root_.Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hF_fac.isFace
              (hF_fac.isFace.subset hxF)).mpr hx_ii
          have hmin2 : FaSub.val = _root_.Convex.minimalFace P xa :=
            (_root_.Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hFa_fac.isFace hxa_P).mpr
              hxa_ii
          exact Subtype.ext (hmin1.trans (hx_eq_xa ▸ hmin2.symm))
        · rfl
      · intro hmem
        exact absurd (Finset.mem_attach _ FaSub) hmem
    rw [Finset.sum_sub_distrib, hpos_sum, hneg_sum, hLHS_y]

/-- **Polytope Fourier Divergence Identity** (`Convex.facetsFinset` formulation). For any convex
polytope `P` with nonempty interior in a finite-dimensional real inner product space `E`, any choice
of outward unit facet normals `u`, and any `ξ v : E`,
`-(2πi ⟪ξ, v⟫) * ∫_P exp(-2πi ⟪ξ, x⟫) dμHE[d]` equals
`∑ F ∈ Convex.facetsFinset P, ⟪u F, v⟫ * ∫_F exp(-2πi ⟪ξ, x⟫) dμHE[d - 1]`. -/
theorem polytope_fourier_divergence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (u : Set E → E)
    (hu : ∀ F, _root_.Convex.IsFacet P F → ‖u F‖ = 1 ∧ u F ∈ _root_.Convex.normalCone P F)
    (ξ v : E) :
    -(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) *
        ∫ x in P, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
          ∂μHE[Module.finrank ℝ E] =
      ∑ F ∈ _root_.Convex.facetsFinset P,
        (⟪u F, v⟫_ℝ : ℂ) *
          ∫ x in F, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
            ∂μHE[Module.finrank ℝ E - 1] := by
  have hu_eq (F : Set E) (hF : _root_.Convex.IsFacet P F) :
      u F = facetUnitNormal hP hPint hF :=
    eq_facetUnitNormal hP hPint hF (hu F hF).1 (hu F hF).2
  have hRHS_eq :
      ∑ F ∈ _root_.Convex.facetsFinset P,
          (⟪u F, v⟫_ℝ : ℂ) *
            ∫ x in F, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
              ∂μHE[Module.finrank ℝ E - 1] =
        ∑ F ∈ (_root_.Convex.facetsFinset P).attach,
          (⟪facetUnitNormal hP hPint
              ((_root_.Convex.mem_facetsFinset_iff hP).mp F.property), v⟫_ℝ : ℂ) *
            ∫ x in F.val, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
              ∂μHE[Module.finrank ℝ E - 1] := by
    rw [← Finset.sum_attach (_root_.Convex.facetsFinset P) fun F ↦
      (⟪u F, v⟫_ℝ : ℂ) *
        ∫ x in F, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
          ∂μHE[Module.finrank ℝ E - 1]]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [hu_eq F.val ((_root_.Convex.mem_facetsFinset_iff hP).mp F.property)]
  rw [hRHS_eq]
  by_cases hv : v = 0
  · subst hv
    simp
  · have hv_norm : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hunit := polytope_fourier_divergence_unit hP hPint ξ hv_norm
    have hmul := congrArg (fun z : ℂ ↦ (‖v‖ : ℂ) * z) hunit
    let I_P : ℂ :=
      ∫ x in P, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
        ∂μHE[Module.finrank ℝ E]
    have hL :
        (‖v‖ : ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, ‖v‖⁻¹ • v⟫_ℝ : ℂ)) * I_P) =
          -(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * I_P := by
      have hinner : (‖v‖ : ℂ) * (⟪ξ, ‖v‖⁻¹ • v⟫_ℝ : ℂ) = (⟪ξ, v⟫_ℝ : ℂ) := by
        rw [real_inner_smul_right]
        push_cast
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)),
          one_mul]
      calc (‖v‖ : ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, ‖v‖⁻¹ • v⟫_ℝ : ℂ)) * I_P)
          = -(2 * (Real.pi : ℂ) * Complex.I *
              ((‖v‖ : ℂ) * (⟪ξ, ‖v‖⁻¹ • v⟫_ℝ : ℂ))) * I_P := by ring
        _ = -(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * I_P := by rw [hinner]
    dsimp only [I_P] at hL
    have hR :
        (‖v‖ : ℂ) * ∑ F ∈ (_root_.Convex.facetsFinset P).attach,
            (⟪facetUnitNormal hP hPint ((_root_.Convex.mem_facetsFinset_iff hP).mp F.property),
              ‖v‖⁻¹ • v⟫_ℝ : ℂ) *
              ∫ x in F.val, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
                ∂μHE[Module.finrank ℝ E - 1] =
          ∑ F ∈ (_root_.Convex.facetsFinset P).attach,
            (⟪facetUnitNormal hP hPint
                ((_root_.Convex.mem_facetsFinset_iff hP).mp F.property), v⟫_ℝ : ℂ) *
              ∫ x in F.val, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
                ∂μHE[Module.finrank ℝ E - 1] := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      have hinner :
          (‖v‖ : ℂ) * (⟪facetUnitNormal hP hPint
              ((_root_.Convex.mem_facetsFinset_iff hP).mp F.property),
            ‖v‖⁻¹ • v⟫_ℝ : ℂ) =
          (⟪facetUnitNormal hP hPint
            ((_root_.Convex.mem_facetsFinset_iff hP).mp F.property), v⟫_ℝ : ℂ) := by
        rw [real_inner_smul_right]
        push_cast
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)),
          one_mul]
      rw [← mul_assoc, hinner]
    rw [hL, hR] at hmul
    exact hmul

/-- **Polytope Fourier Divergence Identity** (subtype formulation). -/
theorem polytope_fourier_divergence_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Set E} (hP : _root_.Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    [Fintype {F : Set E // _root_.Convex.IsFacet P F}]
    (u : {F : Set E // _root_.Convex.IsFacet P F} → E)
    (hu : ∀ F, ‖u F‖ = 1 ∧ u F ∈ _root_.Convex.normalCone P F.val)
    (ξ v : E) :
    -(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) *
        ∫ x in P, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
          ∂μHE[Module.finrank ℝ E] =
      ∑ F : {F : Set E // _root_.Convex.IsFacet P F},
        (⟪u F, v⟫_ℝ : ℂ) *
          ∫ x in F.val, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))
            ∂μHE[Module.finrank ℝ E - 1] := by
  classical
  let u' : Set E → E := fun F ↦ if hF : _root_.Convex.IsFacet P F then u ⟨F, hF⟩ else 0
  have hu' : ∀ F, _root_.Convex.IsFacet P F →
      ‖u' F‖ = 1 ∧ u' F ∈ _root_.Convex.normalCone P F := fun F hF ↦ by
    dsimp only [u']
    split_ifs
    exact hu ⟨F, hF⟩
  have hdiv := polytope_fourier_divergence hP hPint u' hu' ξ v
  rw [hdiv, Finset.sum_subtype (_root_.Convex.facetsFinset P)
    (fun F ↦ _root_.Convex.mem_facetsFinset_iff hP)]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  simp only [u', F.property, ↓reduceDIte]

end DivergenceTheorem

section Examples

example (ξ v : ℝ) :
    let P : Set ℝ := Set.Icc 0 1;
    ∃ u : Set ℝ → ℝ,
      (∀ F, _root_.Convex.IsFacet P F → ‖u F‖ = 1 ∧ u F ∈ _root_.Convex.normalCone P F) ∧
      -(2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) *
          ∫ x in P, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ)) ∂μHE[1] =
        ∑ F ∈ _root_.Convex.facetsFinset P,
          (⟪u F, v⟫_ℝ : ℂ) *
            ∫ x in F, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ)) ∂μHE[0] := by
  classical
  intro P
  have hP : _root_.Convex.IsPolytope P :=
    ⟨{0, 1}, by
      rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc zero_le_one]⟩
  have hPint : (interior P).Nonempty := ⟨1 / 2, by rw [interior_Icc]; norm_num⟩
  let u : Set ℝ → ℝ := fun F ↦
    if hF : _root_.Convex.IsFacet P F then facetUnitNormal hP hPint hF else 0
  have hu : ∀ F, _root_.Convex.IsFacet P F → ‖u F‖ = 1 ∧ u F ∈ _root_.Convex.normalCone P F :=
    fun F hF ↦ by
      simp only [u, hF, ↓reduceDIte]
      exact ⟨facetUnitNormal_norm hP hPint hF, facetUnitNormal_mem_normalCone hP hPint hF⟩
  refine ⟨u, hu, ?_⟩
  simpa only [Module.finrank_self, Nat.sub_self] using
    polytope_fourier_divergence hP hPint u hu ξ v

end Examples

end PaperLib.Convex
