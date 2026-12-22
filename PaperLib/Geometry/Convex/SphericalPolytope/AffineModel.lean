module

public import PaperLib.Analysis.PolyhedralBanach.Subdivision
public import PaperLib.Geometry.Convex.SphericalPolytope.Basic

import PaperLib.Geometry.Convex.Polytope.SubdivisionParity
import Mathlib.Analysis.Convex.Cone.Dual
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Basic
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Affine Models of Spherical Polytopes and Subdivision Correspondence

Canonical affine-polytope models of spherical polytopes on `Metric.sphere (0 : E) 1` via
minimum-norm separating hyperplanes:

- **Positive-functional hyperplane sections (`Convex.coneSection`)**: convex-polytope structure,
  `affineDim (coneSection C ℓ) + 1 = finrank (span C)`, cone hull characterization, and cone-face
  lifting for sections of FG cones by functionals positive on `C \ {0}`.
- **Minimum-norm separating hyperplane (`Convex.sphericalConv`, `Convex.minNormPoint`,
  `Convex.minNormDual`, `Convex.affineHyperplane`, `Convex.affinePolytope`)**: for any nonzero
  salient FG cone `C`, `0 ∉ sphericalConv C`, and `q = minNormPoint C` defines
  `minNormDual C x = ⟪q, x⟫ / ‖q‖ ^ 2` satisfying `minNormDual C ≥ 1` on `sphericalConv C`,
  `‖x‖ ≤ minNormDual C x` on `C`, and `0 < minNormDual C x` on `C \ {0}`.
- **Homeomorphic, facial, relative-interior, and bidirectional subdivision correspondences**:
  `Convex.sphericalAffineHomeomorph`, `Convex.affineModelFaceOrderIso`,
  `Convex.sphericalFaceAffineOrderIso`,
  `Convex.mem_sphericalRelint_iff_mem_intrinsicInterior_affinePolytope`, and mutually inverse
  bijections `Convex.affineModelSubdivision` / `Convex.sphericalSubdivisionOfAffine` between
  face-to-face spherical subdivisions of `P` and polyhedral subdivisions of `affinePolytope P.cone`
  (`Convex.isSphericalSubdivision_iff_isPolyhedralSubdivision`).
- **Euclidean witness**: explicit `minNormPoint`, `minNormDual`, and `affinePolytope` for the
  positive-orthant spherical `1`-polytope in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Convex.coneSection`, `Convex.isPolytope_coneSection`, `Convex.affineDim_coneSection`,
  `Convex.coneSection_hull_eq`.
- `Convex.sphericalConv`, `Convex.zero_notMem_sphericalConv`, `Convex.minNormPoint`,
  `Convex.minNormDual`, `Convex.affineHyperplane`, `Convex.affinePolytope`,
  `Convex.one_le_minNormDual_of_mem_sphericalConv`, `Convex.norm_le_minNormDual_of_mem_cone`,
  `Convex.minNormDual_pos_of_mem_cone_ne_zero`, `Convex.isPolytope_affinePolytope`,
  `Convex.affineDim_affinePolytope`, `Convex.sphericalAffineHomeomorph`,
  `Convex.affineModelFaceOrderIso`, `Convex.sphericalFaceConeOrderIso`,
  `Convex.sphericalFaceAffineOrderIso`,
  `Convex.mem_sphericalRelint_iff_mem_intrinsicInterior_affinePolytope`,
  `Convex.affineModelSubdivision`, `Convex.isPolyhedralSubdivision_affineModelSubdivision`,
  `Convex.isSphericalSubdivision_iff_isPolyhedralSubdivision`,
  `Convex.sphericalSubdivisionOfAffine`, `Convex.mem_sphericalSubdivisionOfAffine_iff`,
  `Convex.affineModelSubdivision_sphericalSubdivisionOfAffine`,
  `Convex.isSphericalSubdivision_sphericalSubdivisionOfAffine`,
  `Convex.sphericalSubdivisionOfAffine_affineModelSubdivision`.
- `Convex.minNormPoint_orthantConeFinTwo`, `Convex.minNormDual_orthantConeFinTwo_apply`,
  `Convex.affinePolytope_orthantConeFinTwo`.

## References

* Hehui Wu, Ningyuan Yang, *A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's
  Antipodal-Coloring Conjecture*, arXiv:2607.19276 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma submodule_fg_span_of_cone_fg {C : PointedCone ℝ E} (hFG : C.FG) :
    (Submodule.span ℝ (C : Set E)).FG := by
  obtain ⟨s, hs⟩ := hFG
  rw [show Submodule.span ℝ (C : Set E) = Submodule.span ℝ (s : Set E) from by
    rw [← hs]; exact Submodule.span_span_of_tower (Nonneg ℝ) ℝ (s : Set E)]
  exact Submodule.fg_span s.finite_toSet

private lemma isFaceOf_fg_of_fg {C D : PointedCone ℝ E} (hD : D.IsFaceOf C) (hC : C.FG) : D.FG := by
  obtain ⟨s, hs⟩ := hC; rw [hD.eq_hull_inter_of_eq_hull hs.symm]
  exact Submodule.fg_span (s.finite_toSet.inter_of_left _)

private lemma finrank_span_pos_of_fg_ne_bot {D : PointedCone ℝ E} (hFG : D.FG) (hDne : D ≠ ⊥) :
    0 < Module.finrank ℝ (Submodule.span ℝ (D : Set E)) := by
  have _ : Module.Finite ℝ (Submodule.span ℝ (D : Set E)) :=
    (Submodule.fg_iff_finiteDimensional _).mp (submodule_fg_span_of_cone_fg hFG)
  refine Nat.pos_of_ne_zero fun h0 ↦ hDne ?_
  have hbot : Submodule.span ℝ (D : Set E) = ⊥ := Submodule.finrank_eq_zero.mp h0
  exact le_antisymm (fun x hx ↦ (Submodule.mem_bot ℝ).mpr
    ((Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.subset_span hx))) bot_le

end Helpers

/-! ### 1. Positive-functional hyperplane sections -/

section PositiveFunctionalModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine hyperplane section `{x ∈ C | ℓ x = 1}` of `C` by `ℓ : StrongDual ℝ E`. -/
def coneSection (C : PointedCone ℝ E) (ℓ : StrongDual ℝ E) : Set E :=
  (C : Set E) ∩ {x : E | ℓ x = 1}

/-- Definitional unfolding of `Convex.coneSection`. -/
theorem coneSection_def (C : PointedCone ℝ E) (ℓ : StrongDual ℝ E) :
    coneSection C ℓ = (C : Set E) ∩ {x : E | ℓ x = 1} := rfl

@[simp, grind =] theorem mem_coneSection_iff {C : PointedCone ℝ E} {ℓ : StrongDual ℝ E} {x : E} :
    x ∈ coneSection C ℓ ↔ x ∈ C ∧ ℓ x = 1 := Iff.rfl

/-- Every affine section `coneSection C ℓ` is convex. -/
theorem coneSection_convex (C : PointedCone ℝ E) (ℓ : StrongDual ℝ E) :
    Convex ℝ (coneSection C ℓ) :=
  C.convex.inter ((convex_singleton (1 : ℝ)).linear_preimage ℓ.toLinearMap)

/-- If `C ≠ ⊥` and `ℓ` is positive on `C \ {0}`, then `coneSection C ℓ` is nonempty. -/
theorem coneSection_nonempty {C : PointedCone ℝ E} (hCne : C ≠ ⊥) (ℓ : StrongDual ℝ E)
    (hℓ : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x) : (coneSection C ℓ).Nonempty := by
  obtain ⟨x, hxS, hxC⟩ := sphere_inter_cone_nonempty_iff.mpr hCne
  have hℓx := hℓ x hxC fun h0 ↦ by
    rw [h0, Metric.mem_sphere, dist_zero_right, norm_zero] at hxS; exact zero_ne_one hxS
  exact ⟨(ℓ x)⁻¹ • x, PointedCone.smul_mem C (inv_nonneg.mpr hℓx.le) hxC,
    by simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓx.ne']⟩

/-- If `C` is FG and `ℓ` is positive on `C \ {0}`, `coneSection C ℓ` is a polytope. -/
theorem isPolytope_coneSection {C : PointedCone ℝ E} (hFG : C.FG) (ℓ : StrongDual ℝ E)
    (hℓ : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x) : IsPolytope (coneSection C ℓ) := by
  classical
  obtain ⟨S, hS⟩ := hFG; let T := S.filter fun v ↦ v ≠ 0; let S' := T.image fun v ↦ (ℓ v)⁻¹ • v
  refine ⟨S', Subset.antisymm (convexHull_min (fun y hy ↦ ?_) (coneSection_convex C ℓ))
    fun y ⟨hyC, hyℓ⟩ ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hvC : v ∈ C := hS ▸ PointedCone.subset_hull (Finset.mem_filter.mp hv).1
    have hℓv := hℓ v hvC (Finset.mem_filter.mp hv).2
    exact ⟨PointedCone.smul_mem C (inv_nonneg.mpr hℓv.le) hvC,
      by simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓv.ne']⟩
  · obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp (hS.symm ▸ hyC)
    have hyT : ∑ v ∈ T, (c v : ℝ) • v = y :=
      (Finset.sum_filter_of_ne (s := S) (p := fun v ↦ v ≠ 0) (f := fun v ↦ (c v : ℝ) • v)
        fun v _ hne ↦ by_contra fun h0 ↦ hne (by simp [of_not_not h0])).trans hc
    have hyℓ' : ℓ y = 1 := hyℓ
    have hℓsum : ∑ v ∈ T, (c v : ℝ) * ℓ v = 1 := by
      have h := congrArg ℓ hyT; rw [map_sum] at h
      simpa only [map_smul, smul_eq_mul, ← Nonneg.coe_smul, hyℓ'] using h
    have hy_comb : ∑ v ∈ T, ((c v : ℝ) * ℓ v) • ((ℓ v)⁻¹ • v) = y := hyT ▸
      Finset.sum_congr rfl fun v hv ↦ by
        have hℓv := hℓ v (hS ▸ PointedCone.subset_hull (Finset.mem_filter.mp hv).1)
          (Finset.mem_filter.mp hv).2
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hℓv.ne', mul_one]
    rw [← hy_comb]
    exact (convex_convexHull ℝ (S' : Set E)).sum_mem (fun v hv ↦ mul_nonneg (c v).val_nonneg
      (hℓ v (hS ▸ PointedCone.subset_hull (Finset.mem_filter.mp hv).1)
        (Finset.mem_filter.mp hv).2).le)
      hℓsum fun v hv ↦ subset_convexHull ℝ (S' : Set E)
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))

private lemma vectorSpan_coneSection {C : PointedCone ℝ E} (ℓ : StrongDual ℝ E)
    (hℓ : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x) :
    vectorSpan ℝ (coneSection C ℓ) =
      Submodule.span ℝ (C : Set E) ⊓ LinearMap.ker ℓ.toLinearMap := by
  refine le_antisymm ?_ fun v ⟨hvW, hvker⟩ ↦ ?_
  · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
    have ha1 : ℓ a = 1 := ha.2; have hb1 : ℓ b = 1 := hb.2
    refine ⟨Submodule.sub_mem _ (Submodule.subset_span ha.1) (Submodule.subset_span hb.1), ?_⟩
    dsimp only; rw [vsub_eq_sub, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      map_sub, ha1, hb1, sub_self]
  · obtain ⟨p, hp, n, hn, rfl⟩ := PointedCone.mem_span.mp hvW
    have hℓeq : ℓ p = ℓ n := sub_eq_zero.mp (by simpa [LinearMap.mem_ker] using hvker)
    rcases eq_or_ne p 0 with rfl | hp0
    · have hn0 : n = 0 := by_contra fun hnne ↦ by
        have := hℓ n hn hnne; simp only [map_zero] at hℓeq; linarith
      simp [hn0]
    · have hc := hℓ p hp hp0
      have hpc : (ℓ p)⁻¹ • p ∈ coneSection C ℓ :=
        ⟨PointedCone.smul_mem C (inv_nonneg.mpr hc.le) hp,
          by simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hc.ne']⟩
      have hnc : (ℓ p)⁻¹ • n ∈ coneSection C ℓ :=
        ⟨PointedCone.smul_mem C (inv_nonneg.mpr hc.le) hn,
          by simp [map_smul, smul_eq_mul, hℓeq, inv_mul_cancel₀ (hℓeq ▸ hc).ne']⟩
      have hsub := vsub_mem_vectorSpan ℝ hpc hnc; rw [vsub_eq_sub, ← smul_sub] at hsub
      simpa [smul_inv_smul₀ hc.ne'] using (vectorSpan ℝ (coneSection C ℓ)).smul_mem (ℓ p) hsub

/-- Affine dimension of `coneSection C ℓ` satisfies
`affineDim (coneSection C ℓ) + 1 = Module.finrank ℝ (Submodule.span ℝ (C : Set E))`. -/
theorem affineDim_coneSection {C : PointedCone ℝ E} (hCne : C ≠ ⊥) (hFG : C.FG)
    (ℓ : StrongDual ℝ E) (hℓ : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x) :
    affineDim (coneSection C ℓ) + 1 = Module.finrank ℝ (Submodule.span ℝ (C : Set E)) := by
  let W : Submodule ℝ E := Submodule.span ℝ (C : Set E)
  have _ : Module.Finite ℝ W :=
    (Submodule.fg_iff_finiteDimensional W).mp (submodule_fg_span_of_cone_fg hFG)
  let ℓW : Module.Dual ℝ W := ℓ.toLinearMap.domRestrict W
  have hℓW_ne : ℓW ≠ 0 := fun h0 ↦ by
    obtain ⟨y, hyC, hy1⟩ := coneSection_nonempty hCne ℓ hℓ
    have hev := LinearMap.congr_fun h0 ⟨y, Submodule.subset_span hyC⟩
    have hy1' : ℓ y = 1 := hy1
    simp only [ℓW, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
      LinearMap.zero_apply] at hev; linarith
  have hmap : (LinearMap.ker ℓW).map W.subtype = W ⊓ LinearMap.ker ℓ.toLinearMap := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun ⟨⟨y, hyW⟩, hy0, hyx⟩ ↦ ⟨hyx ▸ hyW, hyx ▸ hy0⟩,
      fun ⟨hxW, hx0⟩ ↦ ⟨⟨x, hxW⟩, hx0, rfl⟩⟩
  rw [affineDim_def, vectorSpan_coneSection ℓ hℓ, ← hmap,
    Submodule.finrank_map_subtype_eq W (LinearMap.ker ℓW)]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hℓW_ne

/-- Radial projection of a unit-sphere cone point into `coneSection C ℓ`. -/
theorem sphere_mem_to_coneSection {C : PointedCone ℝ E} (ℓ : StrongDual ℝ E)
    (hℓ : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x) {x : E} (hx : x ∈ Metric.sphere (0 : E) 1 ∩ (C : Set E)) :
    (ℓ x)⁻¹ • x ∈ coneSection C ℓ := by
  have hnx : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx.1
  have hℓx := hℓ x hx.2 fun h0 ↦ by rw [h0, norm_zero] at hnx; exact zero_ne_one hnx
  exact ⟨PointedCone.smul_mem C (inv_nonneg.mpr hℓx.le) hx.2,
    by simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓx.ne']⟩

/-- Radial normalization of a point in `coneSection C ℓ` into `Metric.sphere (0 : E) 1 ∩ C`. -/
theorem coneSection_mem_to_sphere {C : PointedCone ℝ E} {ℓ : StrongDual ℝ E} {y : E}
    (hy : y ∈ coneSection C ℓ) : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : E) 1 ∩ (C : Set E) := by
  have hy1 : ℓ y = 1 := hy.2
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr fun h0 ↦ by rw [h0, map_zero] at hy1; exact zero_ne_one hy1
  exact ⟨by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hny.le), inv_mul_cancel₀ hny.ne'],
    PointedCone.smul_mem C (inv_nonneg.mpr hny.le) hy.1⟩

/-- Characterization of `PointedCone.hull ℝ P` for convex `P ⊆ {ℓ = 1}`. -/
theorem mem_hull_coneSection_iff {P : Set E} (ℓ : StrongDual ℝ E)
    (hPℓ : ∀ y ∈ P, ℓ y = 1) (hPconv : Convex ℝ P) {z : E} :
    z ∈ PointedCone.hull ℝ P ↔ z = 0 ∨ (0 < ℓ z ∧ (ℓ z)⁻¹ • z ∈ P) := by
  constructor
  · intro hz; obtain ⟨c, hsupp, hc0, rfl⟩ := PointedCone.mem_hull_set.mp hz
    have hsumℓ : ℓ (c.sum fun m r ↦ r • m) = ∑ m ∈ c.support, c m := by
      rw [Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun m hm ↦ by rw [map_smul, smul_eq_mul, hPℓ m (hsupp hm), mul_one]
    have hsum_nn : 0 ≤ ∑ m ∈ c.support, c m := Finset.sum_nonneg fun m _ ↦ hc0 m
    rcases hsum_nn.eq_or_lt with h0 | hpos
    · left; have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hc0 m).mp h0.symm
      rw [Finsupp.sum]; exact Finset.sum_eq_zero fun m hm ↦ by simp [hzero m hm]
    · right; refine ⟨hsumℓ ▸ hpos, ?_⟩; rw [hsumℓ, Finsupp.sum, Finset.smul_sum]
      simpa [smul_smul] using hPconv.sum_mem (fun m _ ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hc0 m))
        (by rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']) (fun m hm ↦ hsupp hm)
  · rintro (rfl | ⟨hℓz, hzP⟩)
    · exact Submodule.zero_mem _
    · simpa [smul_inv_smul₀ hℓz.ne'] using
        PointedCone.smul_mem (PointedCone.hull ℝ P) hℓz.le (PointedCone.subset_hull hzP)

/-- If `ℓ` is positive on `D \ {0}`, `PointedCone.hull ℝ (coneSection D ℓ)` recovers `D`. -/
theorem hull_coneSection_eq_of_pos {D : PointedCone ℝ E} (ℓ : StrongDual ℝ E)
    (hℓ : ∀ x ∈ D, x ≠ 0 → 0 < ℓ x) : PointedCone.hull ℝ (coneSection D ℓ) = D := by
  refine le_antisymm (Submodule.span_le.mpr inter_subset_left) fun x hx ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Submodule.zero_mem _
  · have hℓx := hℓ x hx hx0
    have hsec : (ℓ x)⁻¹ • x ∈ coneSection D ℓ := ⟨PointedCone.smul_mem D (inv_nonneg.mpr hℓx.le) hx,
      by simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓx.ne']⟩
    simpa [smul_inv_smul₀ hℓx.ne'] using PointedCone.smul_mem
      (PointedCone.hull ℝ (coneSection D ℓ)) hℓx.le (PointedCone.subset_hull hsec)

/-- For any convex set `K ⊆ {x | ℓ x = 1}`, `coneSection (PointedCone.hull ℝ K) ℓ = K`. -/
theorem coneSection_hull_eq {K : Set E} (ℓ : StrongDual ℝ E)
    (hKℓ : ∀ y ∈ K, ℓ y = 1) (hKconv : Convex ℝ K) :
    coneSection (PointedCone.hull ℝ K) ℓ = K := by
  ext z; rw [mem_coneSection_iff, mem_hull_coneSection_iff ℓ hKℓ hKconv]
  refine ⟨?_, fun hz ↦ ⟨Or.inr ⟨(hKℓ z hz).symm ▸ zero_lt_one, by
    rw [hKℓ z hz, inv_one, one_smul]; exact hz⟩, hKℓ z hz⟩⟩
  rintro ⟨rfl | ⟨-, hzK⟩, hz1⟩
  · simp at hz1
  · rw [hz1, inv_one, one_smul] at hzK; exact hzK

/-- The conic hull of a face of `coneSection C ℓ` is a face of `C`. -/
theorem isFaceOf_hull_of_isFace_coneSection {C : PointedCone ℝ E} (ℓ : StrongDual ℝ E)
    (hℓ : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x) {F : Set E} (hF : IsFace (coneSection C ℓ) F) :
    (PointedCone.hull ℝ F).IsFaceOf C := by
  have hFsub := hF.subset; have hFconv := hF.convex (coneSection_convex C ℓ)
  have hFℓ : ∀ y ∈ F, ℓ y = 1 := fun y hy ↦ (hFsub hy).2
  refine ⟨Submodule.span_le.mpr fun y hy ↦ (hFsub hy).1, fun {x y a} hx hy ha hxy ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Submodule.zero_mem _
  have hℓx := hℓ x hx hx0
  have hℓy : 0 ≤ ℓ y := (eq_or_ne y 0).elim (by rintro rfl; simp) fun hy0 ↦ (hℓ y hy hy0).le
  have hℓxy : 0 < ℓ (a • x + y) := by rw [map_add, map_smul, smul_eq_mul]; linarith [mul_pos ha hℓx]
  have hxy_mem := ((mem_hull_coneSection_iff ℓ hFℓ hFconv).mp hxy).resolve_left
    fun h0 ↦ by rw [h0, map_zero] at hℓxy; exact lt_irrefl 0 hℓxy
  have hx' : (ℓ x)⁻¹ • x ∈ coneSection C ℓ :=
    ⟨PointedCone.smul_mem C (inv_nonneg.mpr hℓx.le) hx,
      by simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓx.ne']⟩
  have hxF : (ℓ x)⁻¹ • x ∈ F := by
    rcases eq_or_ne y 0 with rfl | hy0
    · have heq : (ℓ (a • x + 0))⁻¹ • (a • x + 0) = (ℓ x)⁻¹ • x := by
        rw [add_zero, map_smul, smul_eq_mul, mul_inv, smul_smul]; congr 1
        field_simp [ha.ne', hℓx.ne']
      exact heq ▸ hxy_mem.2
    · have hℓy_pos := hℓ y hy hy0
      have hy' : (ℓ y)⁻¹ • y ∈ coneSection C ℓ :=
        ⟨PointedCone.smul_mem C (inv_nonneg.mpr hℓy_pos.le) hy,
          by simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓy_pos.ne']⟩
      let denom : ℝ := a * ℓ x + ℓ y
      have hdenom : 0 < denom := by dsimp [denom]; positivity
      have hcomb : (a * ℓ x / denom) • ((ℓ x)⁻¹ • x) + (ℓ y / denom) • ((ℓ y)⁻¹ • y) =
          (ℓ (a • x + y))⁻¹ • (a • x + y) := by
        have hℓeq : ℓ (a • x + y) = denom := by simp [denom, map_add, map_smul, smul_eq_mul]
        rw [hℓeq, smul_add, smul_smul, smul_smul, smul_smul]
        congr 1
        · congr 1; field_simp [hℓx.ne', hdenom.ne']
        · congr 1; field_simp [hℓy_pos.ne', hdenom.ne']
      exact hF.isExtreme.left_mem_of_mem_openSegment hx' hy' (hcomb ▸ hxy_mem.2)
        ⟨a * ℓ x / denom, ℓ y / denom, div_pos (mul_pos ha hℓx) hdenom, div_pos hℓy_pos hdenom,
          by rw [← add_div, div_self hdenom.ne'], rfl⟩
  simpa [smul_inv_smul₀ hℓx.ne'] using
    PointedCone.smul_mem (PointedCone.hull ℝ F) hℓx.le (PointedCone.subset_hull hxF)

end PositiveFunctionalModel

/-! ### 2. Minimum-norm hyperplane and spherical affine models -/

section SphericalConv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The convex hull `sphericalConv C` of `Metric.sphere (0 : E) 1 ∩ C`. -/
def sphericalConv (C : PointedCone ℝ E) : Set E :=
  convexHull ℝ (Metric.sphere (0 : E) 1 ∩ (C : Set E))

/-- Definitional unfolding of `Convex.sphericalConv`. -/
theorem sphericalConv_def (C : PointedCone ℝ E) :
    sphericalConv C = convexHull ℝ (Metric.sphere (0 : E) 1 ∩ (C : Set E)) := rfl

/-- When `C` is salient, `0 ∉ sphericalConv C`. -/
theorem zero_notMem_sphericalConv {C : PointedCone ℝ E} (hSal : (C : ConvexCone ℝ E).Salient) :
    (0 : E) ∉ sphericalConv C := by
  classical
  intro h0; rw [sphericalConv_def, _root_.convexHull_eq] at h0
  obtain ⟨ι, t, w, z, hw0, hw1, hz, hsum⟩ := h0
  obtain ⟨i₀, hi₀t, hi₀pos⟩ : ∃ i ∈ t, 0 < w i := by_contra fun hall ↦ by
    push Not at hall
    have : ∑ i ∈ t, w i = 0 := Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall i hi) (hw0 i hi)
    linarith
  have hi₀_ne : z i₀ ≠ 0 := fun h0z ↦ by
    have hn := (hz i₀ hi₀t).1; rw [h0z, Metric.mem_sphere, dist_zero_right, norm_zero] at hn
    exact zero_ne_one hn
  have hsum' : ∑ i ∈ t, w i • z i = 0 := by rwa [Finset.centerMass, hw1, inv_one, one_smul] at hsum
  have hadd : w i₀ • z i₀ + ∑ i ∈ t.erase i₀, w i • z i = 0 := by
    rw [Finset.add_sum_erase t (fun i ↦ w i • z i) hi₀t]; exact hsum'
  exact hSal (w i₀ • z i₀) (PointedCone.smul_mem C hi₀pos.le (hz i₀ hi₀t).2)
    (smul_ne_zero hi₀pos.ne' hi₀_ne) ((neg_eq_iff_add_eq_zero.mpr hadd).symm ▸
      C.sum_mem fun i hi ↦ PointedCone.smul_mem C (hw0 i (Finset.mem_of_mem_erase hi))
        (hz i (Finset.mem_of_mem_erase hi)).2)

/-- For a nonzero pointed cone `C`, `sphericalConv C` is nonempty. -/
theorem sphericalConv_nonempty {C : PointedCone ℝ E} (hCne : C ≠ ⊥) :
    (sphericalConv C).Nonempty := (sphere_inter_cone_nonempty_iff.mpr hCne).convexHull

end SphericalConv

section AffineModel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a finitely generated pointed cone `C`, `sphericalConv C` is compact. -/
theorem isCompact_sphericalConv {C : PointedCone ℝ E} (hFG : C.FG) :
    IsCompact (sphericalConv C) := by
  obtain ⟨s, hs⟩ := PointedCone.fg_iff_dualFG.mp hFG
  have hclosed : IsClosed (C : Set E) :=
    hs ▸ PointedCone.isClosed_dual fun f ↦ f.continuous_of_finiteDimensional
  exact IsCompact.convexHull (𝕜 := ℝ) ((isCompact_sphere (0 : E) 1).inter_right hclosed)

/-- Existence and uniqueness of the minimum-norm point in `sphericalConv C`. -/
theorem existsUnique_minNormPoint {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) :
    ∃! q ∈ sphericalConv C, ∀ w ∈ sphericalConv C, ‖q‖ ≤ ‖w‖ := by
  let _ := hSal; have hne := sphericalConv_nonempty hCne
  let _ : Nonempty (sphericalConv C) := hne.to_subtype
  have hconv : Convex ℝ (sphericalConv C) := convex_convexHull ℝ _
  obtain ⟨q, hqmem, hqiInf⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (isCompact_sphericalConv hFG).isClosed.isComplete hconv 0
  have hbd : BddBelow (Set.range fun u : sphericalConv C ↦ ‖0 - (u : E)‖) :=
    ⟨0, Set.forall_mem_range.2 fun u ↦ norm_nonneg (0 - (u : E))⟩
  have hqmin : ∀ w ∈ sphericalConv C, ‖q‖ ≤ ‖w‖ := fun w hw ↦ by
    have hci := ciInf_le hbd ⟨w, hw⟩
    rw [← hqiInf, zero_sub, zero_sub, norm_neg, norm_neg] at hci; exact hci
  refine ⟨q, ⟨hqmem, hqmin⟩, fun q' ⟨hq'mem, hq'min⟩ ↦ ?_⟩
  have hq_le := (norm_eq_iInf_iff_real_inner_le_zero hconv hqmem).mp hqiInf
  have hq'iInf : ‖0 - q'‖ = ⨅ u : sphericalConv C, ‖0 - (u : E)‖ :=
    le_antisymm (le_ciInf fun u ↦ by simpa using hq'min u.val u.property)
        (ciInf_le hbd ⟨q', hq'mem⟩)
  have hq'_le := (norm_eq_iInf_iff_real_inner_le_zero hconv hq'mem).mp hq'iInf
  have h1 : ⟪q, q⟫ ≤ ⟪q, q'⟫ := by
    have h := hq_le q' hq'mem
    rw [zero_sub, inner_neg_left, inner_sub_right, neg_nonpos] at h; linarith
  have h2 : ⟪q', q'⟫ ≤ ⟪q, q'⟫ := by
    have h := hq'_le q hqmem; rw [zero_sub, inner_neg_left, inner_sub_right, neg_nonpos] at h
    rw [real_inner_comm] at h; linarith
  have hsq : ‖q' - q‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq q', ← real_inner_self_eq_norm_sq q]
    linarith [real_inner_comm q' q]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg ‖q' - q‖))))

/-- The unique minimum-norm point `q` of `sphericalConv C`. -/
noncomputable def minNormPoint (C : PointedCone ℝ E) : E := by
  classical
  exact if h : C ≠ ⊥ ∧ (C : ConvexCone ℝ E).Salient ∧ C.FG then
    (existsUnique_minNormPoint h.1 h.2.1 h.2.2).choose else 0

/-- Membership of `minNormPoint C` in `sphericalConv C`. -/
theorem minNormPoint_mem {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) :
    minNormPoint C ∈ sphericalConv C := by
  classical
  simpa [minNormPoint, hCne, hSal, hFG] using
    (existsUnique_minNormPoint hCne hSal hFG).choose_spec.1.1

/-- Norm-minimality of `minNormPoint C` on `sphericalConv C`. -/
theorem minNormPoint_le_norm {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) {w : E} (hw : w ∈ sphericalConv C) :
    ‖minNormPoint C‖ ≤ ‖w‖ := by
  classical
  simpa [minNormPoint, hCne, hSal, hFG] using
    (existsUnique_minNormPoint hCne hSal hFG).choose_spec.1.2 w hw

/-- `minNormPoint C` is nonzero for any nonzero salient finitely generated cone `C`. -/
theorem minNormPoint_ne_zero {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) : minNormPoint C ≠ 0 :=
  fun h0 ↦ zero_notMem_sphericalConv hSal (h0 ▸ minNormPoint_mem hCne hSal hFG)

/-- Uniqueness characterization of `minNormPoint C`. -/
theorem eq_minNormPoint_of_norm_le {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) {q : E} (hq : q ∈ sphericalConv C)
    (hmin : ∀ w ∈ sphericalConv C, ‖q‖ ≤ ‖w‖) : q = minNormPoint C := by
  classical
  simpa [minNormPoint, hCne, hSal, hFG] using
    (existsUnique_minNormPoint hCne hSal hFG).choose_spec.2 q ⟨hq, hmin⟩

/-- The continuous linear functional `ℓ(x) = ⟪minNormPoint C, x⟫ / ‖minNormPoint C‖ ^ 2`. -/
noncomputable def minNormDual (C : PointedCone ℝ E) : StrongDual ℝ E :=
  (‖minNormPoint C‖ ^ 2)⁻¹ • innerSL ℝ (minNormPoint C)

/-- Definitional evaluation formula for `Convex.minNormDual`. -/
theorem minNormDual_def (C : PointedCone ℝ E) (x : E) :
    minNormDual C x = ⟪minNormPoint C, x⟫ / ‖minNormPoint C‖ ^ 2 := by
  simp [minNormDual, div_eq_inv_mul]

@[simp, grind =] theorem minNormDual_apply (C : PointedCone ℝ E) (x : E) :
    minNormDual C x = ⟪minNormPoint C, x⟫ / ‖minNormPoint C‖ ^ 2 := minNormDual_def C x

/-- `minNormDual C` evaluates to `1` at `minNormPoint C`. -/
theorem minNormDual_minNormPoint {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) : minNormDual C (minNormPoint C) = 1 := by
  have hpos := pow_ne_zero 2 (norm_ne_zero_iff.mpr (minNormPoint_ne_zero hCne hSal hFG))
  rw [minNormDual_apply, real_inner_self_eq_norm_sq, div_self hpos]

/-- `minNormDual C` is at least `1` everywhere on `sphericalConv C`. -/
theorem one_le_minNormDual_of_mem_sphericalConv {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) {w : E} (hw : w ∈ sphericalConv C) :
    1 ≤ minNormDual C w := by
  let q := minNormPoint C; have hqmem := minNormPoint_mem hCne hSal hFG
  let _ : Nonempty (sphericalConv C) := (sphericalConv_nonempty hCne).to_subtype
  have hbd : BddBelow (Set.range fun u : sphericalConv C ↦ ‖0 - (u : E)‖) :=
    ⟨0, Set.forall_mem_range.2 fun u ↦ norm_nonneg (0 - (u : E))⟩
  have hqiInf : ‖0 - q‖ = ⨅ u : sphericalConv C, ‖0 - (u : E)‖ :=
    le_antisymm (le_ciInf fun u ↦ by simpa using minNormPoint_le_norm hCne hSal hFG u.property)
      (ciInf_le hbd ⟨q, hqmem⟩)
  have hle := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) hqmem).mp hqiInf w hw
  rw [zero_sub, inner_neg_left, inner_sub_right, neg_nonpos] at hle
  have hqsq : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (minNormPoint_ne_zero hCne hSal hFG))
  rw [minNormDual_apply, le_div_iff₀ hqsq, one_mul, ← real_inner_self_eq_norm_sq]; linarith

/-- For every `x ∈ C`, `‖x‖ ≤ minNormDual C x`. -/
theorem norm_le_minNormDual_of_mem_cone {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) {x : E} (hx : x ∈ C) :
    ‖x‖ ≤ minNormDual C x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hunit : ‖x‖⁻¹ • x ∈ sphericalConv C := subset_convexHull ℝ _
      ⟨by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne'],
        PointedCone.smul_mem C (inv_nonneg.mpr hnx.le) hx⟩
    have h1 := one_le_minNormDual_of_mem_sphericalConv hCne hSal hFG hunit
    rw [map_smul, smul_eq_mul, ← mul_le_mul_iff_right₀ hnx, mul_one, ← mul_assoc,
      mul_inv_cancel₀ hnx.ne', one_mul] at h1
    exact h1

/-- `minNormDual C` is strictly positive on `C \ {0}`. -/
theorem minNormDual_pos_of_mem_cone_ne_zero {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) {x : E} (hx : x ∈ C) (hx0 : x ≠ 0) :
    0 < minNormDual C x :=
  (norm_pos_iff.mpr hx0).trans_le (norm_le_minNormDual_of_mem_cone hCne hSal hFG hx)

/-- The affine hyperplane `{x : E | minNormDual C x = 1}` of the affine model of `C`. -/
def affineHyperplane (C : PointedCone ℝ E) : Set E := {x : E | minNormDual C x = 1}

/-- Definitional unfolding of `Convex.affineHyperplane`. -/
theorem affineHyperplane_def (C : PointedCone ℝ E) :
    affineHyperplane C = {x : E | minNormDual C x = 1} := rfl

@[simp, grind =] theorem mem_affineHyperplane_iff {C : PointedCone ℝ E} {x : E} :
    x ∈ affineHyperplane C ↔ minNormDual C x = 1 := Iff.rfl

/-- The affine polytope model `(C : Set E) ∩ affineHyperplane C` of `C`. -/
def affinePolytope (C : PointedCone ℝ E) : Set E := (C : Set E) ∩ affineHyperplane C

/-- Definitional unfolding of `Convex.affinePolytope`. -/
theorem affinePolytope_def (C : PointedCone ℝ E) :
    affinePolytope C = (C : Set E) ∩ affineHyperplane C := rfl

@[simp, grind =] theorem mem_affinePolytope_iff {C : PointedCone ℝ E} {x : E} :
    x ∈ affinePolytope C ↔ x ∈ C ∧ minNormDual C x = 1 := Iff.rfl

/-- The affine model `affinePolytope C` is a convex polytope (`Convex.IsPolytope`). -/
theorem isPolytope_affinePolytope {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) : IsPolytope (affinePolytope C) :=
  isPolytope_coneSection hFG (minNormDual C) (fun _ hx hx0 ↦
    minNormDual_pos_of_mem_cone_ne_zero hCne hSal hFG hx hx0)

/-- The affine model `affinePolytope C` is nonempty. -/
theorem nonempty_affinePolytope {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) : (affinePolytope C).Nonempty :=
  coneSection_nonempty hCne (minNormDual C) (fun _ hx hx0 ↦
    minNormDual_pos_of_mem_cone_ne_zero hCne hSal hFG hx hx0)

/-- The affine model `affinePolytope C` is compact. -/
theorem isCompact_affinePolytope {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) : IsCompact (affinePolytope C) :=
  (isPolytope_affinePolytope hCne hSal hFG).isCompact

/-- `affineDim (affinePolytope C) + 1 = Module.finrank ℝ (Submodule.span ℝ (C : Set E))`. -/
theorem affineDim_affinePolytope {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) :
    affineDim (affinePolytope C) + 1 = Module.finrank ℝ (Submodule.span ℝ (C : Set E)) :=
  affineDim_coneSection hCne hFG (minNormDual C) (fun _ hx hx0 ↦
    minNormDual_pos_of_mem_cone_ne_zero hCne hSal hFG hx hx0)

/-- The radial homeomorphism `(Metric.sphere (0 : E) 1 ∩ C : Set E) ≃ₜ affinePolytope C`. -/
noncomputable def sphericalAffineHomeomorph (C : PointedCone ℝ E) (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) :
    (Metric.sphere (0 : E) 1 ∩ (C : Set E) : Set E) ≃ₜ affinePolytope C where
  toFun x := ⟨(minNormDual C (x : E))⁻¹ • (x : E),
    mem_affinePolytope_iff.mpr <| sphere_mem_to_coneSection (minNormDual C)
      (fun _ hy hy0 ↦ minNormDual_pos_of_mem_cone_ne_zero hCne hSal hFG hy hy0) x.property⟩
  invFun y := ⟨‖(y : E)‖⁻¹ • (y : E),
    coneSection_mem_to_sphere (C := C) (ℓ := minNormDual C) (mem_coneSection_iff.mpr y.property)⟩
  left_inv x := Subtype.ext <| by
    have hnx : ‖(x : E)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.property.1
    have hℓx := minNormDual_pos_of_mem_cone_ne_zero hCne hSal hFG x.property.2
      fun h0 ↦ by rw [h0, norm_zero] at hnx; exact zero_ne_one hnx
    have hnorm : ‖(minNormDual C (x : E))⁻¹ • (x : E)‖ = (minNormDual C (x : E))⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓx.le), hnx, mul_one]
    change ‖(minNormDual C (x : E))⁻¹ • (x : E)‖⁻¹ • ((minNormDual C (x : E))⁻¹ • (x : E)) = x
    rw [hnorm, inv_inv, smul_smul, mul_inv_cancel₀ hℓx.ne', one_smul]
  right_inv y := Subtype.ext <| by
    have hy1 : minNormDual C (y : E) = 1 := y.property.2
    have hny : 0 < ‖(y : E)‖ := norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, map_zero] at hy1; exact zero_ne_one hy1
    have hℓ_unit : minNormDual C (‖(y : E)‖⁻¹ • (y : E)) = ‖(y : E)‖⁻¹ := by
      rw [map_smul, smul_eq_mul, hy1, mul_one]
    change (minNormDual C (‖(y : E)‖⁻¹ • (y : E)))⁻¹ • (‖(y : E)‖⁻¹ • (y : E)) = y
    rw [hℓ_unit, inv_inv, smul_smul, mul_inv_cancel₀ hny.ne', one_smul]
  continuous_toFun := Continuous.subtype_mk
    (Continuous.smul (Continuous.inv₀ ((minNormDual C).continuous.comp continuous_subtypeVal)
      fun x ↦ by
        have hnx : ‖(x : E)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.property.1
        exact (minNormDual_pos_of_mem_cone_ne_zero hCne hSal hFG x.property.2 fun h0 ↦ by
          rw [h0, norm_zero] at hnx; exact zero_ne_one hnx).ne') continuous_subtypeVal) _
  continuous_invFun := Continuous.subtype_mk
    (Continuous.smul (Continuous.inv₀ (continuous_norm.comp continuous_subtypeVal) fun y h0 ↦ by
      have hy1 : minNormDual C (y : E) = 1 := y.property.2
      rw [norm_eq_zero.mp h0, map_zero] at hy1; exact zero_ne_one hy1) continuous_subtypeVal) _

@[simp] theorem sphericalAffineHomeomorph_apply {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG)
    (x : (Metric.sphere (0 : E) 1 ∩ (C : Set E) : Set E)) :
    ((sphericalAffineHomeomorph C hCne hSal hFG x : affinePolytope C) : E) =
      (minNormDual C (x : E))⁻¹ • (x : E) := rfl

@[simp] theorem sphericalAffineHomeomorph_symm_apply {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) (y : affinePolytope C) :
    (((sphericalAffineHomeomorph C hCne hSal hFG).symm y :
      (Metric.sphere (0 : E) 1 ∩ (C : Set E) : Set E)) : E) = ‖(y : E)‖⁻¹ • (y : E) := rfl

/-- Dimension-preserving order isomorphism between nonzero faces of `C` and nonempty faces of
`affinePolytope C`. -/
noncomputable def affineModelFaceOrderIso (C : PointedCone ℝ E) (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) :
    {D : PointedCone.Face C // D.toPointedCone ≠ ⊥} ≃o
      {F : Set E // IsFace (affinePolytope C) F ∧ F.Nonempty} where
  toFun D := ⟨(D.val : Set E) ∩ affineHyperplane C, by
    refine ⟨?_, coneSection_nonempty D.property (minNormDual C) fun x hx hx0 ↦
      minNormDual_pos_of_mem_cone_ne_zero hCne hSal hFG (D.val.isFaceOf.le hx) hx0⟩
    have hInter := (D.val.isFaceOf.isExposed_of_fg hFG).inter_of_subset
      (inter_subset_left : affinePolytope C ⊆ (C : Set E))
    have heq : (D.val : Set E) ∩ affinePolytope C = (D.val : Set E) ∩ affineHyperplane C := by
      ext x; simp only [mem_inter_iff, SetLike.mem_coe, mem_affinePolytope_iff,
        mem_affineHyperplane_iff]
      exact ⟨fun ⟨hxD, _, hx1⟩ ↦ ⟨hxD, hx1⟩, fun ⟨hxD, hx1⟩ ↦ ⟨hxD, D.val.isFaceOf.le hxD, hx1⟩⟩
    exact isFace_iff.mpr (heq ▸ hInter)⟩
  invFun F := ⟨⟨PointedCone.hull ℝ (F : Set E), isFaceOf_hull_of_isFace_coneSection
    (minNormDual C) (fun _ hx hx0 ↦ minNormDual_pos_of_mem_cone_ne_zero hCne hSal hFG hx hx0)
    (show IsFace (coneSection C (minNormDual C)) (F : Set E) from F.property.1)⟩, fun hbot ↦ by
      obtain ⟨y, hyF⟩ := F.property.2; have hy1 : minNormDual C y = 1 := (F.property.1.subset hyF).2
      have hy0 : y ∈ (⊥ : PointedCone ℝ E) := hbot ▸ PointedCone.subset_hull hyF
      rw [(Submodule.mem_bot ℝ).mp hy0, map_zero] at hy1; exact zero_ne_one hy1⟩
  left_inv D := Subtype.ext <| PointedCone.Face.ext fun x ↦ SetLike.ext_iff.mp
    (hull_coneSection_eq_of_pos (minNormDual C) fun _ hx hx0 ↦
      minNormDual_pos_of_mem_cone_ne_zero hCne hSal hFG (D.val.isFaceOf.le hx) hx0) x
  right_inv F := Subtype.ext <| coneSection_hull_eq (minNormDual C)
    (fun _ hy ↦ (F.property.1.subset hy).2) (F.property.1.convex (coneSection_convex C
        (minNormDual C)))
  map_rel_iff' {D₁ D₂} := by
    refine ⟨fun hle x hx ↦ ?_, fun hle x ⟨hx1, hxℓ⟩ ↦ ⟨hle hx1, hxℓ⟩⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Submodule.zero_mem _
    · have hℓx := minNormDual_pos_of_mem_cone_ne_zero hCne hSal hFG (D₁.val.isFaceOf.le hx) hx0
      have hxsec : (minNormDual C x)⁻¹ • x ∈ (D₁.val : Set E) ∩ affineHyperplane C :=
        ⟨PointedCone.smul_mem D₁.val.toPointedCone (inv_nonneg.mpr hℓx.le) hx, by
          rw [mem_affineHyperplane_iff, map_smul, smul_eq_mul, inv_mul_cancel₀ hℓx.ne']⟩
      have h2 := PointedCone.smul_mem D₂.val.toPointedCone hℓx.le (hle hxsec).1
      rwa [smul_inv_smul₀ hℓx.ne'] at h2

@[simp] theorem affineModelFaceOrderIso_apply {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG)
    (D : {D : PointedCone.Face C // D.toPointedCone ≠ ⊥}) :
    ((affineModelFaceOrderIso C hCne hSal hFG D :
      {F : Set E // IsFace (affinePolytope C) F ∧ F.Nonempty}) : Set E) =
      (D.val : Set E) ∩ affineHyperplane C := rfl

@[simp] theorem affineModelFaceOrderIso_symm_apply {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG)
    (F : {F : Set E // IsFace (affinePolytope C) F ∧ F.Nonempty}) :
    (((affineModelFaceOrderIso C hCne hSal hFG).symm F :
      {D : PointedCone.Face C // D.toPointedCone ≠ ⊥}) : PointedCone ℝ E) =
      PointedCone.hull ℝ (F : Set E) := rfl

/-- Dimension preservation for `affineModelFaceOrderIso`. -/
theorem affineDim_affineModelFaceOrderIso {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG)
    (D : {D : PointedCone.Face C // D.toPointedCone ≠ ⊥}) :
    affineDim (((affineModelFaceOrderIso C hCne hSal hFG D :
      {F : Set E // IsFace (affinePolytope C) F ∧ F.Nonempty}) : Set E)) + 1 =
      Module.finrank ℝ (Submodule.span ℝ (D.val : Set E)) := by
  rw [affineModelFaceOrderIso_apply]
  exact affineDim_coneSection D.property (isFaceOf_fg_of_fg D.val.isFaceOf hFG) (minNormDual C)
    (fun _ hx hx0 ↦ minNormDual_pos_of_mem_cone_ne_zero hCne hSal hFG (D.val.isFaceOf.le hx) hx0)

/-- Order isomorphism between nonempty spherical faces of `Metric.sphere (0 : E) 1 ∩ C` and
nonzero faces of `C`. -/
def sphericalFaceConeOrderIso (C : PointedCone ℝ E) :
    {F : Set E // IsSphericalFace (Metric.sphere (0 : E) 1 ∩ (C : Set E)) F} ≃o
      {D : PointedCone.Face C // D.toPointedCone ≠ ⊥} where
  toFun F := ⟨⟨PointedCone.hull ℝ (F : Set E), by
    have h := F.property.cone_isFaceOf
    rwa [hull_eq_of_eq_sphere_inter_cone (P := Metric.sphere (0 : E) 1 ∩ (C : Set E)) rfl] at h⟩,
    F.property.cone_ne_bot⟩
  invFun D := ⟨Metric.sphere (0 : E) 1 ∩ (D.val : Set E), ⟨D.val.toPointedCone, by
    rw [hull_eq_of_eq_sphere_inter_cone (P := Metric.sphere (0 : E) 1 ∩ (C : Set E)) rfl]
    exact D.val.isFaceOf, D.property, rfl⟩⟩
  left_inv F := Subtype.ext <| by
    obtain ⟨D, -, -, hFeq⟩ := F.property
    change Metric.sphere (0 : E) 1 ∩ (PointedCone.hull ℝ (F : Set E) : Set E) = F
    rw [hull_eq_of_eq_sphere_inter_cone hFeq, ← hFeq]
  right_inv D := Subtype.ext <| PointedCone.Face.ext fun x ↦ by
    change x ∈ PointedCone.hull ℝ (Metric.sphere (0 : E) 1 ∩ (D.val : Set E)) ↔ x ∈ D.val
    rw [hull_eq_of_eq_sphere_inter_cone (P := Metric.sphere (0 : E) 1 ∩ (D.val : Set E)) rfl]; rfl
  map_rel_iff' {F₁ F₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h ↦ Submodule.span_mono h⟩
    obtain ⟨D₁, -, -, hF₁eq⟩ := F₁.property; obtain ⟨D₂, -, -, hF₂eq⟩ := F₂.property
    have hx1 : x ∈ Metric.sphere (0 : E) 1 := (hF₁eq ▸ hx).1
    have hx2 : x ∈ PointedCone.hull ℝ (F₂ : Set E) := h (PointedCone.subset_hull hx)
    rw [hull_eq_of_eq_sphere_inter_cone hF₂eq] at hx2; exact hF₂eq.symm ▸ ⟨hx1, hx2⟩

/-- Dimension-preserving order isomorphism between nonempty spherical faces of
`Metric.sphere (0 : E) 1 ∩ C` and nonempty faces of `affinePolytope C`. -/
noncomputable def sphericalFaceAffineOrderIso (C : PointedCone ℝ E) (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG) :
    {F : Set E // IsSphericalFace (Metric.sphere (0 : E) 1 ∩ (C : Set E)) F} ≃o
      {F : Set E // IsFace (affinePolytope C) F ∧ F.Nonempty} :=
  (sphericalFaceConeOrderIso C).trans (affineModelFaceOrderIso C hCne hSal hFG)

@[simp] theorem sphericalFaceAffineOrderIso_apply {C : PointedCone ℝ E} (hCne : C ≠ ⊥)
    (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG)
    (F : {F : Set E // IsSphericalFace (Metric.sphere (0 : E) 1 ∩ (C : Set E)) F}) :
    ((sphericalFaceAffineOrderIso C hCne hSal hFG F :
      {G : Set E // IsFace (affinePolytope C) G ∧ G.Nonempty}) : Set E) =
      (fun x ↦ (minNormDual C x)⁻¹ • x) '' (F : Set E) := by
  ext y
  have hCone : PointedCone.hull ℝ (F : Set E) ≤ C := by
    have h := F.property.cone_isFaceOf
    rw [hull_eq_of_eq_sphere_inter_cone (P := Metric.sphere (0 : E) 1 ∩ (C : Set E)) rfl] at h
    exact h.le
  obtain ⟨D, -, -, hFeq⟩ := F.property
  have hval : ((sphericalFaceAffineOrderIso C hCne hSal hFG F :
      {G : Set E // IsFace (affinePolytope C) G ∧ G.Nonempty}) : Set E) =
      (PointedCone.hull ℝ (F : Set E) : Set E) ∩ affineHyperplane C := by
    change ((affineModelFaceOrderIso C hCne hSal hFG (sphericalFaceConeOrderIso C F) :
      {G : Set E // IsFace (affinePolytope C) G ∧ G.Nonempty}) : Set E) = _
    rw [affineModelFaceOrderIso_apply]; rfl
  rw [hval, hull_eq_of_eq_sphere_inter_cone hFeq]
  constructor
  · rintro ⟨hyD, hy1⟩
    have hy1' : minNormDual C y = 1 := hy1
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, map_zero] at hy1'; exact zero_ne_one hy1'
    refine ⟨‖y‖⁻¹ • y, hFeq.symm ▸ ⟨by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hny.le), inv_mul_cancel₀ hny.ne'],
      PointedCone.smul_mem D (inv_nonneg.mpr hny.le) hyD⟩, ?_⟩
    have hℓ : minNormDual C (‖y‖⁻¹ • y) = ‖y‖⁻¹ := by simp [map_smul, smul_eq_mul, hy1']
    simp [hℓ, smul_smul, mul_inv_cancel₀ hny.ne']
  · rintro ⟨x, hxF, rfl⟩
    have hxF' : x ∈ (F : Set E) := hxF; rw [hFeq] at hxF
    have hxC : x ∈ C := hCone (PointedCone.subset_hull hxF')
    have hnx : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hxF.1
    have hℓx := minNormDual_pos_of_mem_cone_ne_zero hCne hSal hFG hxC
      fun h0 ↦ by rw [h0, norm_zero] at hnx; exact zero_ne_one hnx
    refine ⟨PointedCone.smul_mem D (inv_nonneg.mpr hℓx.le) hxF.2, ?_⟩
    rw [mem_affineHyperplane_iff, map_smul, smul_eq_mul, inv_mul_cancel₀ hℓx.ne']

private lemma mem_intrinsicInterior_polytope_iff_not_mem_properFaces {Q : Set E}
    (hQ : IsPolytope Q) {y : E} :
    y ∈ intrinsicInterior ℝ Q ↔
      y ∈ Q ∧ ∀ G : Set E, IsFace Q G → G.Nonempty → G ≠ Q → y ∉ G := by
  refine ⟨fun hy ↦ ⟨intrinsicInterior_subset hy, fun G hG _ hne hyG ↦
    hne (hG.eq_of_mem_intrinsicInterior hyG hy)⟩, fun ⟨hyQ, hynot⟩ ↦ ?_⟩
  have hM : minimalFace Q y = Q := by_contra fun hne ↦
    hynot (minimalFace Q y) (isFace_minimalFace hQ hyQ) (minimalFace_nonempty Q y) hne
      (mem_minimalFace Q y)
  exact hM ▸ mem_intrinsicInterior_minimalFace hQ hyQ

/-- Relative-interior correspondence for the affine model: for `x ∈ Metric.sphere (0 : E) 1 ∩ C`,
`x ∈ sphericalRelint (Metric.sphere (0 : E) 1 ∩ C)` iff
`((minNormDual C x)⁻¹ • x) ∈ intrinsicInterior ℝ (affinePolytope C)`. -/
theorem mem_sphericalRelint_iff_mem_intrinsicInterior_affinePolytope {C : PointedCone ℝ E}
    (hCne : C ≠ ⊥) (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG)
    {x : E} (hx : x ∈ Metric.sphere (0 : E) 1 ∩ (C : Set E)) :
    x ∈ sphericalRelint (Metric.sphere (0 : E) 1 ∩ (C : Set E)) ↔
      (minNormDual C x)⁻¹ • x ∈ intrinsicInterior ℝ (affinePolytope C) := by
  let P : Set E := Metric.sphere (0 : E) 1 ∩ (C : Set E)
  let j := Module.finrank ℝ (Submodule.span ℝ (C : Set E)) - 1
  have hP : IsSphericalPolytope j P :=
    ⟨C, hSal, hFG, (Nat.sub_add_cancel (finrank_span_pos_of_fg_ne_bot hFG hCne)).symm, rfl⟩
  let Q : Set E := affinePolytope C
  let iso := sphericalFaceAffineOrderIso C hCne hSal hFG
  have hiso_top : iso ⟨P, IsSphericalFace.self hP⟩ =
      ⟨Q, isFace_self Q, nonempty_affinePolytope hCne hSal hFG⟩ := Subtype.ext <| by
    have hval : ((iso ⟨P, IsSphericalFace.self hP⟩ :
        {G : Set E // IsFace (affinePolytope C) G ∧ G.Nonempty}) : Set E) =
        (PointedCone.hull ℝ P : Set E) ∩ affineHyperplane C := by
      change ((affineModelFaceOrderIso C hCne hSal hFG
        (sphericalFaceConeOrderIso C ⟨P, IsSphericalFace.self hP⟩) :
        {G : Set E // IsFace (affinePolytope C) G ∧ G.Nonempty}) : Set E) = _
      rw [affineModelFaceOrderIso_apply]; rfl
    rw [hval, hull_eq_of_eq_sphere_inter_cone (P := P) rfl]; rfl
  have hiso_mem (F : {F : Set E // IsSphericalFace P F}) {z : E} (hz : z ∈ P) :
      (minNormDual C z)⁻¹ • z ∈ (iso F : Set E) ↔ z ∈ (F : Set E) := by
    have hval : (iso F : Set E) = (fun w ↦ (minNormDual C w)⁻¹ • w) '' (F : Set E) :=
      sphericalFaceAffineOrderIso_apply hCne hSal hFG F
    rw [hval]
    refine ⟨fun ⟨w, hwF, hwz⟩ ↦ ?_, fun hzF ↦ ⟨z, hzF, rfl⟩⟩
    have hweq : (⟨w, F.property.subset hP hwF⟩ : P) = ⟨z, hz⟩ :=
      (sphericalAffineHomeomorph C hCne hSal hFG).injective (Subtype.ext hwz)
    have hzw : w = z := congrArg Subtype.val hweq
    exact hzw ▸ hwF
  rw [sphericalRelint_eq_sdiff_iUnion_properFaces hP,
    mem_intrinsicInterior_polytope_iff_not_mem_properFaces
      (isPolytope_affinePolytope hCne hSal hFG)]
  simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and]
  have hyQ : (minNormDual C x)⁻¹ • x ∈ Q :=
    ((sphericalAffineHomeomorph C hCne hSal hFG ⟨x, hx⟩) : affinePolytope C).property
  refine and_congr ⟨fun _ ↦ hyQ, fun _ ↦ hx⟩
    ⟨fun hnot G hG hGne hGQ hyG ↦ ?_, fun hnot F ⟨hF, hFP⟩ hxF ↦ ?_⟩
  · let D := iso.symm ⟨G, hG, hGne⟩
    have hDP : (D : Set E) ≠ P := fun heq ↦ hGQ <| congrArg Subtype.val <| by
      have h1 : iso D = iso ⟨P, IsSphericalFace.self hP⟩ := congrArg iso (Subtype.ext heq)
      exact (iso.apply_symm_apply ⟨G, hG, hGne⟩).symm.trans (h1.trans hiso_top)
    exact hnot D.val ⟨D.property, hDP⟩ ((hiso_mem D hx).mp
      ((congrArg Subtype.val (iso.apply_symm_apply ⟨G, hG, hGne⟩)).symm ▸ hyG))
  · let G := iso ⟨F, hF⟩
    have hGQ : (G : Set E) ≠ Q := fun heq ↦ hFP <| congrArg Subtype.val <| iso.injective <|
      Subtype.ext (heq.trans (congrArg Subtype.val hiso_top).symm)
    exact hnot G.val G.property.1 G.property.2 hGQ ((hiso_mem ⟨F, hF⟩ hx).mpr hxF)

/-- The finite family of affine-model cells induced by `s` relative to `P`: all sections
`D ∩ affineHyperplane P.cone` of nonzero faces `D` of cones of `Q ∈ s`. -/
noncomputable def affineModelSubdivision {j : ℕ} (P : SphericalPolytope E j)
    (s : Finset (SphericalPolytope E j)) : Finset (Set E) := by
  classical
  let S : Set (Set E) := {F : Set E | ∃ Q ∈ s, ∃ D : PointedCone ℝ E,
    D.IsFaceOf Q.cone ∧ D ≠ ⊥ ∧ F = (D : Set E) ∩ affineHyperplane P.cone}
  have _ : ∀ Q : s, Finite (PointedCone.Face Q.val.cone) :=
    fun Q ↦ PointedCone.FG.finite_face Q.val.cone_fg
  let f : (Σ Q : s, PointedCone.Face Q.val.cone) → Set E :=
    fun p ↦ (p.2 : Set E) ∩ affineHyperplane P.cone
  have hSfin : S.Finite := (Set.finite_univ.image f).subset fun F ⟨Q, hQ, D, hD, _, hFeq⟩ ↦
    ⟨⟨⟨Q, hQ⟩, ⟨D, hD⟩⟩, Set.mem_univ _, hFeq.symm⟩
  exact hSfin.toFinset

/-- Membership characterization for `Convex.affineModelSubdivision`. -/
theorem mem_affineModelSubdivision_iff {j : ℕ} {P : SphericalPolytope E j}
    {s : Finset (SphericalPolytope E j)} {F : Set E} :
    F ∈ affineModelSubdivision P s ↔
      ∃ Q ∈ s, ∃ D : PointedCone ℝ E,
        D.IsFaceOf Q.cone ∧ D ≠ ⊥ ∧ F = (D : Set E) ∩ affineHyperplane P.cone := by
  classical simp [affineModelSubdivision]

omit [FiniteDimensional ℝ E] in
private lemma isFace_inter_coneSection_of_inter_face {C₁ C₂ D₁ D₂ : PointedCone ℝ E}
    (h₁FG : C₁.FG) (hD₁ : D₁.IsFaceOf C₁) (hD₂ : D₂.IsFaceOf C₂)
    (hcone₁ : (C₁ ⊓ C₂).IsFaceOf C₁) (ℓ : StrongDual ℝ E) :
    IsFace (coneSection D₁ ℓ) (coneSection D₁ ℓ ∩ coneSection D₂ ℓ) := by
  have hinf₁ : (D₁ ⊓ D₂).IsFaceOf D₁ := by
    have hc := ((hD₂.inf_of_le inf_le_right).trans hcone₁).inf_of_le hD₁.le
    rwa [show D₁ ⊓ ((C₁ ⊓ C₂) ⊓ D₂) = D₁ ⊓ D₂ from by
      ext z; simp only [Submodule.mem_inf]
      exact ⟨fun ⟨a, _, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨a, ⟨hD₁.le a, hD₂.le b⟩, b⟩⟩] at hc
  have hExp := (hinf₁.isExposed_of_fg (isFaceOf_fg_of_fg hD₁ h₁FG)).inter_of_subset
    (inter_subset_left : coneSection D₁ ℓ ⊆ (D₁ : Set E))
  have hEq : (D₁ ⊓ D₂ : Set E) ∩ coneSection D₁ ℓ = coneSection D₁ ℓ ∩ coneSection D₂ ℓ := by
    ext z; simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_coneSection_iff]; tauto
  exact isFace_iff.mpr (hEq ▸ hExp)

omit [FiniteDimensional ℝ E] in
private lemma cone_inter_isFaceOf_of_spherical {j : ℕ} {Q₁ Q₂ : SphericalPolytope E j}
    (h : IsSphericalFace (Q₁ : Set E) ((Q₁ : Set E) ∩ (Q₂ : Set E))) :
    (Q₁.cone ⊓ Q₂.cone).IsFaceOf Q₁.cone := by
  have hinter : (Q₁ : Set E) ∩ (Q₂ : Set E) =
      Metric.sphere (0 : E) 1 ∩ ((Q₁.cone ⊓ Q₂.cone : PointedCone ℝ E) : Set E) := by
    rw [Q₁.coe_eq_sphere_inter_cone, Q₂.coe_eq_sphere_inter_cone]
    ext z; simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_inf]; tauto
  simpa [hull_eq_of_eq_sphere_inter_cone hinter, Q₁.cone_def] using h.cone_isFaceOf

/-- A face-to-face spherical subdivision `s` of `P` induces a polyhedral subdivision
`IsPolyhedralSubdivision (affinePolytope P.cone) (affineModelSubdivision P s)`. -/
theorem isPolyhedralSubdivision_affineModelSubdivision {j : ℕ} {P : SphericalPolytope E j}
    {s : Finset (SphericalPolytope E j)} (hsub : IsSphericalSubdivision P s) :
    IsPolyhedralSubdivision (affinePolytope P.cone) (affineModelSubdivision P s) := by
  let ℓ := minNormDual P.cone
  have hℓP : ∀ x ∈ P.cone, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦
    minNormDual_pos_of_mem_cone_ne_zero P.cone_ne_bot P.cone_salient P.cone_fg hx hx0
  have hQcone (Q : SphericalPolytope E j) (hQs : Q ∈ s) : Q.cone ≤ P.cone :=
    Submodule.span_mono (hsub.subset_of_mem hQs)
  rw [isPolyhedralSubdivision_iff]
  refine ⟨fun F hF ↦ ?_, ?_, fun F hF G hG hGne ↦ ?_, fun F₁ h₁ F₂ h₂ ↦ ?_⟩
  · obtain ⟨Q, hQ, D, hD, hDne, rfl⟩ := mem_affineModelSubdivision_iff.mp hF
    exact ⟨isPolytope_coneSection (isFaceOf_fg_of_fg hD Q.cone_fg) ℓ fun x hx hx0 ↦
      hℓP x (hQcone Q hQ (hD.le hx)) hx0,
      coneSection_nonempty hDne ℓ fun x hx hx0 ↦ hℓP x (hQcone Q hQ (hD.le hx)) hx0⟩
  · refine Subset.antisymm (iUnion₂_subset fun F hF ↦ ?_) fun y ⟨hyP, hy1⟩ ↦ ?_
    · obtain ⟨Q, hQ, D, hD, -, rfl⟩ := mem_affineModelSubdivision_iff.mp hF
      exact inter_subset_inter_left _ (hD.le.trans (hQcone Q hQ))
    · have hy1' : ℓ y = 1 := hy1
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr fun h0 ↦ by
        rw [h0, map_zero] at hy1'; exact zero_ne_one hy1'
      have huP := coneSection_mem_to_sphere (C := P.cone) (ℓ := ℓ) ⟨hyP, hy1⟩
      rw [← P.coe_eq_sphere_inter_cone, hsub.1] at huP
      obtain ⟨Q, hQs, huQ⟩ := mem_iUnion₂.mp huP
      have hyQ : y ∈ Q.cone := by
        simpa [smul_inv_smul₀ hny.ne'] using
          PointedCone.smul_mem Q.cone hny.le (Q.mem_cone_of_mem huQ)
      exact mem_iUnion₂.mpr ⟨(Q.cone : Set E) ∩ affineHyperplane P.cone,
        mem_affineModelSubdivision_iff.mpr
          ⟨Q, hQs, Q.cone, PointedCone.IsFaceOf.refl _, Q.cone_ne_bot, rfl⟩, hyQ, hy1⟩
  · obtain ⟨Q, hQs, D, hD, -, rfl⟩ := mem_affineModelSubdivision_iff.mp hF
    have hℓD : ∀ x ∈ D, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦ hℓP x (hQcone Q hQs (hD.le hx)) hx0
    have hDG := isFaceOf_hull_of_isFace_coneSection ℓ hℓD hG
    have hDG_ne : PointedCone.hull ℝ G ≠ ⊥ := fun hbot ↦ by
      obtain ⟨y, hyG⟩ := hGne; have hy1 : ℓ y = 1 := (hG.subset hyG).2
      have hy0 : y ∈ (⊥ : PointedCone ℝ E) := hbot ▸ PointedCone.subset_hull hyG
      rw [(Submodule.mem_bot ℝ).mp hy0, map_zero] at hy1; exact zero_ne_one hy1
    have hGeq : G = (PointedCone.hull ℝ G : Set E) ∩ affineHyperplane P.cone :=
      (coneSection_hull_eq ℓ (fun y hy ↦ (hG.subset hy).2)
        (hG.convex (coneSection_convex D ℓ))).symm
    exact mem_affineModelSubdivision_iff.mpr
      ⟨Q, hQs, PointedCone.hull ℝ G, hDG.trans hD, hDG_ne, hGeq⟩
  · obtain ⟨Q₁, hQ₁, D₁, hD₁, -, rfl⟩ := mem_affineModelSubdivision_iff.mp h₁
    obtain ⟨Q₂, hQ₂, D₂, hD₂, -, rfl⟩ := mem_affineModelSubdivision_iff.mp h₂
    rcases (coneSection D₁ ℓ ∩ coneSection D₂ ℓ).eq_empty_or_nonempty with hempty | ⟨y, hy₁, hy₂⟩
    · change coneSection D₁ ℓ ∩ coneSection D₂ ℓ = ∅ at hempty
      exact ⟨(hempty ▸ isFace_empty _ : IsFace (coneSection D₁ ℓ) _),
        (hempty ▸ isFace_empty _ : IsFace (coneSection D₂ ℓ) _)⟩
    · have hu₁ := coneSection_mem_to_sphere hy₁; have hu₂ := coneSection_mem_to_sphere hy₂
      have hne : ((Q₁ : Set E) ∩ (Q₂ : Set E)).Nonempty := ⟨‖y‖⁻¹ • y,
        Q₁.coe_eq_sphere_inter_cone ▸ ⟨hu₁.1, hD₁.le hu₁.2⟩,
        Q₂.coe_eq_sphere_inter_cone ▸ ⟨hu₂.1, hD₂.le hu₂.2⟩⟩
      obtain ⟨hf₁, hf₂⟩ := hsub.2.2 Q₁ hQ₁ Q₂ hQ₂ hne
      have h2 := isFace_inter_coneSection_of_inter_face Q₂.cone_fg hD₂ hD₁
        (cone_inter_isFaceOf_of_spherical (inter_comm (Q₁ : Set E) (Q₂ : Set E) ▸ hf₂)) ℓ
      rw [inter_comm (coneSection D₂ ℓ) (coneSection D₁ ℓ)] at h2
      exact ⟨isFace_inter_coneSection_of_inter_face Q₁.cone_fg hD₁ hD₂
        (cone_inter_isFaceOf_of_spherical hf₁) ℓ, h2⟩

/-- Bidirectional subdivision correspondence: a finite family `s` of spherical `j`-polytopes is a
face-to-face spherical subdivision of `P` iff every `Q ∈ s` is contained in `P` and
`affineModelSubdivision P s` is a polyhedral subdivision of `affinePolytope P.cone`. -/
theorem isSphericalSubdivision_iff_isPolyhedralSubdivision {j : ℕ} {P : SphericalPolytope E j}
    {s : Finset (SphericalPolytope E j)} :
    IsSphericalSubdivision P s ↔
      (∀ Q ∈ s, (Q : Set E) ⊆ (P : Set E)) ∧
        IsPolyhedralSubdivision (affinePolytope P.cone) (affineModelSubdivision P s) := by
  refine ⟨fun hs ↦ ⟨fun Q hQ ↦ hs.subset_of_mem hQ,
    isPolyhedralSubdivision_affineModelSubdivision hs⟩, fun ⟨hsubP, hpoly⟩ ↦ ?_⟩
  let ℓ := minNormDual P.cone
  have hℓP : ∀ x ∈ P.cone, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦
    minNormDual_pos_of_mem_cone_ne_zero P.cone_ne_bot P.cone_salient P.cone_fg hx hx0
  have hQcone (Q : SphericalPolytope E j) (hQs : Q ∈ s) : Q.cone ≤ P.cone :=
    Submodule.span_mono (hsubP Q hQs)
  have hQmem (Q : SphericalPolytope E j) (hQs : Q ∈ s) :
      coneSection Q.cone ℓ ∈ affineModelSubdivision P s :=
    mem_affineModelSubdivision_iff.mpr
      ⟨Q, hQs, Q.cone, PointedCone.IsFaceOf.refl _, Q.cone_ne_bot, rfl⟩
  have hfaces : ∀ Q₁ ∈ s, ∀ Q₂ ∈ s, ((Q₁ : Set E) ∩ (Q₂ : Set E)).Nonempty →
      IsSphericalFace (Q₁ : Set E) ((Q₁ : Set E) ∩ (Q₂ : Set E)) ∧
        IsSphericalFace (Q₂ : Set E) ((Q₁ : Set E) ∩ (Q₂ : Set E)) := by
    intro Q₁ h₁ Q₂ h₂ hne
    obtain ⟨hf₁, hf₂⟩ := hpoly.2.2.2 _ (hQmem Q₁ h₁) _ (hQmem Q₂ h₂)
    have hℓ₁ : ∀ x ∈ Q₁.cone, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦ hℓP x (hQcone Q₁ h₁ hx) hx0
    have hℓ₂ : ∀ x ∈ Q₂.cone, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦ hℓP x (hQcone Q₂ h₂ hx) hx0
    have hhull_inf : PointedCone.hull ℝ (coneSection Q₁.cone ℓ ∩ coneSection Q₂.cone ℓ) =
        Q₁.cone ⊓ Q₂.cone := by
      rw [show coneSection Q₁.cone ℓ ∩ coneSection Q₂.cone ℓ = coneSection (Q₁.cone ⊓ Q₂.cone) ℓ
        from by ext x; simp only [mem_inter_iff, mem_coneSection_iff, Submodule.mem_inf]; tauto]
      exact hull_coneSection_eq_of_pos ℓ fun x hx hx0 ↦ hℓ₁ x hx.1 hx0
    have hf₁_cone : (Q₁.cone ⊓ Q₂.cone).IsFaceOf Q₁.cone :=
      hhull_inf ▸ isFaceOf_hull_of_isFace_coneSection ℓ hℓ₁ hf₁
    have hf₂_cone : (Q₁.cone ⊓ Q₂.cone).IsFaceOf Q₂.cone := by
      rw [← hhull_inf, inter_comm]
      exact isFaceOf_hull_of_isFace_coneSection ℓ hℓ₂ (inter_comm (coneSection Q₁.cone ℓ) _ ▸ hf₂)
    have hinter_sp : (Q₁ : Set E) ∩ (Q₂ : Set E) =
        Metric.sphere (0 : E) 1 ∩ ((Q₁.cone ⊓ Q₂.cone : PointedCone ℝ E) : Set E) := by
      rw [Q₁.coe_eq_sphere_inter_cone, Q₂.coe_eq_sphere_inter_cone]
      ext x; simp only [mem_inter_iff, SetLike.mem_coe, Submodule.mem_inf]; tauto
    have hne_inf : Q₁.cone ⊓ Q₂.cone ≠ ⊥ := sphere_inter_cone_nonempty_iff.mp (hinter_sp ▸ hne)
    exact ⟨⟨Q₁.cone ⊓ Q₂.cone, Q₁.cone_def ▸ hf₁_cone, hne_inf, hinter_sp⟩,
      ⟨Q₁.cone ⊓ Q₂.cone, Q₂.cone_def ▸ hf₂_cone, hne_inf, hinter_sp⟩⟩
  refine ⟨Subset.antisymm (fun x hxP ↦ ?_) (iUnion₂_subset hsubP), fun Q₁ h₁ Q₂ h₂ hne ↦ ?_, hfaces⟩
  · have hℓx := hℓP x (P.mem_cone_of_mem hxP) (P.ne_zero_of_mem hxP)
    have hy : (ℓ x)⁻¹ • x ∈ affinePolytope P.cone :=
      sphere_mem_to_coneSection ℓ hℓP (P.coe_eq_sphere_inter_cone ▸ hxP)
    obtain ⟨F, hF, hyF⟩ := mem_iUnion₂.mp (hpoly.biUnion_eq.symm ▸ hy)
    obtain ⟨Q, hQs, D, hDQ, -, rfl⟩ := mem_affineModelSubdivision_iff.mp hF
    have hxQ : x ∈ Q.cone := by
      simpa [smul_inv_smul₀ hℓx.ne'] using PointedCone.smul_mem Q.cone hℓx.le (hDQ.le hyF.1)
    exact mem_iUnion₂.mpr ⟨Q, hQs, Q.coe_eq_sphere_inter_cone.symm ▸ ⟨P.subset_sphere hxP, hxQ⟩⟩
  · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| by
      have hx12 : x ∈ (Q₁ : Set E) ∩ (Q₂ : Set E) := ⟨sphericalRelint_subset Q₁.isSphericalPolytope
        hx₁, sphericalRelint_subset Q₂.isSphericalPolytope hx₂⟩
      obtain ⟨hf₁, hf₂⟩ := hfaces Q₁ h₁ Q₂ h₂ ⟨x, hx12⟩
      exact SetLike.coe_injective ((hf₁.eq_of_inter_sphericalRelint_nonempty Q₁.isSphericalPolytope
        ⟨x, hx12, hx₁⟩).symm.trans (hf₂.eq_of_inter_sphericalRelint_nonempty Q₂.isSphericalPolytope
        ⟨x, hx12, hx₂⟩))

/-- Pullback of a polyhedral subdivision `𝒴` of `affinePolytope P.cone` to a finite set of
spherical `j`-polytopes, sending each `j`-dimensional cell `C ∈ 𝒴` to
`SphericalPolytope.ofCone (PointedCone.hull ℝ C) ...`. -/
noncomputable def sphericalSubdivisionOfAffine {j : ℕ} (P : SphericalPolytope E j)
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision (affinePolytope P.cone) 𝒴) :
    Finset (SphericalPolytope E j) := by
  classical
  exact (𝒴.filter fun C ↦ affineDim C = j).attach.image
    fun (C : {C : Set E // C ∈ 𝒴.filter fun C ↦ affineDim C = j}) ↦
      have hC𝒴 : C.val ∈ 𝒴 := (Finset.mem_filter.mp C.property).1
      have hCsub : C.val ⊆ affinePolytope P.cone := h𝒴.subset_of_mem hC𝒴
      have hCpoly : IsPolytope C.val := h𝒴.isPolytope_of_mem hC𝒴
      have hCle : PointedCone.hull ℝ C.val ≤ P.cone :=
        Submodule.span_le.mpr (hCsub.trans inter_subset_left)
      have hCFG : (PointedCone.hull ℝ C.val).FG := let ⟨S, hS⟩ := hCpoly
        ⟨S, hS ▸ le_antisymm (Submodule.span_mono (subset_convexHull ℝ (S : Set E)))
          (Submodule.span_le.mpr (convexHull_min PointedCone.subset_hull
            (PointedCone.hull ℝ (S : Set E)).convex))⟩
      have hDne : PointedCone.hull ℝ C.val ≠ ⊥ := fun hbot ↦ by
        obtain ⟨y, hy⟩ := h𝒴.nonempty_of_mem hC𝒴
        have hy1 : minNormDual P.cone y = 1 := (hCsub hy).2
        have hy0 : y ∈ (⊥ : PointedCone ℝ E) := hbot ▸ PointedCone.subset_hull hy
        rw [(Submodule.mem_bot ℝ).mp hy0, map_zero] at hy1; exact zero_ne_one hy1
      have hdim : Module.finrank ℝ (Submodule.span ℝ (PointedCone.hull ℝ C.val : Set E)) =
          j + 1 := by
        have h := affineDim_coneSection hDne hCFG (minNormDual P.cone) fun x hx hx0 ↦
          minNormDual_pos_of_mem_cone_ne_zero P.cone_ne_bot P.cone_salient P.cone_fg (hCle hx) hx0
        rw [coneSection_hull_eq (minNormDual P.cone) (fun y hy ↦ (hCsub hy).2) hCpoly.convex,
          (Finset.mem_filter.mp C.property).2] at h; exact h.symm
      SphericalPolytope.ofCone (PointedCone.hull ℝ C.val) (P.cone_salient.anti hCle) hCFG hdim

/-- Membership characterization for `Convex.sphericalSubdivisionOfAffine`. -/
@[simp, grind =] theorem mem_sphericalSubdivisionOfAffine_iff {j : ℕ} {P : SphericalPolytope E j}
    {𝒴 : Finset (Set E)} {h𝒴 : IsPolyhedralSubdivision (affinePolytope P.cone) 𝒴}
    {Q : SphericalPolytope E j} :
    Q ∈ sphericalSubdivisionOfAffine P h𝒴 ↔
      (Q : Set E) ⊆ (P : Set E) ∧ (Q.cone : Set E) ∩ affineHyperplane P.cone ∈ 𝒴 := by
  classical
  let ℓ := minNormDual P.cone
  have hℓP : ∀ x ∈ P.cone, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦
    minNormDual_pos_of_mem_cone_ne_zero P.cone_ne_bot P.cone_salient P.cone_fg hx hx0
  simp only [sphericalSubdivisionOfAffine, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨C, hCfilt, rfl⟩
    have hC𝒴 : C ∈ 𝒴 := (Finset.mem_filter.mp hCfilt).1
    have hCsub : C ⊆ affinePolytope P.cone := h𝒴.subset_of_mem hC𝒴
    have hCle : PointedCone.hull ℝ C ≤ P.cone :=
      Submodule.span_le.mpr (hCsub.trans inter_subset_left)
    have hsec : ((PointedCone.hull ℝ C : Set E) ∩ affineHyperplane P.cone) = C :=
      coneSection_hull_eq ℓ (fun y hy ↦ (hCsub hy).2) (h𝒴.isPolytope_of_mem hC𝒴).convex
    refine ⟨by rw [SphericalPolytope.coe_ofCone, P.coe_eq_sphere_inter_cone]
               exact inter_subset_inter_right _ hCle, ?_⟩
    rw [SphericalPolytope.cone_ofCone, hsec]; exact hC𝒴
  · rintro ⟨hQP, hsec𝒴⟩
    have hℓQ : ∀ x ∈ Q.cone, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦
      hℓP x (Submodule.span_mono hQP hx) hx0
    have hceq : (Q.cone : Set E) ∩ affineHyperplane P.cone = coneSection Q.cone ℓ := rfl
    have hdimC : affineDim ((Q.cone : Set E) ∩ affineHyperplane P.cone) = j := by
      have h := affineDim_coneSection Q.cone_ne_bot Q.cone_fg ℓ hℓQ
      rw [Q.finrank_span_cone, ← hceq] at h; omega
    refine ⟨(Q.cone : Set E) ∩ affineHyperplane P.cone, Finset.mem_filter.mpr ⟨hsec𝒴, hdimC⟩, ?_⟩
    exact SetLike.coe_injective (by rw [SphericalPolytope.coe_ofCone, hceq,
      hull_coneSection_eq_of_pos ℓ hℓQ, ← Q.coe_eq_sphere_inter_cone])

private lemma exists_mem_sphericalSubdivisionOfAffine_of_topCell {j : ℕ}
    {P : SphericalPolytope E j} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision (affinePolytope P.cone) 𝒴) {C : Set E}
    (hC𝒴 : C ∈ 𝒴) (hCdim : affineDim C = j) :
    ∃ Q ∈ sphericalSubdivisionOfAffine P h𝒴, (Q.cone : Set E) ∩ affineHyperplane P.cone = C := by
  classical
  obtain ⟨Q, hQmem, hQeq⟩ : ∃ Q ∈ sphericalSubdivisionOfAffine P h𝒴,
      Q.cone = PointedCone.hull ℝ C := by
    simp only [sphericalSubdivisionOfAffine, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    exact ⟨_, ⟨C, Finset.mem_filter.mpr ⟨hC𝒴, hCdim⟩, rfl⟩, SphericalPolytope.cone_ofCone _ _ _ _⟩
  exact ⟨Q, hQmem, hQeq ▸ coneSection_hull_eq (minNormDual P.cone)
    (fun y hy ↦ (h𝒴.subset_of_mem hC𝒴 hy).2) (h𝒴.isPolytope_of_mem hC𝒴).convex⟩

/-- Applying `affineModelSubdivision` to `sphericalSubdivisionOfAffine P h𝒴` recovers `𝒴`. -/
@[simp] theorem affineModelSubdivision_sphericalSubdivisionOfAffine {j : ℕ}
    (P : SphericalPolytope E j) {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision (affinePolytope P.cone) 𝒴) :
    affineModelSubdivision P (sphericalSubdivisionOfAffine P h𝒴) = 𝒴 := by
  let ℓ := minNormDual P.cone
  have hℓP : ∀ x ∈ P.cone, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦
    minNormDual_pos_of_mem_cone_ne_zero P.cone_ne_bot P.cone_salient P.cone_fg hx hx0
  have hPpoly := isPolytope_affinePolytope P.cone_ne_bot P.cone_salient P.cone_fg
  have hPdim : affineDim (affinePolytope P.cone) = j := by
    have h := affineDim_affinePolytope P.cone_ne_bot P.cone_salient P.cone_fg
    rw [P.finrank_span_cone] at h; omega
  ext F; rw [mem_affineModelSubdivision_iff]; constructor
  · rintro ⟨Q, hQ, D, hDQ, hDne, rfl⟩
    obtain ⟨hQP, hQ𝒴⟩ := mem_sphericalSubdivisionOfAffine_iff.mp hQ
    let C := (Q.cone : Set E) ∩ affineHyperplane P.cone
    have hExp := (hDQ.isExposed_of_fg Q.cone_fg).inter_of_subset (inter_subset_left : C ⊆ Q.cone)
    have hEq : (D : Set E) ∩ C = (D : Set E) ∩ affineHyperplane P.cone := by
      ext x; simp only [C, mem_inter_iff, SetLike.mem_coe, mem_affineHyperplane_iff]
      exact ⟨fun ⟨hxD, _, hx1⟩ ↦ ⟨hxD, hx1⟩, fun ⟨hxD, hx1⟩ ↦ ⟨hxD, hDQ.le hxD, hx1⟩⟩
    exact h𝒴.face_mem hQ𝒴 (isFace_iff.mpr (hEq ▸ hExp))
      (coneSection_nonempty hDne ℓ fun x hx hx0 ↦ hℓP x (Submodule.span_mono hQP (hDQ.le hx)) hx0)
  · intro hF𝒴
    obtain ⟨C, hC𝒴, hCdim, hFC⟩ := h𝒴.exists_topCell_superset hPpoly hF𝒴
    obtain ⟨Q, hQmem, hQsec⟩ :=
      exists_mem_sphericalSubdivisionOfAffine_of_topCell h𝒴 hC𝒴 (hPdim ▸ hCdim)
    have hQP_cone : Q.cone ≤ P.cone :=
      Submodule.span_mono (mem_sphericalSubdivisionOfAffine_iff.mp hQmem).1
    have hCF : IsFace (coneSection Q.cone ℓ) F := by
      change IsFace ((Q.cone : Set E) ∩ affineHyperplane P.cone) F
      rw [hQsec]; simpa [inter_eq_right.mpr hFC] using h𝒴.isFace_inter_left hC𝒴 hF𝒴
    have hDF := isFaceOf_hull_of_isFace_coneSection ℓ (fun x hx hx0 ↦ hℓP x (hQP_cone hx) hx0) hCF
    have hDFne : PointedCone.hull ℝ F ≠ ⊥ := fun hbot ↦ by
      obtain ⟨y, hy⟩ := h𝒴.nonempty_of_mem hF𝒴; have hy1 : ℓ y = 1 := (h𝒴.subset_of_mem hF𝒴 hy).2
      rw [(Submodule.mem_bot ℝ).mp (hbot ▸ PointedCone.subset_hull hy : y ∈ (⊥ : PointedCone ℝ E)),
        map_zero] at hy1; exact zero_ne_one hy1
    exact ⟨Q, hQmem, PointedCone.hull ℝ F, hDF, hDFne, (coneSection_hull_eq ℓ
      (fun y hy ↦ (h𝒴.subset_of_mem hF𝒴 hy).2) (h𝒴.isPolytope_of_mem hF𝒴).convex).symm⟩

/-- Any polyhedral subdivision `𝒴` of `affinePolytope P.cone` pulls back via
`sphericalSubdivisionOfAffine P h𝒴` to a face-to-face spherical subdivision of `P`. -/
theorem isSphericalSubdivision_sphericalSubdivisionOfAffine {j : ℕ} (P : SphericalPolytope E j)
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision (affinePolytope P.cone) 𝒴) :
    IsSphericalSubdivision P (sphericalSubdivisionOfAffine P h𝒴) :=
  isSphericalSubdivision_iff_isPolyhedralSubdivision.mpr
    ⟨fun _ hQ ↦ (mem_sphericalSubdivisionOfAffine_iff.mp hQ).1,
     by rw [affineModelSubdivision_sphericalSubdivisionOfAffine]; exact h𝒴⟩

/-- Pulling back `affineModelSubdivision P s` via `sphericalSubdivisionOfAffine` recovers `s` for
every face-to-face spherical subdivision `s` of `P`. -/
@[simp] theorem sphericalSubdivisionOfAffine_affineModelSubdivision {j : ℕ}
    {P : SphericalPolytope E j} {s : Finset (SphericalPolytope E j)}
    (hs : IsSphericalSubdivision P s) :
    sphericalSubdivisionOfAffine P (isPolyhedralSubdivision_affineModelSubdivision hs) = s := by
  let ℓ := minNormDual P.cone
  have hℓP : ∀ x ∈ P.cone, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦
    minNormDual_pos_of_mem_cone_ne_zero P.cone_ne_bot P.cone_salient P.cone_fg hx hx0
  ext Q; rw [mem_sphericalSubdivisionOfAffine_iff]
  refine ⟨fun ⟨hQP, hQmem⟩ ↦ ?_, fun hQs ↦ ⟨hs.subset_of_mem hQs, mem_affineModelSubdivision_iff.mpr
    ⟨Q, hQs, Q.cone, PointedCone.IsFaceOf.refl _, Q.cone_ne_bot, rfl⟩⟩⟩
  obtain ⟨R, hRs, D, hDR, -, hEq⟩ := mem_affineModelSubdivision_iff.mp hQmem
  have hQP_cone : Q.cone ≤ P.cone := Submodule.span_mono hQP
  have hRP_cone : R.cone ≤ P.cone := Submodule.span_mono (hs.subset_of_mem hRs)
  have hQD : Q.cone = D := by
    rw [← hull_coneSection_eq_of_pos ℓ (fun x hx hx0 ↦ hℓP x (hQP_cone hx) hx0),
      ← hull_coneSection_eq_of_pos ℓ (fun x hx hx0 ↦ hℓP x (hRP_cone (hDR.le hx)) hx0)]
    exact congrArg (PointedCone.hull ℝ) hEq
  have hspan : Submodule.span ℝ (D : Set E) = Submodule.span ℝ (R.cone : Set E) := by
    have _ : Module.Finite ℝ (Submodule.span ℝ (R.cone : Set E)) :=
      (Submodule.fg_iff_finiteDimensional _).mp (submodule_fg_span_of_cone_fg R.cone_fg)
    exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono hDR.le)
      (by rw [← hQD, Q.finrank_span_cone, R.finrank_span_cone])
  obtain ⟨f, -, hf_iff⟩ := hDR.exists_nonneg_linear_zero_iff R.cone_fg
  have hDR_eq : D = R.cone := le_antisymm hDR.le fun x hxR ↦ (hf_iff x hxR).mp <|
    LinearMap.mem_ker.mp ((Submodule.span_le.mpr fun y hy ↦ (hf_iff y (hDR.le hy)).mpr hy)
      (hspan ▸ Submodule.subset_span hxR))
  exact (SetLike.coe_injective
    (by rw [Q.coe_eq_sphere_inter_cone, R.coe_eq_sphere_inter_cone, hQD, hDR_eq]) : Q = R) ▸ hRs

end AffineModel

/-! ### 3. Concrete `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- The minimum-norm point of `sphericalConv orthantConeFinTwo` is `(1/2, 1/2)`. -/
theorem minNormPoint_orthantConeFinTwo :
    minNormPoint orthantConeFinTwo = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have he (i : Fin 2) : EuclideanSpace.single i (1 : ℝ) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ (orthantConeFinTwo : Set _) :=
    ⟨by rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]; simp,
      mem_orthantConeFinTwo_iff.mpr (by fin_cases i <;> simp)⟩
  have hq_eq : q = (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp [q]
  have hq_mem : q ∈ sphericalConv orthantConeFinTwo := hq_eq ▸ (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (he 0)) (subset_convexHull ℝ _ (he 1))
    (by norm_num) (by norm_num) (by norm_num)
  have hsum_ge : ∀ w ∈ sphericalConv orthantConeFinTwo, 1 ≤ w 0 + w 1 := by
    refine convexHull_min (fun x hx ↦ ?_)
      (show Convex ℝ {w : EuclideanSpace ℝ (Fin 2) | 1 ≤ w 0 + w 1} from
        (convex_Ici (1 : ℝ)).linear_preimage
          ({ toFun := fun w ↦ w 0 + w 1, map_add' := fun _ _ ↦ by simp; ring,
             map_smul' := fun _ _ ↦ by simp; ring } : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))
    have hnx : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx.1
    have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hnx; rw [EuclideanSpace.norm_sq_eq] at h
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
    have hxnn := mem_orthantConeFinTwo_iff.mp hx.2
    change 1 ≤ x 0 + x 1; by_contra hnot
    have hlt : (x 0 + x 1) ^ 2 < 1 := by nlinarith [not_le.mp hnot, add_nonneg hxnn.1 hxnn.2]
    exact hlt.not_ge (by nlinarith [mul_nonneg hxnn.1 hxnn.2])
  have hq_norm_sq : ‖q‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q]; norm_num
  have hmin : ∀ w ∈ sphericalConv orthantConeFinTwo, ‖q‖ ≤ ‖w‖ := fun w hw ↦ by
    refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg w) ?_
    rw [← sq, ← sq, hq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [hsum_ge w hw, sq_nonneg (w 0 - w 1)]
  exact (eq_minNormPoint_of_norm_le orthantConeFinTwo_ne_bot salient_orthantConeFinTwo
    fg_orthantConeFinTwo hq_mem hmin).symm

/-- Explicit evaluation: `minNormDual orthantConeFinTwo x = x 0 + x 1`. -/
theorem minNormDual_orthantConeFinTwo_apply (x : EuclideanSpace ℝ (Fin 2)) :
    minNormDual orthantConeFinTwo x = x 0 + x 1 := by
  rw [minNormDual_apply, minNormPoint_orthantConeFinTwo]
  have hnorm_sq : ‖(WithLp.toLp 2 ![1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  have hinner : ⟪(WithLp.toLp 2 ![1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)), x⟫ =
      (1 / 2) * (x 0 + x 1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]; ring
  rw [hnorm_sq, hinner]; ring

/-- The affine polytope of `orthantConeFinTwo` is the segment joining `(1, 0)` and `(0, 1)`. -/
theorem affinePolytope_orthantConeFinTwo :
    affinePolytope orthantConeFinTwo =
      segment ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  ext x; rw [mem_affinePolytope_iff, mem_orthantConeFinTwo_iff, minNormDual_orthantConeFinTwo_apply,
    segment_eq_image]; simp only [Set.mem_image, Set.mem_Icc]
  refine ⟨fun ⟨⟨hx0, hx1⟩, hsum⟩ ↦ ⟨x 1, ⟨hx1, by linarith⟩, by
    ext i; fin_cases i
    · simp; linarith
    · simp⟩, fun ⟨t, ⟨ht0, ht1⟩, h⟩ ↦ ?_⟩
  subst h; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue]
  norm_num; exact ⟨ht1, ht0⟩

end Witness
end Convex
