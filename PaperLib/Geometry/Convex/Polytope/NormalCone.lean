module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Supporting Faces, Polytope Facets, and Normal Cones

Inner-product geometry of supporting faces, intrinsic facets, simplex faces, and normal cones of
convex sets and convex polytopes, built directly on `Convex.IsPolytope`, `Convex.IsFace`,
`Convex.IsFacet`, `Convex.affineDim`, `Convex.IsSimplex`, and `ConvexBody.supportFace`:

- **Supporting faces (`Convex.supportFaceSet`)**: compactness, nonemptiness, convexity,
  exposedness (`IsFace`), scaling, translation, negation, Minkowski additivity
  $F(K + L, u) = F(K, u) + F(L, u)$, equivariance under linear isometries and adjoint linear maps
  $F(T(K), u) = T(F(K, T^\dagger u))$, Riesz characterization of nonempty faces, and bridges to
  `ConvexBody.supportFace` and `ConvexBody.innerSupportFun`.
- **Intrinsic facets and simplex faces**: codimension-one characterization and affine invariance of
  `Convex.IsFacet`, finiteness of facets (`IsPolytope.finite_facets`), polytopality of simplices
  (`IsSimplex.isPolytope`), face classification of simplices (`isFace_closedSimplex_iff`), and
  simpliciality of nonempty simplex faces in their affine spans.
- **Normal cones (`Convex.normalCone`)**: closedness, convexity, cone closure, antitonicity,
  orthogonality to `vectorSpan ℝ F`, lineality $N_K(F) \cap (-N_K(F)) = (\mathrm{dir}\,K)^\perp$,
  salience when `(interior K).Nonempty`, and affine/isometric equivariance.
- **Fundamental polytope normal-cone theorems**: relative-interior characterization
  $u \in \mathrm{ri}(N_P(F)) \iff F = F(P, u)$, orthogonal span
  $\mathrm{span}_{\mathbb{R}}(N_P(F)) = \mathrm{dir}(N_P(F)) = (\mathrm{dir}\,F)^\perp$ and
  dimension complementarity $\dim N_P(F) + \dim F = \dim E$, unique outward unit facet normals,
  and facet halfspace intersection, together with concrete witnesses on $[0, 1] \subset \mathbb{R}$
  and $\mathbb{R}^2$ and a non-salience sharpness witness without nonempty interior.

## Main declarations

- `Convex.supportFaceSet`, `Convex.isFace_supportFaceSet`, `Convex.supportFaceSet_add`,
  `Convex.supportFaceSet_image_linearMap`, `Convex.isFace_iff_exists_supportFaceSet`.
- `Convex.isFacet_iff_finrank_vectorSpan`, `Convex.isFacet_image_affineEquiv`,
  `Convex.IsPolytope.finite_facets`, `Convex.IsSimplex.isPolytope`,
  `Convex.isFace_closedSimplex_iff`, `Convex.IsSimplex.exists_affineSimplex_of_isFace`,
  `Convex.IsSimplex.isSimplex_preimage_of_isFace`.
- `Convex.normalCone`, `Convex.convex_normalCone`, `Convex.isClosed_normalCone`,
  `Convex.normalCone_subset_orthogonal_vectorSpan`,
  `Convex.normalCone_inter_neg_eq_orthogonal_vectorSpan`,
  `Convex.normalCone_inter_neg_eq_singleton_zero`.
- `Convex.IsPolytope.mem_intrinsicInterior_normalCone_iff`,
  `Convex.IsPolytope.span_normalCone_eq_orthogonal_vectorSpan`,
  `Convex.IsPolytope.finrank_vectorSpan_normalCone`,
  `Convex.IsPolytope.existsUnique_unit_normal_of_isFacet`,
  `Convex.IsPolytope.normalCone_eq_ray_and_supportFaceSet_of_isFacet`,
  `Convex.IsPolytope.eq_iInter_facet_normalCone_halfspace`,
  `Convex.IsPolytope.eq_iInter_facet_halfspace`.

## References

* Damjan Škulj, *Normal cones corresponding to credal sets of lower probabilities*,
  arXiv:2201.10161 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Supporting faces of sets -/

section SupportFaceSetBasic

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **supporting face** of a set `K` in direction `u`: the subset of points in `K` maximizing
`y ↦ ⟪y, u⟫`. -/
def supportFaceSet (K : Set E) (u : E) : Set E := {x ∈ K | ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫}

/-- Definitional unfolding of `Convex.supportFaceSet`. -/
theorem supportFaceSet_def (K : Set E) (u : E) :
    supportFaceSet K u = {x ∈ K | ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫} := rfl

/-- Membership characterization for `Convex.supportFaceSet`. -/
@[simp, grind =]
theorem mem_supportFaceSet_iff {K : Set E} {u x : E} :
    x ∈ supportFaceSet K u ↔ x ∈ K ∧ ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫ := Iff.rfl

/-- Every supporting face of `K` is contained in `K`. -/
theorem supportFaceSet_subset (K : Set E) (u : E) : supportFaceSet K u ⊆ K := fun _ hx ↦ hx.1

/-- The supporting face of `∅` in any direction is `∅`. -/
@[simp] theorem supportFaceSet_empty (u : E) : supportFaceSet (∅ : Set E) u = ∅ := by ext; simp

/-- The supporting face of `K` in direction `0` is `K`. -/
@[simp] theorem supportFaceSet_zero (K : Set E) : supportFaceSet K 0 = K := by ext; simp

private lemma supportFaceSet_image_of_inner_eq {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f : E → F} {u : F} {v : E} (h : ∀ x : E, ⟪f x, u⟫ = ⟪x, v⟫)
    (K : Set E) : supportFaceSet (f '' K) u = f '' supportFaceSet K v := by
  ext z; simp only [mem_supportFaceSet_iff, mem_image]
  constructor
  · rintro ⟨⟨x, hxK, rfl⟩, hmax⟩
    exact ⟨x, ⟨hxK, fun y hyK ↦ by rw [← h y, ← h x]; exact hmax (f y) ⟨y, hyK, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hxK, hmax⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    rintro _ ⟨y, hyK, rfl⟩; rw [h y, h x]; exact hmax y hyK

/-- The supporting face of a convex set in any direction is convex. -/
theorem convex_supportFaceSet {K : Set E} (hK : Convex ℝ K) (u : E) :
    Convex ℝ (supportFaceSet K u) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hK hx.1 hy.1 ha hb hab, fun z hz ↦ ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left (hx.2 z hz) ha
  have h2 := mul_le_mul_of_nonneg_left (hy.2 z hz) hb
  have h3 : a * ⟪z, u⟫ + b * ⟪z, u⟫ = ⟪z, u⟫ := by rw [← add_mul, hab, one_mul]
  linarith

/-- Every supporting face `supportFaceSet K u` is an exposed face of `K`. -/
theorem isFace_supportFaceSet (K : Set E) (u : E) : IsFace K (supportFaceSet K u) := by
  intro _; refine ⟨innerSL ℝ u, ?_⟩
  ext x; simp only [mem_supportFaceSet_iff, Set.mem_ofPred_eq, innerSL_apply_apply,
    real_inner_comm u]

/-- Scaling the direction by a positive real leaves the supporting face unchanged. -/
theorem supportFaceSet_smul_dir_of_pos (K : Set E) (u : E) {r : ℝ} (hr : 0 < r) :
    supportFaceSet K (r • u) = supportFaceSet K u := by
  ext x; simp only [mem_supportFaceSet_iff, real_inner_smul_right]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ mul_le_mul_iff_right₀ hr

/-- Positive scaling of a set commutes with taking supporting faces. -/
theorem supportFaceSet_smul_pos (K : Set E) (u : E) {r : ℝ} (hr : 0 < r) :
    supportFaceSet (r • K) u = r • supportFaceSet K u := by
  have h := supportFaceSet_image_of_inner_eq (f := fun x : E ↦ r • x) (u := u) (v := r • u)
    (fun x ↦ by rw [real_inner_smul_left, real_inner_smul_right]) K
  simpa [supportFaceSet_smul_dir_of_pos K u hr] using h

/-- Translation commutes with taking supporting faces. -/
theorem supportFaceSet_vadd (K : Set E) (v u : E) :
    supportFaceSet (v +ᵥ K) u = v +ᵥ supportFaceSet K u := by
  ext z; simp only [mem_supportFaceSet_iff, mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨⟨x, hxK, rfl⟩, hmax⟩
    refine ⟨x, ⟨hxK, fun y hyK ↦ ?_⟩, rfl⟩
    have h := hmax (v + y) ⟨y, hyK, rfl⟩; rw [inner_add_left, inner_add_left] at h; linarith
  · rintro ⟨x, ⟨hxK, hmax⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    rintro _ ⟨y, hyK, rfl⟩; rw [inner_add_left, inner_add_left]; linarith [hmax y hyK]

/-- Negation reverses the supporting direction: `supportFaceSet (-K) u = -supportFaceSet K (-u)`. -/
theorem supportFaceSet_neg (K : Set E) (u : E) :
    supportFaceSet (-K) u = -supportFaceSet K (-u) := by
  have h := supportFaceSet_image_of_inner_eq (f := fun x : E ↦ -x) (u := u) (v := -u)
    (fun x ↦ by rw [inner_neg_left, inner_neg_right]) K
  simpa [Set.image_neg_eq_neg] using h

/-- Linear isometry equivalences intertwine supporting faces. -/
theorem supportFaceSet_image_linearIsometryEquiv {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (K : Set E) (u : F) :
    supportFaceSet (e '' K) u = e '' supportFaceSet K (e.symm u) :=
  supportFaceSet_image_of_inner_eq (fun x ↦ by
    rw [← e.inner_map_map x (e.symm u), LinearIsometryEquiv.apply_symm_apply]) K

/-- Minkowski additivity of supporting faces whenever both summand supporting faces are nonempty. -/
theorem supportFaceSet_add_of_nonempty {K L : Set E} {u : E}
    (hK : (supportFaceSet K u).Nonempty) (hL : (supportFaceSet L u).Nonempty) :
    supportFaceSet (K + L) u = supportFaceSet K u + supportFaceSet L u := by
  obtain ⟨x₀, hx₀K, hx₀max⟩ := hK; obtain ⟨y₀, hy₀L, hy₀max⟩ := hL
  ext z; simp only [mem_supportFaceSet_iff, Set.mem_add]
  constructor
  · rintro ⟨⟨x, hxK, y, hyL, rfl⟩, hmax⟩
    have hxy := hmax (x₀ + y₀) ⟨x₀, hx₀K, y₀, hy₀L, rfl⟩
    rw [inner_add_left, inner_add_left] at hxy
    exact ⟨x, ⟨hxK, fun x' hx'K ↦ by linarith [hx₀max x hxK, hy₀max y hyL, hx₀max x' hx'K]⟩,
      y, ⟨hyL, fun y' hy'L ↦ by linarith [hx₀max x hxK, hy₀max y hyL, hy₀max y' hy'L]⟩, rfl⟩
  · rintro ⟨x, ⟨hxK, hxmax⟩, y, ⟨hyL, hymax⟩, rfl⟩
    refine ⟨⟨x, hxK, y, hyL, rfl⟩, ?_⟩
    rintro _ ⟨x', hx'K, y', hy'L, rfl⟩
    rw [inner_add_left, inner_add_left]; exact add_le_add (hxmax x' hx'K) (hymax y' hy'L)

end SupportFaceSetBasic

section SupportFaceSetCompact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every nonempty compact set has a nonempty supporting face in every direction. -/
theorem supportFaceSet_nonempty {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) (u : E) :
    (supportFaceSet K u).Nonempty := by
  have hcont : Continuous fun x : E ↦ ⟪x, u⟫ := continuous_id.inner continuous_const
  obtain ⟨x, hxK, hxmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
  exact ⟨x, hxK, fun y hyK ↦ hxmax hyK⟩

/-- The supporting face of a compact set is compact. -/
theorem isCompact_supportFaceSet {K : Set E} (hK : IsCompact K) (u : E) :
    IsCompact (supportFaceSet K u) := (isFace_supportFaceSet K u).isCompact hK

/-- Minkowski additivity of supporting faces for nonempty compact sets. -/
theorem supportFaceSet_add {K L : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    (hL : IsCompact L) (hLne : L.Nonempty) (u : E) :
    supportFaceSet (K + L) u = supportFaceSet K u + supportFaceSet L u :=
  supportFaceSet_add_of_nonempty (supportFaceSet_nonempty hK hKne u)
    (supportFaceSet_nonempty hL hLne u)

/-- Bridge to `ConvexBody.supportFace` via `innerSL ℝ u`. -/
theorem supportFaceSet_coe_eq_supportFace_innerSL (K : ConvexBody E) (u : E) :
    supportFaceSet (K : Set E) u = K.supportFace (innerSL ℝ u) := by
  ext x
  simp only [mem_supportFaceSet_iff, ConvexBody.mem_supportFace, SetLike.mem_coe,
    innerSL_apply_apply]
  refine and_congr_right fun hxK ↦ ⟨fun hmax ↦ le_antisymm (K.apply_le_supportFun (innerSL ℝ u) hxK)
      (K.supportFun_le_iff.mpr fun y hy ↦ by simpa [real_inner_comm] using hmax y hy),
    fun heq y hyK ↦ ?_⟩
  have hle : ⟪u, y⟫ ≤ K.supportFun (innerSL ℝ u) := K.apply_le_supportFun (innerSL ℝ u) hyK
  rw [real_inner_comm y u] at hle; rw [real_inner_comm x u] at heq; linarith

/-- Bridge to `ConvexBody.supportFace` via the Riesz isomorphism `InnerProductSpace.toDual`. -/
theorem supportFaceSet_coe_eq_supportFace_toDual [CompleteSpace E] (K : ConvexBody E) (u : E) :
    supportFaceSet (K : Set E) u = K.supportFace (InnerProductSpace.toDual ℝ E u) :=
  supportFaceSet_coe_eq_supportFace_innerSL K u

/-- Bridge to `ConvexBody.innerSupportFun`: `x ∈ supportFaceSet K u` iff `x ∈ K` and
`⟪x, u⟫ = K.innerSupportFun u`. -/
theorem mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun (K : ConvexBody E) (u x : E) :
    x ∈ supportFaceSet (K : Set E) u ↔ x ∈ K ∧ ⟪x, u⟫ = K.innerSupportFun u := by
  simp only [mem_supportFaceSet_iff, SetLike.mem_coe]
  refine and_congr_right fun hxK ↦ ⟨fun hmax ↦ le_antisymm (K.inner_le_innerSupportFun u hxK)
      (K.innerSupportFun_le_iff.mpr fun y hy ↦ hmax y hy),
    fun heq y hyK ↦ heq ▸ K.inner_le_innerSupportFun u hyK⟩

/-- Riesz characterization of nonempty exposed faces in a real Hilbert space: a nonempty subset `F`
is a face of `K` iff `F = supportFaceSet K u` for some `u : E`. -/
theorem isFace_iff_exists_supportFaceSet [CompleteSpace E] {K F : Set E} (hFne : F.Nonempty) :
    IsFace K F ↔ ∃ u : E, F = supportFaceSet K u := by
  refine ⟨fun hF ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ isFace_supportFaceSet K u⟩
  obtain ⟨l, hl⟩ := hF hFne
  let u : E := (InnerProductSpace.toDual ℝ E).symm l
  have hu (z : E) : ⟪z, u⟫ = l z := by
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
  exact ⟨u, by rw [hl]; ext x; simp only [Set.mem_ofPred_eq, mem_supportFaceSet_iff, hu]⟩

/-- Equivariance of supporting faces under continuous linear maps between real Hilbert spaces. -/
theorem supportFaceSet_image_continuousLinearMap {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (T : E →L[ℝ] F) (K : Set E) (u : F) :
    supportFaceSet (T '' K) u = T '' supportFaceSet K (T.adjoint u) :=
  supportFaceSet_image_of_inner_eq (fun x ↦ (ContinuousLinearMap.adjoint_inner_right T x u).symm) K

/-- Equivariance of supporting faces under linear maps between finite-dimensional real inner
product spaces. -/
theorem supportFaceSet_image_linearMap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F) (K : Set E) (u : F) :
    supportFaceSet (T '' K) u = T '' supportFaceSet K (LinearMap.adjoint T u) :=
  supportFaceSet_image_of_inner_eq (fun x ↦ (LinearMap.adjoint_inner_right T x u).symm) K

end SupportFaceSetCompact

/-! ### 2. Intrinsic facets and simplex face structure -/

section FacetAPI

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Codimension-one characterization of `Convex.IsFacet`: `F ≠ P` is automatic from the finrank
equation `Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ P)`. -/
theorem isFacet_iff_finrank_vectorSpan {P F : Set E} :
    IsFacet P F ↔ IsFace P F ∧ F.Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ P) := by
  rw [isFacet_iff, affineDim_def, affineDim_def]
  exact ⟨fun ⟨hF, hne, _, hdim⟩ ↦ ⟨hF, hne, hdim⟩,
    fun ⟨hF, hne, hdim⟩ ↦ ⟨hF, hne, fun hEq ↦ by rw [hEq] at hdim; omega, hdim⟩⟩

/-- Every facet of `P` is a face of `P`. -/
theorem IsFacet.isFace {P F : Set E} (h : IsFacet P F) : IsFace P F := h.1

/-- Every facet of `P` is nonempty. -/
theorem IsFacet.nonempty {P F : Set E} (h : IsFacet P F) : F.Nonempty := h.2.1

/-- Every facet of `P` is distinct from `P`. -/
theorem IsFacet.ne {P F : Set E} (h : IsFacet P F) : F ≠ P := h.2.2.1

/-- Every facet of `P` is a strict subset of `P`. -/
theorem IsFacet.ssubset {P F : Set E} (h : IsFacet P F) : F ⊂ P :=
  h.isFace.subset.ssubset_of_ne h.ne

/-- Every facet of `P` has vector-span dimension one less than `P`. -/
theorem IsFacet.finrank_vectorSpan {P F : Set E} (h : IsFacet P F) :
    Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ P) := h.2.2.2

/-- Continuous affine equivalences preserve and reflect `Convex.IsFacet`. -/
theorem isFacet_image_continuousAffineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    (e : E ≃ᴬ[ℝ] F) (P Q : Set E) :
    IsFacet (e '' P) (e '' Q) ↔ IsFacet P Q := by
  have hdim (S : Set E) : Module.finrank ℝ (vectorSpan ℝ (e '' S)) =
      Module.finrank ℝ (vectorSpan ℝ S) := by
    have hmap : vectorSpan ℝ (e '' S) =
        (vectorSpan ℝ S).map e.toAffineEquiv.linear.toLinearMap := by
      rw [← direction_affineSpan, ← direction_affineSpan,
        show e '' S = e.toAffineEquiv.toAffineMap '' S from rfl,
        ← AffineSubspace.map_span, AffineSubspace.map_direction]; rfl
    rw [hmap]; exact LinearEquiv.finrank_map_eq e.toAffineEquiv.linear (vectorSpan ℝ S)
  rw [isFacet_iff_finrank_vectorSpan, isFacet_iff_finrank_vectorSpan, hdim Q, hdim P]
  refine and_congr ?_ (and_congr (by simp) Iff.rfl)
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_continuousAffineEquiv e⟩
  have hback := h.image_continuousAffineEquiv e.symm
  rwa [show e.symm '' (e '' P) = P by ext; simp, show e.symm '' (e '' Q) = Q by ext; simp] at hback

/-- Translation preserves and reflects `Convex.IsFacet`. -/
theorem isFacet_vadd [IsTopologicalAddGroup E] (v : E) (P Q : Set E) :
    IsFacet (v +ᵥ P) (v +ᵥ Q) ↔ IsFacet P Q := by
  let e : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E v
  have himg (S : Set E) : e '' S = v +ᵥ S := by ext; rfl
  rw [← himg P, ← himg Q]; exact isFacet_image_continuousAffineEquiv e P Q

end TopologicalVectorSpace

section NormedFacet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex polytope has only finitely many facets. -/
theorem IsPolytope.finite_facets {P : Set E} (hP : IsPolytope P) :
    {F : Set E | IsFacet P F}.Finite := hP.finite_faces.subset fun _ h ↦ h.isFace

/-- Linear isometry equivalences preserve and reflect `Convex.IsFacet`. -/
theorem isFacet_image_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (P Q : Set E) : IsFacet (e '' P) (e '' Q) ↔ IsFacet P Q :=
  isFacet_image_continuousAffineEquiv e.toContinuousLinearEquiv.toContinuousAffineEquiv P Q

/-- In finite-dimensional real normed spaces, affine equivalences preserve and reflect
`Convex.IsFacet`. -/
theorem isFacet_image_affineEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : E ≃ᵃ[ℝ] F) (P Q : Set E) :
    IsFacet (e '' P) (e '' Q) ↔ IsFacet P Q :=
  isFacet_image_continuousAffineEquiv
    { toAffineEquiv := e
      continuous_toFun := e.toAffineMap.continuous_of_finiteDimensional
      continuous_invFun := e.symm.toAffineMap.continuous_of_finiteDimensional } P Q

end NormedFacet

end FacetAPI

section SimplexFaces

/-- Every `Convex.IsSimplex` is a convex polytope (`Convex.IsPolytope`). -/
theorem IsSimplex.isPolytope {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (hK : IsSimplex K) : IsPolytope K := by
  classical
  obtain ⟨_, s, rfl⟩ := isSimplex_iff.mp hK
  exact ⟨Finset.univ.image s.points, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Affine.Simplex.closedSimplex_def]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Complete characterization of faces of an `n`-simplex: `F` is a face of `s.closedSimplex` iff
`F = convexHull ℝ (s.points '' I)` for some index subset `I ⊆ Fin (n + 1)`. -/
theorem isFace_closedSimplex_iff {n : ℕ} (s : Affine.Simplex ℝ E n) {F : Set E} :
    IsFace s.closedSimplex F ↔ ∃ I : Set (Fin (n + 1)), F = convexHull ℝ (s.points '' I) := by
  classical
  have hpoly : IsPolytope s.closedSimplex := ⟨Finset.univ.image s.points, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Affine.Simplex.closedSimplex_def]⟩
  constructor
  · intro hF
    have hconv : F = convexHull ℝ (Set.range s.points ∩ F) := by
      simpa [extremePoints_closedSimplex s] using IsFace.eq_convexHull_extremePoints hpoly hF
    refine ⟨s.points ⁻¹' F, hconv.trans (congrArg (convexHull ℝ) ?_)⟩
    ext x; simp only [mem_inter_iff, Set.mem_range, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨⟨i, hi⟩, hxF⟩ ↦ ⟨i, hi ▸ hxF, hi⟩, fun ⟨i, hiF, hix⟩ ↦ ⟨⟨i, hix⟩, hix ▸ hiF⟩⟩
  · rintro ⟨I, rfl⟩
    rw [hpoly.isFace_iff_convex_and_isExtreme]
    exact ⟨convex_convexHull ℝ _, by
      rw [Affine.Simplex.closedSimplex_def]; exact s.independent.isExtreme_convexHull I⟩

/-- Every nonempty face `F` of a simplex `K` is the closed simplex of an `Affine.Simplex` of
dimension `affineDim F` in `E`. -/
theorem IsSimplex.exists_affineSimplex_of_isFace {K F : Set E} (hK : IsSimplex K)
    (hF : IsFace K F) (hFne : F.Nonempty) :
    ∃ t : Affine.Simplex ℝ E (affineDim F), F = t.closedSimplex := by
  classical
  obtain ⟨s, rfl⟩ := isSimplex_iff_of_finiteDimensional.mp hK
  obtain ⟨I, rfl⟩ := (isFace_closedSimplex_iff s).mp hF
  let I' : Finset (Fin (Module.finrank ℝ E + 1)) := I.toFinite.toFinset
  have hI'coe : (I' : Set (Fin (Module.finrank ℝ E + 1))) = I := Set.Finite.coe_toFinset _
  have hI'ne : I'.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hIempty : I = ∅ := by rw [← hI'coe, h]; simp
    simp [hIempty] at hFne
  let k : ℕ := I'.card - 1
  have hk : k + 1 = I'.card := Nat.sub_add_cancel hI'ne.card_pos
  let e : Fin (k + 1) ≃ I' := (finCongr hk).trans I'.equivFin.symm
  let t : Affine.Simplex ℝ E k :=
    ⟨fun i ↦ s.points (e i).val,
     s.independent.comp_embedding (e.toEmbedding.trans (Function.Embedding.subtype _))⟩
  have hrange : Set.range t.points = s.points '' I := by
    ext x; simp only [t, Set.mem_range, Set.mem_image, ← hI'coe]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨(e i).val, (e i).property, hi⟩,
      fun ⟨j, hj, hjx⟩ ↦ ⟨e.symm ⟨j, hj⟩, by simpa using hjx⟩⟩
  have hFeq : convexHull ℝ (s.points '' I) = t.closedSimplex := by
    rw [Affine.Simplex.closedSimplex_def, hrange]
  have hdim : affineDim (convexHull ℝ (s.points '' I)) = k := by
    rw [affineDim_def, hFeq, Affine.Simplex.closedSimplex_def, ← direction_affineSpan,
      affineSpan_convexHull, direction_affineSpan]
    exact t.independent.finrank_vectorSpan (Fintype.card_fin _)
  rw [hdim]; exact ⟨t, hFeq⟩

/-- Every nonempty face `F` of a simplex `K`, translated by `-x₀` (`x₀ ∈ F`) and viewed inside its
direction subspace `vectorSpan ℝ F`, satisfies `Convex.IsSimplex`. -/
theorem IsSimplex.isSimplex_preimage_of_isFace {K F : Set E} (hK : IsSimplex K)
    (hF : IsFace K F) {x₀ : E} (hx₀ : x₀ ∈ F) :
    IsSimplex ((vectorSpan ℝ F).subtype ⁻¹' ((-x₀) +ᵥ F)) := by
  obtain ⟨t, hFt⟩ := IsSimplex.exists_affineSimplex_of_isFace hK hF ⟨x₀, hx₀⟩
  have htmem (i : Fin (affineDim F + 1)) : t.points i ∈ F :=
    (Set.ext_iff.mp hFt (t.points i)).mpr (subset_convexHull ℝ _ (mem_range_self i))
  let p : Fin (affineDim F + 1) → vectorSpan ℝ F :=
    fun i ↦ ⟨t.points i - x₀, vsub_mem_vectorSpan ℝ (htmem i) hx₀⟩
  have hind : AffineIndependent ℝ p := fun u w hw hsum i hi ↦ by
    have hcoe := congrArg (vectorSpan ℝ F).subtype hsum
    rw [u.weightedVSub_eq_linear_combination hw, map_sum, map_zero] at hcoe
    simp only [map_smul, Submodule.coe_subtype, p, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hw, zero_smul, sub_zero] at hcoe
    exact t.independent u w hw (by rw [u.weightedVSub_eq_linear_combination hw]; exact hcoe) i hi
  refine isSimplex_iff_of_finiteDimensional.mpr ⟨⟨p, hind⟩, ?_⟩
  rw [Affine.Simplex.closedSimplex_def]
  have hmap : (vectorSpan ℝ F).subtype '' convexHull ℝ (Set.range p) = (-x₀) +ᵥ F := by
    rw [LinearMap.image_convexHull, ← Set.range_comp]
    refine Eq.trans ?_ (congrArg ((-x₀) +ᵥ ·) hFt.symm)
    rw [Affine.Simplex.closedSimplex_def, ← convexHull_vadd]
    congr 1; ext z
    simp only [Set.mem_range, Function.comp_apply, Submodule.coe_subtype, p, mem_vadd_set,
      vadd_eq_add, sub_eq_add_neg]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨t.points i, ⟨i, rfl⟩, by rwa [add_comm]⟩,
      fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, by rwa [add_comm]⟩⟩
  ext v; simp only [Set.mem_preimage, Submodule.coe_subtype, ← hmap, Set.mem_image]
  exact ⟨fun ⟨w, hw, hvw⟩ ↦ Subtype.ext hvw ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩

end SimplexFaces

/-! ### 3. Normal cones -/

section NormalConeBasic

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **normal cone** of a set `K` at a subset `F`: directions `u` with `F ⊆ supportFaceSet K u`.
-/
def normalCone (K F : Set E) : Set E := {u : E | F ⊆ supportFaceSet K u}

/-- Definitional unfolding of `Convex.normalCone`. -/
theorem normalCone_def (K F : Set E) : normalCone K F = {u : E | F ⊆ supportFaceSet K u} := rfl

/-- Membership characterization for `Convex.normalCone`. -/
@[simp, grind =]
theorem mem_normalCone_iff {K F : Set E} {u : E} :
    u ∈ normalCone K F ↔ F ⊆ supportFaceSet K u := Iff.rfl

/-- Pointwise inner-product characterization of `normalCone K F` when `F ⊆ K`. -/
theorem mem_normalCone_iff_forall {K F : Set E} (hFK : F ⊆ K) {u : E} :
    u ∈ normalCone K F ↔ ∀ x ∈ F, ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫ := by
  simp only [mem_normalCone_iff, subset_def, mem_supportFaceSet_iff]
  exact ⟨fun h x hx y hy ↦ (h x hx).2 y hy, fun h x hx ↦ ⟨hFK hx, h x hx⟩⟩

/-- When `F ⊆ K`, the zero vector belongs to `normalCone K F`. -/
theorem zero_mem_normalCone {K F : Set E} (hFK : F ⊆ K) : (0 : E) ∈ normalCone K F := by
  rw [mem_normalCone_iff, supportFaceSet_zero]; exact hFK

/-- When `F ⊆ K`, the normal cone `normalCone K F` is nonempty. -/
theorem normalCone_nonempty {K F : Set E} (hFK : F ⊆ K) : (normalCone K F).Nonempty :=
  ⟨0, zero_mem_normalCone hFK⟩

/-- `normalCone K F` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_normalCone {K F : Set E} {u : E} {r : ℝ} (hr : 0 ≤ r)
    (hu : u ∈ normalCone K F) : r • u ∈ normalCone K F := fun _ hxF ↦
  let ⟨hxK, hxmax⟩ := hu hxF
  ⟨hxK, fun y hyK ↦ by
    rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hxmax y hyK) hr⟩

/-- `normalCone K F` is closed under vector addition. -/
theorem add_mem_normalCone {K F : Set E} {u v : E}
    (hu : u ∈ normalCone K F) (hv : v ∈ normalCone K F) : u + v ∈ normalCone K F := fun _ hxF ↦
  let ⟨hxK, hxu⟩ := hu hxF; let ⟨_, hxv⟩ := hv hxF
  ⟨hxK, fun y hyK ↦ by
    rw [inner_add_right, inner_add_right]; exact add_le_add (hxu y hyK) (hxv y hyK)⟩

/-- The normal cone `normalCone K F` is convex. -/
theorem convex_normalCone (K F : Set E) : Convex ℝ (normalCone K F) :=
  fun _ hu _ hv _ _ ha hb _ ↦
    add_mem_normalCone (smul_mem_normalCone ha hu) (smul_mem_normalCone hb hv)

/-- The normal cone `normalCone K F` is closed. -/
theorem isClosed_normalCone (K F : Set E) : IsClosed (normalCone K F) := by
  by_cases hFK : F ⊆ K
  · have heq : normalCone K F = ⋂ x ∈ F, ⋂ y ∈ K, {u : E | ⟪y, u⟫ ≤ ⟪x, u⟫} := by
      ext u; simp only [mem_normalCone_iff_forall hFK, mem_iInter, mem_ofPred_eq]
    rw [heq]
    exact isClosed_biInter fun _ _ ↦ isClosed_biInter fun _ _ ↦
      isClosed_le (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  · have hempty : normalCone K F = ∅ := by
      ext u; simp only [mem_normalCone_iff, mem_empty_iff_false, iff_false]
      exact fun hu ↦ hFK (hu.trans (supportFaceSet_subset K u))
    rw [hempty]; exact isClosed_empty

/-- The normal cone `F ↦ normalCone K F` is inclusion-reversing. -/
theorem normalCone_antitone (K : Set E) : Antitone (normalCone K) :=
  fun _ _ hsub _ hu ↦ hsub.trans hu

/-- Translation leaves normal cones invariant. -/
theorem normalCone_vadd (K F : Set E) (v : E) :
    normalCone (v +ᵥ K) (v +ᵥ F) = normalCone K F := by
  ext u; simp only [mem_normalCone_iff, supportFaceSet_vadd, subset_def, mem_vadd_set, vadd_eq_add]
  exact ⟨fun h x hx ↦ by obtain ⟨y, hy, hyx⟩ := h (v + x) ⟨x, hx, rfl⟩; rwa [← add_left_cancel hyx],
    fun h _ ⟨x, hx, hxz⟩ ↦ ⟨x, h x hx, hxz⟩⟩

/-- Positive scaling leaves normal cones invariant. -/
theorem normalCone_smul_pos (K F : Set E) {r : ℝ} (hr : 0 < r) :
    normalCone (r • K) (r • F) = normalCone K F := by
  ext u; simp only [mem_normalCone_iff, supportFaceSet_smul_pos K u hr,
    smul_set_subset_smul_set_iff₀ hr.ne']

/-- Negation negates normal cones: `normalCone (-K) (-F) = -normalCone K F`. -/
theorem normalCone_neg (K F : Set E) : normalCone (-K) (-F) = -normalCone K F := by
  ext u; simp only [mem_normalCone_iff, Set.mem_neg, supportFaceSet_neg, Set.neg_subset_neg]

/-- Linear isometry equivalences intertwine normal cones. -/
theorem normalCone_image_linearIsometryEquiv {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (K S : Set E) :
    normalCone (e '' K) (e '' S) = e '' normalCone K S := by
  ext u; simp only [mem_normalCone_iff, supportFaceSet_image_linearIsometryEquiv,
    Set.image_subset_image_iff e.injective, mem_image]
  exact ⟨fun h ↦ ⟨e.symm u, h, e.apply_symm_apply u⟩,
    fun ⟨v, hv, hvu⟩ ↦ by simpa [← hvu] using hv⟩

end NormalConeBasic

section NormalConeNormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every normal vector to `K` at `F` is orthogonal to `vectorSpan ℝ F`. -/
theorem normalCone_subset_orthogonal_vectorSpan (K F : Set E) :
    normalCone K F ⊆ ((vectorSpan ℝ F)ᗮ : Set E) := by
  intro u hu; rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro w hw; rw [vectorSpan_def] at hw
  refine Submodule.span_induction (p := fun w _ ↦ ⟪w, u⟫ = 0) ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun r x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hw
  rintro _ ⟨x, hxF, y, hyF, rfl⟩; dsimp only; rw [vsub_eq_sub, inner_sub_left]
  linarith [(hu hxF).2 y (hu hyF).1, (hu hyF).2 x (hu hxF).1]

/-- The normal cone of `K` at `K` itself equals `(vectorSpan ℝ K)ᗮ`. -/
theorem normalCone_self_eq_orthogonal_vectorSpan (K : Set E) :
    normalCone K K = ((vectorSpan ℝ K)ᗮ : Set E) := by
  refine Subset.antisymm (normalCone_subset_orthogonal_vectorSpan K K) fun u hu ↦ ?_
  rw [mem_normalCone_iff_forall Subset.rfl]; intro x hx y hy
  have horth : ⟪y - x, u⟫ = 0 :=
    (Submodule.mem_orthogonal (vectorSpan ℝ K) u).mp hu (y - x) (vsub_mem_vectorSpan ℝ hy hx)
  rw [inner_sub_left] at horth; linarith

/-- For any nonempty subset `F ⊆ K`, the lineality space `normalCone K F ∩ -normalCone K F` equals
`(vectorSpan ℝ K)ᗮ`. -/
theorem normalCone_inter_neg_eq_orthogonal_vectorSpan {K F : Set E} (hFK : F ⊆ K)
    (hFne : F.Nonempty) :
    normalCone K F ∩ -normalCone K F = ((vectorSpan ℝ K)ᗮ : Set E) := by
  ext u
  simp only [mem_inter_iff, Set.mem_neg, mem_normalCone_iff_forall hFK, inner_neg_right,
    neg_le_neg_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨hu, hnu⟩; obtain ⟨x₀, hx₀F⟩ := hFne
    rw [Submodule.mem_orthogonal]; intro w hw; rw [vectorSpan_def] at hw
    refine Submodule.span_induction (p := fun w _ ↦ ⟪w, u⟫ = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hw
    rintro _ ⟨y, hyK, z, hzK, rfl⟩; dsimp only; rw [vsub_eq_sub, inner_sub_left]
    linarith [hu x₀ hx₀F y hyK, hnu x₀ hx₀F y hyK, hu x₀ hx₀F z hzK, hnu x₀ hx₀F z hzK]
  · intro hu
    have hconst (x : E) (hx : x ∈ F) (y : E) (hy : y ∈ K) : ⟪y, u⟫ = ⟪x, u⟫ := by
      have horth : ⟪y - x, u⟫ = 0 := (Submodule.mem_orthogonal (vectorSpan ℝ K) u).mp hu (y - x)
        (vsub_mem_vectorSpan ℝ hy (hFK hx))
      rw [inner_sub_left] at horth; linarith
    exact ⟨fun x hx y hy ↦ (hconst x hx y hy).le, fun x hx y hy ↦ (hconst x hx y hy).ge⟩

private lemma vectorSpan_eq_top_of_nonempty_interior {K : Set E} (hK : (interior K).Nonempty) :
    vectorSpan ℝ K = ⊤ := by
  obtain ⟨p, hp⟩ := hK
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  rw [eq_top_iff]; intro v _
  let t : ℝ := r / (2 * (‖v‖ + 1)); have ht : 0 < t := div_pos hr (by positivity)
  have hmem : p + t • v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
    nlinarith [norm_nonneg v]
  have hsub : t • v ∈ vectorSpan ℝ K := by
    simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem (interior_subset hp)
  simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ K).smul_mem t⁻¹ hsub

/-- If `K` has nonempty interior and `F ⊆ K` is nonempty, then `normalCone K F` is salient:
`normalCone K F ∩ -normalCone K F = {0}`. -/
theorem normalCone_inter_neg_eq_singleton_zero {K F : Set E} (hK : (interior K).Nonempty)
    (hFK : F ⊆ K) (hFne : F.Nonempty) :
    normalCone K F ∩ -normalCone K F = {0} := by
  rw [normalCone_inter_neg_eq_orthogonal_vectorSpan hFK hFne,
    vectorSpan_eq_top_of_nonempty_interior hK, Submodule.top_orthogonal_eq_bot, Submodule.bot_coe]

end NormalConeNormed

/-! ### 4. Fundamental polytope normal-cone theorems -/

section PolytopeNormalCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_lt_of_not_mem_supportFaceSet {P F : Set E} {u x₀ s : E}
    (hF : F = supportFaceSet P u) (hx₀ : x₀ ∈ F) (hsP : s ∈ P) (hsnotF : s ∉ F) :
    ⟪s, u⟫ < ⟪x₀, u⟫ := by
  refine lt_of_le_of_ne ((hF ▸ hx₀).2 s hsP) fun heq ↦ hsnotF ?_
  rw [hF]; exact ⟨hsP, fun y hyP ↦ heq.symm ▸ (hF ▸ hx₀).2 y hyP⟩

private lemma normalCone_polytope_presentation {S : Finset E} {F : Set E} [DecidablePred (· ∈ F)]
    (hF : IsFace (convexHull ℝ (S : Set E)) F) {x₀ : E} (hx₀ : x₀ ∈ F) :
    let P := convexHull ℝ (S : Set E)
    let T := S.filter (· ∈ F)
    let g : S ⊕ T → (E →ᴬ[ℝ] ℝ) := Sum.elim
      (fun s ↦ (innerSL ℝ (s.val - x₀)).toContinuousAffineMap)
      (fun t ↦ (innerSL ℝ (x₀ - t.val)).toContinuousAffineMap)
    normalCone P F = {u : E | ∀ j, g j u ≤ 0} := by
  intro P T g
  have hFT : F = convexHull ℝ (T : Set E) := by
    refine Subset.antisymm ?_
      (convexHull_min (fun _ hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
        (hF.convex (convex_convexHull ℝ (S : Set E))))
    rw [show (T : Set E) = (S : Set E) ∩ F from by ext; simp [T]]
    exact fun _ hx ↦ hF.isExtreme.convexHull_inter_subset Subset.rfl ⟨hF.subset hx, hx⟩
  ext u; rw [mem_normalCone_iff_forall hF.subset]
  simp only [mem_ofPred_eq, Sum.forall, g, Sum.elim_inl, Sum.elim_inr,
    ContinuousLinearMap.coe_toContinuousAffineMap, innerSL_apply_apply, inner_sub_left,
    sub_nonpos, Subtype.forall, T, Finset.mem_filter]
  refine ⟨fun hu ↦ ⟨fun s hs ↦ hu x₀ hx₀ s (subset_convexHull ℝ (S : Set E) hs),
    fun t ht ↦ hu t ht.2 x₀ (hF.subset hx₀)⟩, fun ⟨hS, hT⟩ x hxF y hyP ↦ ?_⟩
  have hy_le : ⟪y, u⟫ ≤ ⟪x₀, u⟫ := by
    have hconv : Convex ℝ {z : E | ⟪z, u⟫ ≤ ⟪x₀, u⟫} := by
      convert (convex_Iic ⟪x₀, u⟫).linear_preimage (innerSL ℝ u).toLinearMap using 1
      ext z; simp [real_inner_comm]
    exact convexHull_min (fun s hs ↦ hS s hs) hconv hyP
  have hx_ge : ⟪x₀, u⟫ ≤ ⟪x, u⟫ := by
    have hconv : Convex ℝ {z : E | ⟪x₀, u⟫ ≤ ⟪z, u⟫} := by
      convert (convex_Ici ⟪x₀, u⟫).linear_preimage (innerSL ℝ u).toLinearMap using 1
      ext z; simp [real_inner_comm]
    rw [hFT] at hxF
    exact convexHull_min (fun t ht ↦ hT t (Finset.mem_filter.mp (Finset.mem_coe.mp ht))) hconv hxF
  exact hy_le.trans hx_ge

variable [FiniteDimensional ℝ E]

/-- **Relative-interior characterization of polytope normal cones**: for a nonempty face `F` of a
convex polytope `P`, `u ∈ intrinsicInterior ℝ (normalCone P F)` iff `F = supportFaceSet P u`. -/
theorem IsPolytope.mem_intrinsicInterior_normalCone_iff {P F : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) (hFne : F.Nonempty) {u : E} :
    u ∈ intrinsicInterior ℝ (normalCone P F) ↔ F = supportFaceSet P u := by
  classical
  obtain ⟨S, rfl⟩ := hP; obtain ⟨x₀, hx₀F⟩ := hFne
  obtain ⟨u₀, hu₀⟩ := (isFace_iff_exists_supportFaceSet ⟨x₀, hx₀F⟩).mp hF
  let P := convexHull ℝ (S : Set E); let T := S.filter (· ∈ F)
  let g : S ⊕ T → (E →ᴬ[ℝ] ℝ) := Sum.elim
    (fun s ↦ (innerSL ℝ (s.val - x₀)).toContinuousAffineMap)
    (fun t ↦ (innerSL ℝ (x₀ - t.val)).toContinuousAffineMap)
  have hpres : normalCone P F = {u : E | ∀ j, g j u ≤ 0} :=
    normalCone_polytope_presentation hF hx₀F
  have hpres' : normalCone P F =
      {u | u ∈ affineSpan ℝ (normalCone P F) ∧ ∀ j, g j u ≤ 0} := by
    ext v
    exact ⟨fun hv ↦ ⟨subset_affineSpan ℝ _ hv, (Set.ext_iff.mp hpres v).mp hv⟩,
      fun hv ↦ (Set.ext_iff.mp hpres v).mpr hv.2⟩
  rw [TauCeti.mem_intrinsicInterior_iff_forall_lt g hpres']
  have hstrict_iff (s : S) : (∃ v ∈ normalCone P F, g (Sum.inl s) v < 0) ↔ s.val ∉ F := by
    refine ⟨fun ⟨v, hv, hlt⟩ hsF ↦ ?_, fun hsnotF ↦ ⟨u₀, hu₀ ▸ Subset.rfl, ?_⟩⟩
    · have hle := (mem_normalCone_iff_forall hF.subset).mp hv s.val hsF x₀ (hF.subset hx₀F)
      simp only [g, Sum.elim_inl, ContinuousLinearMap.coe_toContinuousAffineMap,
        innerSL_apply_apply, inner_sub_left, sub_neg] at hlt
      linarith
    · simp only [g, Sum.elim_inl, ContinuousLinearMap.coe_toContinuousAffineMap,
        innerSL_apply_apply, inner_sub_left, sub_neg]
      exact inner_lt_of_not_mem_supportFaceSet hu₀ hx₀F
        (subset_convexHull ℝ (S : Set E) s.property) hsnotF
  have hnot_inr (t : T) : ¬ ∃ v ∈ normalCone P F, g (Sum.inr t) v < 0 := by
    rintro ⟨v, hv, hlt⟩
    have hle := (mem_normalCone_iff_forall hF.subset).mp hv x₀ hx₀F t.val
      (hF.subset (Finset.mem_filter.mp t.property).2)
    simp only [g, Sum.elim_inr, ContinuousLinearMap.coe_toContinuousAffineMap,
      innerSL_apply_apply, inner_sub_left, sub_neg] at hlt
    linarith
  constructor
  · rintro ⟨hu, hstrict⟩
    refine Subset.antisymm hu fun y hyG ↦ ?_
    have hGsub : (S : Set E) ∩ supportFaceSet P u ⊆ F := by
      rintro s ⟨hsS, hsG⟩; by_contra hsnotF
      have hlt := hstrict (Sum.inl ⟨s, hsS⟩) ((hstrict_iff ⟨s, hsS⟩).mpr hsnotF)
      simp only [g, Sum.elim_inl, ContinuousLinearMap.coe_toContinuousAffineMap,
        innerSL_apply_apply, inner_sub_left, sub_neg] at hlt
      linarith [hsG.2 x₀ (hF.subset hx₀F)]
    exact convexHull_min hGsub (hF.convex (convex_convexHull ℝ (S : Set E)))
      ((isFace_supportFaceSet P u).isExtreme.convexHull_inter_subset Subset.rfl ⟨hyG.1, hyG⟩)
  · intro hFeq; refine ⟨hFeq ▸ Subset.rfl, ?_⟩
    rintro (s | t) hex
    · simp only [g, Sum.elim_inl, ContinuousLinearMap.coe_toContinuousAffineMap,
        innerSL_apply_apply, inner_sub_left, sub_neg]
      exact inner_lt_of_not_mem_supportFaceSet hFeq hx₀F
        (subset_convexHull ℝ (S : Set E) s.property) ((hstrict_iff s).mp hex)
    · exact False.elim (hnot_inr t hex)

/-- **Orthogonal-span theorem for polytope normal cones**: for a nonempty face `F` of a convex
polytope `P`, `Submodule.span ℝ (normalCone P F) = (vectorSpan ℝ F)ᗮ`. -/
theorem IsPolytope.span_normalCone_eq_orthogonal_vectorSpan {P F : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) (hFne : F.Nonempty) :
    Submodule.span ℝ (normalCone P F) = (vectorSpan ℝ F)ᗮ := by
  classical
  refine le_antisymm (Submodule.span_le.mpr (normalCone_subset_orthogonal_vectorSpan P F)) ?_
  obtain ⟨S, rfl⟩ := hP; obtain ⟨x₀, hx₀F⟩ := hFne
  obtain ⟨u₀, hu₀⟩ := (isFace_iff_exists_supportFaceSet ⟨x₀, hx₀F⟩).mp hF
  let P := convexHull ℝ (S : Set E); let T := S.filter (· ∈ F); let S' := S.filter (· ∉ F)
  let g : S ⊕ T → (E →ᴬ[ℝ] ℝ) := Sum.elim
    (fun s ↦ (innerSL ℝ (s.val - x₀)).toContinuousAffineMap)
    (fun t ↦ (innerSL ℝ (x₀ - t.val)).toContinuousAffineMap)
  have hpres : normalCone P F = {v : E | ∀ j, g j v ≤ 0} :=
    normalCone_polytope_presentation hF hx₀F
  intro w hw
  have hw_orth (t : E) (ht : t ∈ T) : ⟪t - x₀, w⟫ = 0 :=
    (Submodule.mem_orthogonal (vectorSpan ℝ F) w).mp hw (t - x₀)
      (vsub_mem_vectorSpan ℝ (Finset.mem_filter.mp ht).2 hx₀F)
  have hev : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ∀ s ∈ S', ⟪s - x₀, u₀ + ε • w⟫ < 0 :=
    (Filter.eventually_all_finset S').mpr fun s hs ↦ by
      obtain ⟨hsS, hsnotF⟩ := Finset.mem_filter.mp hs
      have hlt : ⟪s - x₀, u₀⟫ < 0 := by
        rw [inner_sub_left, sub_neg]
        exact inner_lt_of_not_mem_supportFaceSet hu₀ hx₀F (subset_convexHull ℝ (S : Set E) hsS)
          hsnotF
      have hcont : Continuous fun ε : ℝ ↦ ⟪s - x₀, u₀ + ε • w⟫ :=
        continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
      exact (hcont.continuousAt (x := (0 : ℝ))).eventually_lt continuousAt_const
        (by simpa using hlt)
  obtain ⟨ε, hεpos, hεlt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (hev.filter_mono nhdsWithin_le_nhds)).exists
  have hmem : u₀ + ε • w ∈ normalCone P F := by
    rw [hpres]; rintro (s | t)
    · simp only [g, Sum.elim_inl, ContinuousLinearMap.coe_toContinuousAffineMap,
        innerSL_apply_apply]
      by_cases hsF : s.val ∈ F
      · rw [inner_add_right, real_inner_smul_right,
          hw_orth s.val (Finset.mem_filter.mpr ⟨s.property, hsF⟩), mul_zero, add_zero,
              inner_sub_left,
          sub_nonpos]
        exact (hu₀ ▸ hx₀F).2 s.val (subset_convexHull ℝ (S : Set E) s.property)
      · exact (hεlt s.val (Finset.mem_filter.mpr ⟨s.property, hsF⟩)).le
    · simp only [g, Sum.elim_inr, ContinuousLinearMap.coe_toContinuousAffineMap,
        innerSL_apply_apply]
      have htF : t.val ∈ F := (Finset.mem_filter.mp t.property).2
      have h1 : ⟪x₀ - t.val, u₀⟫ = 0 := by
        rw [inner_sub_left]
        linarith [(hu₀ ▸ hx₀F).2 t.val (hF.subset htF), (hu₀ ▸ htF).2 x₀ (hF.subset hx₀F)]
      have h2 : ⟪x₀ - t.val, w⟫ = 0 := by
        rw [show x₀ - t.val =
            -(t.val - x₀) by abel, inner_neg_left, hw_orth t.val t.property, neg_zero]
      rw [inner_add_right, real_inner_smul_right, h1, h2, mul_zero, add_zero]
  have hu₀_mem : u₀ ∈ normalCone P F := hu₀ ▸ Subset.rfl
  have hsub : ε • w ∈ Submodule.span ℝ (normalCone P F) := by
    simpa [add_sub_cancel_left] using (Submodule.span ℝ (normalCone P F)).sub_mem
      (Submodule.subset_span hmem) (Submodule.subset_span hu₀_mem)
  simpa [inv_smul_smul₀ (mem_Ioi.mp hεpos).ne'] using
    (Submodule.span ℝ (normalCone P F)).smul_mem ε⁻¹ hsub

/-- For a nonempty face `F` of a convex polytope `P`,
`vectorSpan ℝ (normalCone P F) = (vectorSpan ℝ F)ᗮ`. -/
theorem IsPolytope.vectorSpan_normalCone_eq_orthogonal_vectorSpan {P F : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) (hFne : F.Nonempty) :
    vectorSpan ℝ (normalCone P F) = (vectorSpan ℝ F)ᗮ := by
  rw [← hP.span_normalCone_eq_orthogonal_vectorSpan hF hFne]
  refine le_antisymm ?_ (Submodule.span_le.mpr fun u hu ↦ by
    simpa [sub_zero] using vsub_mem_vectorSpan ℝ hu (zero_mem_normalCone hF.subset))
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)

/-- **Dimension complementarity for polytope normal cones**: for a nonempty face `F` of a convex
polytope `P`, `dim(normalCone P F) + dim(F) = dim(E)`. -/
theorem IsPolytope.finrank_vectorSpan_normalCone {P F : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) (hFne : F.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (normalCone P F)) + Module.finrank ℝ (vectorSpan ℝ F) =
      Module.finrank ℝ E := by
  rw [hP.vectorSpan_normalCone_eq_orthogonal_vectorSpan hF hFne, add_comm]
  exact Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ F)

/-- For a convex polytope `P` with nonempty interior and a facet `F` of `P`, any unit vector
`u ∈ normalCone P F` exposes `F` and generates `normalCone P F` as a closed ray. -/
theorem IsPolytope.normalCone_eq_ray_and_supportFaceSet_of_isFacet {P F : Set E} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : IsFacet P F) {u : E} (hu_norm : ‖u‖ = 1)
    (hu_mem : u ∈ normalCone P F) :
    F = supportFaceSet P u ∧ normalCone P F = {v : E | ∃ r : ℝ, 0 ≤ r ∧ v = r • u} := by
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu_norm
  have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
    rw [vectorSpan_eq_top_of_nonempty_interior hPint, finrank_top]
  have hdimN : Module.finrank ℝ (Submodule.span ℝ (normalCone P F)) = 1 := by
    have hcomp := hP.finrank_vectorSpan_normalCone hF.isFace hF.nonempty
    rw [hP.vectorSpan_normalCone_eq_orthogonal_vectorSpan hF.isFace hF.nonempty,
      ← hP.span_normalCone_eq_orthogonal_vectorSpan hF.isFace hF.nonempty] at hcomp
    have hfac := hF.finrank_vectorSpan; omega
  have hspan_eq : Submodule.span ℝ {u} = Submodule.span ℝ (normalCone P F) :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hu_mem)))
      (by rw [finrank_span_singleton hu_ne, hdimN])
  have hray : normalCone P F = {v : E | ∃ r : ℝ, 0 ≤ r ∧ v = r • u} := by
    ext v; simp only [mem_ofPred_eq]
    refine ⟨fun hv ↦ ?_, fun ⟨r, hr, hrEq⟩ ↦ hrEq ▸ smul_mem_normalCone hr hu_mem⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hspan_eq.symm ▸ Submodule.subset_span hv)
    refine ⟨r, ?_, rfl⟩
    by_contra hr; push Not at hr
    have hneg_u : -u ∈ normalCone P F := by
      have h := smul_mem_normalCone (inv_nonneg.mpr (neg_pos.mpr hr).le) hv
      rwa [smul_smul, inv_mul_eq_div, div_neg, div_self hr.ne, neg_one_smul] at h
    have hzero : u ∈ ({0} : Set E) := by
      rw [← normalCone_inter_neg_eq_singleton_zero hPint hF.isFace.subset hF.nonempty]
      exact ⟨hu_mem, by simpa using hneg_u⟩
    exact hu_ne (mem_singleton_iff.mp hzero)
  have hsupp : F = supportFaceSet P u := by
    obtain ⟨u₁, hu₁⟩ := (isFace_iff_exists_supportFaceSet hF.nonempty).mp hF.isFace
    have hu₁_mem : u₁ ∈ normalCone P F := hu₁ ▸ Subset.rfl
    obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ u₁ = r • u := by rwa [hray] at hu₁_mem
    have hr_pos : 0 < r := lt_of_le_of_ne hr fun hr0 ↦ by
      rw [← hr0, zero_smul, supportFaceSet_zero] at hu₁; exact hF.ne hu₁
    rw [hu₁, supportFaceSet_smul_dir_of_pos P u hr_pos]
  exact ⟨hsupp, hray⟩

/-- **Unique outward unit normal of a facet**: for a convex polytope `P` with nonempty interior and
a facet `F` of `P`, there exists a unique unit vector `u ∈ normalCone P F`. -/
theorem IsPolytope.existsUnique_unit_normal_of_isFacet {P F : Set E} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : IsFacet P F) :
    ∃! u : E, ‖u‖ = 1 ∧ u ∈ normalCone P F := by
  obtain ⟨u₀, hu₀⟩ := (isFace_iff_exists_supportFaceSet hF.nonempty).mp hF.isFace
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hF.ne (by rw [hu₀, h0, supportFaceSet_zero])
  have hnorm_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let u : E := ‖u₀‖⁻¹ • u₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
  have hu_mem : u ∈ normalCone P F :=
    smul_mem_normalCone (inv_nonneg.mpr hnorm_pos.le) (hu₀ ▸ Subset.rfl)
  refine ⟨u, ⟨hu_norm, hu_mem⟩, fun v ⟨hv_norm, hv_mem⟩ ↦ ?_⟩
  have hray := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hu_norm hu_mem).2
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ v = r • u := by rwa [hray] at hv_mem
  rw [norm_smul, Real.norm_of_nonneg hr, hu_norm, mul_one] at hv_norm
  rw [hv_norm, one_smul]

/-- **Facet halfspace intersection (choice-free form)**: a convex polytope `P` with nonempty
interior equals the intersection of the closed halfspaces determined by the normal cones of its
facets. -/
theorem IsPolytope.eq_iInter_facet_normalCone_halfspace {P : Set E} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) :
    P = ⋂ F : {F : Set E // IsFacet P F},
      {x : E | ∀ u ∈ normalCone P F.val, ∀ y ∈ F.val, ⟪x, u⟫ ≤ ⟪y, u⟫} := by
  refine Subset.antisymm (fun x hxP ↦ mem_iInter.mpr fun F u hu y hyF ↦ (hu hyF).2 x hxP) ?_
  intro x hx; by_contra hxnotP
  obtain ⟨p₀, hp₀int⟩ := hPint; have hp₀P : p₀ ∈ P := interior_subset hp₀int
  let f : ℝ → E := fun t ↦ AffineMap.lineMap p₀ x t
  have hf_cont : Continuous f := by change Continuous fun t : ℝ ↦ t • (x - p₀) + p₀; fun_prop
  let S : Set ℝ := Icc (0 : ℝ) 1 ∩ f ⁻¹' P
  have hS_cpt : IsCompact S := isCompact_Icc.inter_right (hP.isCompact.isClosed.preimage hf_cont)
  obtain ⟨t₀, ht₀S, ht₀max⟩ := hS_cpt.exists_isGreatest
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [f] using hp₀P⟩
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀S.1.2 fun h1 ↦
    hxnotP (by simpa [f, h1] using ht₀S.2)
  have hstep (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (hsint : f s ∈ interior P) : s < t₀ := by
    have htend : Tendsto f (𝓝[>] s) (𝓝 (f s)) :=
      (hf_cont.continuousAt (x := s)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi s))
    obtain ⟨t, ⟨htgt, htlt1⟩, htP⟩ := (Filter.Eventually.and
      (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi s))
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs1)))
      (htend.eventually (mem_interior_iff_mem_nhds.mp hsint))).exists
    exact lt_of_lt_of_le htgt (ht₀max ⟨⟨(hs0.trans_lt htgt).le, htlt1.le⟩, htP⟩)
  have ht₀_pos : 0 < t₀ := hstep 0 le_rfl zero_lt_one (by simpa [f] using hp₀int)
  let q : E := f t₀; have hqP : q ∈ P := ht₀S.2
  have hq_not_int : q ∉ interior P := fun hqint ↦ (hstep t₀ ht₀_pos.le ht₀_lt1 hqint).false
  have hMneP : minimalFace P q ≠ P := fun hMP ↦ by
    have hqintM : q ∈ intrinsicInterior ℝ (minimalFace P q) :=
      mem_intrinsicInterior_minimalFace hP hqP
    rw [hMP, TauCeti.mem_intrinsicInterior_iff_eventually] at hqintM
    have haffP : affineSpan ℝ P = ⊤ :=
      (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p₀, subset_affineSpan ℝ P hp₀P⟩).mp
        (by rw [direction_affineSpan]; exact vectorSpan_eq_top_of_nonempty_interior ⟨p₀, hp₀int⟩)
    exact hq_not_int (mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset hqintM.2 fun y hy ↦ hy (haffP ▸ AffineSubspace.mem_top ℝ E y)))
  obtain ⟨F, hF, hMF⟩ :=
    exists_isFacet_superset hP (isFace_minimalFace hP hqP) (minimalFace_nonempty P q) hMneP
  obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet ⟨p₀, hp₀int⟩ hF
  have hFsupp : F = supportFaceSet P u :=
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet ⟨p₀, hp₀int⟩ hF hu_norm hu_mem).1
  have hqF : q ∈ F := hMF (mem_minimalFace P q)
  have hxle : ⟪x, u⟫ ≤ ⟪q, u⟫ := (mem_iInter.mp hx ⟨F, hF⟩) u hu_mem q hqF
  have hp₀_lt : ⟪p₀, u⟫ < ⟪q, u⟫ := by
    refine lt_of_le_of_ne ((hu_mem hqF).2 p₀ hp₀P) fun heq ↦ hF.ne ?_
    have hp₀F : p₀ ∈ F := by
      rw [hFsupp]; exact ⟨hp₀P, fun y hyP ↦ heq.symm ▸ (hu_mem hqF).2 y hyP⟩
    exact hF.isFace.eq_of_mem_intrinsicInterior hp₀F (interior_subset_intrinsicInterior hp₀int)
  have hq_inner : ⟪q, u⟫ = (1 - t₀) * ⟪p₀, u⟫ + t₀ * ⟪x, u⟫ := by
    rw [show q = (1 - t₀) • p₀ + t₀ • x from AffineMap.lineMap_apply_module p₀ x t₀,
      inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith

/-- **Facet halfspace representation**: a convex polytope `P` with nonempty interior equals the
intersection of the closed halfspaces `{x | ⟪x, u F⟫ ≤ c F}` determined by the unique outward unit
normals `u F` of its facets `F`. -/
theorem IsPolytope.eq_iInter_facet_halfspace {P : Set E} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) :
    ∃ (u : {F : Set E // IsFacet P F} → E) (c : {F : Set E // IsFacet P F} → ℝ),
      (∀ F, ‖u F‖ = 1 ∧ u F ∈ normalCone P F.val ∧ F.val = supportFaceSet P (u F) ∧
        ∀ x ∈ F.val, ⟪x, u F⟫ = c F) ∧
      P = ⋂ F : {F : Set E // IsFacet P F}, {x : E | ⟪x, u F⟫ ≤ c F} := by
  choose u hu_norm hu_mem using fun F : {F : Set E // IsFacet P F} ↦
    (hP.existsUnique_unit_normal_of_isFacet hPint F.property).exists
  choose y hyF using fun F : {F : Set E // IsFacet P F} ↦ F.property.nonempty
  let c : {F : Set E // IsFacet P F} → ℝ := fun F ↦ ⟪y F, u F⟫
  have hconst (F : {F : Set E // IsFacet P F}) (x : E) (hx : x ∈ F.val) : ⟪x, u F⟫ = c F :=
    le_antisymm ((hu_mem F (hyF F)).2 x (F.property.isFace.subset hx))
      ((hu_mem F hx).2 (y F) (F.property.isFace.subset (hyF F)))
  refine ⟨u, c, fun F ↦ ⟨hu_norm F, hu_mem F,
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint F.property (hu_norm F) (hu_mem F)).1,
    hconst F⟩, (hP.eq_iInter_facet_normalCone_halfspace hPint).trans ?_⟩
  ext x; simp only [mem_iInter, mem_ofPred_eq]
  refine forall_congr' fun F ↦ ⟨fun h ↦ h (u F) (hu_mem F) (y F) (hyF F), fun h v hv z hzF ↦ ?_⟩
  have hray :=
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint F.property (hu_norm F) (hu_mem F)).2
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ v = r • u F := by rwa [hray] at hv
  rw [real_inner_smul_right, real_inner_smul_right, hconst F z hzF]
  exact mul_le_mul_of_nonneg_left h hr

end PolytopeNormalCone

/-! ### 5. Nontriviality and sharpness witnesses -/

section Witnesses

private lemma vectorSpan_Icc_zero_one : vectorSpan ℝ (Icc (0 : ℝ) 1) = ⊤ :=
  vectorSpan_eq_top_of_nonempty_interior ⟨1 / 2, by rw [interior_Icc]; norm_num⟩

/-- Positive witness on `ℝ`: `{1}` is a facet of `[0, 1]`. -/
theorem isFacet_Icc_zero_one_one : IsFacet (Icc (0 : ℝ) 1) ({1} : Set ℝ) := by
  rw [isFacet_iff_finrank_vectorSpan, vectorSpan_Icc_zero_one, vectorSpan_singleton,
    finrank_bot, finrank_top, Module.finrank_self]
  refine ⟨?_, singleton_nonempty 1, rfl⟩
  have h : ({1} : Set ℝ) = supportFaceSet (Icc (0 : ℝ) 1) 1 := by
    ext x; simp only [mem_singleton_iff, mem_supportFaceSet_iff, RCLike.inner_apply, conj_trivial,
      one_mul]
    exact ⟨by rintro rfl; exact ⟨⟨zero_le_one, le_rfl⟩, fun _ hy ↦ hy.2⟩,
      fun ⟨hx, hm⟩ ↦ le_antisymm hx.2 (hm 1 ⟨zero_le_one, le_rfl⟩)⟩
  rw [h]; exact isFace_supportFaceSet _ _

/-- Explicit normal cone of `[0, 1]` at `{1}`: `normalCone [0, 1] {1} = [0, ∞)`. -/
theorem normalCone_Icc_zero_one_one : normalCone (Icc (0 : ℝ) 1) ({1} : Set ℝ) = Ici (0 : ℝ) := by
  ext u
  rw [mem_normalCone_iff_forall (Set.singleton_subset_iff.mpr (by norm_num : (1 : ℝ) ∈ Icc 0 1))]
  simp only [mem_singleton_iff, forall_eq, RCLike.inner_apply, conj_trivial, mem_Ici]
  exact ⟨fun h ↦ by linarith [h 0 ⟨le_rfl, zero_le_one⟩], fun hu _ hy ↦ by nlinarith [hy.2]⟩

/-- Positive witness on `ℝ`: `{0}` is a facet of `[0, 1]`. -/
theorem isFacet_Icc_zero_one_zero : IsFacet (Icc (0 : ℝ) 1) ({0} : Set ℝ) := by
  rw [isFacet_iff_finrank_vectorSpan, vectorSpan_Icc_zero_one, vectorSpan_singleton,
    finrank_bot, finrank_top, Module.finrank_self]
  refine ⟨?_, singleton_nonempty 0, rfl⟩
  have h : ({0} : Set ℝ) = supportFaceSet (Icc (0 : ℝ) 1) (-1) := by
    ext x; simp only [mem_singleton_iff, mem_supportFaceSet_iff, RCLike.inner_apply, conj_trivial,
      neg_mul, one_mul, neg_le_neg_iff]
    exact ⟨by rintro rfl; exact ⟨⟨le_rfl, zero_le_one⟩, fun _ hy ↦ hy.1⟩,
      fun ⟨hx, hm⟩ ↦ le_antisymm (hm 0 ⟨le_rfl, zero_le_one⟩) hx.1⟩
  rw [h]; exact isFace_supportFaceSet _ _

/-- Explicit normal cone of `[0, 1]` at `{0}`: `normalCone [0, 1] {0} = (-∞, 0]`. -/
theorem normalCone_Icc_zero_one_zero : normalCone (Icc (0 : ℝ) 1) ({0} : Set ℝ) = Iic (0 : ℝ) := by
  ext u
  rw [mem_normalCone_iff_forall (Set.singleton_subset_iff.mpr (by norm_num : (0 : ℝ) ∈ Icc 0 1))]
  simp only [mem_singleton_iff, forall_eq, RCLike.inner_apply, conj_trivial, mem_Iic]
  exact ⟨fun h ↦ by linarith [h 1 ⟨zero_le_one, le_rfl⟩], fun hu _ hy ↦ by nlinarith [hy.1]⟩

/-- Positive witness in `EuclideanSpace ℝ (Fin 2)`: the left edge `{x ∈ Δ₂ | x 0 = 0}` is a facet
of `TauCeti.fullSimplex 2` exposed by `-e₀`. -/
theorem isFacet_fullSimplex_two_left :
    IsFacet (TauCeti.fullSimplex 2)
      (supportFaceSet (TauCeti.fullSimplex 2) (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
  let P := TauCeti.fullSimplex 2
  let u : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = 2 := by
    have hS : IsSimplex P := by simpa [P] using isSimplex_stdEuclideanSimplex 2
    rw [vectorSpan_eq_top_of_nonempty_interior hS.nonempty_interior,
      finrank_top, finrank_euclideanSpace_fin]
  have h0P : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P := TauCeti.zero_mem_fullSimplex 2
  have he₁P : e₁ ∈ P := by
    rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two]
    exact ⟨fun i ↦ by fin_cases i <;> simp [e₁], by simp [e₁]⟩
  have hinner_u (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, u⟫ = -x 0 := by
    simp [u, inner_neg_right, EuclideanSpace.inner_single_right]
  have hF_eq : supportFaceSet P u = {x ∈ P | x 0 = 0} := by
    ext x; simp only [mem_supportFaceSet_iff, hinner_u, mem_ofPred_eq]
    refine and_congr_right fun hxP ↦ ⟨fun hm ↦ ?_, fun hx0 _ hyP ↦
      by linarith [(TauCeti.mem_fullSimplex_iff.mp hyP).1 0]⟩
    have h0 := hm 0 h0P; have hx_nn : 0 ≤ x 0 := (TauCeti.mem_fullSimplex_iff.mp hxP).1 0
    simp only [PiLp.zero_apply, neg_zero] at h0; linarith
  have hspanF : vectorSpan ℝ (supportFaceSet P u) = Submodule.span ℝ {e₁} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by
      have h0F : (0 : EuclideanSpace ℝ (Fin 2)) ∈ supportFaceSet P u := by
        rw [hF_eq]; exact ⟨h0P, rfl⟩
      have he₁F : e₁ ∈ supportFaceSet P u := by rw [hF_eq]; exact ⟨he₁P, by simp [e₁]⟩
      simpa using vsub_mem_vectorSpan ℝ he₁F h0F)))
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hxF, y, hyF, rfl⟩; dsimp only
    rw [hF_eq] at hxF hyF; rw [SetLike.mem_coe, Submodule.mem_span_singleton, vsub_eq_sub]
    exact ⟨x 1 - y 1, by ext i; fin_cases i <;> simp [e₁, hxF.2, hyF.2]⟩
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin 2) ↦ f 1) h; simp [e₁] at this
  rw [isFacet_iff_finrank_vectorSpan, hdimP, hspanF, finrank_span_singleton he₁_ne]
  exact ⟨isFace_supportFaceSet P u, ⟨0, by rw [hF_eq]; exact ⟨h0P, rfl⟩⟩, rfl⟩

/-- Explicit normal cone of `TauCeti.fullSimplex 2` at its left facet: the ray generated by `-e₀`.
-/
theorem normalCone_fullSimplex_two_left :
    normalCone (TauCeti.fullSimplex 2)
      (supportFaceSet (TauCeti.fullSimplex 2) (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
    {v : EuclideanSpace ℝ (Fin 2) |
      ∃ r : ℝ, 0 ≤ r ∧ v = r • (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))} :=
  let hS : IsSimplex (TauCeti.fullSimplex 2) := by simpa using isSimplex_stdEuclideanSimplex 2
  ((IsSimplex.isPolytope hS).normalCone_eq_ray_and_supportFaceSet_of_isFacet
    hS.nonempty_interior isFacet_fullSimplex_two_left (by simp) Subset.rfl).2

/-- Sharpness witness in `EuclideanSpace ℝ (Fin 2)`: for the segment `P = segment ℝ 0 e₀` (which
has empty interior in `ℝ²`), the facet `{0}` has a non-salient normal cone containing `± e₁`,
showing that `(interior P).Nonempty` cannot be dropped from
`normalCone_inter_neg_eq_singleton_zero`. -/
theorem exists_polytope_normalCone_not_salient :
    ∃ (P F : Set (EuclideanSpace ℝ (Fin 2))),
      IsPolytope P ∧ IsFacet P F ∧ interior P = ∅ ∧
        normalCone P F ∩ -normalCone P F ≠ {0} := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let P : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ 0 e₀
  have h0P : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P := left_mem_segment ℝ 0 e₀
  have he₀P : e₀ ∈ P := right_mem_segment ℝ 0 e₀
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin 2) ↦ f 0) h; simp [e₀] at this
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin 2) ↦ f 1) h; simp [e₁] at this
  have hspanP : vectorSpan ℝ P = Submodule.span ℝ {e₀} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (by simpa using vsub_mem_vectorSpan ℝ he₀P h0P)))
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, ⟨a, b, -, -, -, rfl⟩, y, ⟨c, d, -, -, -, rfl⟩, rfl⟩; dsimp only
    exact Submodule.mem_span_singleton.mpr ⟨b - d, by simp [sub_smul]⟩
  have hint_empty : interior P = ∅ := by
    by_contra hne
    have htop := vectorSpan_eq_top_of_nonempty_interior (Set.ne_empty_iff_nonempty.mp hne)
    have hdim : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ (⊤ : Submodule ℝ _) :=
      congrArg (fun M : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) ↦ Module.finrank ℝ M) htop
    rw [hspanP, finrank_span_singleton he₀_ne, finrank_top, finrank_euclideanSpace_fin] at hdim
    omega
  have hfacet : IsFacet P ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [isFacet_iff_finrank_vectorSpan, hspanP, finrank_span_singleton he₀_ne,
      vectorSpan_singleton, finrank_bot]
    refine ⟨?_, singleton_nonempty 0, rfl⟩
    have hsupp : ({0} : Set (EuclideanSpace ℝ (Fin 2))) = supportFaceSet P (-e₀) := by
      ext x; simp only [mem_singleton_iff, mem_supportFaceSet_iff]
      constructor
      · rintro rfl; refine ⟨h0P, ?_⟩
        rintro _ ⟨a, b, -, hb, -, rfl⟩
        simp [e₀, inner_neg_right, EuclideanSpace.inner_single_right, hb]
      · rintro ⟨⟨a, b, -, hb, -, rfl⟩, hmax⟩
        have h0 := hmax 0 h0P
        simp [e₀, inner_neg_right, EuclideanSpace.inner_single_right] at h0
        simp [le_antisymm h0 hb]
    rw [hsupp]; exact isFace_supportFaceSet P (-e₀)
  have he₁_orth : e₁ ∈ (vectorSpan ℝ P)ᗮ := by
    rw [hspanP, Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [e₀, e₁, EuclideanSpace.inner_single_right]
  refine ⟨P, {0}, isPolytope_segment 0 e₀, hfacet, hint_empty, fun heq ↦ ?_⟩
  rw [normalCone_inter_neg_eq_orthogonal_vectorSpan (Set.singleton_subset_iff.mpr h0P)
    (singleton_nonempty 0)] at heq
  exact he₁_ne (mem_singleton_iff.mp (heq ▸ he₁_orth))

end Witnesses

end Convex
