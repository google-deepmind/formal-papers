module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Convex.Cone.Face.Finite

import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.Face.Basic
import TauCeti.Geometry.Convex.Cone.Face.Exposed

/-!
# Spherical Polytopes, Faces, Relative Interiors, and Subdivisions

Foundational theory of spherical polytopes on unit spheres `Metric.sphere (0 : E) 1` in real
inner product spaces, built on Mathlib's `PointedCone` and `TauCeti`'s cone-face theory:

- **Spherical polytopes (`Convex.IsSphericalPolytope`, `Convex.SphericalPolytope`)**: unit-sphere
  sections `Metric.sphere (0 : E) 1 ∩ C` of finitely generated salient pointed cones `C` of linear
  span dimension `j + 1`, canonical cone recovery `Convex.hull_eq_of_eq_sphere_inter_cone`,
  `SetLike` / `@[ext]` API, nonemptiness, compactness, and the antipodal involution
  `SphericalPolytope.neg`.
- **Faces and relative interiors (`Convex.IsSphericalFace`, `Convex.IsSphericalFacet`,
  `Convex.sphericalRelint`)**: nonempty faces induced by nonzero faces of `PointedCone.hull ℝ P`,
  finite face and facet collections `facesFinset` and `facetsFinset`, and two equivalent
  characterizations of `sphericalRelint`: (a) topological interior inside
  `Metric.sphere (0 : E) 1 ∩ Submodule.span ℝ (PointedCone.hull ℝ P : Set E)`, and
  (b) complement of the union of all proper spherical faces.
- **Face-to-face subdivisions (`Convex.IsSphericalSubdivision`)**: finite coverings of a spherical
  `j`-polytope by spherical `j`-polytopes with pairwise disjoint relative interiors and common-face
  intersections.
- **Euclidean witness**: the positive-orthant spherical `1`-polytope in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Convex.hull_eq_of_eq_sphere_inter_cone`, `Convex.sphere_inter_cone_nonempty_iff`,
  `Convex.IsSphericalPolytope`, `Convex.SphericalPolytope`, `Convex.SphericalPolytope.cone`,
  `Convex.SphericalPolytope.ofCone`, `Convex.SphericalPolytope.neg`.
- `Convex.IsSphericalFace`, `Convex.IsSphericalFacet`,
  `Convex.SphericalPolytope.facesFinset`, `Convex.SphericalPolytope.facetsFinset`,
  `Convex.sphericalRelint`, `Convex.sphericalRelint_eq_subtype_interior`,
  `Convex.sphericalRelint_eq_sdiff_iUnion_properFaces`, `Convex.IsSphericalSubdivision`.
- `Convex.orthantConeFinTwo`, `Convex.orthantSphericalPolytopeFinTwo`.

## References

* Hehui Wu, Ningyuan Yang, *A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's
  Antipodal-Coloring Conjecture*, arXiv:2607.19276 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace Convex

/-! ### 1. Spherical polytopes and cone recovery -/

section ConeRecovery
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `P = Metric.sphere (0 : E) 1 ∩ C`, then `PointedCone.hull ℝ P = C`. -/
theorem hull_eq_of_eq_sphere_inter_cone {P : Set E} {C : PointedCone ℝ E}
    (h : P = Metric.sphere (0 : E) 1 ∩ (C : Set E)) : PointedCone.hull ℝ P = C := by
  subst h; refine le_antisymm (Submodule.span_le.mpr inter_subset_right) fun x hx ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Submodule.zero_mem _
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 ∩ (C : Set E) :=
      ⟨by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne'],
        PointedCone.smul_mem C (inv_nonneg.mpr hnx.le) hx⟩
    simpa [smul_inv_smul₀ hnx.ne'] using PointedCone.smul_mem
      (PointedCone.hull ℝ (Metric.sphere (0 : E) 1 ∩ (C : Set E))) hnx.le
      (PointedCone.subset_hull hunit)

/-- The unit-sphere section of a pointed cone `C` is nonempty iff `C ≠ ⊥`. -/
theorem sphere_inter_cone_nonempty_iff {C : PointedCone ℝ E} :
    (Metric.sphere (0 : E) 1 ∩ (C : Set E)).Nonempty ↔ C ≠ ⊥ := by
  refine ⟨fun ⟨x, hxS, hxC⟩ hbot ↦ ?_, fun hne ↦ ?_⟩
  · rw [hbot, Submodule.bot_coe, mem_singleton_iff] at hxC
    rw [hxC, Metric.mem_sphere, dist_zero_right, norm_zero] at hxS; exact zero_ne_one hxS
  · obtain ⟨x, hxC, hx0⟩ : ∃ x ∈ C, x ≠ 0 := by_contra fun hall ↦ by
      push Not at hall
      exact hne (le_antisymm (fun y hy ↦ (Submodule.mem_bot ℝ).mpr (hall y hy)) bot_le)
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    exact ⟨‖x‖⁻¹ • x, by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne'],
      PointedCone.smul_mem C (inv_nonneg.mpr hnx.le) hxC⟩

private lemma neg_salient_of_salient {C : PointedCone ℝ E}
    (hSal : (C : ConvexCone ℝ E).Salient) : ((-C : PointedCone ℝ E) : ConvexCone ℝ E).Salient :=
  fun x hx hne hnx ↦ hSal (-x) (by simpa using hx) (neg_ne_zero.mpr hne) (by simpa using hnx)

private lemma neg_fg_of_fg {C : PointedCone ℝ E} (hFG : C.FG) : (-C : PointedCone ℝ E).FG := by
  obtain ⟨s, hs⟩ := hFG; classical
  refine ⟨s.image Neg.neg, ?_⟩
  have himg : ((s.image Neg.neg : Finset E) : Set E) = -(s : Set E) := by ext x; simp [Set.mem_neg]
  change PointedCone.hull ℝ ((s.image Neg.neg : Finset E) : Set E) = -C
  simp only [himg, Submodule.span_neg_eq_neg, hs]

private lemma finrank_span_neg (C : PointedCone ℝ E) :
    Module.finrank ℝ (Submodule.span ℝ ((-C : PointedCone ℝ E) : Set E)) =
      Module.finrank ℝ (Submodule.span ℝ (C : Set E)) := by
  let e : E ≃ₗ[ℝ] E := LinearEquiv.mk (-LinearMap.id) Neg.neg neg_neg neg_neg
  have himg : ((-C : PointedCone ℝ E) : Set E) = (e : E →ₗ[ℝ] E) '' C := by
    ext x; simp only [SetLike.mem_coe, Submodule.mem_neg, Set.mem_image,
        LinearEquiv.coe_toLinearMap]
    exact ⟨fun h ↦ ⟨-x, h, by simp [e]⟩, fun ⟨y, hy, h⟩ ↦
      (show y = -x by simpa [e] using congrArg Neg.neg h) ▸ hy⟩
  rw [himg, ← Submodule.map_span]
  exact LinearEquiv.finrank_map_eq e (Submodule.span ℝ (C : Set E))

private lemma submodule_fg_span_of_pointedCone_fg {C : PointedCone ℝ E} (hFG : C.FG) :
    (Submodule.span ℝ (C : Set E)).FG := by
  obtain ⟨s, hs⟩ := hFG
  rw [show Submodule.span ℝ (C : Set E) = Submodule.span ℝ (s : Set E) from by
    rw [← hs]; exact Submodule.span_span_of_tower (Nonneg ℝ) ℝ (s : Set E)]
  exact Submodule.fg_span s.finite_toSet

private lemma isFaceOf_fg {C D : PointedCone ℝ E} (hD : D.IsFaceOf C) (hC : C.FG) : D.FG := by
  obtain ⟨s, hs⟩ := hC; rw [hD.eq_hull_inter_of_eq_hull hs.symm]
  exact Submodule.fg_span (s.finite_toSet.inter_of_left _)

private lemma isConvexPolyhedron_of_fg [FiniteDimensional ℝ E] {C : PointedCone ℝ E}
    (hFG : C.FG) : TauCeti.IsConvexPolyhedron (C : Set E) := by
  obtain ⟨s, hs⟩ := hFG
  exact TauCeti.isConvexPolyhedron_iff_convexHull_add_hull.mpr ⟨{0}, s, by
    change (C : Set E) = (convexHull ℝ ({0} : Finset E) : Set E) +
      (Submodule.span (Nonneg ℝ) (s : Set E) : Set E)
    rw [Finset.coe_singleton, convexHull_singleton, hs, singleton_add]
    ext x; simp⟩

end ConeRecovery

section SphericalPolytopeDef
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `P` of `E` is a **spherical `j`-polytope** if `P = Metric.sphere (0 : E) 1 ∩ C`
for a salient FG pointed cone `C` with `finrank ℝ (span ℝ C) = j + 1`. -/
def IsSphericalPolytope (j : ℕ) (P : Set E) : Prop :=
  ∃ C : PointedCone ℝ E, (C : ConvexCone ℝ E).Salient ∧ C.FG ∧
    Module.finrank ℝ (Submodule.span ℝ (C : Set E)) = j + 1 ∧
    P = Metric.sphere (0 : E) 1 ∩ (C : Set E)

/-- Definitional unfolding of `Convex.IsSphericalPolytope`. -/
theorem isSphericalPolytope_def (j : ℕ) (P : Set E) :
    IsSphericalPolytope j P = (∃ C : PointedCone ℝ E, (C : ConvexCone ℝ E).Salient ∧ C.FG ∧
      Module.finrank ℝ (Submodule.span ℝ (C : Set E)) = j + 1 ∧
      P = Metric.sphere (0 : E) 1 ∩ (C : Set E)) := rfl

/-- Characterization of `Convex.IsSphericalPolytope`. -/
theorem isSphericalPolytope_iff {j : ℕ} {P : Set E} :
    IsSphericalPolytope j P ↔ ∃ C : PointedCone ℝ E, (C : ConvexCone ℝ E).Salient ∧ C.FG ∧
      Module.finrank ℝ (Submodule.span ℝ (C : Set E)) = j + 1 ∧
      P = Metric.sphere (0 : E) 1 ∩ (C : Set E) := Iff.rfl

/-- For a spherical `j`-polytope `P`, `P = Metric.sphere (0 : E) 1 ∩ PointedCone.hull ℝ P`. -/
theorem IsSphericalPolytope.eq_sphere_inter_hull {j : ℕ} {P : Set E}
    (hP : IsSphericalPolytope j P) :
    P = Metric.sphere (0 : E) 1 ∩ (PointedCone.hull ℝ P : Set E) := by
  obtain ⟨C, -, -, -, hEq⟩ := hP; rwa [hull_eq_of_eq_sphere_inter_cone hEq]

/-- The conic hull `PointedCone.hull ℝ P` of a spherical `j`-polytope `P` is salient. -/
theorem IsSphericalPolytope.cone_salient {j : ℕ} {P : Set E} (hP : IsSphericalPolytope j P) :
    (PointedCone.hull ℝ P : ConvexCone ℝ E).Salient := by
  obtain ⟨C, hSal, -, -, hEq⟩ := hP; rwa [hull_eq_of_eq_sphere_inter_cone hEq]

/-- The conic hull `PointedCone.hull ℝ P` of a spherical `j`-polytope `P` is FG. -/
theorem IsSphericalPolytope.cone_fg {j : ℕ} {P : Set E} (hP : IsSphericalPolytope j P) :
    (PointedCone.hull ℝ P).FG := by
  obtain ⟨C, -, hFG, -, hEq⟩ := hP; rwa [hull_eq_of_eq_sphere_inter_cone hEq]

/-- The linear span of `PointedCone.hull ℝ P` has dimension `j + 1`. -/
theorem IsSphericalPolytope.finrank_span_cone {j : ℕ} {P : Set E} (hP : IsSphericalPolytope j P) :
    Module.finrank ℝ (Submodule.span ℝ (PointedCone.hull ℝ P : Set E)) = j + 1 := by
  obtain ⟨C, -, -, hdim, hEq⟩ := hP; rwa [hull_eq_of_eq_sphere_inter_cone hEq]

/-- The conic hull of a spherical `j`-polytope is nonzero. -/
theorem IsSphericalPolytope.cone_ne_bot {j : ℕ} {P : Set E} (hP : IsSphericalPolytope j P) :
    PointedCone.hull ℝ P ≠ ⊥ := fun hbot ↦ by
  have hdim := hP.finrank_span_cone
  rw [hbot, Submodule.bot_coe, Submodule.span_zero_singleton, finrank_bot] at hdim; omega

/-- Every spherical `j`-polytope lies on `Metric.sphere (0 : E) 1`. -/
theorem IsSphericalPolytope.subset_sphere {j : ℕ} {P : Set E} (hP : IsSphericalPolytope j P) :
    P ⊆ Metric.sphere (0 : E) 1 := hP.eq_sphere_inter_hull ▸ inter_subset_left

/-- Every spherical `j`-polytope is nonempty. -/
theorem IsSphericalPolytope.nonempty {j : ℕ} {P : Set E} (hP : IsSphericalPolytope j P) :
    P.Nonempty := hP.eq_sphere_inter_hull ▸ sphere_inter_cone_nonempty_iff.mpr hP.cone_ne_bot

/-- Every spherical `j`-polytope is compact. -/
theorem IsSphericalPolytope.isCompact [FiniteDimensional ℝ E] {j : ℕ} {P : Set E}
    (hP : IsSphericalPolytope j P) : IsCompact P :=
  hP.eq_sphere_inter_hull ▸
    (isCompact_sphere (0 : E) 1).inter_right (isConvexPolyhedron_of_fg hP.cone_fg).isClosed

/-- Every spherical `j`-polytope is closed. -/
theorem IsSphericalPolytope.isClosed [FiniteDimensional ℝ E] {j : ℕ} {P : Set E}
    (hP : IsSphericalPolytope j P) : IsClosed P := hP.isCompact.isClosed

/-- The dimension `j` of a spherical polytope is uniquely determined by its underlying set. -/
theorem IsSphericalPolytope.dim_unique {j₁ j₂ : ℕ} {P : Set E}
    (h₁ : IsSphericalPolytope j₁ P) (h₂ : IsSphericalPolytope j₂ P) : j₁ = j₂ := by
  have h1 := h₁.finrank_span_cone; have h2 := h₂.finrank_span_cone; omega

/-- The antipode `-P` of a spherical `j`-polytope `P` is again a spherical `j`-polytope. -/
theorem IsSphericalPolytope.neg {j : ℕ} {P : Set E} (hP : IsSphericalPolytope j P) :
    IsSphericalPolytope j (-P) := by
  obtain ⟨C, hSal, hFG, hdim, hEq⟩ := hP
  refine ⟨-C, neg_salient_of_salient hSal, neg_fg_of_fg hFG, (finrank_span_neg C).trans hdim, ?_⟩
  ext x; simp only [Set.mem_neg, hEq, Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right,
    norm_neg, SetLike.mem_coe, Submodule.mem_neg]

end SphericalPolytopeDef

/-- A **spherical `j`-polytope** in a real inner product space `E`, bundled as a `SetLike`
carrier satisfying `Convex.IsSphericalPolytope j carrier`. -/
structure SphericalPolytope (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) where
  /-- The underlying subset of the unit sphere `Metric.sphere (0 : E) 1`. -/
  carrier : Set E
  /-- `carrier` is a spherical `j`-polytope. -/
  isSphericalPolytope' : IsSphericalPolytope j carrier

namespace SphericalPolytope
section BasicAPI
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {j : ℕ}

instance : SetLike (SphericalPolytope E j) E where
  coe P := P.carrier
  coe_injective P Q h := by cases P; cases Q; congr

/-- Two spherical `j`-polytopes are equal iff they have the same points. -/
@[ext] theorem ext {P Q : SphericalPolytope E j} (h : ∀ x, x ∈ P ↔ x ∈ Q) : P = Q :=
  SetLike.ext h

/-- The underlying set of `P : SphericalPolytope E j` satisfies `IsSphericalPolytope j`. -/
theorem isSphericalPolytope (P : SphericalPolytope E j) : IsSphericalPolytope j (P : Set E) :=
  P.isSphericalPolytope'

/-- The defining pointed cone `PointedCone.hull ℝ (P : Set E)` of `P`. -/
def cone (P : SphericalPolytope E j) : PointedCone ℝ E := PointedCone.hull ℝ (P : Set E)

/-- Definitional unfolding of `SphericalPolytope.cone`. -/
theorem cone_def (P : SphericalPolytope E j) : P.cone = PointedCone.hull ℝ (P : Set E) := rfl

/-- The cone `P.cone` of a spherical polytope `P` is salient. -/
theorem cone_salient (P : SphericalPolytope E j) : (P.cone : ConvexCone ℝ E).Salient :=
  P.isSphericalPolytope.cone_salient

/-- The cone `P.cone` of a spherical polytope `P` is finitely generated. -/
theorem cone_fg (P : SphericalPolytope E j) : P.cone.FG := P.isSphericalPolytope.cone_fg

/-- The linear span of `P.cone` has dimension `j + 1`. -/
theorem finrank_span_cone (P : SphericalPolytope E j) :
    Module.finrank ℝ (Submodule.span ℝ (P.cone : Set E)) = j + 1 :=
  P.isSphericalPolytope.finrank_span_cone

/-- The cone `P.cone` is nonzero. -/
theorem cone_ne_bot (P : SphericalPolytope E j) : P.cone ≠ ⊥ := P.isSphericalPolytope.cone_ne_bot

/-- `P` equals the intersection of the unit sphere with `P.cone`. -/
theorem coe_eq_sphere_inter_cone (P : SphericalPolytope E j) :
    (P : Set E) = Metric.sphere (0 : E) 1 ∩ (P.cone : Set E) :=
  P.isSphericalPolytope.eq_sphere_inter_hull

/-- Membership in `P` is equivalent to having norm `1` and belonging to `P.cone`. -/
theorem mem_iff_norm_one_and_mem_cone (P : SphericalPolytope E j) {x : E} :
    x ∈ P ↔ ‖x‖ = 1 ∧ x ∈ P.cone := by
  change x ∈ (P : Set E) ↔ _; rw [P.coe_eq_sphere_inter_cone]
  simp only [Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right, SetLike.mem_coe]

/-- Every point of `P` lies on `Metric.sphere (0 : E) 1`. -/
theorem subset_sphere (P : SphericalPolytope E j) : (P : Set E) ⊆ Metric.sphere (0 : E) 1 :=
  P.isSphericalPolytope.subset_sphere

/-- Every point of `P` has norm `1`. -/
theorem norm_eq_one_of_mem {P : SphericalPolytope E j} {x : E} (hx : x ∈ P) : ‖x‖ = 1 :=
  (P.mem_iff_norm_one_and_mem_cone.mp hx).1

/-- Every point of `P` is nonzero. -/
theorem ne_zero_of_mem {P : SphericalPolytope E j} {x : E} (hx : x ∈ P) : x ≠ 0 := fun h0 ↦ by
  have h1 := P.norm_eq_one_of_mem hx; rw [h0, norm_zero] at h1; exact zero_ne_one h1

/-- Every point of `P` belongs to `P.cone`. -/
theorem mem_cone_of_mem {P : SphericalPolytope E j} {x : E} (hx : x ∈ P) : x ∈ P.cone :=
  (P.mem_iff_norm_one_and_mem_cone.mp hx).2

/-- Every spherical polytope is nonempty. -/
theorem nonempty (P : SphericalPolytope E j) : (P : Set E).Nonempty :=
  P.isSphericalPolytope.nonempty

/-- Every spherical polytope is compact. -/
theorem isCompact [FiniteDimensional ℝ E] (P : SphericalPolytope E j) : IsCompact (P : Set E) :=
  P.isSphericalPolytope.isCompact

/-- Every spherical polytope is closed. -/
theorem isClosed [FiniteDimensional ℝ E] (P : SphericalPolytope E j) : IsClosed (P : Set E) :=
  P.isSphericalPolytope.isClosed

/-- Bundled spherical polytopes with equal carriers have equal dimension and equal sigma pairs. -/
theorem sigma_eq_of_coe_eq {j₁ j₂ : ℕ} {P₁ : SphericalPolytope E j₁}
    {P₂ : SphericalPolytope E j₂} (h : (P₁ : Set E) = (P₂ : Set E)) :
    (⟨j₁, P₁⟩ : Σ j, SphericalPolytope E j) = ⟨j₂, P₂⟩ := by
  have hj : j₁ = j₂ := P₁.isSphericalPolytope.dim_unique (h ▸ P₂.isSphericalPolytope)
  subst hj; congr 1; exact SetLike.coe_injective h

/-- Construct a `SphericalPolytope E j` from a salient FG cone of span dimension `j + 1`. -/
def ofCone (C : PointedCone ℝ E) (hSal : (C : ConvexCone ℝ E).Salient) (hFG : C.FG)
    {j : ℕ} (hdim : Module.finrank ℝ (Submodule.span ℝ (C : Set E)) = j + 1) :
    SphericalPolytope E j := ⟨Metric.sphere (0 : E) 1 ∩ (C : Set E), C, hSal, hFG, hdim, rfl⟩

@[simp] theorem coe_ofCone (C : PointedCone ℝ E) (hSal : (C : ConvexCone ℝ E).Salient)
    (hFG : C.FG) {j : ℕ} (hdim : Module.finrank ℝ (Submodule.span ℝ (C : Set E)) = j + 1) :
    ((ofCone C hSal hFG hdim : SphericalPolytope E j) : Set E) =
      Metric.sphere (0 : E) 1 ∩ (C : Set E) := rfl

@[simp, grind =] theorem mem_ofCone {C : PointedCone ℝ E}
    {hSal : (C : ConvexCone ℝ E).Salient} {hFG : C.FG} {j : ℕ}
    {hdim : Module.finrank ℝ (Submodule.span ℝ (C : Set E)) = j + 1} {x : E} :
    x ∈ ofCone C hSal hFG hdim ↔ x ∈ Metric.sphere (0 : E) 1 ∧ x ∈ C := Iff.rfl

@[simp] theorem cone_ofCone (C : PointedCone ℝ E) (hSal : (C : ConvexCone ℝ E).Salient)
    (hFG : C.FG) {j : ℕ} (hdim : Module.finrank ℝ (Submodule.span ℝ (C : Set E)) = j + 1) :
    (ofCone C hSal hFG hdim).cone = C :=
  hull_eq_of_eq_sphere_inter_cone (coe_ofCone C hSal hFG hdim)

/-- The **antipode** `P.neg` of a spherical `j`-polytope `P`, given by negation `-P`. -/
def neg (P : SphericalPolytope E j) : SphericalPolytope E j :=
  ⟨-(P : Set E), P.isSphericalPolytope.neg⟩

/-- Definitional unfolding of `SphericalPolytope.neg`. -/
theorem neg_def (P : SphericalPolytope E j) : (P.neg : Set E) = -(P : Set E) := rfl

@[simp, norm_cast] theorem coe_neg (P : SphericalPolytope E j) :
    ((P.neg : SphericalPolytope E j) : Set E) = -(P : Set E) := rfl

@[simp, grind =] theorem mem_neg (P : SphericalPolytope E j) {x : E} : x ∈ P.neg ↔ -x ∈ P := Iff.rfl

@[simp] theorem cone_neg (P : SphericalPolytope E j) : P.neg.cone = -P.cone := by
  rw [cone_def, coe_neg]
  exact Submodule.span_neg_eq_neg (P : Set E)

@[simp] theorem neg_neg (P : SphericalPolytope E j) : P.neg.neg = P := by ext x; simp

/-- The antipodal map `SphericalPolytope.neg` is an involution. -/
theorem neg_involutive : Function.Involutive (neg (E := E) (j := j)) := neg_neg

/-- The antipodal map `SphericalPolytope.neg` is injective. -/
theorem neg_injective : Function.Injective (neg (E := E) (j := j)) := neg_involutive.injective

/-- No spherical polytope equals its own antipode (by salience of `P.cone`). -/
theorem neg_ne_self (P : SphericalPolytope E j) : P.neg ≠ P := fun heq ↦ by
  obtain ⟨x, hx⟩ := P.nonempty
  exact P.cone_salient x (P.mem_cone_of_mem hx) (P.ne_zero_of_mem hx)
    (P.mem_cone_of_mem (by rw [← heq]; simpa using hx))

end BasicAPI
end SphericalPolytope

/-! ### 2. Spherical faces, facets, and relative interiors -/

section FacesAndRelint
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `F` is a **(nonempty) spherical face** of `P` if `F = Metric.sphere (0 : E) 1 ∩ D`
for some nonzero face `D` of `PointedCone.hull ℝ P`. -/
def IsSphericalFace (P F : Set E) : Prop :=
  ∃ D : PointedCone ℝ E, D.IsFaceOf (PointedCone.hull ℝ P) ∧ D ≠ ⊥ ∧
    F = Metric.sphere (0 : E) 1 ∩ (D : Set E)

/-- Definitional unfolding of `Convex.IsSphericalFace`. -/
theorem isSphericalFace_def (P F : Set E) :
    IsSphericalFace P F = (∃ D : PointedCone ℝ E, D.IsFaceOf (PointedCone.hull ℝ P) ∧ D ≠ ⊥ ∧
      F = Metric.sphere (0 : E) 1 ∩ (D : Set E)) := rfl

/-- Characterization of `Convex.IsSphericalFace`. -/
theorem isSphericalFace_iff {P F : Set E} :
    IsSphericalFace P F ↔ ∃ D : PointedCone ℝ E, D.IsFaceOf (PointedCone.hull ℝ P) ∧ D ≠ ⊥ ∧
      F = Metric.sphere (0 : E) 1 ∩ (D : Set E) := Iff.rfl

/-- A subset `F` is a **spherical facet** of `P` if it is a spherical face with `F ≠ P` and
cone-span dimension one less than `P`. -/
def IsSphericalFacet (P F : Set E) : Prop :=
  IsSphericalFace P F ∧ F ≠ P ∧
    Module.finrank ℝ (Submodule.span ℝ (PointedCone.hull ℝ F : Set E)) + 1 =
      Module.finrank ℝ (Submodule.span ℝ (PointedCone.hull ℝ P : Set E))

/-- Definitional unfolding of `Convex.IsSphericalFacet`. -/
theorem isSphericalFacet_def (P F : Set E) :
    IsSphericalFacet P F = (IsSphericalFace P F ∧ F ≠ P ∧
      Module.finrank ℝ (Submodule.span ℝ (PointedCone.hull ℝ F : Set E)) + 1 =
        Module.finrank ℝ (Submodule.span ℝ (PointedCone.hull ℝ P : Set E))) := rfl

/-- Every spherical face is nonempty. -/
theorem IsSphericalFace.nonempty {P F : Set E} (hF : IsSphericalFace P F) : F.Nonempty := by
  obtain ⟨D, -, hDne, hEq⟩ := hF; rw [hEq]; exact sphere_inter_cone_nonempty_iff.mpr hDne

/-- The conic hull of a spherical face `F` of `P` is a face of `PointedCone.hull ℝ P`. -/
theorem IsSphericalFace.cone_isFaceOf {P F : Set E} (hF : IsSphericalFace P F) :
    (PointedCone.hull ℝ F).IsFaceOf (PointedCone.hull ℝ P) := by
  obtain ⟨D, hD, -, hEq⟩ := hF; rwa [hull_eq_of_eq_sphere_inter_cone hEq]

/-- The conic hull of a spherical face `F` of `P` is nonzero. -/
theorem IsSphericalFace.cone_ne_bot {P F : Set E} (hF : IsSphericalFace P F) :
    PointedCone.hull ℝ F ≠ ⊥ := by
  obtain ⟨D, -, hDne, hEq⟩ := hF; rwa [hull_eq_of_eq_sphere_inter_cone hEq]

/-- For a spherical polytope `P`, every spherical face `F` of `P` is a subset of `P`. -/
theorem IsSphericalFace.subset {j : ℕ} {P F : Set E} (hP : IsSphericalPolytope j P)
    (hF : IsSphericalFace P F) : F ⊆ P := by
  obtain ⟨D, hD, -, rfl⟩ := hF; rw [hP.eq_sphere_inter_hull]; exact inter_subset_inter_right _ hD.le

private lemma finrank_span_pos_of_fg_of_ne_bot {D : PointedCone ℝ E} (hFG : D.FG) (hDne : D ≠ ⊥) :
    0 < Module.finrank ℝ (Submodule.span ℝ (D : Set E)) := by
  have _ : Module.Finite ℝ (Submodule.span ℝ (D : Set E)) :=
    (Submodule.fg_iff_finiteDimensional _).mp (submodule_fg_span_of_pointedCone_fg hFG)
  refine Nat.pos_of_ne_zero fun h0 ↦ hDne ?_
  have hbot : Submodule.span ℝ (D : Set E) = ⊥ := Submodule.finrank_eq_zero.mp h0
  exact le_antisymm (fun x hx ↦ (Submodule.mem_bot ℝ).mpr
    ((Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.subset_span hx))) bot_le

/-- Every spherical face of a spherical `j`-polytope is a spherical `k`-polytope with `k ≤ j`. -/
theorem IsSphericalFace.isSphericalPolytope {j : ℕ} {P F : Set E}
    (hP : IsSphericalPolytope j P) (hF : IsSphericalFace P F) :
    ∃ k ≤ j, IsSphericalPolytope k F := by
  obtain ⟨D, hD, hDne, hEq⟩ := hF
  have hFG := isFaceOf_fg hD hP.cone_fg; have hpos := finrank_span_pos_of_fg_of_ne_bot hFG hDne
  let k := Module.finrank ℝ (Submodule.span ℝ (D : Set E)) - 1
  have hdim : Module.finrank ℝ (Submodule.span ℝ (D : Set E)) = k + 1 :=
    (Nat.sub_add_cancel hpos).symm
  have hle : k + 1 ≤ j + 1 := by
    have _ : Module.Finite ℝ (Submodule.span ℝ (PointedCone.hull ℝ P : Set E)) :=
      (Submodule.fg_iff_finiteDimensional _).mp (submodule_fg_span_of_pointedCone_fg hP.cone_fg)
    rw [← hdim, ← hP.finrank_span_cone]; exact Submodule.finrank_mono (Submodule.span_mono hD.le)
  exact ⟨k, Nat.succ_le_succ_iff.mp hle, D, hP.cone_salient.anti hD.le, hFG, hdim, hEq⟩

/-- Every spherical `j`-polytope is a spherical face of itself. -/
theorem IsSphericalFace.self {j : ℕ} {P : Set E} (hP : IsSphericalPolytope j P) :
    IsSphericalFace P P :=
  ⟨PointedCone.hull ℝ P, PointedCone.IsFaceOf.refl _, hP.cone_ne_bot, hP.eq_sphere_inter_hull⟩

/-- A spherical face of a spherical face is a spherical face of the ambient polytope. -/
theorem IsSphericalFace.trans {P Q F : Set E} (hPQ : IsSphericalFace P Q)
    (hQF : IsSphericalFace Q F) : IsSphericalFace P F := by
  obtain ⟨DQ, hDQ, -, hQeq⟩ := hPQ; obtain ⟨DF, hDF, hDFne, hFeq⟩ := hQF
  rw [hull_eq_of_eq_sphere_inter_cone hQeq] at hDF; exact ⟨DF, hDF.trans hDQ, hDFne, hFeq⟩

/-- A nonempty intersection of two spherical faces of `P` is a spherical face of `P`. -/
theorem IsSphericalFace.inter {P F₁ F₂ : Set E} (h₁ : IsSphericalFace P F₁)
    (h₂ : IsSphericalFace P F₂) (hne : (F₁ ∩ F₂).Nonempty) : IsSphericalFace P (F₁ ∩ F₂) := by
  obtain ⟨D₁, hD₁, -, hEq₁⟩ := h₁; obtain ⟨D₂, hD₂, -, hEq₂⟩ := h₂
  have hinter : F₁ ∩ F₂ = Metric.sphere (0 : E) 1 ∩ ((D₁ ⊓ D₂ : PointedCone ℝ E) : Set E) := by
    rw [hEq₁, hEq₂]; ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_inf]; tauto
  exact ⟨D₁ ⊓ D₂, hD₁.inf_left hD₂, sphere_inter_cone_nonempty_iff.mp (hinter ▸ hne), hinter⟩

/-- If `F` is a spherical face of `P` contained in `P' ⊆ P`, `F` is a spherical face of `P'`. -/
theorem IsSphericalFace.mono {P P' F : Set E} (hPF : IsSphericalFace P F) (hP'P : P' ⊆ P)
    (hFP' : F ⊆ P') : IsSphericalFace P' F := by
  obtain ⟨D, hD, hDne, hFeq⟩ := hPF
  have hle₁ : D ≤ PointedCone.hull ℝ P' := by
    rw [← hull_eq_of_eq_sphere_inter_cone hFeq]; exact Submodule.span_mono hFP'
  have hface := hD.inf_of_le (Submodule.span_mono hP'P)
  rw [inf_eq_right.mpr hle₁] at hface; exact ⟨D, hface, hDne, hFeq⟩

/-- Negation preserves spherical faces. -/
theorem IsSphericalFace.neg {P F : Set E} (hF : IsSphericalFace P F) :
    IsSphericalFace (-P) (-F) := by
  obtain ⟨D, hD, hDne, rfl⟩ := hF
  refine ⟨-D, ?_, fun hbot ↦ hDne (by
    ext x; have h := SetLike.ext_iff.mp hbot (-x); simpa [Submodule.mem_neg] using h), ?_⟩
  · rw [show PointedCone.hull ℝ (-P) = -PointedCone.hull ℝ P from Submodule.span_neg_eq_neg P]
    refine ⟨fun x hx ↦ hD.le (by simpa using hx), fun {x y a} hx hy ha hxy ↦ ?_⟩
    have hxy' : a • (-x) + (-y) ∈ D := by
      have hmem : -(a • x + y) ∈ D := by simpa [Submodule.mem_neg] using hxy
      rwa [neg_add, ← smul_neg] at hmem
    simpa [Submodule.mem_neg] using
      hD.mem_of_smul_add_mem (by simpa using hx) (by simpa using hy) ha hxy'
  · ext x; simp only [Set.mem_neg, Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right,
      norm_neg, SetLike.mem_coe, Submodule.mem_neg]

@[simp] theorem isSphericalFace_neg_iff {P F : Set E} :
    IsSphericalFace (-P) (-F) ↔ IsSphericalFace P F :=
  ⟨fun h ↦ by simpa using h.neg, IsSphericalFace.neg⟩

end FacesAndRelint

namespace SphericalPolytope
section FacesFinset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The finite set of all nonempty spherical faces of `P : SphericalPolytope E j`, bundled with
their dimensions. -/
noncomputable def facesFinset {j : ℕ} (P : SphericalPolytope E j) :
    Finset (Σ k, SphericalPolytope E k) := by
  classical
  let S : Set (Σ k, SphericalPolytope E k) := {q | IsSphericalFace (P : Set E) (q.2 : Set E)}
  have _ : Finite (PointedCone.Face P.cone) := PointedCone.FG.finite_face P.cone_fg
  let g : S → PointedCone.Face P.cone := fun q ↦ ⟨q.val.2.cone, q.property.cone_isFaceOf⟩
  have hginj : Function.Injective g := fun q₁ q₂ hq ↦ Subtype.ext <| sigma_eq_of_coe_eq <| by
    have hcone : q₁.val.2.cone = q₂.val.2.cone := congrArg PointedCone.Face.toPointedCone hq
    rw [q₁.val.2.coe_eq_sphere_inter_cone, q₂.val.2.coe_eq_sphere_inter_cone, hcone]
  have _ : Finite S := Finite.of_injective g hginj
  exact S.toFinite.toFinset

@[simp, grind =] theorem mem_facesFinset_iff {j : ℕ} {P : SphericalPolytope E j}
    {q : Σ k, SphericalPolytope E k} :
    q ∈ P.facesFinset ↔ IsSphericalFace (P : Set E) (q.2 : Set E) := by
  classical simp [facesFinset]

/-- `⟨j, P⟩` belongs to `P.facesFinset`. -/
theorem self_mem_facesFinset {j : ℕ} (P : SphericalPolytope E j) :
    (⟨j, P⟩ : Σ k, SphericalPolytope E k) ∈ P.facesFinset :=
  mem_facesFinset_iff.mpr (IsSphericalFace.self P.isSphericalPolytope)

/-- Every spherical face `F` of `P` occurs as the carrier of an entry in `P.facesFinset`. -/
theorem exists_mem_facesFinset_of_isSphericalFace {j : ℕ} {P : SphericalPolytope E j} {F : Set E}
    (hF : IsSphericalFace (P : Set E) F) :
    ∃ k ≤ j, ∃ Q : SphericalPolytope E k, (Q : Set E) = F ∧ ⟨k, Q⟩ ∈ P.facesFinset := by
  obtain ⟨k, hkj, hFk⟩ := hF.isSphericalPolytope P.isSphericalPolytope
  exact ⟨k, hkj, ⟨F, hFk⟩, rfl, mem_facesFinset_iff.mpr hF⟩

theorem mem_facesFinset_neg_iff {j : ℕ} {P : SphericalPolytope E j}
    {q : Σ k, SphericalPolytope E k} :
    q ∈ P.neg.facesFinset ↔ ⟨q.1, q.2.neg⟩ ∈ P.facesFinset := by
  rw [mem_facesFinset_iff, mem_facesFinset_iff, coe_neg]
  change IsSphericalFace (-↑P) (q.2 : Set E) ↔ IsSphericalFace (↑P) (q.2.neg : Set E)
  rw [coe_neg, ← isSphericalFace_neg_iff (P := (P : Set E)), _root_.neg_neg]

/-- The finite set of all spherical facets of `P : SphericalPolytope E j`. -/
noncomputable def facetsFinset {j : ℕ} (P : SphericalPolytope E j) :
    Finset (SphericalPolytope E (j - 1)) := by
  classical
  let S : Set (SphericalPolytope E (j - 1)) :=
    {F | 1 ≤ j ∧ IsSphericalFace (P : Set E) (F : Set E)}
  let ι : SphericalPolytope E (j - 1) → Σ k, SphericalPolytope E k := fun F ↦ ⟨j - 1, F⟩
  have hι : Function.Injective ι := fun F₁ F₂ h ↦ SetLike.coe_injective
    (by simpa [ι] using congrArg (fun q : Σ k, SphericalPolytope E k ↦ (q.2 : Set E)) h)
  exact ((P.facesFinset.finite_toSet.preimage hι.injOn).subset
    (fun F hF ↦ mem_facesFinset_iff.mpr hF.2) : S.Finite).toFinset

@[simp, grind =] theorem mem_facetsFinset_iff {j : ℕ} {P : SphericalPolytope E j}
    {F : SphericalPolytope E (j - 1)} :
    F ∈ P.facetsFinset ↔ 1 ≤ j ∧ IsSphericalFace (P : Set E) (F : Set E) := by
  classical simp [facetsFinset]

/-- A spherical `0`-polytope has no nonempty facets. -/
@[simp] theorem facetsFinset_zero (P : SphericalPolytope E 0) : P.facetsFinset = ∅ := by
  ext F; rw [mem_facetsFinset_iff]; simp

/-- For `1 ≤ j`, `F ∈ P.facetsFinset` iff `IsSphericalFace P F`. -/
theorem mem_facetsFinset_iff_of_pos {j : ℕ} {P : SphericalPolytope E j} (hj : 1 ≤ j)
    {F : SphericalPolytope E (j - 1)} :
    F ∈ P.facetsFinset ↔ IsSphericalFace (P : Set E) (F : Set E) := by simp [hj]

/-- `F ∈ P.facetsFinset` iff `IsSphericalFacet P F`. -/
theorem mem_facetsFinset_iff_isSphericalFacet {j : ℕ} {P : SphericalPolytope E j}
    {F : SphericalPolytope E (j - 1)} :
    F ∈ P.facetsFinset ↔ IsSphericalFacet (P : Set E) (F : Set E) := by
  rw [mem_facetsFinset_iff, isSphericalFacet_def]
  have hfinF := F.finrank_span_cone; have hfinP := P.finrank_span_cone
  rw [cone_def] at hfinF hfinP
  refine ⟨fun ⟨hj, hF⟩ ↦ ⟨hF, (fun hEq ↦ by
    have := P.isSphericalPolytope.dim_unique (hEq ▸ F.isSphericalPolytope); omega),
    by rw [hfinF, hfinP]; omega⟩, fun ⟨hF, _, hdim⟩ ↦ by
      rw [hfinF, hfinP] at hdim; exact ⟨by omega, hF⟩⟩

theorem mem_facetsFinset_neg_iff {j : ℕ} {P : SphericalPolytope E j}
    {F : SphericalPolytope E (j - 1)} : F ∈ P.neg.facetsFinset ↔ F.neg ∈ P.facetsFinset := by
  rw [mem_facetsFinset_iff, mem_facetsFinset_iff, coe_neg, coe_neg]
  exact and_congr Iff.rfl ⟨fun h ↦ by simpa using h.neg, fun h ↦ by simpa using h.neg⟩

/-- The facets of `P.neg` are the antipodes of the facets of `P`. -/
theorem facetsFinset_neg {j : ℕ} (P : SphericalPolytope E j) :
    P.neg.facetsFinset =
      P.facetsFinset.map ⟨SphericalPolytope.neg, SphericalPolytope.neg_injective⟩ := by
  ext F; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_facetsFinset_neg_iff]
  exact ⟨fun h ↦ ⟨F.neg, h, neg_neg F⟩, fun ⟨G, hG, hEq⟩ ↦ hEq ▸ by simpa using hG⟩

/-- Every facet of `P` belongs to `P.facesFinset`. -/
theorem mem_facesFinset_of_mem_facetsFinset {j : ℕ} {P : SphericalPolytope E j}
    {F : SphericalPolytope E (j - 1)} (hF : F ∈ P.facetsFinset) :
    (⟨j - 1, F⟩ : Σ k, SphericalPolytope E k) ∈ P.facesFinset :=
  mem_facesFinset_iff.mpr (mem_facetsFinset_iff.mp hF).2

end FacesFinset
end SphericalPolytope

section Relint
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **spherical relative interior** of `P`:
`Metric.sphere (0 : E) 1 ∩ intrinsicInterior ℝ (PointedCone.hull ℝ P : Set E)`. -/
def sphericalRelint (P : Set E) : Set E :=
  Metric.sphere (0 : E) 1 ∩ intrinsicInterior ℝ (PointedCone.hull ℝ P : Set E)

/-- Definitional unfolding of `Convex.sphericalRelint`. -/
theorem sphericalRelint_def (P : Set E) :
    sphericalRelint P =
      Metric.sphere (0 : E) 1 ∩ intrinsicInterior ℝ (PointedCone.hull ℝ P : Set E) := rfl

/-- Membership characterization of `Convex.sphericalRelint`. -/
@[simp, grind =] theorem mem_sphericalRelint_iff {P : Set E} {x : E} :
    x ∈ sphericalRelint P ↔
      x ∈ Metric.sphere (0 : E) 1 ∧ x ∈ intrinsicInterior ℝ (PointedCone.hull ℝ P : Set E) :=
  Iff.rfl

/-- For a spherical polytope `P`, `sphericalRelint P ⊆ P`. -/
theorem sphericalRelint_subset {j : ℕ} {P : Set E} (hP : IsSphericalPolytope j P) :
    sphericalRelint P ⊆ P := fun _ hx ↦
  hP.eq_sphere_inter_hull.symm ▸ ⟨hx.1, intrinsicInterior_subset hx.2⟩

/-- Negation commutes with `Convex.sphericalRelint`. -/
@[simp] theorem sphericalRelint_neg (P : Set E) : sphericalRelint (-P) = -sphericalRelint P := by
  let eL : E ≃ₗ[ℝ] E := LinearEquiv.mk (-LinearMap.id) Neg.neg neg_neg neg_neg
  let e : E ≃ᴬ[ℝ] E := {
    toAffineEquiv := eL.toAffineEquiv
    continuous_toFun := continuous_neg
    continuous_invFun := continuous_neg }
  have he_apply (y : E) : e y = -y := rfl
  have he_coe (s : Set E) : e '' s = -s := by
    ext x; simp only [Set.mem_image, Set.mem_neg]
    exact ⟨fun ⟨y, hy, h⟩ ↦ (show y = -x by simpa [he_apply] using congrArg Neg.neg h) ▸ hy,
      fun h ↦ ⟨-x, h, by rw [he_apply, neg_neg]⟩⟩
  have hcoe : ((-PointedCone.hull ℝ P : PointedCone ℝ E) : Set E) =
      -(PointedCone.hull ℝ P : Set E) := rfl
  have hint : intrinsicInterior ℝ (PointedCone.hull ℝ (-P) : Set E) =
      -intrinsicInterior ℝ (PointedCone.hull ℝ P : Set E) := by
    rw [show PointedCone.hull ℝ (-P) = -PointedCone.hull ℝ P from Submodule.span_neg_eq_neg P,
      hcoe, ← he_coe, e.intrinsicInterior_image, he_coe]
  ext x; simp only [Set.mem_neg, mem_sphericalRelint_iff, Metric.mem_sphere, dist_zero_right,
    norm_neg, hint]

private lemma affineSpan_pointedCone_eq_span (C : PointedCone ℝ E) :
    (affineSpan ℝ (C : Set E) : Set E) = (Submodule.span ℝ (C : Set E) : Set E) := by
  have hdir : (affineSpan ℝ (C : Set E)).direction = Submodule.span ℝ (C : Set E) := by
    rw [direction_affineSpan]
    refine le_antisymm ?_ (Submodule.span_le.mpr fun x hx ↦ by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hx C.zero_mem)
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  have hmem : (0 : E) ∈ affineSpan ℝ (C : Set E) := subset_affineSpan ℝ _ C.zero_mem
  ext x
  exact ⟨fun hx ↦ hdir ▸ (by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hmem),
    fun hx ↦ by simpa using AffineSubspace.vadd_mem_of_mem_direction (hdir ▸ hx) hmem⟩

private lemma mem_affineSpan_cone_iff {C : PointedCone ℝ E} {x : E} :
    x ∈ affineSpan ℝ (C : Set E) ↔ x ∈ Submodule.span ℝ (C : Set E) := by
  have h := Set.ext_iff.mp (affineSpan_pointedCone_eq_span C) x
  simpa only [SetLike.mem_coe] using h

/-- Characterization (a) of `sphericalRelint`: topological interior of `P` inside
`Metric.sphere (0 : E) 1 ∩ Submodule.span ℝ (PointedCone.hull ℝ P : Set E)`. -/
theorem sphericalRelint_eq_subtype_interior {P : Set E}
    (hP : P = Metric.sphere (0 : E) 1 ∩ (PointedCone.hull ℝ P : Set E)) :
    sphericalRelint P = Subtype.val '' interior (((↑) : ↥(Metric.sphere (0 : E) 1 ∩
      (Submodule.span ℝ (PointedCone.hull ℝ P : Set E) : Set E)) → E) ⁻¹' P) := by
  set C : PointedCone ℝ E := PointedCone.hull ℝ P
  set W : Submodule ℝ E := Submodule.span ℝ (C : Set E)
  set SW : Set E := Metric.sphere (0 : E) 1 ∩ (W : Set E)
  ext x; constructor
  · intro hx
    have hxint := hx.2; rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hxint
    refine ⟨⟨x, hx.1, mem_affineSpan_cone_iff.mp hxint.1⟩, mem_interior_iff_mem_nhds.mpr ?_, rfl⟩
    filter_upwards [continuous_subtypeVal.continuousAt.eventually hxint.2] with y hy
    change y.val ∈ P; rw [hP]; exact ⟨y.property.1, hy (mem_affineSpan_cone_iff.mpr y.property.2)⟩
  · rintro ⟨⟨y, hySW⟩, hyint, rfl⟩
    have hynorm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hySW.1
    have hyne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hynorm; exact zero_ne_one hynorm
    obtain ⟨U, hU_nhds, hUP⟩ := (mem_nhds_subtype SW ⟨y, hySW⟩ _).mp
      (mem_interior_iff_mem_nhds.mp hyint)
    let r : E → E := fun z ↦ ‖z‖⁻¹ • z
    have hr_cont : ContinuousAt r y :=
      (continuous_norm.continuousAt.inv₀ (by rw [hynorm]; exact one_ne_zero)).smul continuousAt_id
    have hU_nhds' : r ⁻¹' U ∈ 𝓝 y :=
      hr_cont.preimage_mem_nhds (by simpa [r, hynorm] using hU_nhds)
    refine ⟨hySW.1, TauCeti.mem_intrinsicInterior_iff_eventually.mpr
      ⟨mem_affineSpan_cone_iff.mpr hySW.2, ?_⟩⟩
    filter_upwards [hU_nhds', isOpen_ne.mem_nhds hyne] with z hzU hzne hzA
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    have hrzSW : r z ∈ SW := ⟨by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hnz.le), inv_mul_cancel₀ hnz.ne'],
      W.smul_mem _ (mem_affineSpan_cone_iff.mp hzA)⟩
    have hrzC : r z ∈ C := by
      have hrzP : r z ∈ P := hUP (a := ⟨r z, hrzSW⟩) hzU; rw [hP] at hrzP; exact hrzP.2
    simpa [r, smul_inv_smul₀ hnz.ne'] using PointedCone.smul_mem C hnz.le hrzC

/-- If a spherical face `F` of `P` meets `sphericalRelint P`, then `F = P`. -/
theorem IsSphericalFace.eq_of_inter_sphericalRelint_nonempty {j : ℕ} {P F : Set E}
    (hP : IsSphericalPolytope j P) (hF : IsSphericalFace P F)
    (hne : (F ∩ sphericalRelint P).Nonempty) : F = P := by
  obtain ⟨x, hxF, hxRel⟩ := hne
  have hDeq : PointedCone.hull ℝ F = PointedCone.hull ℝ P :=
    SetLike.coe_injective <| hF.cone_isFaceOf.isExtreme.eq_of_mem_intrinsicInterior
      (PointedCone.subset_hull hxF) hxRel.2
  obtain ⟨D, -, -, hFeq⟩ := hF; rw [hull_eq_of_eq_sphere_inter_cone hFeq] at hDeq
  rw [hFeq, hDeq, ← hP.eq_sphere_inter_hull]

private lemma exists_isFaceOf_mem_intrinsicInterior [FiniteDimensional ℝ E] {C : PointedCone ℝ E}
    (hFG : C.FG) {x : E} (hx : x ∈ C) :
    ∃ D : PointedCone ℝ E, D.IsFaceOf C ∧ x ∈ intrinsicInterior ℝ (D : Set E) := by
  let S : Set (PointedCone ℝ E) := {F | F.IsFaceOf C ∧ x ∈ F}
  let D : PointedCone ℝ E := C ⊓ sInf S
  have hD : D.IsFaceOf C := PointedCone.IsFaceOf.sInf S fun F hF ↦ hF.1
  have hxD : x ∈ D := ⟨hx, Submodule.mem_sInf.mpr fun F hF ↦ hF.2⟩
  refine ⟨D, hD, ?_⟩
  by_contra hxnot
  have hDpoly := isConvexPolyhedron_of_fg (isFaceOf_fg hD hFG)
  have hxfr : x ∈ intrinsicFrontier ℝ (D : Set E) := by
    rw [← hDpoly.isClosed.sdiff_intrinsicInterior]
    exact ⟨hxD, hxnot⟩
  obtain ⟨F, hFexp, hxF, hFne⟩ := hDpoly.exists_isExposed_ne_of_mem_intrinsicFrontier hxfr
  obtain ⟨K, hKD, hKeq⟩ := hFexp.exists_isFaceOf_coe_eq ⟨x, hxF⟩
  have hDK : D ≤ K :=
    inf_le_of_right_le (sInf_le ⟨hKD.trans hD, SetLike.mem_coe.mp (hKeq.symm ▸ hxF)⟩)
  exact hFne (hKeq.symm.trans (congrArg SetLike.coe (le_antisymm hKD.le hDK)))

/-- Characterization (b) of `sphericalRelint`: complement in `P` of all proper spherical faces. -/
theorem sphericalRelint_eq_sdiff_iUnion_properFaces [FiniteDimensional ℝ E] {j : ℕ} {P : Set E}
    (hP : IsSphericalPolytope j P) :
    sphericalRelint P = P \ ⋃ F ∈ {F : Set E | IsSphericalFace P F ∧ F ≠ P}, F := by
  ext x; simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists,
    not_and]
  refine ⟨fun hxRel ↦ ⟨sphericalRelint_subset hP hxRel, fun F ⟨hF, hne⟩ hxF ↦
    hne (hF.eq_of_inter_sphericalRelint_nonempty hP ⟨x, hxF, hxRel⟩)⟩, fun ⟨hxP, hxnot⟩ ↦ ?_⟩
  have hxC : x ∈ PointedCone.hull ℝ P := (hP.eq_sphere_inter_hull ▸ hxP).2
  have hxS : x ∈ Metric.sphere (0 : E) 1 := hP.subset_sphere hxP
  obtain ⟨D, hD, hxintD⟩ := exists_isFaceOf_mem_intrinsicInterior hP.cone_fg hxC
  let F : Set E := Metric.sphere (0 : E) 1 ∩ (D : Set E)
  have hDne : D ≠ ⊥ := fun hbot ↦ by
    have hx0 := (Submodule.mem_bot ℝ).mp
      (hbot ▸ intrinsicInterior_subset hxintD : x ∈ (⊥ : PointedCone ℝ E))
    rw [hx0, Metric.mem_sphere, dist_zero_right, norm_zero] at hxS; exact zero_ne_one hxS
  have hFP : F = P := by_contra fun hne ↦
    hxnot F ⟨⟨D, hD, hDne, rfl⟩, hne⟩ ⟨hxS, intrinsicInterior_subset hxintD⟩
  exact ⟨hxS, (hull_eq_of_eq_sphere_inter_cone (P := F) (C := D) rfl).symm.trans
    (by rw [hFP]) ▸ hxintD⟩

/-- Every spherical `j`-polytope has a nonempty spherical relative interior. -/
theorem sphericalRelint_nonempty [FiniteDimensional ℝ E] {j : ℕ} {P : Set E}
    (hP : IsSphericalPolytope j P) : (sphericalRelint P).Nonempty := by
  let C : PointedCone ℝ E := PointedCone.hull ℝ P
  obtain ⟨y, hyint⟩ := (Set.nonempty_of_mem C.zero_mem).intrinsicInterior C.convex
  have hy0 : y ≠ 0 := by
    intro h0; subst h0
    obtain ⟨v, hvC, hv0⟩ : ∃ v ∈ C, v ≠ 0 := by_contra fun hall ↦ by
      push Not at hall
      exact hP.cone_ne_bot (le_antisymm (fun w hw ↦ (Submodule.mem_bot ℝ).mpr (hall w hw)) bot_le)
    have hdir : -v ∈ (affineSpan ℝ (C : Set E)).direction := by
      rw [direction_affineSpan]
      simpa [vsub_eq_sub, zero_sub] using vsub_mem_vectorSpan ℝ C.zero_mem hvC
    obtain ⟨ε, hεC, hεpos⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hyint hdir).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hpos : (0 : ℝ) < ε := mem_Ioi.mp hεpos; rw [zero_add, smul_neg] at hεC
    exact hP.cone_salient (ε • v) (PointedCone.smul_mem C hpos.le hvC) (smul_ne_zero hpos.ne' hv0)
      (by simpa using hεC)
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  refine ⟨‖y‖⁻¹ • y, by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hny.le), inv_mul_cancel₀ hny.ne'], ?_⟩
  rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hyint ⊢
  refine ⟨mem_affineSpan_cone_iff.mpr (Submodule.smul_mem _ _ (mem_affineSpan_cone_iff.mp hyint.1)),
    ?_⟩
  have htend : Tendsto (fun z : E ↦ ‖y‖ • z) (𝓝 (‖y‖⁻¹ • y)) (𝓝 y) := by
    convert (continuous_const_smul ‖y‖).tendsto (‖y‖⁻¹ • y) using 2
    exact (smul_inv_smul₀ hny.ne' y).symm
  filter_upwards [htend.eventually hyint.2] with z hz hzA
  have hzW : ‖y‖ • z ∈ affineSpan ℝ (C : Set E) :=
    mem_affineSpan_cone_iff.mpr (Submodule.smul_mem _ _ (mem_affineSpan_cone_iff.mp hzA))
  simpa [inv_smul_smul₀ hny.ne'] using PointedCone.smul_mem C (inv_nonneg.mpr hny.le) (hz hzW)

end Relint

section RelintInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Inclusion of spherical polytopes of the same dimension implies inclusion of relative
interiors. -/
theorem sphericalRelint_mono_of_subset {j : ℕ} {P Q : SphericalPolytope E j}
    (hPQ : (P : Set E) ⊆ (Q : Set E)) :
    sphericalRelint (P : Set E) ⊆ sphericalRelint (Q : Set E) := by
  have hcone : P.cone ≤ Q.cone := Submodule.span_mono hPQ
  have hspan_eq := Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono hcone)
    (by rw [P.finrank_span_cone, Q.finrank_span_cone])
  have haff : affineSpan ℝ (P.cone : Set E) = affineSpan ℝ (Q.cone : Set E) := by
    ext x; rw [← SetLike.mem_coe, affineSpan_pointedCone_eq_span, hspan_eq,
      ← affineSpan_pointedCone_eq_span, SetLike.mem_coe]
  exact fun x hx ↦ ⟨hx.1, TauCeti.intrinsicInterior_mono_of_affineSpan_eq hcone haff hx.2⟩

end RelintInner

/-! ### 3. Face-to-face spherical subdivisions -/

section Subdivision
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite family `s` of spherical `j`-polytopes is a **face-to-face spherical subdivision** of
`P` if `P = ⋃ Q ∈ s, Q`, distinct members have disjoint `sphericalRelint`, and nonempty
intersections are common spherical faces. -/
def IsSphericalSubdivision {j : ℕ} (P : SphericalPolytope E j)
    (s : Finset (SphericalPolytope E j)) : Prop :=
  (P : Set E) = ⋃ Q ∈ s, (Q : Set E) ∧
    (∀ Q₁ ∈ s, ∀ Q₂ ∈ s, Q₁ ≠ Q₂ →
      Disjoint (sphericalRelint (Q₁ : Set E)) (sphericalRelint (Q₂ : Set E))) ∧
    ∀ Q₁ ∈ s, ∀ Q₂ ∈ s, ((Q₁ : Set E) ∩ (Q₂ : Set E)).Nonempty →
      IsSphericalFace (Q₁ : Set E) ((Q₁ : Set E) ∩ (Q₂ : Set E)) ∧
        IsSphericalFace (Q₂ : Set E) ((Q₁ : Set E) ∩ (Q₂ : Set E))

/-- Definitional unfolding of `Convex.IsSphericalSubdivision`. -/
theorem isSphericalSubdivision_def {j : ℕ} (P : SphericalPolytope E j)
    (s : Finset (SphericalPolytope E j)) :
    IsSphericalSubdivision P s = ((P : Set E) = ⋃ Q ∈ s, (Q : Set E) ∧
      (∀ Q₁ ∈ s, ∀ Q₂ ∈ s, Q₁ ≠ Q₂ →
        Disjoint (sphericalRelint (Q₁ : Set E)) (sphericalRelint (Q₂ : Set E))) ∧
      ∀ Q₁ ∈ s, ∀ Q₂ ∈ s, ((Q₁ : Set E) ∩ (Q₂ : Set E)).Nonempty →
        IsSphericalFace (Q₁ : Set E) ((Q₁ : Set E) ∩ (Q₂ : Set E)) ∧
          IsSphericalFace (Q₂ : Set E) ((Q₁ : Set E) ∩ (Q₂ : Set E))) := rfl

/-- Characterization of `Convex.IsSphericalSubdivision`. -/
theorem isSphericalSubdivision_iff {j : ℕ} {P : SphericalPolytope E j}
    {s : Finset (SphericalPolytope E j)} :
    IsSphericalSubdivision P s ↔ (P : Set E) = ⋃ Q ∈ s, (Q : Set E) ∧
      (∀ Q₁ ∈ s, ∀ Q₂ ∈ s, Q₁ ≠ Q₂ →
        Disjoint (sphericalRelint (Q₁ : Set E)) (sphericalRelint (Q₂ : Set E))) ∧
      ∀ Q₁ ∈ s, ∀ Q₂ ∈ s, ((Q₁ : Set E) ∩ (Q₂ : Set E)).Nonempty →
        IsSphericalFace (Q₁ : Set E) ((Q₁ : Set E) ∩ (Q₂ : Set E)) ∧
          IsSphericalFace (Q₂ : Set E) ((Q₁ : Set E) ∩ (Q₂ : Set E)) := Iff.rfl

/-- Every piece of a spherical subdivision of `P` is a subset of `P`. -/
theorem IsSphericalSubdivision.subset_of_mem {j : ℕ} {P : SphericalPolytope E j}
    {s : Finset (SphericalPolytope E j)} (hs : IsSphericalSubdivision P s)
    {Q : SphericalPolytope E j} (hQ : Q ∈ s) : (Q : Set E) ⊆ (P : Set E) := by
  rw [hs.1]; exact subset_biUnion_of_mem hQ

/-- Antipodal reflection preserves face-to-face spherical subdivisions. -/
theorem IsSphericalSubdivision.neg {j : ℕ} {P : SphericalPolytope E j}
    {s : Finset (SphericalPolytope E j)} (hs : IsSphericalSubdivision P s) :
    IsSphericalSubdivision P.neg
      (s.map ⟨SphericalPolytope.neg, SphericalPolytope.neg_injective⟩) := by
  have hneg_inter (A B : Set E) : -(A ∩ B) = -A ∩ -B := by ext; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [SphericalPolytope.coe_neg, hs.1]; ext x
    simp only [Set.mem_neg, Set.mem_iUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
      SetLike.mem_coe]
    exact ⟨fun ⟨Q, hQ, hxQ⟩ ↦ ⟨Q.neg, ⟨Q, hQ, rfl⟩, by simpa using hxQ⟩,
      fun ⟨_, ⟨Q, hQ, rfl⟩, hxQ⟩ ↦ ⟨Q, hQ, hxQ⟩⟩
  · intro R₁ hR₁ R₂ hR₂ hne
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_map.mp hR₁; obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_map.mp hR₂
    change Disjoint (sphericalRelint (Q₁.neg : Set E)) (sphericalRelint (Q₂.neg : Set E))
    rw [SphericalPolytope.coe_neg, SphericalPolytope.coe_neg, sphericalRelint_neg,
      sphericalRelint_neg]
    exact (hs.2.1 Q₁ hQ₁ Q₂ hQ₂ fun h ↦ hne (congrArg SphericalPolytope.neg h)).preimage Neg.neg
  · intro R₁ hR₁ R₂ hR₂ hne
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_map.mp hR₁; obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_map.mp hR₂
    change ((Q₁.neg : Set E) ∩ (Q₂.neg : Set E)).Nonempty at hne
    change IsSphericalFace (Q₁.neg : Set E) ((Q₁.neg : Set E) ∩ (Q₂.neg : Set E)) ∧
      IsSphericalFace (Q₂.neg : Set E) ((Q₁.neg : Set E) ∩ (Q₂.neg : Set E))
    rw [SphericalPolytope.coe_neg, SphericalPolytope.coe_neg, ← hneg_inter] at hne ⊢
    obtain ⟨x, hx⟩ := hne
    obtain ⟨h₁, h₂⟩ := hs.2.2 Q₁ hQ₁ Q₂ hQ₂ ⟨-x, by simpa [Set.mem_neg] using hx⟩
    exact ⟨h₁.neg, h₂.neg⟩

end Subdivision

/-! ### 4. Concrete `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- The nonnegative quadrant cone in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def orthantConeFinTwo : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  PointedCone.hull ℝ
    {EuclideanSpace.single (0 : Fin 2) (1 : ℝ), EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}

/-- Membership in `orthantConeFinTwo` holds iff both coordinates are nonnegative. -/
@[simp, grind =] theorem mem_orthantConeFinTwo_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ orthantConeFinTwo ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  · induction hx using Submodule.span_induction with
    | mem y hy => rcases hy with rfl | rfl <;> simp
    | zero => simp
    | add a b _ _ ha hb => exact ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2 hb.2⟩
    | smul c a _ ha => exact ⟨mul_nonneg c.val_nonneg ha.1, mul_nonneg c.val_nonneg ha.2⟩
  · have hdecomp : x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp
    rw [hdecomp]
    exact orthantConeFinTwo.add_mem
      (PointedCone.smul_mem _ hx0 (PointedCone.subset_hull (Or.inl rfl)))
      (PointedCone.smul_mem _ hx1 (PointedCone.subset_hull (Or.inr rfl)))

/-- `orthantConeFinTwo` is salient. -/
theorem salient_orthantConeFinTwo :
    (orthantConeFinTwo : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))).Salient := by
  intro x hx hne hnx
  have h1 := mem_orthantConeFinTwo_iff.mp hx; have h2 := mem_orthantConeFinTwo_iff.mp hnx
  simp only [PiLp.neg_apply, neg_nonneg] at h2
  apply hne; ext i; fin_cases i <;> dsimp <;> linarith

/-- `orthantConeFinTwo` is finitely generated. -/
theorem fg_orthantConeFinTwo : orthantConeFinTwo.FG := by
  classical
  exact ⟨{EuclideanSpace.single (0 : Fin 2) (1 : ℝ), EuclideanSpace.single (1 : Fin 2) (1 : ℝ)},
    by simp [orthantConeFinTwo]⟩

/-- The linear span of `orthantConeFinTwo` has dimension `2`. -/
theorem finrank_span_orthantConeFinTwo :
    Module.finrank ℝ (Submodule.span ℝ (orthantConeFinTwo : Set (EuclideanSpace ℝ (Fin 2)))) =
      1 + 1 := by
  have htop : Submodule.span ℝ (orthantConeFinTwo : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ by
      have hdecomp : x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp
      rw [hdecomp]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (mem_orthantConeFinTwo_iff.mpr (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (mem_orthantConeFinTwo_iff.mpr (by simp))))
  rw [htop, finrank_top, finrank_euclideanSpace_fin]

/-- `orthantConeFinTwo` is nonzero. -/
theorem orthantConeFinTwo_ne_bot : orthantConeFinTwo ≠ ⊥ := fun hbot ↦ by
  have h0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ orthantConeFinTwo :=
    mem_orthantConeFinTwo_iff.mpr (by simp)
  rw [hbot, Submodule.mem_bot] at h0
  have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp at hval

/-- The positive-orthant spherical `1`-polytope in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def orthantSphericalPolytopeFinTwo :
    SphericalPolytope (EuclideanSpace ℝ (Fin 2)) 1 :=
  SphericalPolytope.ofCone orthantConeFinTwo salient_orthantConeFinTwo fg_orthantConeFinTwo
    finrank_span_orthantConeFinTwo

end Witness

end Convex
