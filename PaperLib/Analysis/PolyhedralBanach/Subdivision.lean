module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Polyhedral Subdivisions, Carriers, Dual Graphs, and Piecewise-Affine Subdivisions

Polyhedral subdivisions of convex polytopes in finite-dimensional real normed spaces, built on
`PaperLib.Analysis.PolyhedralBanach.{Polytope,FacePoly}`, `TauCeti`, and `Mathlib`:
relative-interior partitions, face polynomials, common refinements, face restrictions, cell
carriers, dual-graph connectivity, shared-facet carriers, piecewise-affine max/min subdivisions,
transversality relative to faces, and positive/negative non-vacuity witnesses on `Fin 2 → ℝ`.

## Main declarations

- `Convex.IsPolyhedralSubdivision`, `Convex.subdivisionFaceCount`, `Convex.subdivisionFacePoly`,
  `Convex.subdivisionRefinement`, `Convex.subdivisionRestrict`, `Convex.faceCarrier`,
  `Convex.subdivisionDualGraph`, `Convex.IsPolyhedralSubdivision.connected_subdivisionDualGraph`,
  `Convex.IsPolyhedralSubdivision.faceCarrier_sharedFacet_eq_self`.
- `Convex.IsAffineOn`, `Convex.pwMax`, `Convex.pwMin`, `Convex.maxSubdivision`,
  `Convex.minSubdivision`, `Convex.exists_mem_maxSubdivision_restrict_superset`,
  `Convex.mem_maxSubdivision_restrict_top_iff`,
  `Convex.exists_mem_minSubdivision_restrict_superset`,
  `Convex.mem_minSubdivision_restrict_top_iff`, `Convex.AreTransverseSubdivisions`.
-/

@[expose] public section

open Set Filter Topology
open scoped Polynomial
namespace Convex

/-! ### Polyhedral subdivisions and relative-interior partitions -/
section Basic
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
/-- A finite family `𝒴` is a **polyhedral subdivision** of `Q` if every cell is a nonempty
polytope, `⋃ C ∈ 𝒴, C = Q`, `𝒴` is closed under nonempty faces, and any two cells meet in a common
face. -/
def IsPolyhedralSubdivision (Q : Set E) (𝒴 : Finset (Set E)) : Prop :=
  (∀ C ∈ 𝒴, IsPolytope C ∧ C.Nonempty) ∧ (⋃ C ∈ 𝒴, C) = Q ∧
    (∀ C ∈ 𝒴, ∀ F, IsFace C F → F.Nonempty → F ∈ 𝒴) ∧
    ∀ C₁ ∈ 𝒴, ∀ C₂ ∈ 𝒴, IsFace C₁ (C₁ ∩ C₂) ∧ IsFace C₂ (C₁ ∩ C₂)
theorem isPolyhedralSubdivision_def (Q : Set E) (𝒴 : Finset (Set E)) :
    IsPolyhedralSubdivision Q 𝒴 =
      ((∀ C ∈ 𝒴, IsPolytope C ∧ C.Nonempty) ∧ (⋃ C ∈ 𝒴, C) = Q ∧
        (∀ C ∈ 𝒴, ∀ F, IsFace C F → F.Nonempty → F ∈ 𝒴) ∧
        ∀ C₁ ∈ 𝒴, ∀ C₂ ∈ 𝒴, IsFace C₁ (C₁ ∩ C₂) ∧ IsFace C₂ (C₁ ∩ C₂)) := rfl
@[simp, grind =] theorem isPolyhedralSubdivision_iff {Q : Set E} {𝒴 : Finset (Set E)} :
    IsPolyhedralSubdivision Q 𝒴 ↔
      (∀ C ∈ 𝒴, IsPolytope C ∧ C.Nonempty) ∧ (⋃ C ∈ 𝒴, C) = Q ∧
        (∀ C ∈ 𝒴, ∀ F, IsFace C F → F.Nonempty → F ∈ 𝒴) ∧
        ∀ C₁ ∈ 𝒴, ∀ C₂ ∈ 𝒴, IsFace C₁ (C₁ ∩ C₂) ∧ IsFace C₂ (C₁ ∩ C₂) := Iff.rfl
theorem IsPolyhedralSubdivision.isPolytope_of_mem {Q : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) {C : Set E} (hC : C ∈ 𝒴) : IsPolytope C := (h𝒴.1 C hC).1
theorem IsPolyhedralSubdivision.nonempty_of_mem {Q : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) {C : Set E} (hC : C ∈ 𝒴) : C.Nonempty := (h𝒴.1 C hC).2
theorem IsPolyhedralSubdivision.biUnion_eq {Q : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) : (⋃ C ∈ 𝒴, C) = Q := h𝒴.2.1
theorem IsPolyhedralSubdivision.subset_of_mem {Q : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) {C : Set E} (hC : C ∈ 𝒴) : C ⊆ Q :=
  fun _ hx ↦ h𝒴.2.1 ▸ mem_iUnion₂.mpr ⟨C, hC, hx⟩
theorem IsPolyhedralSubdivision.face_mem {Q : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) {C F : Set E} (hC : C ∈ 𝒴)
    (hF : IsFace C F) (hFne : F.Nonempty) : F ∈ 𝒴 := h𝒴.2.2.1 C hC F hF hFne
theorem IsPolyhedralSubdivision.isFace_inter_left {Q : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) {C₁ C₂ : Set E} (h₁ : C₁ ∈ 𝒴) (h₂ : C₂ ∈ 𝒴) :
    IsFace C₁ (C₁ ∩ C₂) := (h𝒴.2.2.2 C₁ h₁ C₂ h₂).1
theorem IsPolyhedralSubdivision.isFace_inter_right {Q : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) {C₁ C₂ : Set E} (h₁ : C₁ ∈ 𝒴) (h₂ : C₂ ∈ 𝒴) :
    IsFace C₂ (C₁ ∩ C₂) := (h𝒴.2.2.2 C₁ h₁ C₂ h₂).2
theorem IsPolyhedralSubdivision.inter_mem {Q : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) {C₁ C₂ : Set E} (h₁ : C₁ ∈ 𝒴) (h₂ : C₂ ∈ 𝒴)
    (hne : (C₁ ∩ C₂).Nonempty) : C₁ ∩ C₂ ∈ 𝒴 := h𝒴.face_mem h₁ (h𝒴.isFace_inter_left h₁ h₂) hne
end Basic
section PartitionNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Distinct cells of a polyhedral subdivision have disjoint intrinsic interiors. -/
theorem IsPolyhedralSubdivision.disjoint_intrinsicInterior {Q : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) {C₁ C₂ : Set E} (h₁ : C₁ ∈ 𝒴) (h₂ : C₂ ∈ 𝒴)
    (hne : C₁ ≠ C₂) : Disjoint (intrinsicInterior ℝ C₁) (intrinsicInterior ℝ C₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne <|
    ((h𝒴.isFace_inter_left h₁ h₂).eq_of_mem_intrinsicInterior
      ⟨intrinsicInterior_subset hx₁, intrinsicInterior_subset hx₂⟩ hx₁).symm.trans
    ((h𝒴.isFace_inter_right h₁ h₂).eq_of_mem_intrinsicInterior
      ⟨intrinsicInterior_subset hx₁, intrinsicInterior_subset hx₂⟩ hx₂)
variable [FiniteDimensional ℝ E]
/-- Every point of `Q` lies in the intrinsic interior of some cell of `𝒴`. -/
theorem IsPolyhedralSubdivision.eq_biUnion_intrinsicInterior {Q : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) : Q = ⋃ C ∈ 𝒴, intrinsicInterior ℝ C := by
  refine Subset.antisymm (fun x hxQ ↦ ?_) (iUnion₂_subset fun C hC ↦
    intrinsicInterior_subset.trans (h𝒴.subset_of_mem hC))
  obtain ⟨C, hC𝒴, hxC⟩ := mem_iUnion₂.mp (h𝒴.biUnion_eq.symm ▸ hxQ)
  exact mem_iUnion₂.mpr ⟨minimalFace C x,
    h𝒴.face_mem hC𝒴 (isFace_minimalFace (h𝒴.isPolytope_of_mem hC𝒴) hxC)
      (minimalFace_nonempty C x),
    mem_intrinsicInterior_minimalFace (h𝒴.isPolytope_of_mem hC𝒴) hxC⟩
/-- Every point of `Q` belongs to the intrinsic interior of a unique cell of `𝒴`. -/
theorem IsPolyhedralSubdivision.existsUnique_mem_intrinsicInterior {Q : Set E}
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴) {x : E} (hx : x ∈ Q) :
    ∃! C : Set E, C ∈ 𝒴 ∧ x ∈ intrinsicInterior ℝ C := by
  obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp (h𝒴.eq_biUnion_intrinsicInterior ▸ hx)
  exact ⟨C, ⟨hC, hxC⟩, fun C' ⟨hC', hxC'⟩ ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (h𝒴.disjoint_intrinsicInterior hC' hC hne) hxC' hxC⟩
end PartitionNormed

/-! ### Subdivision face counts and face polynomials -/
section FacePoly
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Number of `k`-dimensional cells in a finite cell family `𝒴`. -/
noncomputable def subdivisionFaceCount (𝒴 : Finset (Set E)) (k : ℕ) : ℕ :=
  (𝒴.filter fun C ↦ affineDim C = k).card
theorem subdivisionFaceCount_def (𝒴 : Finset (Set E)) (k : ℕ) :
    subdivisionFaceCount 𝒴 k = (𝒴.filter fun C ↦ affineDim C = k).card := rfl
/-- The **face polynomial** of a finite cell family `𝒴`: `∑ C ∈ 𝒴, X ^ affineDim C`. -/
noncomputable def subdivisionFacePoly (𝒴 : Finset (Set E)) : ℤ[X] :=
  ∑ C ∈ 𝒴, (Polynomial.X : ℤ[X]) ^ affineDim C
theorem subdivisionFacePoly_def (𝒴 : Finset (Set E)) :
    subdivisionFacePoly 𝒴 = ∑ C ∈ 𝒴, (Polynomial.X : ℤ[X]) ^ affineDim C := rfl
/-- The `k`-th coefficient of `subdivisionFacePoly 𝒴` is `subdivisionFaceCount 𝒴 k`. -/
@[simp, grind =] theorem coeff_subdivisionFacePoly (𝒴 : Finset (Set E)) (k : ℕ) :
    (subdivisionFacePoly 𝒴).coeff k = (subdivisionFaceCount 𝒴 k : ℤ) := by
  classical
  rw [subdivisionFacePoly_def, subdivisionFaceCount_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]; rw [Finset.sum_boole]; congr 2; ext C; simp [eq_comm]
end FacePoly
section TrivialSubdivision
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- The finite family of nonempty faces of a polytope `Q` forms a polyhedral subdivision of `Q`. -/
theorem isPolyhedralSubdivision_nonemptyFacesFinset {Q : Set E} (hQ : IsPolytope Q) :
    IsPolyhedralSubdivision Q hQ.nonemptyFacesFinset := by
  refine ⟨fun C hC ↦ ?_, Subset.antisymm
    (iUnion₂_subset fun _ hC ↦ (hQ.mem_nonemptyFacesFinset_iff.mp hC).1.subset) fun x hxQ ↦
      mem_iUnion₂.mpr
        ⟨Q, hQ.mem_nonemptyFacesFinset_iff.mpr ⟨isFace_self Q, ⟨x, hxQ⟩⟩, hxQ⟩,
    fun C hC F hF hFne ↦ hQ.mem_nonemptyFacesFinset_iff.mpr
      ⟨(hQ.mem_nonemptyFacesFinset_iff.mp hC).1.trans hQ hF, hFne⟩, fun C₁ h₁ C₂ h₂ ↦ ?_⟩
  · have hC' := hQ.mem_nonemptyFacesFinset_iff.mp hC; exact ⟨hQ.of_isFace hC'.1, hC'.2⟩
  · have h₁' := (hQ.mem_nonemptyFacesFinset_iff.mp h₁).1
    have h₂' := (hQ.mem_nonemptyFacesFinset_iff.mp h₂).1
    exact ⟨(h₁'.inter h₂').mono h₁'.subset inter_subset_left,
      (h₁'.inter h₂').mono h₂'.subset inter_subset_right⟩
/-- The subdivision face polynomial of `hQ.nonemptyFacesFinset` equals `facePoly Q`. -/
@[simp] theorem subdivisionFacePoly_nonemptyFacesFinset {Q : Set E} (hQ : IsPolytope Q) :
    subdivisionFacePoly hQ.nonemptyFacesFinset = facePoly Q := by
  rw [subdivisionFacePoly_def, facePoly_eq_sum_nonemptyFaces hQ]
end TrivialSubdivision

/-! ### Common refinement and restriction to faces -/
section RefinementAndRestrictDef
variable {E : Type*}
/-- The **common refinement** of `𝒮` and `𝒯`: all nonempty intersections `S ∩ T`. -/
noncomputable def subdivisionRefinement (𝒮 𝒯 : Finset (Set E)) : Finset (Set E) :=
  (((𝒮.finite_toSet.prod 𝒯.finite_toSet).image fun p ↦ p.1 ∩ p.2).subset
    (t := {R | (∃ S ∈ 𝒮, ∃ T ∈ 𝒯, S ∩ T = R) ∧ R.Nonempty})
    fun _ ⟨⟨S, hS, T, hT, hEq⟩, _⟩ ↦ ⟨(S, T), ⟨hS, hT⟩, hEq⟩).toFinset
theorem subdivisionRefinement_def (𝒮 𝒯 : Finset (Set E)) :
    subdivisionRefinement 𝒮 𝒯 =
      (((𝒮.finite_toSet.prod 𝒯.finite_toSet).image fun p ↦ p.1 ∩ p.2).subset
        (t := {R | (∃ S ∈ 𝒮, ∃ T ∈ 𝒯, S ∩ T = R) ∧ R.Nonempty})
        fun _ ⟨⟨S, hS, T, hT, hEq⟩, _⟩ ↦ ⟨(S, T), ⟨hS, hT⟩, hEq⟩).toFinset := rfl
@[simp, grind =] theorem mem_subdivisionRefinement_iff {𝒮 𝒯 : Finset (Set E)} {R : Set E} :
    R ∈ subdivisionRefinement 𝒮 𝒯 ↔ (∃ S ∈ 𝒮, ∃ T ∈ 𝒯, S ∩ T = R) ∧ R.Nonempty := by
  rw [subdivisionRefinement_def, Set.Finite.mem_toFinset]; rfl
/-- The **restriction** of `𝒴` to `F`: all nonempty intersections `C ∩ F` for `C ∈ 𝒴`. -/
noncomputable def subdivisionRestrict (𝒴 : Finset (Set E)) (F : Set E) : Finset (Set E) :=
  ((𝒴.finite_toSet.image fun C ↦ C ∩ F).subset
    (t := {D | (∃ C ∈ 𝒴, C ∩ F = D) ∧ D.Nonempty})
    fun _ ⟨⟨C, hC, hEq⟩, _⟩ ↦ ⟨C, hC, hEq⟩).toFinset
theorem subdivisionRestrict_def (𝒴 : Finset (Set E)) (F : Set E) :
    subdivisionRestrict 𝒴 F =
      ((𝒴.finite_toSet.image fun C ↦ C ∩ F).subset
        (t := {D | (∃ C ∈ 𝒴, C ∩ F = D) ∧ D.Nonempty})
        fun _ ⟨⟨C, hC, hEq⟩, _⟩ ↦ ⟨C, hC, hEq⟩).toFinset := rfl
@[simp, grind =] theorem mem_subdivisionRestrict_iff {𝒴 : Finset (Set E)} {F D : Set E} :
    D ∈ subdivisionRestrict 𝒴 F ↔ (∃ C ∈ 𝒴, C ∩ F = D) ∧ D.Nonempty := by
  rw [subdivisionRestrict_def, Set.Finite.mem_toFinset]; rfl
end RefinementAndRestrictDef
section RefinementAndRestrictNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Refining `𝒯` with `hQ.nonemptyFacesFinset` on the left returns `𝒯`. -/
theorem subdivisionRefinement_nonemptyFacesFinset_left {Q : Set E} (hQ : IsPolytope Q)
    {𝒯 : Finset (Set E)} (h𝒯 : IsPolyhedralSubdivision Q 𝒯) :
    subdivisionRefinement hQ.nonemptyFacesFinset 𝒯 = 𝒯 := by
  ext R; rw [mem_subdivisionRefinement_iff]
  refine ⟨?_, fun hR ↦ ⟨⟨Q, hQ.mem_nonemptyFacesFinset_iff.mpr
      ⟨isFace_self Q, (h𝒯.nonempty_of_mem hR).mono (h𝒯.subset_of_mem hR)⟩,
      R, hR, inter_eq_right.mpr (h𝒯.subset_of_mem hR)⟩, h𝒯.nonempty_of_mem hR⟩⟩
  rintro ⟨⟨F, hF, T, hT, rfl⟩, hne⟩
  exact h𝒯.face_mem hT (isFace_iff.mpr ((isFace_iff.mp
    (hQ.mem_nonemptyFacesFinset_iff.mp hF).1).inter_of_subset (h𝒯.subset_of_mem hT))) hne
/-- Refining `𝒮` with `hQ.nonemptyFacesFinset` on the right returns `𝒮`. -/
theorem subdivisionRefinement_nonemptyFacesFinset_right {Q : Set E} (hQ : IsPolytope Q)
    {𝒮 : Finset (Set E)} (h𝒮 : IsPolyhedralSubdivision Q 𝒮) :
    subdivisionRefinement 𝒮 hQ.nonemptyFacesFinset = 𝒮 := by
  rw [show subdivisionRefinement 𝒮 hQ.nonemptyFacesFinset =
      subdivisionRefinement hQ.nonemptyFacesFinset 𝒮 by
    ext R; simp only [mem_subdivisionRefinement_iff]
    exact and_congr_left fun _ ↦
      ⟨fun ⟨S, hS, F, hF, h⟩ ↦ ⟨F, hF, S, hS, (inter_comm F S).trans h⟩,
       fun ⟨F, hF, S, hS, h⟩ ↦ ⟨S, hS, F, hF, (inter_comm S F).trans h⟩⟩]
  exact subdivisionRefinement_nonemptyFacesFinset_left hQ h𝒮
/-- Every cell of `subdivisionRestrict 𝒴 F` (for a face `F` of `Q`) belongs to `𝒴`. -/
theorem IsPolyhedralSubdivision.subdivisionRestrict_subset {Q F : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (hF : IsFace Q F) :
    subdivisionRestrict 𝒴 F ⊆ 𝒴 := fun _ hD ↦ by
  obtain ⟨⟨C, hC, rfl⟩, hDne⟩ := mem_subdivisionRestrict_iff.mp hD
  exact h𝒴.face_mem hC (inter_comm F C ▸ isFace_iff.mpr
    ((isFace_iff.mp hF).inter_of_subset (h𝒴.subset_of_mem hC))) hDne
/-- For a face `F` of `Q`, `subdivisionRestrict 𝒴 F` equals `𝒴.filter (· ⊆ F)`. -/
theorem IsPolyhedralSubdivision.subdivisionRestrict_eq_filter {Q F : Set E} {𝒴 : Finset (Set E)}
    [DecidablePred fun C : Set E ↦ C ⊆ F] (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (hF : IsFace Q F) :
    subdivisionRestrict 𝒴 F = 𝒴.filter fun C ↦ C ⊆ F := by
  ext D; rw [Finset.mem_filter]
  refine ⟨fun hD ↦ ⟨h𝒴.subdivisionRestrict_subset hF hD, ?_⟩, fun ⟨hD, hDF⟩ ↦
    mem_subdivisionRestrict_iff.mpr ⟨⟨D, hD, inter_eq_left.mpr hDF⟩, h𝒴.nonempty_of_mem hD⟩⟩
  obtain ⟨⟨_, _, rfl⟩, _⟩ := mem_subdivisionRestrict_iff.mp hD; exact inter_subset_right
/-- Restricting a polyhedral subdivision `𝒴` of `Q` to a face `F` of `Q` yields a polyhedral
subdivision of `F`. -/
theorem IsPolyhedralSubdivision.restrict {Q F : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (hF : IsFace Q F) :
    IsPolyhedralSubdivision F (subdivisionRestrict 𝒴 F) := by
  have hsub := h𝒴.subdivisionRestrict_subset hF
  refine ⟨fun D hD ↦ h𝒴.1 D (hsub hD), ?_, fun D hD G hG hGne ↦ ?_,
    fun D₁ h₁ D₂ h₂ ↦ h𝒴.2.2.2 D₁ (hsub h₁) D₂ (hsub h₂)⟩
  · refine Subset.antisymm (iUnion₂_subset fun D hD ↦ ?_) fun x hxF ↦ ?_
    · obtain ⟨⟨_, _, rfl⟩, _⟩ := mem_subdivisionRestrict_iff.mp hD
      exact inter_subset_right
    · obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp (h𝒴.biUnion_eq.symm ▸ hF.subset hxF)
      exact mem_iUnion₂.mpr ⟨C ∩ F,
        mem_subdivisionRestrict_iff.mpr ⟨⟨C, hC, rfl⟩, ⟨x, hxC, hxF⟩⟩, hxC, hxF⟩
  · obtain ⟨⟨_, _, rfl⟩, _⟩ := mem_subdivisionRestrict_iff.mp hD
    exact mem_subdivisionRestrict_iff.mpr ⟨⟨G, h𝒴.face_mem (hsub hD) hG hGne,
      inter_eq_left.mpr (hG.subset.trans inter_subset_right)⟩, hGne⟩
private lemma isFace_tight_rows {m : ℕ} (g : Fin m → (E →ᴬ[ℝ] ℝ)) {S F : Set E}
    (hSeq : S = {x | ∀ i, g i x ≤ 0}) :
    IsFace S {x ∈ S | ∀ i : Fin m, (∀ y ∈ F, g i y = 0) → g i x = 0} := by
  classical
  let A : Finset (Fin m) := Finset.univ.filter fun i ↦ ∀ y ∈ F, g i y = 0
  let f : StrongDual ℝ E := ∑ i ∈ A, (g i).contLinear
  have hsum_val (y : E) : ∑ i ∈ A, g i y = f y + ∑ i ∈ A, g i 0 := by
    rw [show f y = ∑ i ∈ A, (g i).contLinear y from sum_apply _ _ _, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have := (g i).contLinear_apply_vsub y 0; simp only [vsub_eq_sub, sub_zero] at this; linarith
  rintro ⟨x₀, hx₀S, hx₀tight⟩
  have hx₀sum : ∑ i ∈ A, g i x₀ = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hx₀tight i (Finset.mem_filter.mp hi).2
  refine ⟨f, ?_⟩; ext x; refine and_congr_right fun hxS ↦ ?_
  have hle (y : E) (hyS : y ∈ S) (i : Fin m) : g i y ≤ 0 := by rw [hSeq] at hyS; exact hyS i
  have hsum_le (y : E) (hyS : y ∈ S) : ∑ i ∈ A, g i y ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ hle y hyS i
  refine ⟨fun htight y hyS ↦ ?_, fun hmax i hi ↦ ?_⟩
  · have hxsum : ∑ i ∈ A, g i x = 0 :=
      Finset.sum_eq_zero fun i hi ↦ htight i (Finset.mem_filter.mp hi).2
    linarith [hsum_le y hyS, hsum_val y, hsum_val x]
  · have hxsum : ∑ j ∈ A, g j x = 0 := by
      linarith [hmax x₀ hx₀S, hsum_le x hxS, hsum_val x, hsum_val x₀]
    exact (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hle x hxS j).mp hxsum i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
variable [FiniteDimensional ℝ E]
private lemma isPolytope_inter_of_isPolytope {P₁ P₂ : Set E}
    (hP₁ : IsPolytope P₁) (hP₂ : IsPolytope P₂) : IsPolytope (P₁ ∩ P₂) := by
  rcases (P₁ ∩ P₂).eq_empty_or_nonempty with h | hne
  · exact h ▸ isPolytope_empty
  have hc₁ := isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hne.mono inter_subset_left, hP₁⟩
  have hc₂ := isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hne.mono inter_subset_right, hP₂⟩
  exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    ⟨hne, hc₁.isCompact.inter hc₂.isCompact,
      hc₁.isConvexPolyhedron.inter hc₂.isConvexPolyhedron⟩).2
/-- The common refinement of two polyhedral subdivisions of `Q` is again one. -/
theorem IsPolyhedralSubdivision.refinement {Q : Set E} {𝒮 𝒯 : Finset (Set E)}
    (h𝒮 : IsPolyhedralSubdivision Q 𝒮) (h𝒯 : IsPolyhedralSubdivision Q 𝒯) :
    IsPolyhedralSubdivision Q (subdivisionRefinement 𝒮 𝒯) := by
  refine ⟨fun R hR ↦ ?_, ?_, fun R hR F hF hFne ↦ ?_, fun R₁ h₁ R₂ h₂ ↦ ?_⟩
  · obtain ⟨⟨S, hS, T, hT, rfl⟩, hRne⟩ := mem_subdivisionRefinement_iff.mp hR
    exact ⟨isPolytope_inter_of_isPolytope
      (h𝒮.isPolytope_of_mem hS) (h𝒯.isPolytope_of_mem hT), hRne⟩
  · refine Subset.antisymm (iUnion₂_subset fun R hR ↦ ?_) fun x hxQ ↦ ?_
    · obtain ⟨⟨S, hS, _, _, rfl⟩, _⟩ := mem_subdivisionRefinement_iff.mp hR
      exact inter_subset_left.trans (h𝒮.subset_of_mem hS)
    · obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.mp (h𝒮.biUnion_eq.symm ▸ hxQ)
      obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp (h𝒯.biUnion_eq.symm ▸ hxQ)
      exact mem_iUnion₂.mpr ⟨S ∩ T,
        mem_subdivisionRefinement_iff.mpr ⟨⟨S, hS, T, hT, rfl⟩, ⟨x, hxS, hxT⟩⟩, hxS, hxT⟩
  · obtain ⟨⟨S, hS, T, hT, rfl⟩, hSTne⟩ := mem_subdivisionRefinement_iff.mp hR
    obtain ⟨m, gS, hSeq⟩ := TauCeti.isConvexPolyhedron_iff.mp
      (isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
        ⟨hSTne.mono inter_subset_left, h𝒮.isPolytope_of_mem hS⟩).isConvexPolyhedron
    obtain ⟨n, gT, hTeq⟩ := TauCeti.isConvexPolyhedron_iff.mp
      (isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
        ⟨hSTne.mono inter_subset_right, h𝒯.isPolytope_of_mem hT⟩).isConvexPolyhedron
    have hSTeq : S ∩ T = {x | ∀ k : Fin m ⊕ Fin n, Sum.elim gS gT k x ≤ 0} := by
      ext x; rw [mem_inter_iff, hSeq, hTeq]; simp [Sum.forall]
    let S₀ : Set E := {x ∈ S | ∀ i : Fin m, (∀ y ∈ F, gS i y = 0) → gS i x = 0}
    let T₀ : Set E := {x ∈ T | ∀ j : Fin n, (∀ y ∈ F, gT j y = 0) → gT j x = 0}
    have hFeq : F = S₀ ∩ T₀ := by
      rw [isFace_eq_inter_tight_defining (Sum.elim gS gT) hSTeq hF hFne]; ext x
      simp only [S₀, T₀, mem_inter_iff, mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr]
      tauto
    exact mem_subdivisionRefinement_iff.mpr
      ⟨⟨S₀, h𝒮.face_mem hS (isFace_tight_rows gS hSeq)
          (hFne.mono (hFeq ▸ inter_subset_left)),
        T₀, h𝒯.face_mem hT (isFace_tight_rows gT hTeq)
          (hFne.mono (hFeq ▸ inter_subset_right)), hFeq.symm⟩, hFne⟩
  · obtain ⟨⟨S₁, hS₁, T₁, hT₁, rfl⟩, _⟩ := mem_subdivisionRefinement_iff.mp h₁
    obtain ⟨⟨S₂, hS₂, T₂, hT₂, rfl⟩, _⟩ := mem_subdivisionRefinement_iff.mp h₂
    have heq₁ : (S₁ ∩ T₁) ∩ (S₂ ∩ T₂) =
        ((S₁ ∩ S₂) ∩ (S₁ ∩ T₁)) ∩ ((T₁ ∩ T₂) ∩ (S₁ ∩ T₁)) := by
      ext x; simp only [mem_inter_iff]; tauto
    have heq₂ : (S₁ ∩ T₁) ∩ (S₂ ∩ T₂) =
        ((S₁ ∩ S₂) ∩ (S₂ ∩ T₂)) ∩ ((T₁ ∩ T₂) ∩ (S₂ ∩ T₂)) := by
      ext x; simp only [mem_inter_iff]; tauto
    exact ⟨heq₁ ▸ IsFace.inter
        (isFace_iff.mpr ((isFace_iff.mp (h𝒮.isFace_inter_left hS₁ hS₂)).inter_of_subset
          inter_subset_left))
        (isFace_iff.mpr ((isFace_iff.mp (h𝒯.isFace_inter_left hT₁ hT₂)).inter_of_subset
          inter_subset_right)),
      heq₂ ▸ IsFace.inter
        (isFace_iff.mpr ((isFace_iff.mp (h𝒮.isFace_inter_right hS₁ hS₂)).inter_of_subset
          inter_subset_left))
        (isFace_iff.mpr ((isFace_iff.mp (h𝒯.isFace_inter_right hT₁ hT₂)).inter_of_subset
          inter_subset_right))⟩
end RefinementAndRestrictNormed

/-! ### Cell carriers -/
section Carrier
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
/-- The **face carrier** of `C` in `Q`: the intersection of all faces of `Q` containing `C`. -/
def faceCarrier (Q C : Set E) : Set E := ⋂₀ {F : Set E | IsFace Q F ∧ C ⊆ F}
theorem faceCarrier_def (Q C : Set E) :
    faceCarrier Q C = ⋂₀ {F : Set E | IsFace Q F ∧ C ⊆ F} := rfl
@[simp, grind =] theorem mem_faceCarrier_iff {Q C : Set E} {x : E} :
    x ∈ faceCarrier Q C ↔ ∀ F, IsFace Q F → C ⊆ F → x ∈ F := by simp [faceCarrier_def]
theorem subset_faceCarrier (Q C : Set E) : C ⊆ faceCarrier Q C := fun _ hx _ hF ↦ hF.2 hx
theorem faceCarrier_minimal {Q C F : Set E} (hF : IsFace Q F) (hCF : C ⊆ F) :
    faceCarrier Q C ⊆ F := fun _ hx ↦ (mem_faceCarrier_iff.mp hx) F hF hCF
theorem faceCarrier_nonempty {Q C : Set E} (hCne : C.Nonempty) : (faceCarrier Q C).Nonempty :=
  hCne.mono (subset_faceCarrier Q C)
end Carrier
section CarrierNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- For a polytope `Q` and `C ⊆ Q`, `faceCarrier Q C` is a face of `Q`. -/
theorem isFace_faceCarrier {Q C : Set E} (hQ : IsPolytope Q) (hCQ : C ⊆ Q) :
    IsFace Q (faceCarrier Q C) := by
  let S : Set (Set E) := {F : Set E | IsFace Q F ∧ C ⊆ F}
  have hSfin : S.Finite := hQ.finite_faces.subset fun _ h ↦ h.1
  change IsFace Q (⋂₀ S); rw [← hSfin.coe_toFinset]
  exact IsExposed.sInter ⟨Q, hSfin.mem_toFinset.mpr ⟨isFace_self Q, hCQ⟩⟩
    fun _ hF ↦ (hSfin.mem_toFinset.mp hF).1
/-- Grouping the face polynomial of a polyhedral subdivision `𝒴` of `Q` by cell carriers. -/
theorem subdivisionFacePoly_eq_sum_carriers {Q : Set E} (hQ : IsPolytope Q)
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴) [DecidableEq (Set E)] :
    subdivisionFacePoly 𝒴 =
      ∑ F ∈ hQ.nonemptyFacesFinset,
        ∑ C ∈ 𝒴.filter (fun C ↦ faceCarrier Q C = F),
          (Polynomial.X : ℤ[X]) ^ affineDim C := by
  rw [subdivisionFacePoly_def]
  exact (Finset.sum_fiberwise_of_maps_to (g := faceCarrier Q)
    (f := fun C ↦ (Polynomial.X : ℤ[X]) ^ affineDim C)
    (fun C hC ↦ hQ.mem_nonemptyFacesFinset_iff.mpr
      ⟨isFace_faceCarrier hQ (h𝒴.subset_of_mem hC),
        faceCarrier_nonempty (h𝒴.nonempty_of_mem hC)⟩)).symm
variable [FiniteDimensional ℝ E]
/-- For `C ⊆ Q`, `intrinsicInterior ℝ C ⊆ intrinsicInterior ℝ (faceCarrier Q C)`. -/
theorem intrinsicInterior_subset_intrinsicInterior_faceCarrier {Q C : Set E}
    (hQ : IsPolytope Q) (hCQ : C ⊆ Q) :
    intrinsicInterior ℝ C ⊆ intrinsicInterior ℝ (faceCarrier Q C) := by
  intro x hxintC
  have hCF := isFace_faceCarrier hQ hCQ
  have hC_sub := subset_faceCarrier Q C
  have hxF : x ∈ faceCarrier Q C := hC_sub (intrinsicInterior_subset hxintC)
  let M := minimalFace (faceCarrier Q C) x
  have hMfaceF : IsFace (faceCarrier Q C) M := isFace_minimalFace (hQ.of_isFace hCF) hxF
  have hCM : C ⊆ M := by
    obtain ⟨l, hl⟩ := hMfaceF (minimalFace_nonempty _ x)
    have hxpair : x ∈ faceCarrier Q C ∧ ∀ y ∈ faceCarrier Q C, l y ≤ l x := by
      have hm := mem_minimalFace (faceCarrier Q C) x; change x ∈ M at hm; rwa [hl] at hm
    intro y hyC; rw [hl]; refine ⟨hC_sub hyC, fun z hzF ↦ ?_⟩
    have h0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
      (g := AffineMap.const ℝ E (l x) - l.toLinearMap.toAffineMap)
      (fun w hwC ↦ by simpa [sub_nonneg] using hxpair.2 w (hC_sub hwC)) hxintC (by simp) hyC
    simp only [FunLike.coe_sub, Pi.sub_apply, AffineMap.const_apply, sub_eq_zero] at h0
    exact h0 ▸ hxpair.2 z hzF
  exact (Subset.antisymm (faceCarrier_minimal (hCF.trans hQ hMfaceF) hCM) hMfaceF.subset) ▸
    mem_intrinsicInterior_minimalFace (hQ.of_isFace hCF) hxF
/-- Uniqueness of the carrier: a face `F` whose intrinsic interior meets `intrinsicInterior ℝ C`
must equal `faceCarrier Q C`. -/
theorem eq_faceCarrier_of_mem_intrinsicInterior {Q C F : Set E}
    (hQ : IsPolytope Q) (hCQ : C ⊆ Q) (hF : IsFace Q F)
    {x : E} (hxC : x ∈ intrinsicInterior ℝ C) (hxF : x ∈ intrinsicInterior ℝ F) :
    F = faceCarrier Q C := by_contra fun hne ↦ Set.disjoint_left.mp
  (disjoint_intrinsicInterior_of_isFace_ne hF (isFace_faceCarrier hQ hCQ) hne)
  hxF (intrinsicInterior_subset_intrinsicInterior_faceCarrier hQ hCQ hxC)
/-- If `C ⊆ F` is nonempty with `affineDim C = affineDim F` (`F` a face of `Q`), then
`faceCarrier Q C = F`. -/
theorem faceCarrier_eq_self_of_isFace_of_affineDim_eq {Q C F : Set E}
    (hQ : IsPolytope Q) (hF : IsFace Q F) (hCne : C.Nonempty)
    (hCF : C ⊆ F) (hdim : affineDim C = affineDim F) :
    faceCarrier Q C = F := by_contra fun hne ↦ by
  have hlt := affineDim_lt_of_isFace_ne (hF.convex hQ.convex)
    ((isFace_faceCarrier hQ (hCF.trans hF.subset)).mono hF.subset (faceCarrier_minimal hF hCF))
    (faceCarrier_nonempty hCne) hne
  have := affineDim_mono (subset_faceCarrier Q C); omega
end CarrierNormed

/-! ### Dual graph connectivity and shared-facet carriers -/
section DualGraphDef
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- The **dual graph** of `𝒴` at dimension `e`: vertices are `e`-cells of `𝒴`, adjacent iff
their intersection is nonempty with `affineDim (C₁ ∩ C₂) + 1 = e`. -/
noncomputable def subdivisionDualGraph (𝒴 : Finset (Set E)) (e : ℕ) :
    SimpleGraph {C : Set E // C ∈ 𝒴 ∧ affineDim C = e} where
  Adj C₁ C₂ :=
    C₁.val ≠ C₂.val ∧ (C₁.val ∩ C₂.val).Nonempty ∧ affineDim (C₁.val ∩ C₂.val) + 1 = e
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, inter_comm _ _ ▸ h.2.1, inter_comm _ _ ▸ h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
theorem subdivisionDualGraph_adj_iff {𝒴 : Finset (Set E)} {e : ℕ}
    {C₁ C₂ : {C : Set E // C ∈ 𝒴 ∧ affineDim C = e}} :
    (subdivisionDualGraph 𝒴 e).Adj C₁ C₂ ↔
      C₁.val ≠ C₂.val ∧ (C₁.val ∩ C₂.val).Nonempty ∧
        affineDim (C₁.val ∩ C₂.val) + 1 = e := Iff.rfl
end DualGraphDef
section DualGraph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private lemma affineDim_le_of_affineSpan_le {A B : Set E}
    (hle : affineSpan ℝ A ≤ affineSpan ℝ B) : affineDim A ≤ affineDim B := by
  have h := AffineSubspace.direction_le hle
  rw [direction_affineSpan, direction_affineSpan] at h; exact Submodule.finrank_mono h
private lemma affineSpan_eq_of_subset_of_affineDim_eq {C Q : Set E}
    (hCne : C.Nonempty) (hCQ : C ⊆ Q) (hdim : affineDim C = affineDim Q) :
    affineSpan ℝ C = affineSpan ℝ Q := by
  obtain ⟨x, hxC⟩ := hCne
  refine AffineSubspace.ext_of_direction_eq ?_
    ⟨x, subset_affineSpan ℝ C hxC, subset_affineSpan ℝ Q (hCQ hxC)⟩
  rw [direction_affineSpan, direction_affineSpan]
  exact Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hCQ) hdim
private lemma affineSpan_insert_not_ge {x : E} {C Q : Set E} (hCne : C.Nonempty)
    (hdim : affineDim C + 1 < affineDim Q ∨
      (affineDim C + 1 = affineDim Q ∧ x ∈ affineSpan ℝ C)) :
    ¬ affineSpan ℝ Q ≤ affineSpan ℝ (insert x C) := fun hle ↦ by
  rcases hdim with hlt | ⟨heq, hxC⟩
  · obtain ⟨c₀, hc₀⟩ := hCne
    have hdir : vectorSpan ℝ (insert x C) ≤
        vectorSpan ℝ C ⊔ Submodule.span ℝ {x - c₀} := by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩; dsimp only
      rcases ha with rfl | haC <;> rcases hb with rfl | hbC
      · rw [vsub_self]; exact Submodule.zero_mem _
      · rw [show a -ᵥ b = (c₀ - b) + (a - c₀) by simp [vsub_eq_sub]]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hc₀ hbC))
          (Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _)))
      · rw [show a -ᵥ b = (a - c₀) + -(b - c₀) by simp [vsub_eq_sub]]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ haC hc₀))
          (Submodule.mem_sup_right (Submodule.neg_mem _ (Submodule.subset_span (mem_singleton _))))
      · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ haC hbC)
    have h1 := AffineSubspace.direction_le hle
    rw [direction_affineSpan, direction_affineSpan] at h1
    have := Submodule.finrank_mono (h1.trans hdir)
    have := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ C) (Submodule.span ℝ {x - c₀})
    have hspan1 : Module.finrank ℝ (Submodule.span ℝ {x - c₀}) ≤ 1 := by
      by_cases h0 : x - c₀ = 0
      · rw [show Submodule.span ℝ ({x - c₀} : Set E) = ⊥ by
          rw [h0, Submodule.span_zero_singleton], finrank_bot]; exact zero_le_one
      · exact (finrank_span_singleton h0).le
    rw [affineDim_def, affineDim_def] at hlt; omega
  · have := affineDim_le_of_affineSpan_le
      (hle.trans (affineSpan_le.mpr (insert_subset hxC (subset_affineSpan ℝ C)))); omega
omit [FiniteDimensional ℝ E] in
private lemma continuous_lineMap (x y : E) :
    Continuous (fun t : ℝ ↦ AffineMap.lineMap x y t) := by
  rw [show (fun t : ℝ ↦ AffineMap.lineMap x y t) = fun t : ℝ ↦ (1 - t) • x + t • y from
    funext fun t ↦ by simp [AffineMap.lineMap_apply_module, add_comm]]
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
private lemma isOpen_preimage_lineMap_intrinsicInterior {Q C : Set E}
    (hCQ : C ⊆ Q) (hCne : C.Nonempty) (hdim : affineDim C = affineDim Q)
    {x y : E} (hxQ : x ∈ Q) (hyQ : y ∈ Q) :
    IsOpen {t : ℝ | AffineMap.lineMap x y t ∈ intrinsicInterior ℝ C} := by
  have hsp := affineSpan_eq_of_subset_of_affineDim_eq hCne hCQ hdim
  let g : ℝ → affineSpan ℝ C := fun t ↦ ⟨AffineMap.lineMap x y t, hsp.symm ▸
    AffineMap.lineMap_mem t (subset_affineSpan ℝ Q hxQ) (subset_affineSpan ℝ Q hyQ)⟩
  rw [show {t : ℝ | AffineMap.lineMap x y t ∈ intrinsicInterior ℝ C} =
      g ⁻¹' interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)) by
    ext t; simp only [mem_ofPred_eq, mem_preimage, mem_intrinsicInterior]
    exact ⟨fun ⟨z, hz, hzeq⟩ ↦ (Subtype.ext hzeq : z = g t) ▸ hz, fun ht ↦ ⟨g t, ht, rfl⟩⟩]
  exact isOpen_interior.preimage ((continuous_lineMap x y).subtype_mk _)
private lemma exists_eq_smul_of_ker_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L G : V →ₗ[ℝ] ℝ} (hL : L ≠ 0) (hker : LinearMap.ker L ≤ LinearMap.ker G) :
    ∃ c : ℝ, G = c • L := by
  have ⟨v, hv⟩ : ∃ v : V, L v ≠ 0 := by
    by_contra hall; push Not at hall; exact hL (LinearMap.ext hall)
  refine ⟨G v / L v, LinearMap.ext fun w ↦ ?_⟩
  have hG0 : G (w - (L w / L v) • v) = 0 := LinearMap.mem_ker.mp <| hker <| by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hG0
  simp only [LinearMap.smul_apply, smul_eq_mul]; rw [hG0]; ring
omit [FiniteDimensional ℝ E] in
private lemma vectorSpan_le_ker_of_const {D : Set E} {f : E →ₗ[ℝ] ℝ}
    (hf : ∀ a ∈ D, ∀ b ∈ D, f a = f b) : vectorSpan ℝ D ≤ LinearMap.ker f := by
  rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
  change f (a - b) = 0; rw [map_sub, hf a ha b hb, sub_self]
private lemma ker_domRestrict_eq_map_vectorSpan {D Q : Set E}
    (hDQ : D ⊆ Q) (hdimD : affineDim D + 1 = affineDim Q) {l : StrongDual ℝ E}
    (hlD : ∀ a ∈ D, ∀ b ∈ D, l a = l b)
    (hLq_ne : l.toLinearMap.domRestrict (vectorSpan ℝ Q) ≠ 0) :
    LinearMap.ker (l.toLinearMap.domRestrict (vectorSpan ℝ Q)) =
      (vectorSpan ℝ D).comap (vectorSpan ℝ Q).subtype := by
  have hle : (vectorSpan ℝ D).comap (vectorSpan ℝ Q).subtype ≤
      LinearMap.ker (l.toLinearMap.domRestrict (vectorSpan ℝ Q)) := fun ⟨_, _⟩ hvD ↦
    vectorSpan_le_ker_of_const (f := l.toLinearMap) hlD hvD
  have hfr_comap : Module.finrank ℝ ((vectorSpan ℝ D).comap (vectorSpan ℝ Q).subtype) =
      affineDim D := by
    have h1 := Submodule.finrank_map_subtype_eq (vectorSpan ℝ Q)
      ((vectorSpan ℝ D).comap (vectorSpan ℝ Q).subtype)
    rw [Submodule.map_comap_eq_self
      (by simpa [Submodule.range_subtype] using vectorSpan_mono ℝ hDQ), affineDim_def] at *
    exact h1.symm
  have hfr_ker := Module.Dual.finrank_ker_add_one_of_ne_zero hLq_ne
  rw [← affineDim_def] at hfr_ker
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
private lemma local_halfspace_near_facet {Q D C : Set E} {l : StrongDual ℝ E} {xD p₁ : E}
    (hDQ : D ⊆ Q) (hDne : D.Nonempty) (hxDint : xD ∈ intrinsicInterior ℝ D)
    (hCpoly : IsPolytope C) (hCdim : affineDim C = affineDim Q) (hCQ : C ⊆ Q) (hDC : IsFace C D)
    (hleC : ∀ y ∈ C, l y ≤ l xD) (hp₁Q : p₁ ∈ Q) (hp₁lt : l p₁ < l xD)
    (hLq_ne : l.toLinearMap.domRestrict (vectorSpan ℝ Q) ≠ 0)
    (hker_eq : LinearMap.ker (l.toLinearMap.domRestrict (vectorSpan ℝ Q)) =
      (vectorSpan ℝ D).comap (vectorSpan ℝ Q).subtype) :
    ∀ᶠ y in 𝓝 xD, y ∈ affineSpan ℝ Q → l y < l xD → y ∈ C := by
  have hxD := intrinsicInterior_subset hxDint; have hCne := hDne.mono hDC.subset
  have hspC := affineSpan_eq_of_subset_of_affineDim_eq hCne hCQ hCdim
  obtain ⟨n, g, hCeq⟩ := TauCeti.isConvexPolyhedron_iff.mp
    (isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hCne, hCpoly⟩).isConvexPolyhedron
  have hle_row (i : Fin n) (y : E) (hy : y ∈ C) : g i y ≤ 0 := by rw [hCeq] at hy; exact hy i
  have hact (i : Fin n) (hgi0 : g i xD = 0) :
      ∀ y ∈ affineSpan ℝ Q, l y < l xD → g i y ≤ 0 := by
    have hgiD (z : E) (hz : z ∈ D) : g i z = 0 := by
      simpa using TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
        (g := -(g i).toAffineMap) (fun w hw ↦ by simpa using hle_row i w (hDC.subset hw))
        hxDint (by simp [hgi0]) hz
    obtain ⟨c, hc⟩ := exists_eq_smul_of_ker_le hLq_ne
      (G := (g i).contLinear.toLinearMap.domRestrict (vectorSpan ℝ Q)) (by
      rw [hker_eq]; rintro ⟨_, _⟩ hvD
      refine vectorSpan_le_ker_of_const
        (f := (g i).contLinear.toLinearMap) (fun a ha b hb ↦ ?_) hvD
      have hsub : (g i).contLinear (a - b) = 0 := by
        rw [← vsub_eq_sub, (g i).contLinear_apply_vsub a b, vsub_eq_sub,
          hgiD a ha, hgiD b hb, sub_self]
      rw [map_sub, sub_eq_zero] at hsub; exact hsub)
    have hgi_eval (y : E) (hyQ : y ∈ affineSpan ℝ Q) : g i y = c * (l y - l xD) := by
      have hv := AffineSubspace.vsub_mem_direction hyQ (subset_affineSpan ℝ Q (hDQ hxD))
      rw [direction_affineSpan] at hv
      have hG := LinearMap.congr_fun hc ⟨y - xD, hv⟩
      simp only [LinearMap.smul_apply, LinearMap.domRestrict_apply,
        ContinuousLinearMap.coe_coe, smul_eq_mul] at hG
      have h1 : (g i).contLinear (y - xD) = g i y := by
        simpa [vsub_eq_sub, hgi0] using (g i).contLinear_apply_vsub y xD
      rw [← h1, hG, map_sub]
    have ⟨q, hqC, hqlt⟩ : ∃ q ∈ C, l q < l xD := by
      by_contra hall; push Not at hall
      have hvp₁ := AffineSubspace.vsub_mem_direction
        (hspC.symm ▸ subset_affineSpan ℝ Q hp₁Q) (subset_affineSpan ℝ C (hDC.subset hxD))
      rw [direction_affineSpan] at hvp₁
      have h0 : l (p₁ - xD) = 0 := vectorSpan_le_ker_of_const (f := l.toLinearMap)
        (fun a ha b hb ↦ by
          change l a = l b; linarith [hleC a ha, hall a ha, hleC b hb, hall b hb]) hvp₁
      rw [map_sub] at h0; linarith
    have hc_nn : 0 ≤ c := by
      have hq := hle_row i q hqC
      rw [hgi_eval q (subset_affineSpan ℝ Q (hCQ hqC))] at hq; nlinarith
    intro y hyQ hylt
    rw [hgi_eval y hyQ]; exact mul_nonpos_of_nonneg_of_nonpos hc_nn (sub_neg.mpr hylt).le
  filter_upwards [Filter.eventually_all.mpr fun i : Fin n ↦
    Filter.eventually_imp_distrib_left.mpr fun hi : g i xD ≠ 0 ↦
      (g i).continuous.continuousAt.eventually_lt continuousAt_const
        ((hle_row i xD (hDC.subset hxD)).lt_of_ne hi)] with y hy hyQ hylt
  rw [hCeq]; intro i; exact if hi : g i xD = 0 then hact i hi y hyQ hylt else (hy i hi).le
private lemma finset_sort_props {P : Finset ℝ} (h0 : (0 : ℝ) ∈ P) (h1 : (1 : ℝ) ∈ P)
    (hsub : ∀ t ∈ P, t ∈ Icc (0 : ℝ) 1) :
    ∃ (hne : (P.sort (· ≤ ·)) ≠ []), (P.sort (· ≤ ·)).head hne = 0 ∧
      (P.sort (· ≤ ·)).getLast hne = 1 ∧ 2 ≤ (P.sort (· ≤ ·)).length ∧
      (P.sort (· ≤ ·)).Pairwise (· < ·) := by
  set L := P.sort (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) := ((P.pairwise_sort (· ≤ ·)).and
    (P.sort_nodup (· ≤ ·))).imp fun ⟨hab, hne⟩ ↦ lt_of_le_of_ne hab hne
  have hmem (t : ℝ) : t ∈ L ↔ t ∈ P := Finset.mem_sort (· ≤ ·)
  have hne : L ≠ [] := fun h ↦ by have := (hmem 0).mpr h0; rw [h] at this; simp at this
  have hstrict := List.pairwise_iff_getElem.mp hsorted
  have hpos : 0 < L.length := List.length_pos_iff.mpr hne
  have hhead : L.head hne = 0 := by
    refine le_antisymm ?_ (hsub _ ((hmem _).mp (List.head_mem hne))).1
    obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem ((hmem 0).mpr h0)
    rw [List.head_eq_getElem_zero, ← hLi]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact le_rfl
    · exact (hstrict 0 i hpos hi hipos).le
  have hlast : L.getLast hne = 1 := by
    refine le_antisymm (hsub _ ((hmem _).mp (List.getLast_mem hne))).2 ?_
    obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem ((hmem 1).mpr h1)
    rw [List.getLast_eq_getElem, ← hLi]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
    · simp [heq]
    · exact (hstrict i (L.length - 1) hi (Nat.sub_lt hpos zero_lt_one) hlt).le
  have hlen : 2 ≤ L.length := by_contra fun hlt ↦ by
    have h1l : L.length = 1 := by omega
    have h01 : L.head hne = L.getLast hne := by
      rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; simp [h1l]
    rw [hhead, hlast] at h01; norm_num at h01
  exact ⟨hne, hhead, hlast, hlen, hsorted⟩
private lemma exists_interval_cell {Q : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) {x y : E} (hxQ : x ∈ Q) (hyQ : y ∈ Q)
    {a b : ℝ} (hab : a < b)
    (hcover_pt : ∀ t ∈ Ioo a b, ∃ C ∈ 𝒴, affineDim C = affineDim Q ∧
      AffineMap.lineMap x y t ∈ intrinsicInterior ℝ C) :
    ∃ v : {C : Set E // C ∈ 𝒴 ∧ affineDim C = affineDim Q},
      ∀ t ∈ Ioo a b, AffineMap.lineMap x y t ∈ intrinsicInterior ℝ v.val := by
  classical
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨C, hC𝒴, hCdim, hmC⟩ := hcover_pt _ hm
  refine ⟨⟨C, hC𝒴, hCdim⟩, fun t ht ↦ ?_⟩
  let U := {s : ℝ | AffineMap.lineMap x y s ∈ intrinsicInterior ℝ C}
  let V := ⋃ D ∈ 𝒴.filter (fun D ↦ affineDim D = affineDim Q ∧ D ≠ C),
    {s : ℝ | AffineMap.lineMap x y s ∈ intrinsicInterior ℝ D}
  have hUopen := isOpen_preimage_lineMap_intrinsicInterior
    (h𝒴.subset_of_mem hC𝒴) (h𝒴.nonempty_of_mem hC𝒴) hCdim hxQ hyQ
  have hVopen : IsOpen V := isOpen_biUnion fun D hD ↦
    isOpen_preimage_lineMap_intrinsicInterior (h𝒴.subset_of_mem (Finset.mem_filter.mp hD).1)
      (h𝒴.nonempty_of_mem (Finset.mem_filter.mp hD).1) (Finset.mem_filter.mp hD).2.1 hxQ hyQ
  have hcover : Ioo a b ⊆ U ∪ V := fun s hs ↦ by
    obtain ⟨D, hD𝒴, hDdim, hsD⟩ := hcover_pt s hs
    by_cases hDC : D = C
    · exact Or.inl (by change AffineMap.lineMap x y s ∈ intrinsicInterior ℝ C; rwa [← hDC])
    · exact Or.inr (mem_iUnion₂.mpr ⟨D, Finset.mem_filter.mpr ⟨hD𝒴, hDdim, hDC⟩, hsD⟩)
  have hdisj : Disjoint U V := Set.disjoint_left.mpr fun s hsU hsV ↦ by
    obtain ⟨D, hD, hsD⟩ := mem_iUnion₂.mp hsV
    exact Set.disjoint_left.mp (h𝒴.disjoint_intrinsicInterior hC𝒴 (Finset.mem_filter.mp hD).1
      (Finset.mem_filter.mp hD).2.2.symm) hsU hsD
  exact (hcover ht).elim id fun htV ↦
    let ⟨_, _, hsU, hsV⟩ :=
      isPreconnected_Ioo U V hUopen hVopen hcover ⟨(a + b) / 2, hm, hmC⟩ ⟨t, ht, htV⟩
    False.elim (Set.disjoint_left.mp hdisj hsU hsV)
/-- **Dual-graph connectivity**: for any polyhedral subdivision `𝒴` of a nonempty polytope `Q` of
dimension `e = affineDim Q`, the dual graph on `e`-cells of `𝒴` is connected. -/
theorem IsPolyhedralSubdivision.connected_subdivisionDualGraph {Q : Set E} (hQ : IsPolytope Q)
    (hQne : Q.Nonempty) {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴) :
    (subdivisionDualGraph 𝒴 (affineDim Q)).Connected := by
  classical
  set e := affineDim Q
  have htop_ne : Nonempty {C : Set E // C ∈ 𝒴 ∧ affineDim C = e} := by
    obtain ⟨x, hxQ, hxnot⟩ := exists_mem_intrinsicInterior_not_mem_biUnion hQne hQ.convex
      ((𝒴.filter fun C ↦ affineDim C < e).image (affineSpan ℝ)) fun A hA hle ↦ by
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
        have := (Finset.mem_filter.mp hC).2; have := affineDim_le_of_affineSpan_le hle; omega
    obtain ⟨C, ⟨hC𝒴, hxC⟩, _⟩ :=
      h𝒴.existsUnique_mem_intrinsicInterior (intrinsicInterior_subset hxQ)
    exact ⟨⟨C, hC𝒴, by_contra fun hne ↦ hxnot (affineSpan ℝ C)
      (Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr
        ⟨hC𝒴, lt_of_le_of_ne (affineDim_mono (h𝒴.subset_of_mem hC𝒴)) hne⟩, rfl⟩)
      (subset_affineSpan ℝ C (intrinsicInterior_subset hxC))⟩⟩
  refine @SimpleGraph.Connected.mk _ _ ?_ htop_ne
  intro v₁ v₂
  rcases eq_or_ne v₁ v₂ with rfl | _
  · exact SimpleGraph.Reachable.rfl
  obtain ⟨x, hxint⟩ :=
    (h𝒴.nonempty_of_mem v₁.property.1).intrinsicInterior (h𝒴.isPolytope_of_mem v₁.property.1).convex
  have hxQ := h𝒴.subset_of_mem v₁.property.1 (intrinsicInterior_subset hxint)
  let bad := 𝒴.filter fun C ↦ affineDim C + 1 < e ∨ (affineDim C + 1 = e ∧ x ∈ affineSpan ℝ C)
  have hsp₂ := affineSpan_eq_of_subset_of_affineDim_eq
    (h𝒴.nonempty_of_mem v₂.property.1) (h𝒴.subset_of_mem v₂.property.1) v₂.property.2
  obtain ⟨y, hyint, hynot⟩ := exists_mem_intrinsicInterior_not_mem_biUnion
    (h𝒴.nonempty_of_mem v₂.property.1) (h𝒴.isPolytope_of_mem v₂.property.1).convex
    (bad.image fun C ↦ affineSpan ℝ (insert x C)) fun A hA hle ↦ by
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
      exact affineSpan_insert_not_ge (h𝒴.nonempty_of_mem (Finset.mem_filter.mp hC).1)
        (Finset.mem_filter.mp hC).2 (hsp₂ ▸ hle)
  have hyQ := h𝒴.subset_of_mem v₂.property.1 (intrinsicInterior_subset hyint)
  let γ : ℝ → E := fun t ↦ AffineMap.lineMap x y t
  have hγ_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ Q := by
    rw [show γ t = (1 - t) • x + t • y by simp [γ, AffineMap.lineMap_apply_module, add_comm]]
    exact hQ.convex hxQ hyQ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_avoid (t : ℝ) (C : Set E) (hCbad : C ∈ bad) : γ t ∉ C := fun hmem ↦ by
    have hC𝒴 := (Finset.mem_filter.mp hCbad).1
    have hCdim : affineDim C < e :=
      (Finset.mem_filter.mp hCbad).2.elim (fun h ↦ by omega) fun ⟨h, _⟩ ↦ by omega
    have ht0 : t ≠ 0 := fun ht ↦ by
      have hEq := (h𝒴.isFace_inter_left v₁.property.1 hC𝒴).eq_of_mem_intrinsicInterior
        ⟨intrinsicInterior_subset hxint, by simpa [γ, ht] using hmem⟩ hxint
      have := affineDim_mono (hEq ▸ inter_subset_right); rw [v₁.property.2] at this; omega
    have hx_in : x ∈ affineSpan ℝ (insert x C) := subset_affineSpan ℝ _ (mem_insert x C)
    have hdir : t • (y - x) ∈ (affineSpan ℝ (insert x C)).direction := by
      simpa [γ, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (mem_insert_of_mem x hmem)) hx_in
    have hyx : y - x ∈ (affineSpan ℝ (insert x C)).direction := by
      simpa [inv_smul_smul₀ ht0] using (affineSpan ℝ (insert x C)).direction.smul_mem t⁻¹ hdir
    exact hynot (affineSpan ℝ (insert x C)) (Finset.mem_image_of_mem _ hCbad)
      (by simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hyx hx_in)
  let codim1 := 𝒴.filter fun C ↦ affineDim C + 1 = e ∧ x ∉ affineSpan ℝ C
  have hcodim1 (C : Set E) (hC : C ∈ codim1) :
      {t : ℝ | γ t ∈ affineSpan ℝ C}.Subsingleton := fun t₁ ht₁ t₂ ht₂ ↦ by_contra fun hne ↦ by
    have ht₁' : γ t₁ ∈ affineSpan ℝ C := ht₁; have ht₂' : γ t₂ ∈ affineSpan ℝ C := ht₂
    have hdir : (t₁ - t₂) • (y - x) ∈ (affineSpan ℝ C).direction := by
      have h := AffineSubspace.vsub_mem_direction ht₁' ht₂'
      rwa [show γ t₁ -ᵥ γ t₂ = (t₁ - t₂) • (y - x) by
        simp only [γ, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        rw [add_sub_add_right_eq_sub, ← sub_smul]] at h
    have hyx : y - x ∈ (affineSpan ℝ C).direction := by
      simpa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] using
        (affineSpan ℝ C).direction.smul_mem (t₁ - t₂)⁻¹ hdir
    exact (Finset.mem_filter.mp hC).2.2 <| by
      have h := AffineSubspace.vadd_mem_of_mem_direction
        ((affineSpan ℝ C).direction.smul_mem (-t₁) hyx) ht₁'
      rwa [show (-t₁) • (y - x) +ᵥ γ t₁ = x by
        simp [γ, AffineMap.lineMap_apply, vadd_eq_add, neg_smul]] at h
  have hexc_fin :
      {t ∈ Icc (0 : ℝ) 1 | ¬ ∃ C ∈ 𝒴, affineDim C = e ∧ γ t ∈ intrinsicInterior ℝ C}.Finite :=
    (codim1.finite_toSet.biUnion fun C hC ↦ (hcodim1 C hC).finite).subset fun t ⟨htIcc, hnot⟩ ↦ by
      obtain ⟨C, ⟨hC𝒴, hγtC⟩, _⟩ := h𝒴.existsUnique_mem_intrinsicInterior (hγ_mem t htIcc)
      have hlt : affineDim C < e := lt_of_le_of_ne (affineDim_mono (h𝒴.subset_of_mem hC𝒴))
        fun heq ↦ hnot ⟨C, hC𝒴, heq, hγtC⟩
      have hnb : C ∉ bad := fun hb ↦ hγ_avoid t C hb (intrinsicInterior_subset hγtC)
      have hC1 : affineDim C + 1 = e := by_contra fun hne ↦
        hnb (Finset.mem_filter.mpr ⟨hC𝒴, Or.inl (by omega)⟩)
      exact mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC𝒴, hC1, fun hxC ↦
        hnb (Finset.mem_filter.mpr ⟨hC𝒴, Or.inr ⟨hC1, hxC⟩⟩)⟩,
        subset_affineSpan ℝ C (intrinsicInterior_subset hγtC)⟩
  let P : Finset ℝ := insert 0 (insert 1 hexc_fin.toFinset)
  have hP_sub : ∀ t ∈ P, t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_insert.mp ht' with rfl | ht''
      · exact ⟨zero_le_one, le_rfl⟩
      · exact (hexc_fin.mem_toFinset.mp ht'').1
  obtain ⟨hL_ne, hL_head, hL_last, hL_len, hL_sorted⟩ :=
    finset_sort_props (P := P) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hP_sub
  set L : List ℝ := P.sort (· ≤ ·)
  have hL_mem (t : ℝ) : t ∈ L ↔ t ∈ P := Finset.mem_sort (· ≤ ·)
  have hstrict := List.pairwise_iff_getElem.mp hL_sorted
  have hadj {a p b : ℝ} {u w : {C : Set E // C ∈ 𝒴 ∧ affineDim C = e}}
      (ha : 0 ≤ a) (hap : a < p) (hpb : p < b) (hb : b ≤ 1)
      (hu : ∀ t ∈ Ioo a p, γ t ∈ intrinsicInterior ℝ u.val)
      (hw : ∀ t ∈ Ioo p b, γ t ∈ intrinsicInterior ℝ w.val) :
      (subdivisionDualGraph 𝒴 e).Reachable u w := by
    rcases eq_or_ne u w with rfl | huw
    · exact SimpleGraph.Reachable.rfl
    have hγp_u : γ p ∈ u.val :=
        (h𝒴.isPolytope_of_mem u.property.1).isCompact.isClosed.mem_of_tendsto
      ((continuous_lineMap x y).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio p)))
      (by filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hap))
            self_mem_nhdsWithin] with t ht; exact intrinsicInterior_subset (hu t ⟨ht.1, ht.2⟩))
    have hγp_w : γ p ∈ w.val :=
        (h𝒴.isPolytope_of_mem w.property.1).isCompact.isClosed.mem_of_tendsto
      ((continuous_lineMap x y).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi p)))
      (by filter_upwards [Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Iio_mem_nhds hpb))] with t ht
          exact intrinsicInterior_subset (hw t ⟨ht.1, ht.2⟩))
    obtain ⟨D, ⟨hD𝒴, hγpD⟩, _⟩ :=
      h𝒴.existsUnique_mem_intrinsicInterior (hγ_mem p ⟨by linarith, by linarith⟩)
    have hDu : D ⊆ u.val := ((h𝒴.isFace_inter_left hD𝒴 u.property.1).eq_of_mem_intrinsicInterior
      ⟨intrinsicInterior_subset hγpD, hγp_u⟩ hγpD) ▸ inter_subset_right
    have hDw : D ⊆ w.val := ((h𝒴.isFace_inter_left hD𝒴 w.property.1).eq_of_mem_intrinsicInterior
      ⟨intrinsicInterior_subset hγpD, hγp_w⟩ hγpD) ▸ inter_subset_right
    have huw_ne : u.val ≠ w.val := fun h ↦ huw (Subtype.ext h)
    have huw_lt : affineDim (u.val ∩ w.val) < e := by
      have hne_u : u.val ∩ w.val ≠ u.val := fun heq ↦ by
        have := affineDim_lt_of_isFace_ne (h𝒴.isPolytope_of_mem w.property.1).convex
          (heq ▸ h𝒴.isFace_inter_right u.property.1 w.property.1)
              (h𝒴.nonempty_of_mem u.property.1) huw_ne
        rw [u.property.2, w.property.2] at this; omega
      have := affineDim_lt_of_isFace_ne (h𝒴.isPolytope_of_mem u.property.1).convex
        (h𝒴.isFace_inter_left u.property.1 w.property.1) ⟨γ p, hγp_u, hγp_w⟩ hne_u
      rwa [u.property.2] at this
    have hD_ge : e ≤ affineDim D + 1 := by_contra fun hlt ↦ hγ_avoid p D
      (Finset.mem_filter.mpr ⟨hD𝒴, Or.inl (by omega)⟩) (intrinsicInterior_subset hγpD)
    have := affineDim_mono (subset_inter hDu hDw)
    exact SimpleGraph.Adj.reachable ⟨huw_ne, ⟨γ p, hγp_u, hγp_w⟩, by omega⟩
  choose cells hcells using fun (i : ℕ) (hi : i + 1 < L.length) ↦
    exists_interval_cell h𝒴 hxQ hyQ (hstrict i (i + 1) (by omega) hi (Nat.lt_succ_self i))
      fun t ht ↦ by_contra fun hnot ↦ by
        have ha0 := (hP_sub L[i] ((hL_mem _).mp (List.getElem_mem (by omega)))).1
        have hb1 := (hP_sub L[i + 1] ((hL_mem _).mp (List.getElem_mem hi))).2
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hL_mem t).mpr (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (hexc_fin.mem_toFinset.mpr
            ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hnot⟩))))
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · exact (hstrict j i hj (by omega) hlt).not_gt ht.1
        · exact lt_irrefl _ ht.1
        · rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with h | h
          · subst h; exact lt_irrefl _ ht.2
          · exact (hstrict (i + 1) j hi hj h).not_gt ht.2
  have heq_hit {i : ℕ} (hi : i + 1 < L.length) {v : {C : Set E // C ∈ 𝒴 ∧ affineDim C = e}}
      {t : ℝ} (ht : t ∈ Ioo L[i] L[i + 1]) (hv : γ t ∈ intrinsicInterior ℝ v.val) :
      cells i hi = v := by_contra fun hne ↦ Set.disjoint_left.mp
    (h𝒴.disjoint_intrinsicInterior (cells i hi).property.1 v.property.1 (fun h ↦ hne
        (Subtype.ext h)))
    (hcells i hi t ht) hv
  have hfirst : cells 0 (by omega) = v₁ := by
    have h0eq : L[0] = 0 := by rw [← List.head_eq_getElem_zero hL_ne, hL_head]
    obtain ⟨t, ht1, ht2, ht3⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (Filter.Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds
        (h0eq ▸ hstrict 0 1 (by omega) (by omega) zero_lt_one)))
        (nhdsWithin_le_nhds ((isOpen_preimage_lineMap_intrinsicInterior
            (h𝒴.subset_of_mem v₁.property.1)
          (h𝒴.nonempty_of_mem v₁.property.1) v₁.property.2 hxQ hyQ).mem_nhds
              (by simpa [γ] using hxint))))).exists
    exact heq_hit (by omega) ⟨h0eq ▸ ht1, ht2⟩ ht3
  have hlast : cells (L.length - 2) (by omega) = v₂ := by
    have h1eq : L[L.length - 1] = 1 := by rw [← List.getLast_eq_getElem hL_ne, hL_last]
    have h1eq' : L[L.length - 2 + 1] = 1 := by
      have : L.length - 2 + 1 = L.length - 1 := by omega
      simp only [this]; exact h1eq
    obtain ⟨t, ht1, ht2, ht3⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Iio (1 : ℝ)))
      (Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds
        (h1eq ▸ hstrict (L.length - 2) (L.length - 1) (by omega) (by omega) (by omega))))
        (nhdsWithin_le_nhds ((isOpen_preimage_lineMap_intrinsicInterior
            (h𝒴.subset_of_mem v₂.property.1)
          (h𝒴.nonempty_of_mem v₂.property.1) v₂.property.2 hxQ hyQ).mem_nhds
              (by simpa [γ] using hyint))))).exists
    exact heq_hit (by omega) ⟨ht2, h1eq' ▸ ht1⟩ ht3
  have hchain : ∀ k (hk : k + 1 < L.length),
      (subdivisionDualGraph 𝒴 e).Reachable (cells 0 (by omega)) (cells k hk) := fun k ↦ by
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.rfl
    | succ k ih => intro hk; exact (ih (by omega)).trans (hadj
        (hP_sub _ ((hL_mem _).mp (List.getElem_mem (by omega)))).1
        (hstrict k (k + 1) (by omega) (by omega) (Nat.lt_succ_self k))
        (hstrict (k + 1) (k + 2) (by omega) hk (Nat.lt_succ_self _))
        (hP_sub _ ((hL_mem _).mp (List.getElem_mem hk))).2
        (hcells k (by omega)) (hcells (k + 1) hk))
  rw [← hfirst, ← hlast]; exact hchain (L.length - 2) (by omega)
/-- **Shared-facet carrier theorem**: if two distinct top-dimensional cells `C₁, C₂` of `𝒴`
share a common facet `D = C₁ ∩ C₂` (`affineDim D + 1 = affineDim Q`), then
`faceCarrier Q D = Q`. -/
theorem IsPolyhedralSubdivision.faceCarrier_sharedFacet_eq_self {Q : Set E} (hQ : IsPolytope Q)
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴)
    {C₁ C₂ : Set E} (h₁ : C₁ ∈ 𝒴) (h₂ : C₂ ∈ 𝒴) (hne : C₁ ≠ C₂)
    (hdim₁ : affineDim C₁ = affineDim Q) (hdim₂ : affineDim C₂ = affineDim Q)
    (hDne : (C₁ ∩ C₂).Nonempty) (hdimD : affineDim (C₁ ∩ C₂) + 1 = affineDim Q) :
    faceCarrier Q (C₁ ∩ C₂) = Q := by
  set D := C₁ ∩ C₂
  have hDface₁ : IsFace C₁ D := h𝒴.isFace_inter_left h₁ h₂
  have hDface₂ : IsFace C₂ D := h𝒴.isFace_inter_right h₁ h₂
  have hDQ : D ⊆ Q := inter_subset_left.trans (h𝒴.subset_of_mem h₁)
  have hsp₁ := affineSpan_eq_of_subset_of_affineDim_eq
    (h𝒴.nonempty_of_mem h₁) (h𝒴.subset_of_mem h₁) hdim₁
  have hsp₂ := affineSpan_eq_of_subset_of_affineDim_eq
    (h𝒴.nonempty_of_mem h₂) (h𝒴.subset_of_mem h₂) hdim₂
  obtain ⟨xD, hxDint⟩ := hDne.intrinsicInterior (hDface₁.convex (h𝒴.isPolytope_of_mem h₁).convex)
  have hxD := intrinsicInterior_subset hxDint
  obtain ⟨l, hDl⟩ := hDface₁ hDne
  have hxD_pair : xD ∈ C₁ ∧ ∀ y ∈ C₁, l y ≤ l xD := by rwa [hDl] at hxD
  have hD_eq (a : E) (ha : a ∈ D) (b : E) (hb : b ∈ D) : l a = l b := by
    rw [hDl] at ha hb
    linarith [hxD_pair.2 a ha.1, ha.2 xD hxD_pair.1, hxD_pair.2 b hb.1, hb.2 xD hxD_pair.1]
  have ⟨p₁, hp₁C₁, hp₁lt⟩ : ∃ p₁ ∈ C₁, l p₁ < l xD := by
    by_contra hnot; push Not at hnot
    have hC₁D : C₁ = D := Subset.antisymm (fun y hy ↦ by
      rw [hDl]; exact ⟨hy, fun z hz ↦ (hxD_pair.2 z hz).trans (hnot y hy)⟩) hDface₁.subset
    rw [← hC₁D, hdim₁] at hdimD; omega
  let Lq : vectorSpan ℝ Q →ₗ[ℝ] ℝ := l.toLinearMap.domRestrict (vectorSpan ℝ Q)
  have hLq_ne : Lq ≠ 0 := fun h0 ↦ by
    have := LinearMap.congr_fun h0 ⟨p₁ - xD,
      vsub_mem_vectorSpan ℝ (h𝒴.subset_of_mem h₁ hp₁C₁) (hDQ hxD)⟩
    change l (p₁ - xD) = 0 at this; rw [map_sub] at this; linarith
  have hker_eq := ker_domRestrict_eq_map_vectorSpan hDQ hdimD hD_eq hLq_ne
  have ⟨p₂, hp₂C₂, hp₂gt⟩ : ∃ p₂ ∈ C₂, l xD < l p₂ := by
    by_contra hnot; push Not at hnot
    have hev₁ := local_halfspace_near_facet hDQ hDne hxDint (h𝒴.isPolytope_of_mem h₁) hdim₁
      (h𝒴.subset_of_mem h₁) hDface₁ hxD_pair.2 (h𝒴.subset_of_mem h₁ hp₁C₁) hp₁lt hLq_ne hker_eq
    have hev₂ := local_halfspace_near_facet hDQ hDne hxDint (h𝒴.isPolytope_of_mem h₂) hdim₂
      (h𝒴.subset_of_mem h₂) hDface₂ hnot (h𝒴.subset_of_mem h₁ hp₁C₁) hp₁lt hLq_ne hker_eq
    obtain ⟨U, hUsub, hUopen, hxDU⟩ := mem_nhds_iff.mp (hev₁.and hev₂)
    have htend : Tendsto (fun t : ℝ ↦ AffineMap.lineMap xD p₁ t) (𝓝[>] (0 : ℝ)) (𝓝 xD) := by
      simpa using ((continuous_lineMap xD p₁).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨t', ht'pos, ht'U⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (htend.eventually (hUopen.mem_nhds hxDU))).exists
    set w := AffineMap.lineMap xD p₁ t'
    have hwA : w ∈ affineSpan ℝ Q := AffineMap.lineMap_mem t'
      (subset_affineSpan ℝ Q (hDQ hxD)) (subset_affineSpan ℝ Q (h𝒴.subset_of_mem h₁ hp₁C₁))
    have hwl : l w < l xD := by
      rw [show l w = (1 - t') * l xD + t' * l p₁ by
        simp [w, AffineMap.lineMap_apply_module, add_comm]]; nlinarith [mem_Ioi.mp ht'pos]
    have hopen : IsOpen {y : E | l y < l xD} := isOpen_lt l.continuous continuous_const
    refine Set.disjoint_left.mp (h𝒴.disjoint_intrinsicInterior h₁ h₂ hne)
      (TauCeti.mem_intrinsicInterior_iff_eventually.mpr ⟨hsp₁.symm ▸ hwA, ?_⟩)
      (TauCeti.mem_intrinsicInterior_iff_eventually.mpr ⟨hsp₂.symm ▸ hwA, ?_⟩)
    · filter_upwards [(hUopen.inter hopen).mem_nhds ⟨ht'U, hwl⟩] with y ⟨hyU, hyl⟩ hyC₁
      exact (hUsub hyU).1 (hsp₁ ▸ hyC₁) hyl
    · filter_upwards [(hUopen.inter hopen).mem_nhds ⟨ht'U, hwl⟩] with y ⟨hyU, hyl⟩ hyC₂
      exact (hUsub hyU).2 (hsp₂ ▸ hyC₂) hyl
  by_contra hneQ
  obtain ⟨H, hH, hFH⟩ := exists_isFacet_superset hQ (isFace_faceCarrier hQ hDQ)
    (faceCarrier_nonempty hDne) hneQ
  have hDH : D ⊆ H := (subset_faceCarrier Q D).trans hFH
  obtain ⟨φ, hHφ⟩ := hH.1 hH.2.1
  have hxD_Hpair : xD ∈ Q ∧ ∀ y ∈ Q, φ y ≤ φ xD := by have := hDH hxD; rwa [hHφ] at this
  have hH_eq (y : E) (hy : y ∈ H) : φ y = φ xD := by
    rw [hHφ] at hy; exact le_antisymm (hxD_Hpair.2 y hy.1) (hy.2 xD hxD_Hpair.1)
  obtain ⟨c, hc⟩ := exists_eq_smul_of_ker_le hLq_ne
    (G := φ.toLinearMap.domRestrict (vectorSpan ℝ Q))
    (by rw [hker_eq]; rintro ⟨_, _⟩ hvD
        exact vectorSpan_le_ker_of_const (f := φ.toLinearMap)
          (fun a ha b hb ↦ by change φ a = φ b; rw [hH_eq a (hDH ha), hH_eq b (hDH hb)]) hvD)
  have hφ_eval (y : E) (hyQ : y ∈ Q) : φ y - φ xD = c * (l y - l xD) := by
    simpa [Lq, smul_eq_mul, map_sub] using
      LinearMap.congr_fun hc ⟨y - xD, vsub_mem_vectorSpan ℝ hyQ (hDQ hxD)⟩
  have hc0 : c = 0 := by
    have h1 := hxD_Hpair.2 p₁ (h𝒴.subset_of_mem h₁ hp₁C₁)
    have h2 := hxD_Hpair.2 p₂ (h𝒴.subset_of_mem h₂ hp₂C₂)
    rw [← sub_nonpos, hφ_eval p₁ (h𝒴.subset_of_mem h₁ hp₁C₁)] at h1
    rw [← sub_nonpos, hφ_eval p₂ (h𝒴.subset_of_mem h₂ hp₂C₂)] at h2; nlinarith
  refine hH.2.2.1 (Subset.antisymm hH.1.subset fun y hyQ ↦ ?_)
  rw [hHφ]; refine ⟨hyQ, fun z hzQ ↦ ?_⟩
  have hy0 := hφ_eval y hyQ; have hz0 := hφ_eval z hzQ; rw [hc0, zero_mul] at hy0 hz0; linarith
end DualGraph

/-! ### Piecewise-affine max and min subdivisions -/
section PwBasic
variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]
/-- `f` is **affine on** `D` if it agrees on `D` with some affine `φ : E →ᵃ[ℝ] ℝ`. -/
def IsAffineOn (f : E → ℝ) (D : Set E) : Prop := ∃ φ : E →ᵃ[ℝ] ℝ, ∀ x ∈ D, f x = φ x
theorem isAffineOn_def (f : E → ℝ) (D : Set E) :
    IsAffineOn f D = (∃ φ : E →ᵃ[ℝ] ℝ, ∀ x ∈ D, f x = φ x) := rfl
@[simp, grind =] theorem isAffineOn_iff {f : E → ℝ} {D : Set E} :
    IsAffineOn f D ↔ ∃ φ : E →ᵃ[ℝ] ℝ, ∀ x ∈ D, f x = φ x := Iff.rfl
/-- The **max-cell** `{x ∈ Q | ∀ j, ℓ j x ≤ ℓ i x}` associated with index `i`. -/
def maxCell (Q : Set E) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (i : ι) : Set E := {x ∈ Q | ∀ j, ℓ j x ≤ ℓ i x}
theorem maxCell_def (Q : Set E) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (i : ι) :
    maxCell Q ℓ i = {x ∈ Q | ∀ j, ℓ j x ≤ ℓ i x} := rfl
@[simp, grind =] theorem mem_maxCell_iff {Q : Set E} {ℓ : ι → (E →ᵃ[ℝ] ℝ)} {i : ι} {x : E} :
    x ∈ maxCell Q ℓ i ↔ x ∈ Q ∧ ∀ j, ℓ j x ≤ ℓ i x := Iff.rfl
/-- The **min-cell** `{x ∈ Q | ∀ j, ℓ i x ≤ ℓ j x}` associated with index `i`. -/
def minCell (Q : Set E) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (i : ι) : Set E := {x ∈ Q | ∀ j, ℓ i x ≤ ℓ j x}
theorem minCell_def (Q : Set E) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (i : ι) :
    minCell Q ℓ i = {x ∈ Q | ∀ j, ℓ i x ≤ ℓ j x} := rfl
@[simp, grind =] theorem mem_minCell_iff {Q : Set E} {ℓ : ι → (E →ᵃ[ℝ] ℝ)} {i : ι} {x : E} :
    x ∈ minCell Q ℓ i ↔ x ∈ Q ∧ ∀ j, ℓ i x ≤ ℓ j x := Iff.rfl
theorem minCell_eq_maxCell_neg (Q : Set E) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (i : ι) :
    minCell Q ℓ i = maxCell Q (fun j ↦ -ℓ j) i := by ext x; simp [minCell_def, maxCell_def]
variable [Fintype ι] [Nonempty ι]
/-- Pointwise maximum of a finite nonempty family of affine functionals `ℓ`. -/
def pwMax (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ℓ i x
theorem pwMax_def (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (x : E) :
    pwMax ℓ x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ℓ i x := rfl
/-- Pointwise minimum of a finite nonempty family of affine functionals `ℓ`. -/
def pwMin (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (x : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ ℓ i x
theorem pwMin_def (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (x : E) :
    pwMin ℓ x = Finset.univ.inf' Finset.univ_nonempty fun i ↦ ℓ i x := rfl
theorem le_pwMax (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (i : ι) (x : E) : ℓ i x ≤ pwMax ℓ x :=
  Finset.le_sup' (fun j ↦ ℓ j x) (Finset.mem_univ i)
theorem pwMin_le (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (i : ι) (x : E) : pwMin ℓ x ≤ ℓ i x :=
  Finset.inf'_le (fun j ↦ ℓ j x) (Finset.mem_univ i)
theorem exists_eq_pwMax (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (x : E) : ∃ i : ι, pwMax ℓ x = ℓ i x :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j ↦ ℓ j x; ⟨i, hi⟩
theorem exists_eq_pwMin (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (x : E) : ∃ i : ι, pwMin ℓ x = ℓ i x :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j ↦ ℓ j x; ⟨i, hi⟩
theorem pwMin_eq_neg_pwMax_neg (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (x : E) :
    pwMin ℓ x = -pwMax (fun i ↦ -ℓ i) x := by
  rw [pwMin_def, pwMax_def, show -Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (-ℓ i) x) =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ -((-ℓ i) x) from
    le_antisymm (Finset.le_inf' _ _ fun i hi ↦ neg_le_neg (Finset.le_sup' (fun j ↦ (-ℓ j) x) hi))
      (le_neg.mpr (Finset.sup'_le _ _ fun i hi ↦
        le_neg.mpr (Finset.inf'_le (fun j ↦ -((-ℓ j) x)) hi)))]
  congr 1; ext i; simp
theorem mem_maxCell_iff_pwMax {Q : Set E} {ℓ : ι → (E →ᵃ[ℝ] ℝ)} {i : ι} {x : E} :
    x ∈ maxCell Q ℓ i ↔ x ∈ Q ∧ pwMax ℓ x = ℓ i x :=
  and_congr_right fun _ ↦
    ⟨fun h ↦ le_antisymm (Finset.sup'_le _ _ fun j _ ↦ h j) (le_pwMax ℓ i x),
     fun h j ↦ h ▸ le_pwMax ℓ j x⟩
theorem mem_minCell_iff_pwMin {Q : Set E} {ℓ : ι → (E →ᵃ[ℝ] ℝ)} {i : ι} {x : E} :
    x ∈ minCell Q ℓ i ↔ x ∈ Q ∧ pwMin ℓ x = ℓ i x := by
  rw [minCell_eq_maxCell_neg, mem_maxCell_iff_pwMax, pwMin_eq_neg_pwMax_neg]
  exact and_congr_right fun _ ↦ by simp [neg_eq_iff_eq_neg]
private lemma isAffineOn_pwMin_iff (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (D : Set E) :
    IsAffineOn (pwMin ℓ) D ↔ IsAffineOn (pwMax fun i ↦ -ℓ i) D :=
  ⟨fun ⟨φ, hφ⟩ ↦ ⟨-φ, fun x hx ↦ by
      have := hφ x hx; rw [pwMin_eq_neg_pwMax_neg] at this; simp at this ⊢; linarith⟩,
   fun ⟨φ, hφ⟩ ↦ ⟨-φ, fun x hx ↦ by
      have := hφ x hx; rw [pwMin_eq_neg_pwMax_neg]; simp at this ⊢; linarith⟩⟩
end PwBasic
section PiecewiseAffine
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private def toContAffine (f : E →ᵃ[ℝ] ℝ) : E →ᴬ[ℝ] ℝ := ⟨f, f.continuous_of_finiteDimensional⟩
/-- Every `maxCell Q ℓ i` of a polytope `Q` is again a polytope. -/
theorem isPolytope_maxCell [Finite ι] {Q : Set E} (hQ : IsPolytope Q)
    (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (i : ι) : IsPolytope (maxCell Q ℓ i) := by
  rcases (maxCell Q ℓ i).eq_empty_or_nonempty with h | hne
  · exact h ▸ isPolytope_empty
  have hQcp := isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨hne.mono fun _ hx ↦ (mem_maxCell_iff.mp hx).1, hQ⟩
  have hpoly : TauCeti.IsConvexPolyhedron (maxCell Q ℓ i) := by
    rw [show maxCell Q ℓ i = Q ∩ {x | ∀ j, toContAffine (ℓ j - ℓ i) x ≤ 0} by
      ext x; simp [maxCell_def, toContAffine]]
    exact hQcp.isConvexPolyhedron.inter (TauCeti.isConvexPolyhedron_setOf_forall _)
  exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    ⟨hne, hQcp.isCompact.of_isClosed_subset hpoly.isClosed (fun _ hx ↦ hx.1), hpoly⟩).2
theorem isPolytope_minCell [Finite ι] {Q : Set E} (hQ : IsPolytope Q)
    (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (i : ι) : IsPolytope (minCell Q ℓ i) :=
  minCell_eq_maxCell_neg Q ℓ i ▸ isPolytope_maxCell hQ _ i
/-- Two `maxCell`s intersect in a common face of both. -/
theorem isFace_maxCell_inter_left (Q : Set E) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (i j : ι) :
    IsFace (maxCell Q ℓ i) (maxCell Q ℓ i ∩ maxCell Q ℓ j) := by
  rintro ⟨x₀, hx₀i, hx₀j⟩
  let f : StrongDual ℝ E := (ℓ j - ℓ i).linear.toContinuousLinearMap
  have hval (y : E) : (ℓ j - ℓ i) y = f y + (ℓ j - ℓ i) 0 := by
    have := (ℓ j - ℓ i).linear_apply_vsub y 0
    simp only [vsub_eq_sub, sub_zero] at this; change _ = (ℓ j - ℓ i).linear y + _; linarith
  have hx₀eq : ℓ j x₀ = ℓ i x₀ := le_antisymm (hx₀i.2 j) (hx₀j.2 i)
  refine ⟨f, ?_⟩; ext x; simp only [mem_inter_iff, mem_maxCell_iff, mem_ofPred_eq]
  refine ⟨fun ⟨⟨hxQ, hxi⟩, ⟨_, hxj⟩⟩ ↦ ⟨⟨hxQ, hxi⟩, fun y ⟨_, hyi⟩ ↦ by
      have hy := hval y; have hx := hval x
      simp only [FunLike.coe_sub, Pi.sub_apply] at hy hx; linarith [hxi j, hxj i, hyi j]⟩,
    fun ⟨⟨hxQ, hxi⟩, hmax⟩ ↦ ⟨⟨hxQ, hxi⟩, ⟨hxQ, fun k ↦ by
      have hx := hval x; have hx0 := hval x₀
      simp only [FunLike.coe_sub, Pi.sub_apply] at hx hx0
      exact (hxi k).trans (by linarith [hmax x₀ hx₀i])⟩⟩⟩
/-- The **max-subdivision** of `Q` induced by `ℓ`: all nonempty faces of the full-dimensional
`maxCell Q ℓ i`. -/
noncomputable def maxSubdivision [Finite ι] (Q : Set E) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) : Finset (Set E) :=
  @dite _ (IsPolytope Q) (Classical.propDecidable _)
    (fun hQ ↦ ((Set.finite_iUnion fun i : ι ↦ (isPolytope_maxCell hQ ℓ i).finite_faces).subset
      (t := {C : Set E | ∃ i : ι, affineDim (maxCell Q ℓ i) = affineDim Q ∧
        IsFace (maxCell Q ℓ i) C ∧ C.Nonempty})
      fun _ ⟨i, _, hF, _⟩ ↦ mem_iUnion.mpr ⟨i, hF⟩).toFinset)
    (fun _ ↦ ∅)
theorem maxSubdivision_def [Finite ι] (Q : Set E) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) :
    maxSubdivision Q ℓ =
      @dite _ (IsPolytope Q) (Classical.propDecidable _)
        (fun hQ ↦ ((Set.finite_iUnion fun i : ι ↦ (isPolytope_maxCell hQ ℓ i).finite_faces).subset
          (t := {C : Set E | ∃ i : ι, affineDim (maxCell Q ℓ i) = affineDim Q ∧
            IsFace (maxCell Q ℓ i) C ∧ C.Nonempty})
          fun _ ⟨i, _, hF, _⟩ ↦ mem_iUnion.mpr ⟨i, hF⟩).toFinset)
        (fun _ ↦ ∅) := rfl
theorem mem_maxSubdivision_iff [Finite ι] {Q : Set E} (hQ : IsPolytope Q)
    (ℓ : ι → (E →ᵃ[ℝ] ℝ)) {C : Set E} : C ∈ maxSubdivision Q ℓ ↔
      ∃ i : ι, affineDim (maxCell Q ℓ i) = affineDim Q ∧ IsFace (maxCell Q ℓ i) C ∧ C.Nonempty :=
  by rw [maxSubdivision_def, dite_eq_left_of_eq_true (eq_true hQ), Set.Finite.mem_toFinset]; rfl
/-- The **min-subdivision** of `Q` induced by `ℓ`, dual to `maxSubdivision` via `-ℓ`. -/
noncomputable def minSubdivision [Finite ι] (Q : Set E) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) : Finset (Set E) :=
  maxSubdivision Q (fun i ↦ -ℓ i)
theorem minSubdivision_def [Finite ι] (Q : Set E) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) :
    minSubdivision Q ℓ = maxSubdivision Q (fun i ↦ -ℓ i) := rfl
theorem mem_minSubdivision_iff [Finite ι] {Q : Set E} (hQ : IsPolytope Q)
    (ℓ : ι → (E →ᵃ[ℝ] ℝ)) {C : Set E} : C ∈ minSubdivision Q ℓ ↔
      ∃ i : ι, affineDim (minCell Q ℓ i) = affineDim Q ∧ IsFace (minCell Q ℓ i) C ∧ C.Nonempty :=
  by rw [minSubdivision_def, mem_maxSubdivision_iff hQ]; simp only [minCell_eq_maxCell_neg]
private lemma biUnion_fullDim_maxCell_eq [Fintype ι] [Nonempty ι] {Q : Set E}
    (hQ : IsPolytope Q) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) :
    (⋃ i ∈ Finset.univ.filter (fun i : ι ↦ affineDim (maxCell Q ℓ i) = affineDim Q),
      maxCell Q ℓ i) = Q := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · ext x; simp [maxCell_def]
  set U := ⋃ i ∈ Finset.univ.filter (fun i : ι ↦ affineDim (maxCell Q ℓ i) = affineDim Q),
    maxCell Q ℓ i
  refine Subset.antisymm (iUnion₂_subset fun i _ _ hx ↦ hx.1) ?_
  have hUclosed : IsClosed U :=
    isClosed_biUnion_finset fun i _ ↦ (isPolytope_maxCell hQ ℓ i).isCompact.isClosed
  rw [← closure_intrinsicInterior_eq_of_isClosed hQ.convex hQ.isCompact.isClosed]
  refine hUclosed.closure_subset_iff.mpr fun x hxint ↦ ?_
  rw [← hUclosed.closure_eq, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (TauCeti.mem_intrinsicInterior_iff_eventually.mp hxint).2
  let r := min (ε / 2) (δ / 2); have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hδ_pos)
  let B := Metric.closedBall x r ∩ (affineSpan ℝ Q : Set E)
  have hxB : x ∈ B :=
    ⟨Metric.mem_closedBall_self hr_pos.le, subset_affineSpan ℝ Q (intrinsicInterior_subset hxint)⟩
  have hBQ : B ⊆ Q := fun y ⟨hyB, hyA⟩ ↦ hδ_sub (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hyB).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))))
    hyA
  have hBdim : affineDim B = affineDim Q := by
    refine le_antisymm (affineDim_mono hBQ) (Submodule.finrank_mono fun v hv ↦ ?_)
    let t : ℝ := r / (‖v‖ + 1); have htp : 0 < t := div_pos hr_pos (by positivity)
    have hxv : x + t • v ∈ B := ⟨by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg htp.le]
      dsimp [t]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < ‖v‖ + 1)]; nlinarith, by
      rw [add_comm, ← vadd_eq_add]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ t (direction_affineSpan ℝ Q ▸ hv)) hxB.2⟩
    have htv : t • v ∈ vectorSpan ℝ B := by
      simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hxv hxB
    simpa [inv_smul_smul₀ htp.ne'] using (vectorSpan ℝ B).smul_mem t⁻¹ htv
  obtain ⟨y, hyintB, hynot⟩ := exists_mem_intrinsicInterior_not_mem_biUnion ⟨x, hxB⟩
    ((convex_closedBall x r).inter (affineSpan ℝ Q).convex)
    ((Finset.univ.filter fun i : ι ↦ affineDim (maxCell Q ℓ i) < affineDim Q).image
      (fun i ↦ affineSpan ℝ (maxCell Q ℓ i))) fun A hA hle ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
      have := (Finset.mem_filter.mp hi).2; have := affineDim_le_of_affineSpan_le hle; omega
  have hyB := intrinsicInterior_subset hyintB
  obtain ⟨i, hi⟩ := exists_eq_pwMax ℓ y
  have hyi : y ∈ maxCell Q ℓ i := mem_maxCell_iff_pwMax.mpr ⟨hBQ hyB, hi⟩
  have hidim : affineDim (maxCell Q ℓ i) = affineDim Q := by_contra fun hne ↦
    hynot (affineSpan ℝ (maxCell Q ℓ i))
      (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        lt_of_le_of_ne (affineDim_mono fun _ h ↦ h.1) hne⟩, rfl⟩) (subset_affineSpan ℝ _ hyi)
  exact ⟨y, mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hidim⟩, hyi⟩,
    dist_comm y x ▸ (Metric.mem_closedBall.mp hyB.1).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε))⟩
/-- `maxSubdivision Q ℓ` is a polyhedral subdivision of any convex polytope `Q`. -/
theorem isPolyhedralSubdivision_maxSubdivision [Finite ι] [Nonempty ι] {Q : Set E}
    (hQ : IsPolytope Q) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) :
    IsPolyhedralSubdivision Q (maxSubdivision Q ℓ) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun C hC ↦ ?_, ?_, fun C hC F hF hFne ↦ ?_, fun C₁ h₁ C₂ h₂ ↦ ?_⟩
  · obtain ⟨i, _, hFi, hne⟩ := (mem_maxSubdivision_iff hQ ℓ).mp hC
    exact ⟨(isPolytope_maxCell hQ ℓ i).of_isFace hFi, hne⟩
  · refine Subset.antisymm (iUnion₂_subset fun C hC ↦ ?_) fun x hxQ ↦ ?_
    · obtain ⟨i, _, hFi, _⟩ := (mem_maxSubdivision_iff hQ ℓ).mp hC
      exact hFi.subset.trans fun _ h ↦ h.1
    · rw [← biUnion_fullDim_maxCell_eq hQ ℓ] at hxQ
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxQ
      exact mem_iUnion₂.mpr ⟨maxCell Q ℓ i, (mem_maxSubdivision_iff hQ ℓ).mpr
        ⟨i, (Finset.mem_filter.mp hi).2, isFace_self _, ⟨x, hxi⟩⟩, hxi⟩
  · obtain ⟨i, hdim, hFi, _⟩ := (mem_maxSubdivision_iff hQ ℓ).mp hC
    exact (mem_maxSubdivision_iff hQ ℓ).mpr
      ⟨i, hdim, hFi.trans (isPolytope_maxCell hQ ℓ i) hF, hFne⟩
  · obtain ⟨i, _, hF₁, _⟩ := (mem_maxSubdivision_iff hQ ℓ).mp h₁
    obtain ⟨j, _, hF₂, _⟩ := (mem_maxSubdivision_iff hQ ℓ).mp h₂
    have h1 : IsFace (maxCell Q ℓ i ∩ maxCell Q ℓ j) (C₁ ∩ maxCell Q ℓ j) := by
      rw [show C₁ ∩ maxCell Q ℓ j = C₁ ∩ (maxCell Q ℓ i ∩ maxCell Q ℓ j) by
        ext x; exact ⟨fun ⟨a, b⟩ ↦ ⟨a, hF₁.subset a, b⟩, fun ⟨a, _, b⟩ ↦ ⟨a, b⟩⟩]
      exact isFace_iff.mpr ((isFace_iff.mp hF₁).inter_of_subset inter_subset_left)
    have h2 : IsFace (maxCell Q ℓ i ∩ maxCell Q ℓ j) (C₂ ∩ maxCell Q ℓ i) := by
      rw [show C₂ ∩ maxCell Q ℓ i = C₂ ∩ (maxCell Q ℓ i ∩ maxCell Q ℓ j) by
        ext x; exact ⟨fun ⟨a, b⟩ ↦ ⟨a, b, hF₂.subset a⟩, fun ⟨a, b, _⟩ ↦ ⟨a, b⟩⟩]
      exact isFace_iff.mpr ((isFace_iff.mp hF₂).inter_of_subset inter_subset_right)
    have hC12 : IsFace (maxCell Q ℓ i ∩ maxCell Q ℓ j) (C₁ ∩ C₂) :=
      (show (C₁ ∩ maxCell Q ℓ j) ∩ (C₂ ∩ maxCell Q ℓ i) = C₁ ∩ C₂ by
        ext x; exact ⟨fun ⟨⟨a, _⟩, ⟨b, _⟩⟩ ↦ ⟨a, b⟩,
          fun ⟨a, b⟩ ↦ ⟨⟨a, hF₂.subset b⟩, ⟨b, hF₁.subset a⟩⟩⟩) ▸ h1.inter h2
    exact ⟨((isFace_maxCell_inter_left Q ℓ i j).trans (isPolytope_maxCell hQ ℓ i) hC12).mono
        hF₁.subset inter_subset_left,
      ((inter_comm _ _ ▸ isFace_maxCell_inter_left Q ℓ j i).trans (isPolytope_maxCell hQ ℓ j)
        hC12).mono hF₂.subset inter_subset_right⟩
/-- `minSubdivision Q ℓ` is a polyhedral subdivision of any convex polytope `Q`. -/
theorem isPolyhedralSubdivision_minSubdivision [Finite ι] [Nonempty ι] {Q : Set E}
    (hQ : IsPolytope Q) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) : IsPolyhedralSubdivision Q (minSubdivision Q ℓ) :=
  isPolyhedralSubdivision_maxSubdivision hQ (fun i ↦ -ℓ i)
variable [Fintype ι] [Nonempty ι]
/-- Every `e`-dimensional nonempty convex subset `D ⊆ F` (for an `e`-face `F` of `Q`) on which
`pwMax ℓ` is affine lies in an `e`-cell of `subdivisionRestrict (maxSubdivision Q ℓ) F`. -/
theorem exists_mem_maxSubdivision_restrict_superset {Q F D : Set E} (hQ : IsPolytope Q)
    (hF : IsFace Q F) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (hDF : D ⊆ F) (hDconv : Convex ℝ D)
    (hDne : D.Nonempty) (hDdim : affineDim D = affineDim F) (hDaff : IsAffineOn (pwMax ℓ) D) :
    ∃ C ∈ subdivisionRestrict (maxSubdivision Q ℓ) F, affineDim C = affineDim F ∧ D ⊆ C := by
  classical
  rcases Nat.eq_zero_or_pos (affineDim F) with hF0 | hFpos
  · obtain ⟨d, hdD⟩ := hDne
    have hsubF := affineDim_eq_zero_iff_subsingleton.mp hF0
    have hdQ := hF.subset (hDF hdD); rw [← biUnion_fullDim_maxCell_eq hQ ℓ] at hdQ
    obtain ⟨i, hi, hdi⟩ := mem_iUnion₂.mp hdQ
    have hAiF : maxCell Q ℓ i ∩ F = F := Subset.antisymm inter_subset_right fun x hxF ↦
      ⟨(hsubF hxF (hDF hdD)).symm ▸ hdi, hxF⟩
    exact ⟨maxCell Q ℓ i ∩ F, mem_subdivisionRestrict_iff.mpr
      ⟨⟨maxCell Q ℓ i, (mem_maxSubdivision_iff hQ ℓ).mpr
        ⟨i, (Finset.mem_filter.mp hi).2, isFace_self _, ⟨d, hdi⟩⟩, rfl⟩,
        ⟨d, hdi, hDF hdD⟩⟩, by rw [hAiF], by rw [hAiF]; exact hDF⟩
  · obtain ⟨φ, hφ⟩ := hDaff
    let I := Finset.univ.filter fun i : ι ↦ affineDim (maxCell Q ℓ i) = affineDim Q
    have hcoverD : D ⊆ ⋃ i ∈ I, maxCell Q ℓ i ∩ D := fun x hxD ↦ by
      have hxQ := hF.subset (hDF hxD); rw [← biUnion_fullDim_maxCell_eq hQ ℓ] at hxQ
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxQ; exact mem_iUnion₂.mpr ⟨i, hi, hxi, hxD⟩
    obtain ⟨i, hiI, hdim_i⟩ : ∃ i ∈ I, affineDim (maxCell Q ℓ i ∩ D) = affineDim D := by
      by_contra hall; push Not at hall
      refine not_subset_biUnion_proper_affineSubspace hDne hDconv
        (I.image fun i ↦ affineSpan ℝ (maxCell Q ℓ i ∩ D)) (fun A hA hle ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
          have := affineDim_le_of_affineSpan_le hle
          have := lt_of_le_of_ne (affineDim_mono inter_subset_right) (hall i hi); omega)
        fun x hxD ↦ ?_
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcoverD hxD)
      exact mem_iUnion₂.mpr ⟨affineSpan ℝ (maxCell Q ℓ i ∩ D),
        Finset.mem_image_of_mem _ hi, subset_affineSpan ℝ _ hxi⟩
    have hne_i : (maxCell Q ℓ i ∩ D).Nonempty := by_contra fun hemp ↦ by
      rw [Set.not_nonempty_iff_eq_empty] at hemp; rw [hemp, affineDim_empty] at hdim_i; omega
    have hsp := affineSpan_eq_of_subset_of_affineDim_eq hne_i inter_subset_right hdim_i
    have hagree : ∀ y ∈ maxCell Q ℓ i ∩ D, φ y = ℓ i y := fun y ⟨hyi, hyD⟩ ↦ by
      rw [← hφ y hyD, (mem_maxCell_iff_pwMax.mp hyi).2]
    have hDsub : D ⊆ maxCell Q ℓ i ∩ F := fun x hxD ↦ by
      have hxeq := AffineMap.eqOn_affineSpan hagree (hsp.symm ▸ subset_affineSpan ℝ D hxD)
      exact ⟨mem_maxCell_iff_pwMax.mpr ⟨hF.subset (hDF hxD), by rw [hφ x hxD, hxeq]⟩, hDF hxD⟩
    exact ⟨maxCell Q ℓ i ∩ F, mem_subdivisionRestrict_iff.mpr
      ⟨⟨maxCell Q ℓ i, (mem_maxSubdivision_iff hQ ℓ).mpr
        ⟨i, (Finset.mem_filter.mp hiI).2, isFace_self _,
          hDne.mono (hDsub.trans inter_subset_left)⟩, rfl⟩, hDne.mono hDsub⟩,
      le_antisymm (affineDim_mono inter_subset_right) (hDdim ▸ affineDim_mono hDsub), hDsub⟩
/-- **Face-restriction characterization of `maxSubdivision`**: the `e`-cells of
`subdivisionRestrict (maxSubdivision Q ℓ) F` (`e = affineDim F`) are precisely the maximal
nonempty `e`-dimensional convex subsets of `F` on which `pwMax ℓ` is affine. -/
theorem mem_maxSubdivision_restrict_top_iff {Q F : Set E} (hQ : IsPolytope Q)
    (hF : IsFace Q F) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) {C : Set E} :
    (C ∈ subdivisionRestrict (maxSubdivision Q ℓ) F ∧ affineDim C = affineDim F) ↔
      (C ⊆ F ∧ Convex ℝ C ∧ C.Nonempty ∧ affineDim C = affineDim F ∧ IsAffineOn (pwMax ℓ) C ∧
        ∀ D, D ⊆ F → Convex ℝ D → D.Nonempty → affineDim D = affineDim F →
          IsAffineOn (pwMax ℓ) D → C ⊆ D → D = C) := by
  classical
  have h𝒮 := isPolyhedralSubdivision_maxSubdivision hQ ℓ; have h𝒮F := h𝒮.restrict hF
  constructor
  · rintro ⟨hCmem, hCdim⟩
    have hCsubF := h𝒮F.subset_of_mem hCmem; have hCne := h𝒮F.nonempty_of_mem hCmem
    obtain ⟨i, _, hCface_i, _⟩ :=
      (mem_maxSubdivision_iff hQ ℓ).mp (h𝒮.subdivisionRestrict_subset hF hCmem)
    have hAiF_face : IsFace (maxCell Q ℓ i) (maxCell Q ℓ i ∩ F) :=
      inter_comm F _ ▸ isFace_iff.mpr ((isFace_iff.mp hF).inter_of_subset fun _ hx ↦ hx.1)
    have hC_eq_AiF : C = maxCell Q ℓ i ∩ F := by_contra fun hne ↦ by
      have := affineDim_lt_of_isFace_ne (hAiF_face.convex (isPolytope_maxCell hQ ℓ i).convex)
        (hCface_i.mono hAiF_face.subset (subset_inter hCface_i.subset hCsubF)) hCne hne
      have hle : affineDim (maxCell Q ℓ i ∩ F) ≤ affineDim F := affineDim_mono inter_subset_right
      omega
    refine ⟨hCsubF, (h𝒮F.isPolytope_of_mem hCmem).convex, hCne, hCdim,
      ⟨ℓ i, fun x hx ↦ (mem_maxCell_iff_pwMax.mp (hC_eq_AiF ▸ hx).1).2⟩,
      fun D hDF _ _ hDdim ⟨φ, hφ⟩ hCD ↦ ?_⟩
    have hsp := affineSpan_eq_of_subset_of_affineDim_eq hCne hCD (hCdim.trans hDdim.symm)
    have hagree : ∀ y ∈ C, φ y = ℓ i y := fun y hyC ↦ by
      rw [← hφ y (hCD hyC), (mem_maxCell_iff_pwMax.mp (hC_eq_AiF ▸ hyC).1).2]
    refine Subset.antisymm (fun x hxD ↦ ?_) hCD
    have hxeq := AffineMap.eqOn_affineSpan hagree (hsp.symm ▸ subset_affineSpan ℝ D hxD)
    rw [hC_eq_AiF]
    exact ⟨mem_maxCell_iff_pwMax.mpr ⟨hF.subset (hDF hxD), by rw [hφ x hxD, hxeq]⟩, hDF hxD⟩
  · rintro ⟨hCF, hCconv, hCne, hCdim, hCaff, hCmax⟩
    obtain ⟨C', hC'mem, hC'dim, hCC'⟩ := exists_mem_maxSubdivision_restrict_superset hQ hF ℓ
      hCF hCconv hCne hCdim hCaff
    obtain ⟨i, _, hC'face, _⟩ :=
      (mem_maxSubdivision_iff hQ ℓ).mp (h𝒮.subdivisionRestrict_subset hF hC'mem)
    exact ⟨(hCmax C' (h𝒮F.subset_of_mem hC'mem) (h𝒮F.isPolytope_of_mem hC'mem).convex
      (h𝒮F.nonempty_of_mem hC'mem) hC'dim
      ⟨ℓ i, fun x hx ↦ (mem_maxCell_iff_pwMax.mp (hC'face.subset hx)).2⟩ hCC') ▸ hC'mem, hCdim⟩
/-- If `pwMax ℓ` is affine on `Q`, `maxSubdivision Q ℓ` equals `hQ.nonemptyFacesFinset`. -/
theorem maxSubdivision_eq_nonemptyFacesFinset_of_isAffineOn {Q : Set E} (hQ : IsPolytope Q)
    (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (haff : IsAffineOn (pwMax ℓ) Q) :
    maxSubdivision Q ℓ = hQ.nonemptyFacesFinset := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · ext C; rw [mem_maxSubdivision_iff hQ, hQ.mem_nonemptyFacesFinset_iff]
    exact ⟨fun ⟨_, _, hF, ⟨_, hx⟩⟩ ↦ False.elim (hF.subset hx).1,
      fun ⟨hF, ⟨_, hx⟩⟩ ↦ False.elim (hF.subset hx)⟩
  have h𝒮 := isPolyhedralSubdivision_maxSubdivision hQ ℓ
  obtain ⟨C, hCmem, _, hQC⟩ := exists_mem_maxSubdivision_restrict_superset
    hQ (isFace_self Q) ℓ Subset.rfl hQ.convex hQne rfl haff
  have hC𝒮 := h𝒮.subdivisionRestrict_subset (isFace_self Q) hCmem
  have hQmem : Q ∈ maxSubdivision Q ℓ := (Subset.antisymm (h𝒮.subset_of_mem hC𝒮) hQC) ▸ hC𝒮
  ext D; rw [hQ.mem_nonemptyFacesFinset_iff]
  refine ⟨fun hD ↦ ?_, fun ⟨hDF, hDne⟩ ↦ h𝒮.face_mem hQmem hDF hDne⟩
  have hface := h𝒮.isFace_inter_left hQmem hD
  rw [inter_eq_right.mpr (h𝒮.subset_of_mem hD)] at hface; exact ⟨hface, h𝒮.nonempty_of_mem hD⟩
/-- Dual of `exists_mem_maxSubdivision_restrict_superset` for `pwMin` and `minSubdivision`. -/
theorem exists_mem_minSubdivision_restrict_superset {Q F D : Set E} (hQ : IsPolytope Q)
    (hF : IsFace Q F) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (hDF : D ⊆ F) (hDconv : Convex ℝ D)
    (hDne : D.Nonempty) (hDdim : affineDim D = affineDim F) (hDaff : IsAffineOn (pwMin ℓ) D) :
    ∃ C ∈ subdivisionRestrict (minSubdivision Q ℓ) F, affineDim C = affineDim F ∧ D ⊆ C :=
  exists_mem_maxSubdivision_restrict_superset hQ hF (fun i ↦ -ℓ i) hDF hDconv hDne hDdim
    ((isAffineOn_pwMin_iff ℓ D).mp hDaff)
/-- Dual of `mem_maxSubdivision_restrict_top_iff` for `pwMin` and `minSubdivision`. -/
theorem mem_minSubdivision_restrict_top_iff {Q F : Set E} (hQ : IsPolytope Q)
    (hF : IsFace Q F) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) {C : Set E} :
    (C ∈ subdivisionRestrict (minSubdivision Q ℓ) F ∧ affineDim C = affineDim F) ↔
      (C ⊆ F ∧ Convex ℝ C ∧ C.Nonempty ∧ affineDim C = affineDim F ∧ IsAffineOn (pwMin ℓ) C ∧
        ∀ D, D ⊆ F → Convex ℝ D → D.Nonempty → affineDim D = affineDim F →
          IsAffineOn (pwMin ℓ) D → C ⊆ D → D = C) := by
  rw [minSubdivision_def, mem_maxSubdivision_restrict_top_iff hQ hF (fun i ↦ -ℓ i)]
  simp only [isAffineOn_pwMin_iff]
/-- If `pwMin ℓ` is affine on `Q`, `minSubdivision Q ℓ` equals `hQ.nonemptyFacesFinset`. -/
theorem minSubdivision_eq_nonemptyFacesFinset_of_isAffineOn {Q : Set E} (hQ : IsPolytope Q)
    (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (haff : IsAffineOn (pwMin ℓ) Q) :
    minSubdivision Q ℓ = hQ.nonemptyFacesFinset :=
  maxSubdivision_eq_nonemptyFacesFinset_of_isAffineOn hQ (fun i ↦ -ℓ i)
    ((isAffineOn_pwMin_iff ℓ Q).mp haff)
end PiecewiseAffine

/-! ### Transversality relative to faces -/
section Transversality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Two subdivisions `𝒮` and `𝒯` of `Q` are **transverse relative to the faces of `Q`** if for
every nonempty face `F` of `Q`, every `u ∈ intrinsicInterior ℝ F`, and cells
`S ∈ subdivisionRestrict 𝒮 F`, `T ∈ subdivisionRestrict 𝒯 F` whose intrinsic interiors contain
`u`, we have `affineDim (S ∩ T) + affineDim F = affineDim S + affineDim T`. -/
def AreTransverseSubdivisions (Q : Set E) (𝒮 𝒯 : Finset (Set E)) : Prop :=
  ∀ F, IsFace Q F → F.Nonempty → ∀ u ∈ intrinsicInterior ℝ F,
    ∀ S ∈ subdivisionRestrict 𝒮 F, u ∈ intrinsicInterior ℝ S →
      ∀ T ∈ subdivisionRestrict 𝒯 F, u ∈ intrinsicInterior ℝ T →
        affineDim (S ∩ T) + affineDim F = affineDim S + affineDim T
theorem areTransverseSubdivisions_def (Q : Set E) (𝒮 𝒯 : Finset (Set E)) :
    AreTransverseSubdivisions Q 𝒮 𝒯 =
      (∀ F, IsFace Q F → F.Nonempty → ∀ u ∈ intrinsicInterior ℝ F,
        ∀ S ∈ subdivisionRestrict 𝒮 F, u ∈ intrinsicInterior ℝ S →
          ∀ T ∈ subdivisionRestrict 𝒯 F, u ∈ intrinsicInterior ℝ T →
            affineDim (S ∩ T) + affineDim F = affineDim S + affineDim T) := rfl
@[simp, grind =] theorem areTransverseSubdivisions_iff {Q : Set E} {𝒮 𝒯 : Finset (Set E)} :
    AreTransverseSubdivisions Q 𝒮 𝒯 ↔
      ∀ F, IsFace Q F → F.Nonempty → ∀ u ∈ intrinsicInterior ℝ F,
        ∀ S ∈ subdivisionRestrict 𝒮 F, u ∈ intrinsicInterior ℝ S →
          ∀ T ∈ subdivisionRestrict 𝒯 F, u ∈ intrinsicInterior ℝ T →
            affineDim (S ∩ T) + affineDim F = affineDim S + affineDim T := Iff.rfl
end Transversality

/-! ### Non-vacuity positive and negative witnesses on `Fin 2 → ℝ` -/
section Witnesses
private lemma affineDim_eq_two_of_closedBall_subset {S : Set (Fin 2 → ℝ)} {c : Fin 2 → ℝ}
    {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall c r ⊆ S) : affineDim S = 2 := by
  have hb : affineDim (Metric.closedBall c r) = 2 := by
    rw [affineDim_closedBall_eq_finrank c hr]; simp
  have := affineDim_mono hsub
  have hle : affineDim S ≤ 2 := by
    simpa [affineDim_def] using Submodule.finrank_le (vectorSpan ℝ S)
  omega
/-- Positive witness on `Fin 2 → ℝ`: splitting `[0, 1]²` along `x₀ = x₁` via `maxSubdivision`
of `{x ↦ x 0, x ↦ x 1}` gives a polyhedral subdivision with two `2`-dimensional triangles. -/
theorem exists_isPolyhedralSubdivision_fin_two :
    ∃ (Q : Set (Fin 2 → ℝ)) (𝒴 : Finset (Set (Fin 2 → ℝ))),
      IsPolytope Q ∧ IsPolyhedralSubdivision Q 𝒴 ∧ 2 ≤ subdivisionFaceCount 𝒴 2 := by
  classical
  let Q : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  let g : Fin 4 → ((Fin 2 → ℝ) →ᴬ[ℝ] ℝ) :=
    ![toContAffine (-AffineMap.proj 0), toContAffine (AffineMap.proj 0 - AffineMap.const ℝ _ 1),
      toContAffine (-AffineMap.proj 1), toContAffine (AffineMap.proj 1 - AffineMap.const ℝ _ 1)]
  have hQeq : Q = {x | ∀ i : Fin 4, g i x ≤ 0} := by
    ext x; refine ⟨fun ⟨h0, h1, h2, h3⟩ i ↦
        by fin_cases i <;> simp [g, toContAffine] <;> linarith,
      fun h ↦ by
        have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
        simp [g, toContAffine] at h0 h1 h2 h3
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  have hQ : IsPolytope Q := (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    ⟨⟨0, by simp [Q]⟩, (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset
      (hQeq ▸ (TauCeti.isConvexPolyhedron_setOf_forall g).isClosed) fun x hx ↦ by
        obtain ⟨h0, h1, h2, h3⟩ := hx
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Real.norm_eq_abs, abs_le] <;> constructor <;>
          linarith, hQeq ▸ TauCeti.isConvexPolyhedron_setOf_forall g⟩).2
  let ℓ : Fin 2 → ((Fin 2 → ℝ) →ᵃ[ℝ] ℝ) := ![AffineMap.proj 0, AffineMap.proj 1]
  have hball {c : Fin 2 → ℝ} {r : ℝ} (hr : 0 ≤ r) {x : Fin 2 → ℝ}
      (hx : x ∈ Metric.closedBall c r) : |x 0 - c 0| ≤ r ∧ |x 1 - c 1| ≤ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr] at hx
    exact ⟨by simpa [Real.norm_eq_abs] using hx 0, by simpa [Real.norm_eq_abs] using hx 1⟩
  have hQdim : affineDim Q = 2 := affineDim_eq_two_of_closedBall_subset
    (c := fun _ ↦ (1 / 2 : ℝ)) (r := 1 / 2) (by norm_num) fun _ hx ↦ by
      obtain ⟨h0, h1⟩ := hball (by norm_num) hx; rw [abs_le] at h0 h1
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hdim_cell (i : Fin 2) : affineDim (maxCell Q ℓ i) = 2 := by
    fin_cases i <;> [refine affineDim_eq_two_of_closedBall_subset (c := ![3 / 4, 1 / 4])
      (r := 1 / 8) (by norm_num) fun _ hx ↦ ?_;
      refine affineDim_eq_two_of_closedBall_subset (c := ![1 / 4, 3 / 4])
      (r := 1 / 8) (by norm_num) fun _ hx ↦ ?_] <;>
    (obtain ⟨h0, h1⟩ := hball (by norm_num) hx
     simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_le] at h0 h1
     exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
       fun j ↦ by fin_cases j <;> simp [ℓ]; linarith⟩)
  refine ⟨Q, maxSubdivision Q ℓ, hQ, isPolyhedralSubdivision_maxSubdivision hQ ℓ, ?_⟩
  rw [subdivisionFaceCount_def]
  have hmem (i : Fin 2) (p : Fin 2 → ℝ) (hp : p ∈ maxCell Q ℓ i) :
      maxCell Q ℓ i ∈ (maxSubdivision Q ℓ).filter (fun C ↦ affineDim C = 2) :=
    Finset.mem_filter.mpr ⟨(mem_maxSubdivision_iff hQ ℓ).mpr
      ⟨i, by rw [hdim_cell i, hQdim], isFace_self _, ⟨p, hp⟩⟩, hdim_cell i⟩
  have h10 : (![1, 0] : Fin 2 → ℝ) ∈ maxCell Q ℓ 0 :=
    ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, fun j ↦ by fin_cases j <;> simp [ℓ]⟩
  have h01 : (![0, 1] : Fin 2 → ℝ) ∈ maxCell Q ℓ 1 :=
    ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, fun j ↦ by fin_cases j <;> simp [ℓ]⟩
  have hne : maxCell Q ℓ 0 ≠ maxCell Q ℓ 1 := fun heq ↦ by
    rw [heq] at h10; have := h10.2 0; simp [ℓ] at this; linarith
  have hcard := Finset.card_le_card (s := {maxCell Q ℓ 0, maxCell Q ℓ 1})
    (t := (maxSubdivision Q ℓ).filter (fun C ↦ affineDim C = 2)) fun C hC ↦ by
      rcases Finset.mem_insert.mp hC with rfl | hC'
      · exact hmem 0 _ h10
      · rw [Finset.mem_singleton.mp hC']; exact hmem 1 _ h01
  rwa [Finset.card_pair hne] at hcard
/-- Negative witness on `Fin 2 → ℝ`: taking `𝒮 = 𝒯` to be the diagonal split of `[0, 1]²` fails
transversality because the shared diagonal `1`-cell meets itself with `1 + 2 ≠ 1 + 1`. -/
theorem exists_not_areTransverseSubdivisions_fin_two :
    ∃ (Q : Set (Fin 2 → ℝ)) (𝒮 𝒯 : Finset (Set (Fin 2 → ℝ))),
      IsPolytope Q ∧ IsPolyhedralSubdivision Q 𝒮 ∧ IsPolyhedralSubdivision Q 𝒯 ∧
        ¬ AreTransverseSubdivisions Q 𝒮 𝒯 := by
  classical
  obtain ⟨Q, 𝒴, hQ, h𝒴, h2⟩ := exists_isPolyhedralSubdivision_fin_two
  refine ⟨Q, 𝒴, 𝒴, hQ, h𝒴, h𝒴, fun htrans ↦ ?_⟩
  rw [subdivisionFaceCount_def] at h2
  have h1lt : 1 < (𝒴.filter fun C ↦ affineDim C = 2).card := by omega
  obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := Finset.one_lt_card.mp h1lt
  have hQdim : affineDim Q = 2 := by
    have hle1 : affineDim C₁ ≤ affineDim Q :=
      affineDim_mono (h𝒴.subset_of_mem (Finset.mem_filter.mp hC₁).1)
    rw [(Finset.mem_filter.mp hC₁).2] at hle1
    have hle2 : affineDim Q ≤ 2 := by
      simpa [affineDim_def] using Submodule.finrank_le (vectorSpan ℝ Q)
    omega
  let v₁ : {C : Set (Fin 2 → ℝ) // C ∈ 𝒴 ∧ affineDim C = 2} :=
    ⟨C₁, (Finset.mem_filter.mp hC₁).1, (Finset.mem_filter.mp hC₁).2⟩
  let v₂ : {C : Set (Fin 2 → ℝ) // C ∈ 𝒴 ∧ affineDim C = 2} :=
    ⟨C₂, (Finset.mem_filter.mp hC₂).1, (Finset.mem_filter.mp hC₂).2⟩
  have hQne : Q.Nonempty := (h𝒴.nonempty_of_mem v₁.property.1).mono (h𝒴.subset_of_mem v₁.property.1)
  have hconn := h𝒴.connected_subdivisionDualGraph hQ hQne
  rw [hQdim] at hconn
  obtain ⟨p⟩ := hconn.preconnected v₁ v₂
  have hv_ne : v₁ ≠ v₂ := fun h ↦ hne (congrArg Subtype.val h)
  have hstep : ∀ {a b : {C : Set (Fin 2 → ℝ) // C ∈ 𝒴 ∧ affineDim C = 2}},
      (subdivisionDualGraph 𝒴 2).Walk a b → a ≠ b → False := by
    intro a b pw hab
    cases pw with
    | nil => exact hab rfl
    | @cons _ w _ hadj _ =>
      obtain ⟨haw, hDne, hDdim⟩ := hadj
      set D := a.val ∩ w.val
      have hD𝒴 : D ∈ 𝒴 := h𝒴.inter_mem a.property.1 w.property.1 hDne
      have hDcar : faceCarrier Q D = Q :=
        h𝒴.faceCarrier_sharedFacet_eq_self hQ a.property.1 w.property.1 haw
          (a.property.2.trans hQdim.symm) (w.property.2.trans hQdim.symm) hDne
              (hDdim.trans hQdim.symm)
      obtain ⟨x, hxD⟩ := hDne.intrinsicInterior (h𝒴.isPolytope_of_mem hD𝒴).convex
      have hxQ : x ∈ intrinsicInterior ℝ Q := hDcar ▸
        intrinsicInterior_subset_intrinsicInterior_faceCarrier hQ (h𝒴.subset_of_mem hD𝒴) hxD
      have hD_res : D ∈ subdivisionRestrict 𝒴 Q := mem_subdivisionRestrict_iff.mpr
        ⟨⟨D, hD𝒴, inter_eq_left.mpr (h𝒴.subset_of_mem hD𝒴)⟩, hDne⟩
      have heq := htrans Q (isFace_self Q) hQne x hxQ D hD_res hxD D hD_res hxD
      have hD1 : affineDim D = 1 := by omega
      rw [inter_self, hD1, hQdim] at heq; omega
  exact hstep p hv_ne
/-- Negative witness on `Fin 2 → ℝ`: two overlapping segments `[(0,0), (2,0)]` and
`[(1,0), (3,0)]` fail the common-face intersection axiom. -/
theorem exists_not_isPolyhedralSubdivision_fin_two :
    ∃ (Q : Set (Fin 2 → ℝ)) (𝒴 : Finset (Set (Fin 2 → ℝ))), ¬ IsPolyhedralSubdivision Q 𝒴 := by
  classical
  let A : Set (Fin 2 → ℝ) := segment ℝ (0 : Fin 2 → ℝ) ![2, 0]
  let B : Set (Fin 2 → ℝ) := segment ℝ (![1, 0] : Fin 2 → ℝ) ![3, 0]
  refine ⟨A ∪ B, {A, B}, fun hsub ↦ ?_⟩
  have hface := hsub.isFace_inter_left (Finset.mem_insert_self A {B})
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
  have h0in : (0 : Fin 2 → ℝ) ∈ A ∩ B :=
    hface.mem_left_of_open_combo (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      ((show (1 - (1 / 2 : ℝ)) • (0 : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![2, 0] = ![1, 0] by
        ext i; fin_cases i <;> norm_num).symm ▸
        ⟨⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
          by ext i; fin_cases i <;> norm_num⟩, left_mem_segment ℝ _ _⟩)
  obtain ⟨a, b, ha, hb, hab, heq⟩ := h0in.2
  have h0c := congrFun heq 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Pi.zero_apply] at h0c
  nlinarith
end Witnesses
end Convex
