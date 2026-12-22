module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarComm
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Topology.Connected.Basic
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.ManifoldSimplex
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Analysis.Convex.Polyhedron.Face

/-!
# Face Order Complexes and Irredundant Polytope Face Geometry

This module provides the foundational order-complex and convex-polytope face-geometry machinery
supporting the Bruggesser--Mani combinatorial ball/sphere theorem and polytopal hyperplane slicing:

1. `PaperLib.faceOrderComplex`, `PaperLib.polytopeFaces`, and `PaperLib.polytopeProperFaces`.
2. Irredundant finite half-space presentations (`PaperLib.IrredundantPresentation`) for
   full-dimensional compact convex polyhedra, strict facet interior points, facet affine hulls,
   active-facet kernel intersections, the ridge incidence theorem (`card_activeFacets_ridge`: every
   ridge lies in exact count two facets), and the boundary ridge separation lemma
   (`exists_mixed_ridge_superset`).

## References

- H. Bruggesser and P. Mani, *Shellable decompositions of cells and spheres*, Math. Scand. 29
  (1971), 197--205.
- C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer, 1972.
* Karim Adiprasito, Zuzana Patáková, *A higher-dimensional version of Fáry's theorem*,
  arXiv:2404.12265 (2024) (CC BY 4.0). -/

open Finset Set Topology TauCeti PreAbstractSimplicialComplex

namespace PaperLib

/-! ### 1. Face Order Complexes and Polytope Face Collections -/

public section

/-- The order complex of a family `𝒞` of subsets of `E`, ordered by inclusion `⊆`: its simplices
are the nonempty finite chains `σ ⊆ 𝒞`. -/
@[expose] def faceOrderComplex {E : Type*} (𝒞 : Set (Set E)) :
    PreAbstractSimplicialComplex (Set E) where
  faces := {σ : Finset (Set E) | σ.Nonempty ∧ (↑σ : Set (Set E)) ⊆ 𝒞 ∧
    IsChain (· ⊆ ·) (↑σ : Set (Set E))}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨hσ.1, fun τ hτσ hτne ↦ ⟨hτne, ?_, ?_⟩⟩
    · exact Subset.trans (Finset.coe_subset.mpr hτσ) hσ.2.1
    · exact hσ.2.2.mono (Finset.coe_subset.mpr hτσ)

/-- Membership characterization for `faceOrderComplex`. -/
theorem mem_faceOrderComplex_iff {E : Type*} {𝒞 : Set (Set E)} {σ : Finset (Set E)} :
    σ ∈ faceOrderComplex 𝒞 ↔
      σ.Nonempty ∧ (↑σ : Set (Set E)) ⊆ 𝒞 ∧ IsChain (· ⊆ ·) (↑σ : Set (Set E)) :=
  Iff.rfl

/-- The collection of nonempty exposed faces of a subset `P` of a topological real vector space
`E`. -/
@[expose] def polytopeFaces {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) : Set (Set E) :=
  {F : Set E | IsExposed ℝ P F ∧ F.Nonempty}

/-- The collection of nonempty proper exposed faces of `P`. -/
@[expose] def polytopeProperFaces {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) : Set (Set E) :=
  {F : Set E | IsExposed ℝ P F ∧ F.Nonempty ∧ F ≠ P}

/-- Membership characterization for `polytopeFaces`. -/
theorem mem_polytopeFaces_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P F : Set E} :
    F ∈ polytopeFaces P ↔ IsExposed ℝ P F ∧ F.Nonempty :=
  Iff.rfl

/-- Membership characterization for `polytopeProperFaces`. -/
theorem mem_polytopeProperFaces_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P F : Set E} :
    F ∈ polytopeProperFaces P ↔ IsExposed ℝ P F ∧ F.Nonempty ∧ F ≠ P :=
  Iff.rfl

/-- `faceOrderComplex` is monotone in the family of subsets. -/
@[gcongr] theorem faceOrderComplex_mono {E : Type*} {𝒞₁ 𝒞₂ : Set (Set E)} (h : 𝒞₁ ⊆ 𝒞₂) :
    faceOrderComplex 𝒞₁ ≤ faceOrderComplex 𝒞₂ :=
  fun _ hσ ↦ ⟨hσ.1, hσ.2.1.trans h, hσ.2.2⟩

/-- A finite family of sets has a finite face order complex. -/
theorem finite_faces_faceOrderComplex {E : Type*} {𝒞 : Set (Set E)} (h𝒞 : 𝒞.Finite) :
    (faceOrderComplex 𝒞).faces.Finite := by
  classical
  refine (h𝒞.toFinset.powerset.finite_toSet).subset fun σ hσ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro F hF
  exact h𝒞.mem_toFinset.mpr (hσ.2.1 hF)

/-- `faceOrderComplex` distributes over intersections. -/
theorem faceOrderComplex_inter {E : Type*} (𝒞₁ 𝒞₂ : Set (Set E)) :
    faceOrderComplex (𝒞₁ ∩ 𝒞₂) = faceOrderComplex 𝒞₁ ⊓ faceOrderComplex 𝒞₂ := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_faceOrderComplex_iff, mem_inf, subset_inter_iff]
  tauto

/-- Every simplex of a face order complex has a maximum element under inclusion. -/
theorem exists_max_of_mem_faceOrderComplex {E : Type*} {𝒞 : Set (Set E)}
    {σ : Finset (Set E)} (hσ : σ ∈ faceOrderComplex 𝒞) :
    ∃ M ∈ σ, ∀ A ∈ σ, A ⊆ M := by
  classical
  obtain ⟨hne, -, hch⟩ := hσ
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, fun A hA ↦ by
      rw [Finset.mem_singleton.mp hA]⟩
  | cons a s has hsne ih =>
    have hch_s : IsChain (· ⊆ ·) (↑s : Set (Set E)) :=
      hch.mono (Finset.coe_subset.mpr (Finset.subset_cons has))
    obtain ⟨M, hMs, hMmax⟩ := ih hch_s
    have hMa : a ∈ (↑(Finset.cons a s has) : Set (Set E)) := by simp
    have hMm : M ∈ (↑(Finset.cons a s has) : Set (Set E)) := by simp [hMs]
    rcases hch.total hMa hMm with haM | hMa'
    · refine ⟨M, Finset.mem_cons_of_mem hMs, fun A hA ↦ ?_⟩
      rcases Finset.mem_cons.mp hA with rfl | hAs
      · exact haM
      · exact hMmax A hAs
    · refine ⟨a, Finset.mem_cons_self a s, fun A hA ↦ ?_⟩
      rcases Finset.mem_cons.mp hA with rfl | hAs
      · exact Subset.rfl
      · exact (hMmax A hAs).trans hMa'

/-- An order-embedding on sets commutes with `faceOrderComplex`. -/
theorem faceOrderComplex_image_eq_map {E F : Type*} [DecidableEq (Set F)]
    {φ : Set E → Set F} (hφ_inj : Function.Injective φ)
    (hφ_sub : ∀ A B : Set E, A ⊆ B ↔ φ A ⊆ φ B) (𝒞 : Set (Set E)) :
    faceOrderComplex (φ '' 𝒞) = (faceOrderComplex 𝒞).map φ := by
  classical
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_faceOrderComplex_iff, mem_map_iff]
  constructor
  · rintro ⟨hτne, hτsub, hτch⟩
    have hpre : ∀ y ∈ τ, ∃ x ∈ 𝒞, φ x = y := fun y hy ↦ hτsub hy
    choose inv hinvC hinv_eq using hpre
    let σ : Finset (Set E) := τ.attach.image fun y ↦ inv y.val y.property
    refine ⟨σ, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (Finset.attach_nonempty_iff.mpr hτne).image _
    · intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
      exact hinvC y.val y.property
    · intro x₁ hx₁ x₂ hx₂ hne
      obtain ⟨y₁, -, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨y₂, -, rfl⟩ := Finset.mem_image.mp hx₂
      have hyne : y₁.val ≠ y₂.val := fun heq ↦ hne (hφ_inj (by rw [hinv_eq, hinv_eq, heq]))
      rcases hτch y₁.property y₂.property hyne with h | h
      · exact Or.inl ((hφ_sub _ _).mpr (by rw [hinv_eq, hinv_eq]; exact h))
      · exact Or.inr ((hφ_sub _ _).mpr (by rw [hinv_eq, hinv_eq]; exact h))
    · ext y
      simp only [σ, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rwa [hinv_eq z hz]
      · intro hy
        exact ⟨inv y hy, ⟨y, hy, rfl⟩, hinv_eq y hy⟩
  · rintro ⟨σ, ⟨hσne, hσC, hσch⟩, rfl⟩
    refine ⟨hσne.image φ, ?_, ?_⟩
    · rw [Finset.coe_image]
      exact Set.image_mono hσC
    · intro y₁ hy₁ y₂ hy₂ hne
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy₂
      have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg φ h)
      rcases hσch hx₁ hx₂ hxne with h | h
      · exact Or.inl ((hφ_sub _ _).mp h)
      · exact Or.inr ((hφ_sub _ _).mp h)

/-- Any nonempty set `P` belongs to `polytopeFaces P`. -/
theorem polytopeFaces_self_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hPne : P.Nonempty) : P ∈ polytopeFaces P :=
  ⟨fun _ ↦ ⟨0, by simp⟩, hPne⟩

/-- The face order complex of `polytopeFaces P` is the cone from `P` over the face order complex
of `polytopeProperFaces P`. -/
theorem faceOrderComplex_polytopeFaces_eq_disjJoin_point {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq (Set E)]
    {P : Set E} (hPne : P.Nonempty) :
    faceOrderComplex (polytopeFaces P) =
      disjJoin (point P) (faceOrderComplex (polytopeProperFaces P)) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_faceOrderComplex_iff, mem_disjJoin_iff]
  constructor
  · rintro ⟨hσne, hσsub, hσch⟩
    by_cases hP : P ∈ σ
    · by_cases hEq : σ = {P}
      · exact Or.inl (hEq ▸ mem_point.mpr rfl)
      · refine Or.inr (Or.inr ⟨{P}, mem_point.mpr rfl, σ.erase P, ?_, ?_⟩)
        · have herase_ne : (σ.erase P).Nonempty := by
            by_contra h
            rw [Finset.not_nonempty_iff_eq_empty] at h
            apply hEq
            rw [← Finset.insert_erase hP, h]
            rfl
          refine ⟨herase_ne, fun F hF ↦ ?_,
            hσch.mono (Finset.coe_subset.mpr (Finset.erase_subset P σ))⟩
          obtain ⟨hFP, hFσ⟩ := Finset.mem_erase.mp hF
          obtain ⟨hFexp, hFne⟩ := hσsub hFσ
          exact ⟨hFexp, hFne, hFP⟩
        · rw [Finset.singleton_union, Finset.insert_erase hP]
    · refine Or.inr (Or.inl ⟨hσne, fun F hF ↦ ?_, hσch⟩)
      obtain ⟨hFexp, hFne⟩ := hσsub hF
      exact ⟨hFexp, hFne, fun hFP ↦ hP (hFP ▸ hF)⟩
  · rintro (h | h | ⟨σ₁, h₁, σ₂, h₂, rfl⟩)
    · rw [mem_point.mp h]
      refine ⟨Finset.singleton_nonempty P, by simp [polytopeFaces_self_mem hPne], ?_⟩
      simp
    · exact ⟨h.1, fun F hF ↦ ⟨(h.2.1 hF).1, (h.2.1 hF).2.1⟩, h.2.2⟩
    · rw [mem_point.mp h₁, Finset.singleton_union]
      refine ⟨Finset.insert_nonempty P σ₂, ?_, ?_⟩
      · intro F hF
        rcases Finset.mem_insert.mp hF with rfl | hF₂
        · exact polytopeFaces_self_mem hPne
        · exact ⟨(h₂.2.1 hF₂).1, (h₂.2.1 hF₂).2.1⟩
      · intro A hA B hB hne
        rcases Finset.mem_insert.mp hA with rfl | hA₂
        · rcases Finset.mem_insert.mp hB with rfl | hB₂
          · exact (hne rfl).elim
          · exact Or.inr (h₂.2.1 hB₂).1.subset
        · rcases Finset.mem_insert.mp hB with rfl | hB₂
          · exact Or.inl (h₂.2.1 hA₂).1.subset
          · exact h₂.2.2 hA₂ hB₂ hne

/-- Exposed faces are preserved and reflected by translating a linear subspace `W ⊆ E`. -/
theorem isExposed_image_subspace_translate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ E) (x₀ : E) {P G : Set W} :
    IsExposed ℝ ((fun w : W ↦ (w : E) + x₀) '' P) ((fun w : W ↦ (w : E) + x₀) '' G) ↔
      IsExposed ℝ P G := by
  let ι : W → E := fun w ↦ (w : E) + x₀
  have hι_inj : Function.Injective ι := fun a b h ↦
    Subtype.ext (add_right_cancel h)
  constructor
  · intro h hGne
    obtain ⟨l, hl⟩ := h (hGne.image ι)
    refine ⟨l.comp W.subtypeL, ?_⟩
    ext w
    simp only [Set.mem_ofPred_eq, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    constructor
    · intro hwG
      have hw' : ι w ∈ {x ∈ ι '' P | ∀ y ∈ ι '' P, l y ≤ l x} := hl ▸ ⟨w, hwG, rfl⟩
      refine ⟨hι_inj.mem_set_image.mp hw'.1, fun u hu ↦ ?_⟩
      have hle := hw'.2 (ι u) ⟨u, hu, rfl⟩
      simp only [ι, map_add] at hle
      linarith
    · rintro ⟨hwP, hmax⟩
      have hw' : ι w ∈ {x ∈ ι '' P | ∀ y ∈ ι '' P, l y ≤ l x} := by
        refine ⟨⟨w, hwP, rfl⟩, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        have hle := hmax u hu
        simp only [ι, map_add]
        linarith
      exact hι_inj.mem_set_image.mp (hl.symm ▸ hw')
  · intro h hGne
    obtain ⟨l, hl⟩ := h (by rwa [Set.image_nonempty] at hGne)
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
    let proj : E →ₗ[ℝ] W := W.projectionOnto W' hcompl
    have hproj : ∀ w : W, proj (w : E) = w := Submodule.projectionOnto_apply_left hcompl
    let lE : StrongDual ℝ E := (l.toLinearMap.comp proj).toContinuousLinearMap
    refine ⟨lE, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hwG, rfl⟩
      rw [hl] at hwG
      refine ⟨⟨w, hwG.1, rfl⟩, ?_⟩
      rintro _ ⟨u, huP, rfl⟩
      have hle := hwG.2 u huP
      have hval : ∀ z : W, lE (ι z) = l z + lE x₀ := fun z ↦ by
        simp only [ι, lE, map_add, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
          hproj, ContinuousLinearMap.coe_coe]
      rw [hval u, hval w]
      linarith
    · rintro ⟨⟨w, hwP, rfl⟩, hmax⟩
      refine ⟨w, ?_, rfl⟩
      rw [hl]
      refine ⟨hwP, fun u huP ↦ ?_⟩
      have hle := hmax (ι u) ⟨u, huP, rfl⟩
      have hval : ∀ z : W, lE (ι z) = l z + lE x₀ := fun z ↦ by
        simp only [ι, lE, map_add, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
          hproj, ContinuousLinearMap.coe_coe]
      rw [hval u, hval w] at hle
      linarith

/-- A proper nonempty exposed face of a convex polyhedron has strictly smaller affine dimension. -/
theorem finrank_direction_lt_of_isExposed_ssubset {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} (hP : IsConvexPolyhedron P) (hF : IsExposed ℝ P F)
    (hFne : F.Nonempty) (hFneP : F ≠ P) :
    Module.finrank ℝ (affineSpan ℝ F).direction <
      Module.finrank ℝ (affineSpan ℝ P).direction := by
  obtain ⟨m, g, rfl⟩ := isConvexPolyhedron_iff.mp hP
  obtain ⟨I, hIF⟩ := hF.eq_setOf_active g hFne
  have hex : ∃ j ∈ I, ∃ p ∈ {x | ∀ i, g i x ≤ 0}, g j p ≠ 0 := by
    by_contra h
    push Not at h
    apply hFneP
    rw [hIF]
    ext x
    simp only [mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun hx j hj ↦ h j hj x hx
  obtain ⟨j, hjI, p, hpP, hgp⟩ := hex
  have hsub : F ⊆ {x | ∀ i, g i x ≤ 0} ∩ {x | (g j).toAffineMap x = 0} := by
    rw [hIF]
    intro x ⟨hxP, hxI⟩
    exact ⟨hxP, hxI j hjI⟩
  have hle : Module.finrank ℝ (affineSpan ℝ F).direction ≤
      Module.finrank ℝ
        (affineSpan ℝ ({x | ∀ i, g i x ≤ 0} ∩ {x | (g j).toAffineMap x = 0})).direction :=
    Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ hsub))
  have hlt := (g j).toAffineMap.finrank_direction_inter_zero_lt
    (hFne.mono hsub) ⟨p, hpP, hgp⟩
  exact lt_of_le_of_lt hle hlt

/-- An exposed face `G` of `P` contained in `F ⊆ P` is also exposed in `F`. -/
theorem isExposed_of_subset_of_isExposed {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P F G : Set E} (hG : IsExposed ℝ P G) (hGF : G ⊆ F) (hFP : F ⊆ P) :
    IsExposed ℝ F G := by
  intro hGne
  obtain ⟨l, hl⟩ := hG hGne
  refine ⟨l, ?_⟩
  ext x
  constructor
  · intro hxG
    have hx' : x ∈ {y ∈ P | ∀ z ∈ P, l z ≤ l y} := hl ▸ hxG
    exact ⟨hGF hxG, fun z hz ↦ hx'.2 z (hFP hz)⟩
  · rintro ⟨hxF, hmax⟩
    have hx' : x ∈ {y ∈ P | ∀ z ∈ P, l z ≤ l y} := by
      obtain ⟨x₀, hx₀G⟩ := hGne
      have hx₀' : x₀ ∈ {y ∈ P | ∀ z ∈ P, l z ≤ l y} := hl ▸ hx₀G
      refine ⟨hFP hxF, fun z hz ↦ ?_⟩
      exact (hx₀'.2 z hz).trans (hmax x₀ (hGF hx₀G))
    exact hl.symm ▸ hx'

/-- Faces of a face `F` of a convex polyhedron `P` are precisely the faces of `P` contained in
`F`. -/
theorem mem_polytopeFaces_of_mem_polytopeFaces_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P F G : Set E} (hP : IsConvexPolyhedron P) (hF : F ∈ polytopeFaces P) :
    G ∈ polytopeFaces F ↔ G ∈ polytopeFaces P ∧ G ⊆ F := by
  constructor
  · rintro ⟨hG, hGne⟩
    exact ⟨⟨hF.1.trans_of_isConvexPolyhedron hG hP, hGne⟩, hG.subset⟩
  · rintro ⟨⟨hG, hGne⟩, hGF⟩
    exact ⟨isExposed_of_subset_of_isExposed hG hGF hF.1.subset, hGne⟩

/-- An irredundant finite halfspace presentation of a full-dimensional convex polyhedron
`P ⊆ E`. -/
structure IrredundantPresentation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) where
  /-- The finite index type of facets. -/
  ι : Type
  /-- Finiteness of the facet index type. -/
  fintype : Fintype ι
  /-- Decidable equality on facet indices. -/
  decEq : DecidableEq ι
  /-- The defining continuous affine functionals `g i ≤ 0`. -/
  g : ι → (E →ᴬ[ℝ] ℝ)
  /-- `P` equals the intersection of the closed halfspaces `{x | g i x ≤ 0}`. -/
  eq_poly : P = {x : E | ∀ i, g i x ≤ 0}
  /-- A witness point in the interior of `P`. -/
  interiorPt : E
  /-- Every defining functional is strictly negative at `interiorPt`. -/
  interior_strict : ∀ i, g i interiorPt < 0
  /-- No single inequality is implied by the others. -/
  irredundant : ∀ i, ∃ y : E, (∀ j, j ≠ i → g j y ≤ 0) ∧ 0 < g i y

attribute [instance] IrredundantPresentation.fintype IrredundantPresentation.decEq

/-- From any finite defining family of inequalities for a full-dimensional polyhedron `P`, one can
extract an irredundant subfamily with a strictly interior point. -/
theorem exists_irredundant_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type} (g₀ : α → (E →ᴬ[ℝ] ℝ)) (S₀ : Finset α) {P : Set E}
    (hPeq : P = {x : E | ∀ i ∈ S₀, g₀ i x ≤ 0}) (hPint : (interior P).Nonempty) :
    ∃ T : Finset α, T ⊆ S₀ ∧ P = {x : E | ∀ i ∈ T, g₀ i x ≤ 0} ∧
      (∃ p₀ ∈ P, ∀ i ∈ T, g₀ i p₀ < 0) ∧
      ∀ i ∈ T, ∃ y : E, (∀ j ∈ T, j ≠ i → g₀ j y ≤ 0) ∧ 0 < g₀ i y := by
  classical
  obtain ⟨p₀, hp₀⟩ := hPint
  have hex_min : ∀ n : ℕ, ∀ S : Finset α, S.card ≤ n → S ⊆ S₀ →
      P = {x | ∀ i ∈ S, g₀ i x ≤ 0} →
      ∃ T : Finset α, T ⊆ S₀ ∧ P = {x | ∀ i ∈ T, g₀ i x ≤ 0} ∧
        ∀ i ∈ T, ∃ y : E, (∀ j ∈ T, j ≠ i → g₀ j y ≤ 0) ∧ 0 < g₀ i y := by
    intro n
    induction n with
    | zero =>
      intro S hSc hSS₀ hSP
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hSc)
      exact ⟨∅, hS0 ▸ hSS₀, hS0 ▸ hSP, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
    | succ n ih =>
      intro S hSc hSS₀ hSP
      by_cases hred : ∃ i ∈ S, ∀ y : E, (∀ j ∈ S, j ≠ i → g₀ j y ≤ 0) → g₀ i y ≤ 0
      · obtain ⟨i, hiS, hiredund⟩ := hred
        have hS' : P = {x | ∀ j ∈ S.erase i, g₀ j x ≤ 0} := by
          rw [hSP]
          ext x
          simp only [mem_ofPred_eq, Finset.mem_erase]
          constructor
          · exact fun h j ⟨_, hj⟩ ↦ h j hj
          · intro h j hj
            by_cases hji : j = i
            · subst hji; exact hiredund x fun k hk hki ↦ h k ⟨hki, hk⟩
            · exact h j ⟨hji, hj⟩
        have hcard' : (S.erase i).card ≤ n := by
          have := Finset.card_erase_lt_of_mem hiS
          omega
        exact ih (S.erase i) hcard' ((Finset.erase_subset i S).trans hSS₀) hS'
      · push Not at hred
        exact ⟨S, hSS₀, hSP, hred⟩
  obtain ⟨T, hTS₀, hTP, hTirred⟩ := hex_min S₀.card S₀ le_rfl Finset.Subset.rfl hPeq
  have hp₀_strict : ∀ i ∈ T, g₀ i p₀ < 0 := by
    intro i hiT
    have hp₀P : p₀ ∈ P := interior_subset hp₀
    have hle : g₀ i p₀ ≤ 0 := by rw [hTP] at hp₀P; exact hp₀P i hiT
    refine lt_of_le_of_ne hle fun h0 ↦ ?_
    obtain ⟨y, -, hgy⟩ := hTirred i hiT
    have hU : P ∈ 𝓝 p₀ := mem_interior_iff_mem_nhds.mp hp₀
    have hcont : Continuous (fun t : ℝ ↦ t • (y - p₀) + p₀) := by fun_prop
    have hpre : (fun t : ℝ ↦ t • (y - p₀) + p₀) ⁻¹' P ∈ 𝓝 (0 : ℝ) := by
      have h0eq : (0 : ℝ) • (y - p₀) + p₀ = p₀ := by simp
      exact hcont.continuousAt.preimage_mem_nhds (h0eq.symm ▸ hU)
    obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hpre
    have hmem : (ε / 2) • (y - p₀) + p₀ ∈ P := by
      apply hεsub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hεpos)]
      exact half_lt_self hεpos
    have hle' : g₀ i ((ε / 2) • (y - p₀) + p₀) ≤ 0 := by
      rw [hTP] at hmem; exact hmem i hiT
    have h1 := (g₀ i).map_vadd p₀ ((ε / 2) • (y - p₀))
    rw [vadd_eq_add, vadd_eq_add, map_smul, smul_eq_mul] at h1
    have h2 := (g₀ i).contLinear_apply_vsub y p₀
    rw [vsub_eq_sub, vsub_eq_sub, h0, sub_zero] at h2
    rw [h1, h2, h0, add_zero] at hle'
    have hpos : 0 < (ε / 2) * g₀ i y := mul_pos (half_pos hεpos) hgy
    linarith
  exact ⟨T, hTS₀, hTP, ⟨p₀, interior_subset hp₀, hp₀_strict⟩, hTirred⟩

/-- Every full-dimensional convex polyhedron admits an irredundant presentation. -/
theorem exists_irredundantPresentation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hPpoly : IsConvexPolyhedron P) (hPint : (interior P).Nonempty) :
    Nonempty (IrredundantPresentation P) := by
  obtain ⟨m, g₀, hPeq⟩ := isConvexPolyhedron_iff.mp hPpoly
  obtain ⟨T, -, hTP, ⟨p₀, -, hp₀s⟩, hTirred⟩ := exists_irredundant_subset g₀ Finset.univ
    (by rw [hPeq]; ext x; simp) hPint
  exact ⟨{
    ι := {i : Fin m // i ∈ T}
    fintype := inferInstance
    decEq := inferInstance
    g := fun i ↦ g₀ i.val
    eq_poly := by rw [hTP]; ext x; simp
    interiorPt := p₀
    interior_strict := fun i ↦ hp₀s i.val i.property
    irredundant := fun i ↦ by
      obtain ⟨y, hy1, hy2⟩ := hTirred i.val i.property
      exact ⟨y, fun j hj ↦ hy1 j.val j.property (fun h ↦ hj (Subtype.ext h)), hy2⟩
  }⟩

namespace IrredundantPresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Set E} (π : IrredundantPresentation P)

/-- The `i`-th facet of `P` in the irredundant presentation `π`. -/
@[expose] def facet (i : π.ι) : Set E := {x ∈ P | π.g i x = 0}

/-- Membership in the `i`-th facet of `π`. -/
@[simp] theorem mem_facet {i : π.ι} {x : E} : x ∈ π.facet i ↔ x ∈ P ∧ π.g i x = 0 := Iff.rfl

/-- Membership in `P` via the inequalities of `π`. -/
theorem mem_P_iff {x : E} : x ∈ P ↔ ∀ i, π.g i x ≤ 0 :=
  Set.ext_iff.mp π.eq_poly x

/-- Any set admitting an irredundant presentation is a convex polyhedron. -/
theorem isConvexPolyhedron (π : IrredundantPresentation P) : IsConvexPolyhedron P := by
  have h := isConvexPolyhedron_setOf_forall π.g
  convert h using 1
  exact π.eq_poly

/-- Every facet contains a point where all other defining functionals are strictly negative. -/
theorem exists_strict_facet_pt (i : π.ι) :
    ∃ z ∈ π.facet i, ∀ j, j ≠ i → π.g j z < 0 := by
  obtain ⟨y, hy_le, hy_pos⟩ := π.irredundant i
  let p := π.interiorPt
  have hp : ∀ j, π.g j p < 0 := π.interior_strict
  have hden : 0 < π.g i y - π.g i p := by linarith [hp i]
  let t : ℝ := -π.g i p / (π.g i y - π.g i p)
  have ht0 : 0 < t := div_pos (by linarith [hp i]) hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
  let z : E := AffineMap.lineMap p y t
  have hgz : ∀ j, π.g j z = (1 - t) * π.g j p + t * π.g j y := fun j ↦ by
    have := (π.g j).toAffineMap.apply_lineMap p y t
    simpa [z, AffineMap.lineMap_apply_module] using this
  have hgi : π.g i z = 0 := by
    rw [hgz i]
    have hmul : t * (π.g i y - π.g i p) = -π.g i p := div_mul_cancel₀ _ hden.ne'
    linarith
  have hgj : ∀ j, j ≠ i → π.g j z < 0 := fun j hji ↦ by
    rw [hgz j]
    have h1 : (1 - t) * π.g j p < 0 := mul_neg_of_pos_of_neg (by linarith) (hp j)
    have h2 : t * π.g j y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le (hy_le j hji)
    linarith
  refine ⟨z, ⟨π.mem_P_iff.mpr fun j ↦ ?_, hgi⟩, hgj⟩
  by_cases hji : j = i
  · subst hji; exact hgi.le
  · exact (hgj j hji).le

/-- Every facet of `π` is a nonempty proper exposed face of `P`. -/
theorem facet_mem_polytopeProperFaces (i : π.ι) : π.facet i ∈ polytopeProperFaces P := by
  obtain ⟨z, hz, -⟩ := π.exists_strict_facet_pt i
  refine ⟨?_, ⟨z, hz⟩, ?_⟩
  · have h := isExposed_setOf_active π.g {i}
    have heq : {x | (∀ j, π.g j x ≤ 0) ∧ ∀ j ∈ ({i} : Finset π.ι), π.g j x = 0} = π.facet i := by
      ext x; simp [facet, π.mem_P_iff]
    rw [heq] at h
    convert h using 1
    exact π.eq_poly
  · intro hEq
    have hpP : π.interiorPt ∈ P := π.mem_P_iff.mpr fun j ↦ (π.interior_strict j).le
    have hpF : π.interiorPt ∈ π.facet i := hEq.symm ▸ hpP
    exact (π.interior_strict i).ne hpF.2

/-- Distinct indices in an irredundant presentation give distinct facets. -/
theorem facet_injective : Function.Injective π.facet := by
  intro i j hEq
  by_contra hne
  obtain ⟨z, hz, hstrict⟩ := π.exists_strict_facet_pt i
  rw [hEq] at hz
  exact (hstrict j (Ne.symm hne)).ne hz.2

/-- Each facet of `π` is itself a convex polyhedron. -/
theorem facet_isConvexPolyhedron (i : π.ι) : IsConvexPolyhedron (π.facet i) := by
  have h := isConvexPolyhedron_setOf_active π.g {i}
  convert h using 1
  ext x; simp [facet, π.mem_P_iff]

/-- Each facet of a compact polyhedron is compact. -/
theorem facet_isCompact (hPcpt : IsCompact P) (i : π.ι) : IsCompact (π.facet i) :=
  hPcpt.of_isClosed_subset (π.facet_isConvexPolyhedron i).isClosed (fun _ h ↦ h.1)

/-- Every proper nonempty exposed face of `P` is contained in some facet of `π`. -/
theorem exists_facet_superset_of_proper {G : Set E} (hG : G ∈ polytopeProperFaces P) :
    ∃ i : π.ι, G ⊆ π.facet i := by
  obtain ⟨hGexp, hGne, hGneP⟩ := hG
  have hGexp' : IsExposed ℝ {x | ∀ j, π.g j x ≤ 0} G := π.eq_poly ▸ hGexp
  obtain ⟨I, hIG⟩ := hGexp'.eq_setOf_active π.g hGne
  have hIne : I.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hGneP
    rw [hIG, h]
    ext x
    simp [π.mem_P_iff]
  obtain ⟨i, hiI⟩ := hIne
  refine ⟨i, fun x hx ↦ ?_⟩
  rw [hIG] at hx
  exact ⟨π.mem_P_iff.mpr hx.1, hx.2 i hiI⟩

/-- The affine hull of the `i`-th facet is the hyperplane `{x | π.g i x = 0}`. -/
theorem affineSpan_facet_eq_zeroLocus (i : π.ι) :
    (affineSpan ℝ (π.facet i) : Set E) = {x : E | π.g i x = 0} := by
  obtain ⟨z, hz, hstrict⟩ := π.exists_strict_facet_pt i
  have hsub : (affineSpan ℝ (π.facet i) : Set E) ⊆ {x : E | π.g i x = 0} := by
    intro x hx
    exact AffineMap.eqOn_affineSpan (s := π.facet i) (f := (π.g i).toAffineMap) (g := 0)
      (fun y hy ↦ hy.2) hx
  refine Subset.antisymm hsub fun x hx ↦ ?_
  have hU : IsOpen {y : E | ∀ j : π.ι, j ≠ i → π.g j y < 0} := by
    have heq : {y : E | ∀ j : π.ι, j ≠ i → π.g j y < 0} =
        ⋂ j : {j : π.ι // j ≠ i}, {y : E | π.g j.val y < 0} := by ext y; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (π.g j.val).continuous continuous_const
  have hzU : z ∈ {y : E | ∀ j : π.ι, j ≠ i → π.g j y < 0} := hstrict
  have hcont : Continuous (fun t : ℝ ↦ AffineMap.lineMap z x t) := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hpre : (fun t : ℝ ↦ AffineMap.lineMap z x t) ⁻¹'
      {y : E | ∀ j : π.ι, j ≠ i → π.g j y < 0} ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hzU)
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hpre
  let t : ℝ := ε / 2
  have htpos : 0 < t := half_pos hεpos
  have hyt : AffineMap.lineMap z x t ∈ π.facet i := by
    have hlt := hεsub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos]
      exact half_lt_self hεpos)
    have hgi : π.g i (AffineMap.lineMap z x t) = 0 := by
      have h1 := (π.g i).toAffineMap.apply_lineMap z x t
      change π.g i (AffineMap.lineMap z x t) = AffineMap.lineMap (π.g i z) (π.g i x) t at h1
      have hgx : π.g i x = 0 := hx
      rw [h1, hz.2, hgx, AffineMap.lineMap_apply_module]
      ring
    refine ⟨π.mem_P_iff.mpr fun j ↦ ?_, hgi⟩
    by_cases hji : j = i
    · subst hji; exact hgi.le
    · exact (hlt j hji).le
  have hspan_z : z ∈ affineSpan ℝ (π.facet i) := subset_affineSpan ℝ _ hz
  have hspan_y : AffineMap.lineMap z x t ∈ affineSpan ℝ (π.facet i) :=
    subset_affineSpan ℝ _ hyt
  have hvsub_mem : AffineMap.lineMap z x t -ᵥ z ∈ (affineSpan ℝ (π.facet i)).direction :=
    AffineSubspace.vsub_mem_direction hspan_y hspan_z
  have hsmul_mem : t⁻¹ • (AffineMap.lineMap z x t -ᵥ z) ∈ (affineSpan ℝ (π.facet i)).direction :=
    Submodule.smul_mem _ t⁻¹ hvsub_mem
  have hv_eq : t⁻¹ • (AffineMap.lineMap z x t -ᵥ z) +ᵥ z = x := by
    rw [AffineMap.lineMap_vsub_left, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul, vsub_vadd]
  rw [← hv_eq]
  exact AffineSubspace.vadd_mem_of_mem_direction hsmul_mem hspan_z

/-- Every facet of a full-dimensional polyhedron has codimension 1. -/
theorem finrank_direction_facet [FiniteDimensional ℝ E] (i : π.ι) :
    Module.finrank ℝ (affineSpan ℝ (π.facet i)).direction + 1 = Module.finrank ℝ E := by
  obtain ⟨z, hz, -⟩ := π.exists_strict_facet_pt i
  have hker : (affineSpan ℝ (π.facet i)).direction = LinearMap.ker (π.g i).linear := by
    ext v
    rw [AffineSubspace.mem_direction_iff_eq_vsub ⟨z, subset_affineSpan ℝ _ hz⟩]
    simp only [LinearMap.mem_ker]
    constructor
    · rintro ⟨a, ha, b, hb, hv⟩
      have ha0 : π.g i a = 0 := (Set.ext_iff.mp (π.affineSpan_facet_eq_zeroLocus i) a).mp ha
      have hb0 : π.g i b = 0 := (Set.ext_iff.mp (π.affineSpan_facet_eq_zeroLocus i) b).mp hb
      rw [hv]
      have hlin : (π.g i).linear (a -ᵥ b) = π.g i a -ᵥ π.g i b :=
        (π.g i).toAffineMap.linear_apply_vsub a b
      rw [hlin, ha0, hb0, vsub_self]
    · intro hv
      refine ⟨v +ᵥ z, ?_, z, subset_affineSpan ℝ _ hz, (vadd_vsub v z).symm⟩
      change v +ᵥ z ∈ (affineSpan ℝ (π.facet i) : Set E)
      rw [π.affineSpan_facet_eq_zeroLocus i]
      change π.g i (v +ᵥ z) = 0
      rw [(π.g i).map_vadd]
      have hcv : (π.g i).contLinear v = 0 := hv
      rw [hcv, hz.2, vadd_eq_add, zero_add]
  have hsurj : Function.Surjective (π.g i).linear := by
    have hne : (π.g i).linear ≠ 0 := by
      intro h0
      have hconst : π.g i π.interiorPt = π.g i z := by
        have hlin : (π.g i).linear (π.interiorPt -ᵥ z) = π.g i π.interiorPt -ᵥ π.g i z :=
          (π.g i).toAffineMap.linear_apply_vsub π.interiorPt z
        rw [h0, LinearMap.zero_apply, vsub_eq_sub] at hlin
        linarith
      linarith [π.interior_strict i, hz.2]
    obtain ⟨v, hv⟩ : ∃ v, (π.g i).linear v ≠ 0 := by
      by_contra h; push Not at h; exact hne (LinearMap.ext h)
    intro r
    exact ⟨(r / (π.g i).linear v) • v, by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (π.g i).linear
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, ← hker] at hrn
  omega

/-- Active facet index set of a face `G` of `P`. -/
noncomputable def activeFacets (G : Set E) : Finset π.ι :=
  (Set.toFinite {i : π.ι | G ⊆ π.facet i}).toFinset

/-- Membership characterization for `activeFacets`. -/
theorem mem_activeFacets_iff {G : Set E} {i : π.ι} :
    i ∈ π.activeFacets G ↔ G ⊆ π.facet i := by
  simp [activeFacets]

/-- At any intrinsic-interior point of a face `G`, a defining functional vanishes iff that facet
contains `G`. -/
theorem active_eq_of_mem_intrinsicInterior {G : Set E} (hG : G ∈ polytopeFaces P)
    {x : E} (hx : x ∈ intrinsicInterior ℝ G) (i : π.ι) :
    π.g i x = 0 ↔ i ∈ π.activeFacets G := by
  rw [mem_activeFacets_iff]
  constructor
  · intro hgx y hyG
    have hle : ∀ z ∈ G, π.g i z ≤ 0 := fun z hz ↦ (π.mem_P_iff.mp (hG.1.subset hz)) i
    have hzero := eq_zero_of_nonneg_of_mem_intrinsicInterior (g := -(π.g i).toAffineMap)
      (fun z hz ↦ by simpa using hle z hz) hx (by simp [hgx]) hyG
    exact ⟨hG.1.subset hyG, by simpa using hzero⟩
  · intro hGF
    exact (hGF (intrinsicInterior_subset hx)).2

/-- Every nonempty face `G` of `P` is cut out by its active facets. -/
theorem face_eq_setOf_activeFacets {G : Set E} (hG : G ∈ polytopeFaces P) :
    G = {x ∈ P | ∀ i ∈ π.activeFacets G, π.g i x = 0} := by
  obtain ⟨hGexp, hGne⟩ := hG
  have hGexp' : IsExposed ℝ {x | ∀ i, π.g i x ≤ 0} G := π.eq_poly ▸ hGexp
  obtain ⟨I, hIG⟩ := hGexp'.eq_setOf_active π.g hGne
  refine Subset.antisymm (fun x hxG ↦ ⟨hGexp.subset hxG, fun i hi ↦
    ((π.mem_activeFacets_iff).mp hi hxG).2⟩) fun x ⟨hxP, hxact⟩ ↦ ?_
  rw [hIG]
  refine ⟨π.mem_P_iff.mp hxP, fun i hiI ↦ hxact i ?_⟩
  rw [π.mem_activeFacets_iff]
  intro y hyG
  rw [hIG] at hyG
  exact ⟨π.mem_P_iff.mpr hyG.1, hyG.2 i hiI⟩

/-- The direction space of the affine hull of a face `G` is the intersection of the kernels of its
active facet functionals. -/
theorem direction_affineSpan_face_eq_iInter_ker [FiniteDimensional ℝ E] {G : Set E}
    (hG : G ∈ polytopeFaces P) :
    (affineSpan ℝ G).direction = ⨅ i ∈ π.activeFacets G, LinearMap.ker (π.g i).linear := by
  have hGconv : Convex ℝ G := hG.1.convex π.isConvexPolyhedron.convex
  obtain ⟨x, hx⟩ := (_root_.intrinsicInterior_nonempty hGconv).mpr hG.2
  have hxG : x ∈ G := intrinsicInterior_subset hx
  ext v
  rw [AffineSubspace.mem_direction_iff_eq_vsub ⟨x, subset_affineSpan ℝ _ hxG⟩]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · rintro ⟨a, ha, b, hb, hv⟩ i hi
    have hGi : ∀ y ∈ G, π.g i y = 0 := fun y hy ↦ ((π.mem_activeFacets_iff).mp hi hy).2
    have ha0 : π.g i a = 0 :=
      AffineMap.eqOn_affineSpan (s := G) (f := (π.g i).toAffineMap) (g := 0) hGi ha
    have hb0 : π.g i b = 0 :=
      AffineMap.eqOn_affineSpan (s := G) (f := (π.g i).toAffineMap) (g := 0) hGi hb
    rw [hv]
    have hlin : (π.g i).linear (a -ᵥ b) = π.g i a -ᵥ π.g i b :=
      (π.g i).toAffineMap.linear_apply_vsub a b
    rw [hlin, ha0, hb0, vsub_self]
  · intro hv
    have hnot : ∀ j, j ∉ π.activeFacets G → π.g j x < 0 := fun j hj ↦
      lt_of_le_of_ne ((π.mem_P_iff.mp (hG.1.subset hxG)) j)
        (fun h0 ↦ hj ((π.active_eq_of_mem_intrinsicInterior hG hx j).mp h0))
    have hU : IsOpen {y : E | ∀ j : π.ι, j ∉ π.activeFacets G → π.g j y < 0} := by
      have heq : {y : E | ∀ j : π.ι, j ∉ π.activeFacets G → π.g j y < 0} =
          ⋂ j : {j : π.ι // j ∉ π.activeFacets G}, {y : E | π.g j.val y < 0} := by ext y; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (π.g j.val).continuous continuous_const
    have hcont : Continuous (fun t : ℝ ↦ t • v +ᵥ x) := by
      simp only [vadd_eq_add]
      fun_prop
    have hpre : (fun t : ℝ ↦ t • v +ᵥ x) ⁻¹'
        {y : E | ∀ j : π.ι, j ∉ π.activeFacets G → π.g j y < 0} ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa [vadd_eq_add] using hU.mem_nhds hnot)
    obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hpre
    let t : ℝ := ε / 2
    have htpos : 0 < t := half_pos hεpos
    have hyt : t • v +ᵥ x ∈ G := by
      rw [π.face_eq_setOf_activeFacets hG]
      have hlt := hεsub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos]
        exact half_lt_self hεpos)
      have hact : ∀ i ∈ π.activeFacets G, π.g i (t • v +ᵥ x) = 0 := fun i hi ↦ by
        rw [(π.g i).map_vadd, map_smul]
        have hcv : (π.g i).contLinear v = 0 := hv i hi
        rw [hcv, smul_zero, (π.active_eq_of_mem_intrinsicInterior hG hx i).mpr hi,
          vadd_eq_add, zero_add]
      refine ⟨π.mem_P_iff.mpr fun j ↦ ?_, hact⟩
      by_cases hj : j ∈ π.activeFacets G
      · exact (hact j hj).le
      · exact (hlt j hj).le
    have hv_mem : t • v ∈ (affineSpan ℝ G).direction := by
      have := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hyt)
        (subset_affineSpan ℝ _ hxG)
      rwa [vadd_vsub] at this
    have hv_dir : v ∈ (affineSpan ℝ G).direction := by
      have := Submodule.smul_mem _ t⁻¹ hv_mem
      rwa [smul_smul, inv_mul_cancel₀ htpos.ne', one_smul] at this
    exact (AffineSubspace.mem_direction_iff_eq_vsub ⟨x, subset_affineSpan ℝ _ hxG⟩ v).mp hv_dir

/-- Every ridge (`finrank = finrank E - 2`) of `P` lies in exactly two facets of `P`. -/
theorem card_activeFacets_ridge [FiniteDimensional ℝ E] {R : Set E} (hR : R ∈ polytopeFaces P)
    (hRdim : Module.finrank ℝ (affineSpan ℝ R).direction + 2 = Module.finrank ℝ E) :
    (π.activeFacets R).card = 2 := by
  have hRconv : Convex ℝ R := hR.1.convex π.isConvexPolyhedron.convex
  obtain ⟨x, hx⟩ := (_root_.intrinsicInterior_nonempty hRconv).mpr hR.2
  have hge2 : 2 ≤ (π.activeFacets R).card := by
    let φ : E →ₗ[ℝ] (π.activeFacets R → ℝ) :=
      LinearMap.pi fun i ↦ (π.g i.val).linear
    have hker : LinearMap.ker φ = (affineSpan ℝ R).direction := by
      rw [π.direction_affineSpan_face_eq_iInter_ker hR]
      ext v
      simp [φ, funext_iff]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hker] at hrn
    have hle_dom : Module.finrank ℝ (LinearMap.range φ) ≤ (π.activeFacets R).card := by
      calc
        Module.finrank ℝ (LinearMap.range φ)
            ≤ Module.finrank ℝ (π.activeFacets R → ℝ) := Submodule.finrank_le _
        _ = (π.activeFacets R).card := by simp
    omega
  have hle2 : (π.activeFacets R).card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩ :
        ∃ i₁ ∈ π.activeFacets R, ∃ i₂ ∈ π.activeFacets R, ∃ i₃ ∈ π.activeFacets R,
          i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ := by
      have h3 : 3 ≤ (π.activeFacets R).card := hgt
      obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq h3
      obtain ⟨i₁, i₂, i₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hsc
      exact ⟨i₁, hs (by simp), i₂, hs (by simp), i₃, hs (by simp), h12, h13, h23⟩
    let ψ : E →ₗ[ℝ] (Fin 3 → ℝ) :=
      LinearMap.pi ![((π.g i₁).linear), ((π.g i₂).linear), ((π.g i₃).linear)]
    have hsub_ker : (affineSpan ℝ R).direction ≤ LinearMap.ker ψ := by
      rw [π.direction_affineSpan_face_eq_iInter_ker hR]
      intro v hv
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hv
      rw [LinearMap.mem_ker]
      ext k
      fin_cases k
      · exact hv i₁ hi₁
      · exact hv i₂ hi₂
      · exact hv i₃ hi₃
    have hrange_lt : Module.finrank ℝ (LinearMap.range ψ) < Module.finrank ℝ (Fin 3 → ℝ) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ
      have hker_ge : Module.finrank ℝ (affineSpan ℝ R).direction ≤
          Module.finrank ℝ (LinearMap.ker ψ) := Submodule.finrank_mono hsub_ker
      simp only [Module.finrank_fin_fun]
      omega
    have hne_top : LinearMap.range ψ ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hrange_lt
      exact lt_irrefl _ hrange_lt
    obtain ⟨f, hf0, hfv⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne_top)
    let a : ℝ := f (Pi.single 0 1)
    let b : ℝ := f (Pi.single 1 1)
    let c : ℝ := f (Pi.single 2 1)
    have hfabc : ∀ u : Fin 3 → ℝ, f u = a * u 0 + b * u 1 + c * u 2 := fun u ↦ by
      have hu : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 + u 2 • Pi.single 2 1 := by
        ext k; fin_cases k <;> simp
      conv_lhs => rw [hu]
      simp only [map_add, map_smul, smul_eq_mul, a, b, c]
      ring
    have habc_ne : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
      rintro ⟨ha0, hb0, hc0⟩
      apply hf0
      ext u
      fin_cases u <;> assumption
    have hlin_zero : ∀ v : E,
        a * (π.g i₁).linear v + b * (π.g i₂).linear v + c * (π.g i₃).linear v = 0 := fun v ↦ by
      have hmem : ψ v ∈ LinearMap.ker f := hfv ⟨v, rfl⟩
      rw [LinearMap.mem_ker, hfabc] at hmem
      simpa [ψ] using hmem
    obtain ⟨z₁, hz₁, hz₁s⟩ := π.exists_strict_facet_pt i₁
    obtain ⟨z₂, hz₂, hz₂s⟩ := π.exists_strict_facet_pt i₂
    obtain ⟨z₃, hz₃, hz₃s⟩ := π.exists_strict_facet_pt i₃
    have hx1 : π.g i₁ x = 0 := (π.active_eq_of_mem_intrinsicInterior hR hx i₁).mpr hi₁
    have hx2 : π.g i₂ x = 0 := (π.active_eq_of_mem_intrinsicInterior hR hx i₂).mpr hi₂
    have hx3 : π.g i₃ x = 0 := (π.active_eq_of_mem_intrinsicInterior hR hx i₃).mpr hi₃
    have heval : ∀ (j : π.ι) (z : E), π.g j x = 0 → (π.g j).linear (z - x) = π.g j z :=
      fun j z hxj ↦ by
        have h : (π.g j).linear (z -ᵥ x) = π.g j z -ᵥ π.g j x :=
          (π.g j).toAffineMap.linear_apply_vsub z x
        rw [vsub_eq_sub, vsub_eq_sub, hxj, sub_zero] at h
        exact h
    have heq1 := hlin_zero (z₁ - x)
    rw [heval i₁ z₁ hx1, heval i₂ z₁ hx2, heval i₃ z₁ hx3, hz₁.2, mul_zero, zero_add] at heq1
    have heq2 := hlin_zero (z₂ - x)
    rw [heval i₁ z₂ hx1, heval i₂ z₂ hx2, heval i₃ z₂ hx3, hz₂.2, mul_zero, add_zero] at heq2
    have heq3 := hlin_zero (z₃ - x)
    rw [heval i₁ z₃ hx1, heval i₂ z₃ hx2, heval i₃ z₃ hx3, hz₃.2, mul_zero, add_zero] at heq3
    have h12' : π.g i₂ z₁ < 0 := hz₁s i₂ h12.symm
    have h13' : π.g i₃ z₁ < 0 := hz₁s i₃ h13.symm
    have h21' : π.g i₁ z₂ < 0 := hz₂s i₁ h12
    have h23' : π.g i₃ z₂ < 0 := hz₂s i₃ h23.symm
    have h31' : π.g i₁ z₃ < 0 := hz₃s i₁ h13
    have h32' : π.g i₂ z₃ < 0 := hz₃s i₂ h23
    rcases lt_trichotomy a 0 with ha | ha0 | ha
    · have hb : 0 < b := by nlinarith
      have hc : 0 < c := by nlinarith
      nlinarith
    · have hc : c = 0 := by nlinarith
      have hb : b = 0 := by nlinarith
      exact habc_ne ⟨ha0, hb, hc⟩
    · have hb : b < 0 := by nlinarith
      have hc : c < 0 := by nlinarith
      nlinarith
  omega

/-- **Boundary ridge separation lemma**: for any partition `I₊ ⊔ I₋ = univ` of the facets of `P`,
any nonempty face `G` contained in both a facet in `I₊` and a facet in `I₋` is contained in a
ridge `R` (`finrank R + 2 = finrank E`) that is also contained in both a facet in `I₊` and a
facet in `I₋`. -/
theorem exists_mixed_ridge_superset [FiniteDimensional ℝ E] {Ipos Ineg : Set π.ι}
    (hcov : ∀ i, i ∈ Ipos ∨ i ∈ Ineg) (hdisj : ∀ i, ¬ (i ∈ Ipos ∧ i ∈ Ineg))
    {G : Set E} (hG : G ∈ polytopeFaces P)
    (hpos : ∃ i ∈ Ipos, G ⊆ π.facet i) (hneg : ∃ j ∈ Ineg, G ⊆ π.facet j) :
    ∃ R ∈ polytopeProperFaces P, G ⊆ R ∧
      Module.finrank ℝ (affineSpan ℝ R).direction + 2 = Module.finrank ℝ E ∧
      (∃ i ∈ Ipos, R ⊆ π.facet i) ∧ (∃ j ∈ Ineg, R ⊆ π.facet j) := by
  classical
  have hdim_le : ∀ F : Set E, F ∈ polytopeFaces P →
      (∃ i ∈ Ipos, F ⊆ π.facet i) → (∃ j ∈ Ineg, F ⊆ π.facet j) →
      Module.finrank ℝ (affineSpan ℝ F).direction + 2 ≤ Module.finrank ℝ E := by
    intro F hF ⟨i, hi_pos, hFi⟩ ⟨j, hj_neg, hFj⟩
    have hij : i ≠ j := fun h ↦ hdisj i ⟨hi_pos, h ▸ hj_neg⟩
    have hFne : F ≠ π.facet i := by
      intro hEq
      obtain ⟨z, hz, hz_s⟩ := π.exists_strict_facet_pt i
      rw [← hEq] at hz
      exact (hz_s j hij.symm).ne (hFj hz).2
    have hFexp_i : IsExposed ℝ (π.facet i) F :=
      isExposed_of_subset_of_isExposed hF.1 hFi (π.facet_mem_polytopeProperFaces i).1.subset
    have hlt := finrank_direction_lt_of_isExposed_ssubset (π.facet_isConvexPolyhedron i)
      hFexp_i hF.2 hFne
    have hfi := π.finrank_direction_facet i
    omega
  have haux : ∀ gap : ℕ, ∀ F : Set E, F ∈ polytopeFaces P →
      (∃ i ∈ Ipos, F ⊆ π.facet i) → (∃ j ∈ Ineg, F ⊆ π.facet j) →
      Module.finrank ℝ E - 2 - Module.finrank ℝ (affineSpan ℝ F).direction ≤ gap →
      ∃ R ∈ polytopeProperFaces P, F ⊆ R ∧
        Module.finrank ℝ (affineSpan ℝ R).direction + 2 = Module.finrank ℝ E ∧
        (∃ i ∈ Ipos, R ⊆ π.facet i) ∧ (∃ j ∈ Ineg, R ⊆ π.facet j) := by
    intro gap
    induction gap with
    | zero =>
      intro F hF hFp hFn hgap
      have hFle := hdim_le F hF hFp hFn
      have hFdim : Module.finrank ℝ (affineSpan ℝ F).direction + 2 = Module.finrank ℝ E := by
        omega
      have hFneP : F ≠ P := by
        obtain ⟨i, -, hFi⟩ := hFp
        intro hEq
        subst hEq
        exact (π.facet_mem_polytopeProperFaces i).2.2
          (Subset.antisymm (π.facet_mem_polytopeProperFaces i).1.subset hFi)
      exact ⟨F, ⟨hF.1, hF.2, hFneP⟩, Subset.rfl, hFdim, hFp, hFn⟩
    | succ gap ih =>
      intro F hF hFp hFn hgap
      have hFle := hdim_le F hF hFp hFn
      by_cases hdone : Module.finrank ℝ (affineSpan ℝ F).direction + 2 = Module.finrank ℝ E
      · have hFneP : F ≠ P := by
          obtain ⟨i, -, hFi⟩ := hFp
          intro hEq
          subst hEq
          exact (π.facet_mem_polytopeProperFaces i).2.2
            (Subset.antisymm (π.facet_mem_polytopeProperFaces i).1.subset hFi)
        exact ⟨F, ⟨hF.1, hF.2, hFneP⟩, Subset.rfl, hdone, hFp, hFn⟩
      · have hlt3 : Module.finrank ℝ (affineSpan ℝ F).direction + 3 ≤ Module.finrank ℝ E := by
          omega
        obtain ⟨i, hi_pos, hFi⟩ := hFp
        obtain ⟨j, hj_neg, hFj⟩ := hFn
        have hij : i ≠ j := fun h ↦ hdisj i ⟨hi_pos, h ▸ hj_neg⟩
        have hiA : i ∈ π.activeFacets F := (π.mem_activeFacets_iff).mpr hFi
        have hjA : j ∈ π.activeFacets F := (π.mem_activeFacets_iff).mpr hFj
        have hFconv : Convex ℝ F := hF.1.convex π.isConvexPolyhedron.convex
        obtain ⟨x, hx⟩ := (_root_.intrinsicInterior_nonempty hFconv).mpr hF.2
        have hxF : x ∈ F := intrinsicInterior_subset hx
        have hxA : ∀ m ∈ π.activeFacets F, π.g m x = 0 := fun m hm ↦
          (π.active_eq_of_mem_intrinsicInterior hF hx m).mpr hm
        have hx_notA : ∀ m, m ∉ π.activeFacets F → π.g m x < 0 := fun m hm ↦
          lt_of_le_of_ne ((π.mem_P_iff.mp (hF.1.subset hxF)) m)
            (fun h0 ↦ hm ((π.active_eq_of_mem_intrinsicInterior hF hx m).mp h0))
        let ψ : E →ₗ[ℝ] (Fin 2 → ℝ) :=
          LinearMap.pi ![(π.g i).linear, (π.g j).linear]
        have hker_gt : Module.finrank ℝ (affineSpan ℝ F).direction <
            Module.finrank ℝ (LinearMap.ker ψ) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker ψ
          have hle2 : Module.finrank ℝ (LinearMap.range ψ) ≤ 2 := by
            calc
              Module.finrank ℝ (LinearMap.range ψ) ≤ Module.finrank ℝ (Fin 2 → ℝ) :=
                Submodule.finrank_le _
              _ = 2 := by simp
          omega
        have hex_w0 : ∃ w₀ ∈ LinearMap.ker ψ, w₀ ∉ (affineSpan ℝ F).direction := by
          by_contra h
          push Not at h
          have hle := Submodule.finrank_mono (show LinearMap.ker ψ ≤ (affineSpan ℝ F).direction
            from fun v hv ↦ h v hv)
          omega
        obtain ⟨w₀, hw₀_ker, hw₀_not⟩ := hex_w0
        have hw₀_ne : ∃ m ∈ π.activeFacets F, (π.g m).linear w₀ ≠ 0 := by
          by_contra h
          push Not at h
          apply hw₀_not
          rw [π.direction_affineSpan_face_eq_iInter_ker hF]
          simp only [Submodule.mem_iInf, LinearMap.mem_ker]
          exact h
        obtain ⟨m₀, hm₀A, hm₀_ne⟩ := hw₀_ne
        let w : E := if 0 < (π.g m₀).linear w₀ then w₀ else -w₀
        have hw_i : (π.g i).linear w = 0 := by
          have h0 : (π.g i).linear w₀ = 0 := by
            have := congrFun (LinearMap.mem_ker.mp hw₀_ker) 0
            simpa [ψ] using this
          dsimp only [w]; split_ifs <;> simp [h0]
        have hw_j : (π.g j).linear w = 0 := by
          have h0 : (π.g j).linear w₀ = 0 := by
            have := congrFun (LinearMap.mem_ker.mp hw₀_ker) 1
            simpa [ψ] using this
          dsimp only [w]; split_ifs <;> simp [h0]
        let S : Finset π.ι := (π.activeFacets F).filter fun m ↦ 0 < (π.g m).linear w
        have hSne : S.Nonempty := by
          refine ⟨m₀, Finset.mem_filter.mpr ⟨hm₀A, ?_⟩⟩
          dsimp only [w]
          split_ifs with hpos_m
          · exact hpos_m
          · rw [map_neg]
            have : (π.g m₀).linear w₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos_m) hm₀_ne
            linarith
        obtain ⟨zi, hzi, hzi_s⟩ := π.exists_strict_facet_pt i
        obtain ⟨zj, hzj, hzj_s⟩ := π.exists_strict_facet_pt j
        let vi : E := zi - x
        let vj : E := zj - x
        have hlin_vi : ∀ m ∈ π.activeFacets F, (π.g m).linear vi = π.g m zi := fun m hm ↦ by
          have h : (π.g m).linear (zi -ᵥ x) = π.g m zi -ᵥ π.g m x :=
            (π.g m).toAffineMap.linear_apply_vsub zi x
          rw [vsub_eq_sub, vsub_eq_sub, hxA m hm, sub_zero] at h
          exact h
        have hlin_vj : ∀ m ∈ π.activeFacets F, (π.g m).linear vj = π.g m zj := fun m hm ↦ by
          have h : (π.g m).linear (zj -ᵥ x) = π.g m zj -ᵥ π.g m x :=
            (π.g m).toAffineMap.linear_apply_vsub zj x
          rw [vsub_eq_sub, vsub_eq_sub, hxA m hm, sub_zero] at h
          exact h
        let vs : ℝ → E := fun s ↦ (1 - s) • vi + s • vj
        let hit : ℝ → ℝ := fun s ↦
          S.inf' hSne fun m ↦ -((π.g m).linear (vs s)) / (π.g m).linear w
        let γ : ℝ → E := fun s ↦ vs s + hit s • w
        have hcont_vs : Continuous vs := by fun_prop
        have hcont_hit : Continuous hit := by
          have hinf : ∀ (T : Finset π.ι) (hT : T.Nonempty),
              Continuous (fun s ↦ T.inf' hT
                fun m ↦ -((π.g m).linear (vs s)) / (π.g m).linear w) := by
            intro T hT
            induction hT using Finset.Nonempty.cons_induction with
            | singleton m =>
              simpa using ((π.g m).contLinear.continuous.comp hcont_vs).neg.div_const _
            | cons m T hm hTne ih =>
              have hfun : (fun s ↦ (Finset.cons m T hm).inf' (Finset.cons_nonempty hm)
                  fun k ↦ -((π.g k).linear (vs s)) / (π.g k).linear w) =
                  fun s ↦ min (-((π.g m).linear (vs s)) / (π.g m).linear w)
                    (T.inf' hTne fun k ↦ -((π.g k).linear (vs s)) / (π.g k).linear w) := by
                ext s; exact Finset.inf'_cons hTne _
              rw [hfun]
              exact (((π.g m).contLinear.continuous.comp hcont_vs).neg.div_const _).min ih
          exact hinf S hSne
        have hcont_γ : Continuous γ := hcont_vs.add (hcont_hit.smul continuous_const)
        have hhit_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < hit s := by
          intro s hs
          rw [Finset.lt_inf'_iff]
          intro m hmS
          obtain ⟨hmA, hm_pos⟩ := Finset.mem_filter.mp hmS
          have hmi : m ≠ i := fun h ↦ by subst h; linarith
          have hmj : m ≠ j := fun h ↦ by subst h; linarith
          have h1 : (π.g m).linear vi < 0 := by rw [hlin_vi m hmA]; exact hzi_s m hmi
          have h2 : (π.g m).linear vj < 0 := by rw [hlin_vj m hmA]; exact hzj_s m hmj
          have hvs_neg : (π.g m).linear (vs s) < 0 := by
            simp only [vs, map_add, map_smul, smul_eq_mul]
            by_cases hs0 : s = 0
            · subst hs0; linarith
            · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
              have ht1 : (1 - s) * (π.g m).linear vi ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.2]) h1.le
              have ht2 : s * (π.g m).linear vj < 0 := mul_neg_of_pos_of_neg hspos h2
              linarith
          exact div_pos (by linarith) hm_pos
        have hγ_cone : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m ∈ π.activeFacets F,
            (π.g m).linear (γ s) ≤ 0 := by
          intro s hs m hmA
          have hvs_le : (π.g m).linear (vs s) ≤ 0 := by
            simp only [vs, map_add, map_smul, smul_eq_mul, hlin_vi m hmA, hlin_vj m hmA]
            have h1 : π.g m zi ≤ 0 := (π.mem_P_iff.mp hzi.1) m
            have h2 : π.g m zj ≤ 0 := (π.mem_P_iff.mp hzj.1) m
            nlinarith [hs.1, hs.2]
          simp only [γ, map_add, map_smul, smul_eq_mul]
          by_cases hmpos : 0 < (π.g m).linear w
          · have hmS : m ∈ S := Finset.mem_filter.mpr ⟨hmA, hmpos⟩
            have hle : hit s ≤ -((π.g m).linear (vs s)) / (π.g m).linear w :=
              Finset.inf'_le _ hmS
            have hmul := mul_le_mul_of_nonneg_right hle hmpos.le
            rw [div_mul_cancel₀ _ hmpos.ne'] at hmul
            linarith
          · have hle0 : (π.g m).linear w ≤ 0 := not_lt.mp hmpos
            have hmul : hit s * (π.g m).linear w ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (hhit_pos s hs).le hle0
            linarith
        have hγ_hit : ∀ s ∈ Icc (0 : ℝ) 1, ∃ m ∈ π.activeFacets F, (π.g m).linear (γ s) = 0 := by
          intro s _
          obtain ⟨m, hmS, hmeq⟩ := Finset.exists_mem_eq_inf' hSne
            (fun m ↦ -((π.g m).linear (vs s)) / (π.g m).linear w)
          obtain ⟨hmA, hmpos⟩ := Finset.mem_filter.mp hmS
          refine ⟨m, hmA, ?_⟩
          simp only [γ, map_add, map_smul, smul_eq_mul, hit, hmeq]
          rw [div_mul_cancel₀ _ hmpos.ne']
          ring
        let Kpos : Set ℝ :=
          ⋃ m ∈ (π.activeFacets F).filter (fun m ↦ m ∈ Ipos), {s | (π.g m).linear (γ s) = 0}
        let Kneg : Set ℝ :=
          ⋃ m ∈ (π.activeFacets F).filter (fun m ↦ m ∈ Ineg), {s | (π.g m).linear (γ s) = 0}
        have hKpos_cl : IsClosed Kpos :=
          (Finset.finite_toSet _).isClosed_biUnion fun m _ ↦
            isClosed_eq ((π.g m).contLinear.continuous.comp hcont_γ) continuous_const
        have hKneg_cl : IsClosed Kneg :=
          (Finset.finite_toSet _).isClosed_biUnion fun m _ ↦
            isClosed_eq ((π.g m).contLinear.continuous.comp hcont_γ) continuous_const
        have h0_Kpos : (0 : ℝ) ∈ Kpos := by
          refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨hiA, hi_pos⟩) ?_
          simp only [Set.mem_ofPred_eq, γ, vs, map_add, map_smul, smul_eq_mul, hw_i, mul_zero,
            add_zero, zero_mul, hlin_vi i hiA, hzi.2]
        have h1_Kneg : (1 : ℝ) ∈ Kneg := by
          refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨hjA, hj_neg⟩) ?_
          simp only [Set.mem_ofPred_eq, γ, vs, map_add, map_smul, smul_eq_mul, hw_j, mul_zero,
            add_zero, sub_self, zero_mul, hlin_vj j hjA, hzj.2]
        have hIcc_sub : Icc (0 : ℝ) 1 ⊆ Kpos ∪ Kneg := by
          intro s hs
          obtain ⟨m, hmA, hm0⟩ := hγ_hit s hs
          rcases hcov m with hm_pos | hm_neg
          · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hmA, hm_pos⟩) hm0)
          · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hmA, hm_neg⟩) hm0)
        have hmeet : (Icc (0 : ℝ) 1 ∩ (Kpos ∩ Kneg)).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          have hdisj : ∀ s ∈ Icc (0 : ℝ) 1, ¬ (s ∈ Kpos ∧ s ∈ Kneg) := fun s hs hboth ↦ by
            have : s ∈ Icc (0 : ℝ) 1 ∩ (Kpos ∩ Kneg) := ⟨hs, hboth⟩
            rw [hempty] at this; exact this
          have hsub_compl : Icc (0 : ℝ) 1 ⊆ Kposᶜ ∪ Knegᶜ := fun s hs ↦ by
            by_cases hsp : s ∈ Kpos
            · exact Or.inr fun hsn ↦ hdisj s hs ⟨hsp, hsn⟩
            · exact Or.inl hsp
          have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr (by norm_num)
          have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr (by norm_num)
          have hconn := (isConnected_Icc (show (0 : ℝ) ≤ 1 by norm_num)).isPreconnected
          obtain ⟨s, hs, hsp, hsn⟩ := hconn Kposᶜ Knegᶜ hKpos_cl.isOpen_compl hKneg_cl.isOpen_compl
            hsub_compl
            ⟨1, h1_mem, fun h1p ↦ hdisj 1 h1_mem ⟨h1p, h1_Kneg⟩⟩
            ⟨0, h0_mem, fun h0n ↦ hdisj 0 h0_mem ⟨h0_Kpos, h0n⟩⟩
          rcases hIcc_sub hs with h | h
          · exact hsp h
          · exact hsn h
        obtain ⟨s, hs, hsp, hsn⟩ := hmeet
        obtain ⟨i', hi'f, hi'0⟩ := Set.mem_iUnion₂.mp hsp
        obtain ⟨j', hj'f, hj'0⟩ := Set.mem_iUnion₂.mp hsn
        obtain ⟨hi'A, hi'_pos⟩ := Finset.mem_filter.mp hi'f
        obtain ⟨hj'A, hj'_neg⟩ := Finset.mem_filter.mp hj'f
        let v := γ s
        have hv_not : v ∉ (affineSpan ℝ F).direction := by
          intro hv_dir
          rw [π.direction_affineSpan_face_eq_iInter_ker hF] at hv_dir
          simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hv_dir
          have hvi0 : (π.g i).linear v = 0 := hv_dir i hiA
          have hvj0 : (π.g j).linear v = 0 := hv_dir j hjA
          have hsum : (π.g i).linear v + (π.g j).linear v =
              (1 - s) * π.g j zi + s * π.g i zj := by
            simp only [v, γ, vs, map_add, map_smul, smul_eq_mul, hw_i, hw_j, mul_zero, add_zero,
              hlin_vi i hiA, hlin_vj i hiA, hlin_vi j hjA, hlin_vj j hjA, hzi.2, hzj.2]
            ring
          have hji_neg : π.g j zi < 0 := hzi_s j hij.symm
          have hij_neg : π.g i zj < 0 := hzj_s i hij
          have hneg_sum : (1 - s) * π.g j zi + s * π.g i zj < 0 := by
            by_cases hs0 : s = 0
            · subst hs0; linarith
            · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
              have ht1 : (1 - s) * π.g j zi ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.2]) hji_neg.le
              have ht2 : s * π.g i zj < 0 := mul_neg_of_pos_of_neg hspos hij_neg
              linarith
          linarith
        have hU : IsOpen {y : E | ∀ m : π.ι, m ∉ π.activeFacets F → π.g m y < 0} := by
          have heq : {y : E | ∀ m : π.ι, m ∉ π.activeFacets F → π.g m y < 0} =
              ⋂ m : {m : π.ι // m ∉ π.activeFacets F}, {y : E | π.g m.val y < 0} := by ext y; simp
          rw [heq]
          exact isOpen_iInter_of_finite fun m ↦ isOpen_lt (π.g m.val).continuous continuous_const
        have hcont_ray : Continuous (fun t : ℝ ↦ t • v +ᵥ x) := by
          simp only [vadd_eq_add]
          fun_prop
        have hpre : (fun t : ℝ ↦ t • v +ᵥ x) ⁻¹'
            {y : E | ∀ m : π.ι, m ∉ π.activeFacets F → π.g m y < 0} ∈ 𝓝 (0 : ℝ) :=
          hcont_ray.continuousAt.preimage_mem_nhds
            (by simpa [vadd_eq_add] using hU.mem_nhds hx_notA)
        obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hpre
        let t : ℝ := ε / 2
        have htpos : 0 < t := half_pos hεpos
        let y : E := t • v +ᵥ x
        have hy_notA : ∀ m, m ∉ π.activeFacets F → π.g m y < 0 := hεsub (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos]
          exact half_lt_self hεpos)
        have hgy_active : ∀ m ∈ π.activeFacets F, π.g m y = t * (π.g m).linear v := fun m hmA ↦ by
          change π.g m (t • v +ᵥ x) = _
          rw [(π.g m).map_vadd, map_smul, smul_eq_mul, hxA m hmA, vadd_eq_add, add_zero]
          rfl
        have hyP : y ∈ P := π.mem_P_iff.mpr fun m ↦ by
          by_cases hmA : m ∈ π.activeFacets F
          · rw [hgy_active m hmA]
            exact mul_nonpos_of_nonneg_of_nonpos htpos.le (hγ_cone s hs m hmA)
          · exact (hy_notA m hmA).le
        have hy_i' : π.g i' y = 0 := by
          rw [hgy_active i' hi'A]
          have : (π.g i').linear v = 0 := hi'0
          rw [this, mul_zero]
        have hy_j' : π.g j' y = 0 := by
          rw [hgy_active j' hj'A]
          have : (π.g j').linear v = 0 := hj'0
          rw [this, mul_zero]
        have hy_notF : y ∉ F := by
          intro hyF
          have hmem_dir : t • v ∈ (affineSpan ℝ F).direction := by
            have := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hyF)
              (subset_affineSpan ℝ _ hxF)
            rwa [vadd_vsub] at this
          have := Submodule.smul_mem _ t⁻¹ hmem_dir
          rw [smul_smul, inv_mul_cancel₀ htpos.ne', one_smul] at this
          exact hv_not this
        let F' : Set E := π.facet i' ∩ π.facet j'
        have hF'_eq : F' =
            {z | (∀ m, π.g m z ≤ 0) ∧ ∀ m ∈ ({i', j'} : Finset π.ι), π.g m z = 0} := by
          ext z
          simp only [F', facet, mem_inter_iff, mem_ofPred_eq, π.mem_P_iff, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hzP, hzi'⟩, ⟨-, hzj'⟩⟩
            exact ⟨hzP, fun m hm ↦ by rcases hm with rfl | rfl <;> assumption⟩
          · rintro ⟨hzP, hact⟩
            exact ⟨⟨hzP, hact i' (Or.inl rfl)⟩, ⟨hzP, hact j' (Or.inr rfl)⟩⟩
        have hF'_exp : IsExposed ℝ P F' := by
          have h := isExposed_setOf_active π.g {i', j'}
          rw [← hF'_eq] at h
          convert h using 1
          exact π.eq_poly
        have hF'_mem : F' ∈ polytopeFaces P := ⟨hF'_exp, ⟨y, ⟨hyP, hy_i'⟩, ⟨hyP, hy_j'⟩⟩⟩
        have hFF' : F ⊆ F' := Set.subset_inter ((π.mem_activeFacets_iff).mp hi'A)
          ((π.mem_activeFacets_iff).mp hj'A)
        have hF_ne_F' : F ≠ F' := fun hEq ↦ hy_notF (hEq ▸ ⟨⟨hyP, hy_i'⟩, ⟨hyP, hy_j'⟩⟩)
        have hF'_poly : IsConvexPolyhedron F' :=
          hF'_exp.isExtreme.isConvexPolyhedron π.isConvexPolyhedron
            (hF'_exp.convex π.isConvexPolyhedron.convex)
        have hlt_dim : Module.finrank ℝ (affineSpan ℝ F).direction <
            Module.finrank ℝ (affineSpan ℝ F').direction :=
          finrank_direction_lt_of_isExposed_ssubset hF'_poly
            (isExposed_of_subset_of_isExposed hF.1 hFF' hF'_exp.subset) hF.2 hF_ne_F'
        obtain ⟨R, hR, hF'R, hRdim, hRp, hRn⟩ := ih F' hF'_mem
          ⟨i', hi'_pos, Set.inter_subset_left⟩ ⟨j', hj'_neg, Set.inter_subset_right⟩ (by omega)
        exact ⟨R, hR, hFF'.trans hF'R, hRdim, hRp, hRn⟩
  exact haux (Module.finrank ℝ E) G hG hpos hneg (by omega)

end IrredundantPresentation

/-- A nonempty open set `U` contains a point avoiding finitely many proper affine hyperplanes. -/
theorem exists_mem_open_avoiding_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : Type*} (U : Set E) (hUopen : IsOpen U) (hUne : U.Nonempty)
    (S : Finset α) (h : α → (E →ᴬ[ℝ] ℝ)) (hne : ∀ a ∈ S, ∃ y : E, h a y ≠ 0) :
    ∃ p ∈ U, ∀ a ∈ S, h a p ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨p, hp⟩ := hUne
    exact ⟨p, hp, fun a ha ↦ (Finset.notMem_empty a ha).elim⟩
  | @insert a T haT ih =>
    obtain ⟨p, hpU, hpT⟩ := ih fun b hb ↦ hne b (Finset.mem_insert_of_mem hb)
    by_cases hap : h a p ≠ 0
    · refine ⟨p, hpU, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbT
      · exact hap
      · exact hpT b hbT
    · push Not at hap
      obtain ⟨y, hy⟩ := hne a (Finset.mem_insert_self a T)
      let V : Set E := U ∩ ⋂ b : {b : α // b ∈ T}, {z : E | h b.val z ≠ 0}
      have hVopen : IsOpen V := hUopen.inter <|
        isOpen_iInter_of_finite fun b ↦ isOpen_ne_fun (h b.val).continuous continuous_const
      have hpV : p ∈ V := ⟨hpU, Set.mem_iInter.mpr fun b ↦ hpT b.val b.property⟩
      have hcont : Continuous (fun t : ℝ ↦ AffineMap.lineMap p y t) := by
        simp only [AffineMap.lineMap_apply_module]
        fun_prop
      have hpre : (fun t : ℝ ↦ AffineMap.lineMap p y t) ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
        hcont.continuousAt.preimage_mem_nhds (by simpa using hVopen.mem_nhds hpV)
      obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hpre
      let t : ℝ := ε / 2
      have htpos : 0 < t := half_pos hεpos
      have hztV : AffineMap.lineMap p y t ∈ V := hεsub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos]
        exact half_lt_self hεpos)
      refine ⟨AffineMap.lineMap p y t, hztV.1, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbT
      · have hval := (h b).toAffineMap.apply_lineMap p y t
        change h b (AffineMap.lineMap p y t) = AffineMap.lineMap (h b p) (h b y) t at hval
        rw [hval, hap, AffineMap.lineMap_apply_module]
        simp only [smul_eq_mul, mul_zero, zero_add]
        exact mul_ne_zero htpos.ne' hy
      · exact Set.mem_iInter.mp hztV.2 ⟨b, hbT⟩

/-- Every polytope `Q ⊆ E` translates into its affine direction subspace `W` as a full-dimensional
compact convex polyhedron `Q' ⊆ W` with order-isomorphic exposed faces. -/
theorem exists_subspace_translate_fullDim {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E}
    (hQpoly : IsConvexPolyhedron Q) (hQcpt : IsCompact Q) (hQne : Q.Nonempty) :
    ∃ (W : Submodule ℝ E) (x₀ : E) (Q' : Set W),
      Module.finrank ℝ W = Module.finrank ℝ (affineSpan ℝ Q).direction ∧
      IsConvexPolyhedron Q' ∧ IsCompact Q' ∧ (interior Q').Nonempty ∧
      ((fun w : W ↦ (w : E) + x₀) '' Q' = Q) ∧
      (∀ G' : Set W,
        ((fun w : W ↦ (w : E) + x₀) '' G' ∈ polytopeFaces Q ↔ G' ∈ polytopeFaces Q')) ∧
      (∀ G' : Set W,
        ((fun w : W ↦ (w : E) + x₀) '' G' ∈ polytopeProperFaces Q ↔
          G' ∈ polytopeProperFaces Q')) ∧
      (∀ G ∈ polytopeFaces Q, ∃ G' ∈ polytopeFaces Q',
        (fun w : W ↦ (w : E) + x₀) '' G' = G) := by
  let W : Submodule ℝ E := (affineSpan ℝ Q).direction
  obtain ⟨x₀, hx₀int⟩ := (_root_.intrinsicInterior_nonempty hQpoly.convex).mpr hQne
  have hx₀Q : x₀ ∈ Q := intrinsicInterior_subset hx₀int
  have hx₀span : x₀ ∈ affineSpan ℝ Q := subset_affineSpan ℝ _ hx₀Q
  let ι : W → E := fun w ↦ (w : E) + x₀
  have hι_inj : Function.Injective ι := fun a b h ↦ Subtype.ext (add_right_cancel h)
  let Q' : Set W := ι ⁻¹' Q
  have hι_img : ι '' Q' = Q := by
    refine Subset.antisymm (Set.image_preimage_subset ι Q) fun x hxQ ↦ ?_
    have hmem : x - x₀ ∈ W := by
      have := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hxQ) hx₀span
      rwa [vsub_eq_sub] at this
    refine ⟨⟨x - x₀, hmem⟩, ?_, ?_⟩
    · change (x - x₀) + x₀ ∈ Q
      simpa using hxQ
    · change (x - x₀) + x₀ = x
      simp
  have hQ'poly : IsConvexPolyhedron Q' := by
    obtain ⟨m, g, hQeq⟩ := isConvexPolyhedron_iff.mp hQpoly
    let affι : W →ᴬ[ℝ] E :=
      (W.subtypeL.toContinuousAffineMap) + ContinuousAffineMap.const ℝ W x₀
    have haff : ∀ w : W, affι w = ι w := fun _ ↦ rfl
    have heq' : Q' = {w : W | ∀ i : Fin m, ((g i).comp affι) w ≤ 0} := by
      ext w
      change ι w ∈ Q ↔ ∀ i, g i (affι w) ≤ 0
      rw [hQeq, haff]
      rfl
    rw [heq']
    exact isConvexPolyhedron_setOf_forall fun i ↦ (g i).comp affι
  have hι_emb : Topology.IsClosedEmbedding ι := by
    have h1 : Topology.IsClosedEmbedding (fun x : E ↦ x + x₀) :=
      (Homeomorph.addRight x₀).isClosedEmbedding
    have h2 : Topology.IsClosedEmbedding (W.subtype : W → E) :=
      W.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal
    exact h1.comp h2
  have hQ'cpt : IsCompact Q' := hι_emb.isCompact_preimage hQcpt
  have hQ'int : (interior Q').Nonempty := by
    obtain ⟨y, hyU, hyeq⟩ := hx₀int
    have hopen_pre : IsOpen ((fun w : W ↦ (⟨ι w, by
        have hw : (w : E) ∈ (affineSpan ℝ Q).direction := w.property
        have := AffineSubspace.vadd_mem_of_mem_direction hw hx₀span
        rwa [vadd_eq_add] at this⟩ : affineSpan ℝ Q)) ⁻¹'
        (interior ((↑) ⁻¹' Q : Set (affineSpan ℝ Q)))) := by
      refine isOpen_interior.preimage ?_
      refine Continuous.subtype_mk ?_ _
      exact (continuous_subtypeVal).add continuous_const
    have h0_mem : (0 : W) ∈ (fun w : W ↦ (⟨ι w, by
        have hw : (w : E) ∈ (affineSpan ℝ Q).direction := w.property
        have := AffineSubspace.vadd_mem_of_mem_direction hw hx₀span
        rwa [vadd_eq_add] at this⟩ : affineSpan ℝ Q)) ⁻¹'
        (interior ((↑) ⁻¹' Q : Set (affineSpan ℝ Q))) := by
      change (⟨(0 : E) + x₀, _⟩ : affineSpan ℝ Q) ∈ interior ((↑) ⁻¹' Q : Set (affineSpan ℝ Q))
      have heq_y : (⟨(0 : E) + x₀, by
          have := AffineSubspace.vadd_mem_of_mem_direction (0 : W).property hx₀span
          rwa [vadd_eq_add] at this⟩ : affineSpan ℝ Q) = y := by
        ext; simp [hyeq]
      rw [heq_y]
      exact hyU
    have hsub_Q' : (fun w : W ↦ (⟨ι w, by
        have hw : (w : E) ∈ (affineSpan ℝ Q).direction := w.property
        have := AffineSubspace.vadd_mem_of_mem_direction hw hx₀span
        rwa [vadd_eq_add] at this⟩ : affineSpan ℝ Q)) ⁻¹'
        (interior ((↑) ⁻¹' Q : Set (affineSpan ℝ Q))) ⊆ Q' := fun _ hw ↦
      interior_subset (s := ((↑) ⁻¹' Q : Set (affineSpan ℝ Q))) hw
    exact ⟨0, mem_interior.mpr ⟨_, hsub_Q', hopen_pre, h0_mem⟩⟩
  refine ⟨W, x₀, Q', rfl, hQ'poly, hQ'cpt, hQ'int, hι_img, ?_, ?_, ?_⟩
  · intro G'
    simp only [mem_polytopeFaces_iff, ← hι_img, Set.image_nonempty]
    dsimp only [ι]
    rw [isExposed_image_subspace_translate]
  · intro G'
    simp only [mem_polytopeProperFaces_iff, ← hι_img, Set.image_nonempty, ne_eq]
    dsimp only [ι]
    rw [isExposed_image_subspace_translate, Set.image_eq_image hι_inj]
  · intro G hG
    refine ⟨ι ⁻¹' G, ?_, ?_⟩
    · have hsubQ : G ⊆ Q := hG.1.subset
      have hGimg : ι '' (ι ⁻¹' G) = G := by
        refine Subset.antisymm (Set.image_preimage_subset ι G) fun x hxG ↦ ?_
        obtain ⟨w, -, rfl⟩ := hι_img.symm ▸ hsubQ hxG
        exact ⟨w, hxG, rfl⟩
      have hmem : ι '' (ι ⁻¹' G) ∈ polytopeFaces Q := hGimg.symm ▸ hG
      simp only [mem_polytopeFaces_iff, ← hι_img, Set.image_nonempty] at hmem ⊢
      dsimp only [ι] at hmem
      rwa [isExposed_image_subspace_translate] at hmem
    · refine Subset.antisymm (Set.image_preimage_subset ι G) fun x hxG ↦ ?_
      obtain ⟨w, -, rfl⟩ := hι_img.symm ▸ hG.1.subset hxG
      exact ⟨w, hxG, rfl⟩

/-- The face order complex of a union of facets equals the union of their face order complexes. -/
theorem mem_faceOrderComplex_biUnion_facets_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} (π : IrredundantPresentation P) (S : Set π.ι)
    {σ : Finset (Set E)} :
    σ ∈ faceOrderComplex (⋃ i ∈ S, polytopeFaces (π.facet i)) ↔
      ∃ i ∈ S, σ ∈ faceOrderComplex (polytopeFaces (π.facet i)) := by
  constructor
  · intro hσ
    obtain ⟨M, hMσ, hMmax⟩ := exists_max_of_mem_faceOrderComplex hσ
    obtain ⟨i, hiS, hMFi⟩ := Set.mem_iUnion₂.mp (hσ.2.1 hMσ)
    refine ⟨i, hiS, hσ.1, fun A hA ↦ ?_, hσ.2.2⟩
    obtain ⟨j, -, hAFj⟩ := Set.mem_iUnion₂.mp (hσ.2.1 hA)
    have hAP : A ∈ polytopeFaces P :=
      ((mem_polytopeFaces_of_mem_polytopeFaces_iff π.isConvexPolyhedron
        ⟨(π.facet_mem_polytopeProperFaces j).1, (π.facet_mem_polytopeProperFaces j).2.1⟩).mp
        hAFj).1
    exact (mem_polytopeFaces_of_mem_polytopeFaces_iff π.isConvexPolyhedron
      ⟨(π.facet_mem_polytopeProperFaces i).1, (π.facet_mem_polytopeProperFaces i).2.1⟩).mpr
      ⟨hAP, (hMmax A hA).trans hMFi.1.subset⟩
  · rintro ⟨i, hiS, hσ⟩
    exact faceOrderComplex_mono (Set.subset_biUnion_of_mem hiS) hσ

/-- The proper faces of `P` are the union of the faces of all facets of `π`. -/
theorem biUnion_polytopeFaces_facets_eq_proper {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} (π : IrredundantPresentation P) :
    (⋃ i : π.ι, polytopeFaces (π.facet i)) = polytopeProperFaces P := by
  ext G
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hG⟩
    have hFi := π.facet_mem_polytopeProperFaces i
    have hGP := (mem_polytopeFaces_of_mem_polytopeFaces_iff π.isConvexPolyhedron
      ⟨hFi.1, hFi.2.1⟩).mp hG
    refine ⟨hGP.1.1, hGP.1.2, fun hEq ↦ hFi.2.2 ?_⟩
    exact Subset.antisymm hFi.1.subset (hEq ▸ hGP.2)
  · intro hG
    obtain ⟨i, hGi⟩ := π.exists_facet_superset_of_proper hG
    have hFi := π.facet_mem_polytopeProperFaces i
    exact ⟨i, (mem_polytopeFaces_of_mem_polytopeFaces_iff π.isConvexPolyhedron
      ⟨hFi.1, hFi.2.1⟩).mpr ⟨⟨hG.1, hG.2.1⟩, hGi⟩⟩

/-- For any chain `σ` of faces of a convex polyhedron `Q`, `σ.card ≤ finrank Q + 1`. -/
theorem chain_card_le_finrank_add_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E} (hQ : IsConvexPolyhedron Q)
    {σ : Finset (Set E)} (hσ : σ ∈ faceOrderComplex (polytopeFaces Q)) :
    σ.card ≤ Module.finrank ℝ (affineSpan ℝ Q).direction + 1 := by
  classical
  let d : Set E → ℕ := fun F ↦ Module.finrank ℝ (affineSpan ℝ F).direction
  have hinj : Set.InjOn d (↑σ : Set (Set E)) := by
    intro A hA B hB hEq
    by_contra hne
    rcases hσ.2.2 hA hB hne with hAB | hBA
    · have hBmem := hσ.2.1 hB
      have hBpoly : IsConvexPolyhedron B :=
        hBmem.1.isExtreme.isConvexPolyhedron hQ (hBmem.1.convex hQ.convex)
      have hAexp : IsExposed ℝ B A :=
        isExposed_of_subset_of_isExposed (hσ.2.1 hA).1 hAB hBmem.1.subset
      have hlt := finrank_direction_lt_of_isExposed_ssubset hBpoly hAexp (hσ.2.1 hA).2 hne
      exact hlt.ne hEq
    · have hAmem := hσ.2.1 hA
      have hApoly : IsConvexPolyhedron A :=
        hAmem.1.isExtreme.isConvexPolyhedron hQ (hAmem.1.convex hQ.convex)
      have hBexp : IsExposed ℝ A B :=
        isExposed_of_subset_of_isExposed (hσ.2.1 hB).1 hBA hAmem.1.subset
      have hlt := finrank_direction_lt_of_isExposed_ssubset hApoly hBexp (hσ.2.1 hB).2 (Ne.symm hne)
      exact hlt.ne hEq.symm
  have hsub : σ.image d ⊆ Finset.range (Module.finrank ℝ (affineSpan ℝ Q).direction + 1) := by
    intro n hn
    obtain ⟨F, hFσ, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Submodule.finrank_mono
      (AffineSubspace.direction_le (affineSpan_mono ℝ (hσ.2.1 hFσ).1.subset))
  calc
    σ.card = (σ.image d).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (Module.finrank ℝ (affineSpan ℝ Q).direction + 1)).card :=
      Finset.card_le_card hsub
    _ = Module.finrank ℝ (affineSpan ℝ Q).direction + 1 := Finset.card_range _

/-- A chain `σ` of faces of `Q` of cardinality `finrank Q + 1` must contain `Q`. -/
theorem max_eq_of_chain_card_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E} (hQ : IsConvexPolyhedron Q)
    {σ : Finset (Set E)} (hσ : σ ∈ faceOrderComplex (polytopeFaces Q))
    (hcard : σ.card = Module.finrank ℝ (affineSpan ℝ Q).direction + 1) :
    Q ∈ σ := by
  obtain ⟨M, hMσ, hMmax⟩ := exists_max_of_mem_faceOrderComplex hσ
  have hMface : M ∈ polytopeFaces Q := hσ.2.1 hMσ
  have hMpoly : IsConvexPolyhedron M :=
    hMface.1.isExtreme.isConvexPolyhedron hQ (hMface.1.convex hQ.convex)
  have hσM : σ ∈ faceOrderComplex (polytopeFaces M) := by
    refine ⟨hσ.1, fun A hA ↦ ?_, hσ.2.2⟩
    exact (mem_polytopeFaces_of_mem_polytopeFaces_iff hQ hMface).mpr ⟨hσ.2.1 hA, hMmax A hA⟩
  have hle := chain_card_le_finrank_add_one hMpoly hσM
  by_contra hQn
  have hMneQ : M ≠ Q := fun hEq ↦ hQn (hEq ▸ hMσ)
  have hlt := finrank_direction_lt_of_isExposed_ssubset hQ hMface.1 hMface.2 hMneQ
  omega

/-- A positive-dimensional real normed space contains a nonzero vector. -/
theorem exists_nonzero_of_finrank_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : 0 < Module.finrank ℝ E) : ∃ v : E, v ≠ 0 := by
  by_contra hno
  push Not at hno
  have hsub : Subsingleton E := subsingleton_iff.mpr fun a b ↦ by rw [hno a, hno b]
  have h0 : Module.finrank ℝ E = 0 := @Module.finrank_zero_of_subsingleton ℝ E _ _ _ _ hsub
  omega

/-- Every irredundant presentation of a compact polytope in positive dimension has at least one
facet. -/
theorem nonempty_index_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (π : IrredundantPresentation P)
    (hPcpt : IsCompact P) (hdim : 0 < Module.finrank ℝ E) : Nonempty π.ι := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have hPun : P = Set.univ := by rw [π.eq_poly]; ext x; simp [IsEmpty.forall_iff]
  obtain ⟨M, hM⟩ := hPcpt.isBounded.subset_closedBall (0 : E)
  obtain ⟨w, hw⟩ := exists_nonzero_of_finrank_pos hdim
  have hmem : ((|M| + 1) / ‖w‖) • w ∈ P := hPun.symm ▸ trivial
  have hdist := Metric.mem_closedBall.mp (hM hmem)
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity)
    (norm_nonneg w)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)] at hdist
  linarith [le_abs_self M]

end

end PaperLib
