module

public import PaperLib.AlgebraicTopology.SimplicialComplex.PolytopeBarycentric
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.GenCollar

import Mathlib.Analysis.Convex.Intrinsic
import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.NewmanBall
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarGluing
import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Polyhedron.Face
import TauCeti.Analysis.Convex.Polyhedron.Face.Intersection

/-!
# Polytopal Complexes, Hyperplane Slicing, and Slice-Face Combinatorics

This module defines finite polytopal complexes `PaperLib.IsPolytopalComplex` in a real normed
space `E`, single-hyperplane slicing `PaperLib.slicePolytopalComplex`, proves closure of polytopal
complexes under hyperplane slicing (`PaperLib.IsPolytopalComplex.slice`), and establishes the
combinatorial ball and boundary structure of the lower faces of a split polytope cell via the
Bruggesser--Mani theorem and Newman's complementary ball theorem.

## Main declarations

- `PaperLib.IsPolytopalComplex`: finite collection of nonempty compact convex polyhedra closed
  under nonempty exposed faces with exposed pairwise intersections.
- `PaperLib.slicePolytopalComplex`: single-hyperplane slice of a cell family along a continuous
  affine functional `g : E →ᴬ[ℝ] ℝ`.
- `PaperLib.IsPolytopalComplex.slice`: closure of polytopal complexes under hyperplane slicing.

## References

* Karim Adiprasito, Zuzana Patáková, *A higher-dimensional version of Fáry's theorem*,
  arXiv:2404.12265 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Topology
open TauCeti PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex

namespace PaperLib

/-! ### 1. Polytopal Complexes and Hyperplane Slicing -/

section PolytopalComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite **polytopal complex** in `E`: a finite collection `𝒞` of nonempty compact convex
polyhedra closed under taking nonempty exposed faces and such that the intersection of any two
cells is an exposed face of each. -/
structure IsPolytopalComplex (𝒞 : Set (Set E)) : Prop where
  finite : 𝒞.Finite
  isConvexPolyhedron : ∀ C ∈ 𝒞, IsConvexPolyhedron C
  isCompact : ∀ C ∈ 𝒞, IsCompact C
  nonempty : ∀ C ∈ 𝒞, C.Nonempty
  face_mem : ∀ C ∈ 𝒞, ∀ F : Set E, IsExposed ℝ C F → F.Nonempty → F ∈ 𝒞
  inter_isExposed : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, IsExposed ℝ C₁ (C₁ ∩ C₂)

/-- A set `C ⊆ E` is **split** by a continuous affine functional `g : E →ᴬ[ℝ] ℝ` if `g` takes
both strictly positive and strictly negative values on `C`. -/
@[expose] def IsSplitBy (C : Set E) (g : E →ᴬ[ℝ] ℝ) : Prop :=
  (∃ x ∈ C, 0 < g x) ∧ (∃ y ∈ C, g y < 0)

/-- The non-negative half of `C` with respect to `g`. -/
@[expose] def slicePos (C : Set E) (g : E →ᴬ[ℝ] ℝ) : Set E := {x ∈ C | 0 ≤ g x}

/-- The non-positive half of `C` with respect to `g`. -/
@[expose] def sliceNeg (C : Set E) (g : E →ᴬ[ℝ] ℝ) : Set E := {x ∈ C | g x ≤ 0}

/-- The hyperplane section of `C` with respect to `g`. -/
@[expose] def sliceZero (C : Set E) (g : E →ᴬ[ℝ] ℝ) : Set E := {x ∈ C | g x = 0}

/-- Membership in `slicePos C g`. -/
@[simp] lemma mem_slicePos {C : Set E} {g : E →ᴬ[ℝ] ℝ} {x : E} :
    x ∈ slicePos C g ↔ x ∈ C ∧ 0 ≤ g x := Iff.rfl

/-- Membership in `sliceNeg C g`. -/
@[simp] lemma mem_sliceNeg {C : Set E} {g : E →ᴬ[ℝ] ℝ} {x : E} :
    x ∈ sliceNeg C g ↔ x ∈ C ∧ g x ≤ 0 := Iff.rfl

/-- Membership in `sliceZero C g`. -/
@[simp] lemma mem_sliceZero {C : Set E} {g : E →ᴬ[ℝ] ℝ} {x : E} :
    x ∈ sliceZero C g ↔ x ∈ C ∧ g x = 0 := Iff.rfl

/-- The **hyperplane slice** of a cell family `𝒞` by a continuous affine functional `g`: every
split cell `C` is replaced by its three closed pieces `C⁺`, `C⁻`, `C⁰`. -/
@[expose] def slicePolytopalComplex (𝒞 : Set (Set E)) (g : E →ᴬ[ℝ] ℝ) : Set (Set E) :=
  {C ∈ 𝒞 | ¬ IsSplitBy C g} ∪
    ⋃ C ∈ {C ∈ 𝒞 | IsSplitBy C g}, ({slicePos C g, sliceNeg C g, sliceZero C g} : Set (Set E))

lemma isConvexPolyhedron_halfspacePos (g : E →ᴬ[ℝ] ℝ) :
    IsConvexPolyhedron {x : E | 0 ≤ g x} := by
  have h := TauCeti.isConvexPolyhedron_setOf_forall (fun _ : Unit ↦ -g)
  convert h using 1
  ext x
  simp

lemma isConvexPolyhedron_halfspaceNeg (g : E →ᴬ[ℝ] ℝ) :
    IsConvexPolyhedron {x : E | g x ≤ 0} := by
  have h := TauCeti.isConvexPolyhedron_setOf_forall (fun _ : Unit ↦ g)
  convert h using 1
  ext x
  simp

lemma isConvexPolyhedron_hyperplane (g : E →ᴬ[ℝ] ℝ) :
    IsConvexPolyhedron {x : E | g x = 0} := by
  have h := TauCeti.isConvexPolyhedron_setOf_forall
    (fun b : Bool ↦ if b then g else -g)
  convert h using 1
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · intro hx b
    cases b <;> simp [hx]
  · intro hx
    exact le_antisymm (by simpa using hx true) (by simpa using hx false)

private lemma exists_zero_openSegment {C : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hC : Convex ℝ C) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hgx : 0 < g x) (hgy : g y < 0) :
    ∃ z ∈ openSegment ℝ y x, z ∈ C ∧ g z = 0 := by
  have hden : 0 < g x - g y := by linarith
  let t : ℝ := -g y / (g x - g y)
  have ht0 : 0 < t := div_pos (by linarith) hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
  refine ⟨(1 - t) • y + t • x, ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩,
    hC hy hx (by linarith) ht0.le (by ring), ?_⟩
  have h1 := g.toAffineMap.apply_lineMap y x t
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, smul_eq_mul,
    smul_eq_mul] at h1
  change g ((1 - t) • y + t • x) = (1 - t) * g y + t * g x at h1
  rw [h1]
  have hmul : (g x - g y) * t = -g y := mul_div_cancel₀ _ hden.ne'
  nlinarith

lemma sliceZero_nonempty_of_isSplitBy {C : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hC : Convex ℝ C) (hs : IsSplitBy C g) : (sliceZero C g).Nonempty := by
  obtain ⟨⟨x, hx, hgx⟩, ⟨y, hy, hgy⟩⟩ := hs
  obtain ⟨z, -, hzC, hgz⟩ := exists_zero_openSegment hC hx hy hgx hgy
  exact ⟨z, hzC, hgz⟩

lemma slicePos_nonempty_of_isSplitBy {C : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hs : IsSplitBy C g) : (slicePos C g).Nonempty :=
  let ⟨⟨x, hx, hgx⟩, _⟩ := hs; ⟨x, hx, hgx.le⟩

lemma sliceNeg_nonempty_of_isSplitBy {C : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hs : IsSplitBy C g) : (sliceNeg C g).Nonempty :=
  let ⟨_, ⟨y, hy, hgy⟩⟩ := hs; ⟨y, hy, hgy.le⟩

/-- If an extreme subset `F` of a split convex set `C` contains `sliceZero C g`, then `C ⊆ F`. -/
private lemma subset_of_sliceZero_subset_isExtreme {C F : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hC : Convex ℝ C) (hs : IsSplitBy C g) (hF : IsExtreme ℝ C F)
    (hsub : sliceZero C g ⊆ F) : C ⊆ F := by
  obtain ⟨⟨x, hx, hgx⟩, ⟨y, hy, hgy⟩⟩ := hs
  intro w hw
  rcases lt_trichotomy (g w) 0 with hgw | hgw | hgw
  · obtain ⟨z, hzseg, hzC, hgz⟩ := exists_zero_openSegment hC hx hw hgx hgw
    exact hF.left_mem_of_mem_openSegment hw hx (hsub ⟨hzC, hgz⟩) hzseg
  · exact hsub ⟨hw, hgw⟩
  · obtain ⟨z, hzseg, hzC, hgz⟩ := exists_zero_openSegment hC hw hy hgw hgy
    exact hF.right_mem_of_mem_openSegment hy hw (hsub ⟨hzC, hgz⟩) hzseg

lemma sliceZero_subset_slicePos (C : Set E) (g : E →ᴬ[ℝ] ℝ) :
    sliceZero C g ⊆ slicePos C g := fun _ h ↦ ⟨h.1, h.2.ge⟩

lemma sliceZero_subset_sliceNeg (C : Set E) (g : E →ᴬ[ℝ] ℝ) :
    sliceZero C g ⊆ sliceNeg C g := fun _ h ↦ ⟨h.1, h.2.le⟩

private lemma not_isExtreme_slicePos {C : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hC : Convex ℝ C) (hs : IsSplitBy C g) : ¬ IsExtreme ℝ C (slicePos C g) := by
  intro hext
  have hsub := subset_of_sliceZero_subset_isExtreme hC hs hext (sliceZero_subset_slicePos C g)
  obtain ⟨_, ⟨y, hy, hgy⟩⟩ := hs
  linarith [(hsub hy).2]

private lemma not_isExtreme_sliceNeg {C : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hC : Convex ℝ C) (hs : IsSplitBy C g) : ¬ IsExtreme ℝ C (sliceNeg C g) := by
  intro hext
  have hsub := subset_of_sliceZero_subset_isExtreme hC hs hext (sliceZero_subset_sliceNeg C g)
  obtain ⟨⟨x, hx, hgx⟩, _⟩ := hs
  linarith [(hsub hx).2]

private lemma not_isExtreme_sliceZero {C : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hC : Convex ℝ C) (hs : IsSplitBy C g) : ¬ IsExtreme ℝ C (sliceZero C g) := by
  intro hext
  have hsub := subset_of_sliceZero_subset_isExtreme hC hs hext Subset.rfl
  obtain ⟨⟨x, hx, hgx⟩, _⟩ := hs
  linarith [(hsub hx).2]

lemma slicePos_notMem {𝒞 : Set (Set E)} (h𝒞 : IsPolytopalComplex 𝒞)
    {C : Set E} (hC : C ∈ 𝒞) {g : E →ᴬ[ℝ] ℝ} (hs : IsSplitBy C g) :
    slicePos C g ∉ 𝒞 := fun hmem ↦ by
  have heq : C ∩ slicePos C g = slicePos C g := inter_eq_right.mpr fun _ h ↦ h.1
  exact not_isExtreme_slicePos (h𝒞.isConvexPolyhedron C hC).convex hs
    (heq ▸ (h𝒞.inter_isExposed C hC (slicePos C g) hmem).isExtreme)

lemma sliceNeg_notMem {𝒞 : Set (Set E)} (h𝒞 : IsPolytopalComplex 𝒞)
    {C : Set E} (hC : C ∈ 𝒞) {g : E →ᴬ[ℝ] ℝ} (hs : IsSplitBy C g) :
    sliceNeg C g ∉ 𝒞 := fun hmem ↦ by
  have heq : C ∩ sliceNeg C g = sliceNeg C g := inter_eq_right.mpr fun _ h ↦ h.1
  exact not_isExtreme_sliceNeg (h𝒞.isConvexPolyhedron C hC).convex hs
    (heq ▸ (h𝒞.inter_isExposed C hC (sliceNeg C g) hmem).isExtreme)

lemma sliceZero_notMem {𝒞 : Set (Set E)} (h𝒞 : IsPolytopalComplex 𝒞)
    {C : Set E} (hC : C ∈ 𝒞) {g : E →ᴬ[ℝ] ℝ} (hs : IsSplitBy C g) :
    sliceZero C g ∉ 𝒞 := fun hmem ↦ by
  have heq : C ∩ sliceZero C g = sliceZero C g := inter_eq_right.mpr fun _ h ↦ h.1
  exact not_isExtreme_sliceZero (h𝒞.isConvexPolyhedron C hC).convex hs
    (heq ▸ (h𝒞.inter_isExposed C hC (sliceZero C g) hmem).isExtreme)

lemma slicePos_ne_sliceNeg {C D : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hs : IsSplitBy C g) : slicePos C g ≠ sliceNeg D g := fun h ↦ by
  obtain ⟨⟨x, hx, hgx⟩, _⟩ := hs
  have hx' : x ∈ sliceNeg D g := h ▸ ⟨hx, hgx.le⟩
  linarith [hx'.2]

lemma slicePos_ne_sliceZero {C D : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hs : IsSplitBy C g) : slicePos C g ≠ sliceZero D g := fun h ↦ by
  obtain ⟨⟨x, hx, hgx⟩, _⟩ := hs
  have hx' : x ∈ sliceZero D g := h ▸ ⟨hx, hgx.le⟩
  linarith [hx'.2]

lemma sliceNeg_ne_sliceZero {C D : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hs : IsSplitBy C g) : sliceNeg C g ≠ sliceZero D g := fun h ↦ by
  obtain ⟨_, ⟨y, hy, hgy⟩⟩ := hs
  have hy' : y ∈ sliceZero D g := h ▸ ⟨hy, hgy.le⟩
  linarith [hy'.2]

lemma eq_of_sliceZero_subset_inter {𝒞 : Set (Set E)} (h𝒞 : IsPolytopalComplex 𝒞)
    {C D : Set E} (hC : C ∈ 𝒞) (hD : D ∈ 𝒞) {g : E →ᴬ[ℝ] ℝ} (hsC : IsSplitBy C g)
    (hsub : sliceZero C g ⊆ D) : C ⊆ D := by
  have h1 : sliceZero C g ⊆ C ∩ D := fun x hx ↦ ⟨hx.1, hsub hx⟩
  exact (subset_of_sliceZero_subset_isExtreme (h𝒞.isConvexPolyhedron C hC).convex hsC
    (h𝒞.inter_isExposed C hC D hD).isExtreme h1).trans inter_subset_right

private lemma isExposed_hyperplane_eq {g : E →ᴬ[ℝ] ℝ} {K : Set E}
    (hK : IsExposed ℝ {x : E | g x = 0} K) (hne : K.Nonempty) :
    K = {x : E | g x = 0} := by
  refine Subset.antisymm hK.subset fun y hy ↦ ?_
  obtain ⟨x, hx⟩ := hne
  let z : E := (2 : ℝ) • x - y
  have hgz : g z = 0 := by
    have h1 := g.toAffineMap.apply_lineMap y x 2
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, smul_eq_mul,
      smul_eq_mul] at h1
    change g ((1 - (2 : ℝ)) • y + (2 : ℝ) • x) = (1 - 2) * g y + 2 * g x at h1
    have hz_eq : (1 - (2 : ℝ)) • y + (2 : ℝ) • x = z := by
      simp only [z]
      norm_num
      abel
    rw [hz_eq, hy, hK.subset hx] at h1
    linarith
  have hxseg : x ∈ openSegment ℝ y z := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    change (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • ((2 : ℝ) • x - y) = x
    rw [smul_sub, smul_smul]; norm_num⟩
  exact hK.isExtreme.left_mem_of_mem_openSegment hy hgz hx hxseg

private lemma isExposed_halfspacePos_cases {g : E →ᴬ[ℝ] ℝ} {K : Set E}
    (hK : IsExposed ℝ {x : E | 0 ≤ g x} K) (hne : K.Nonempty) :
    K = {x : E | 0 ≤ g x} ∨ K = {x : E | g x = 0} := by
  by_cases hex : ∃ x ∈ K, 0 < g x
  · left
    obtain ⟨x, hxK, hgx⟩ := hex
    refine Subset.antisymm hK.subset fun y hy ↦ ?_
    by_cases hxy : y = x
    · rwa [hxy]
    let ε : ℝ := g x / (|g y - g x| + 1)
    have hεpos : 0 < ε := div_pos hgx (by positivity)
    let z : E := x + ε • (x - y)
    have hgz : 0 ≤ g z := by
      have h1 := g.toAffineMap.apply_lineMap y x (1 + ε)
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, smul_eq_mul,
        smul_eq_mul] at h1
      change g ((1 - (1 + ε)) • y + (1 + ε) • x) = (1 - (1 + ε)) * g y + (1 + ε) * g x at h1
      have hz_eq : (1 - (1 + ε)) • y + (1 + ε) • x = z := by
        simp only [z]
        rw [add_smul, one_smul, smul_sub, sub_add_cancel_left, neg_smul]
        abel
      rw [hz_eq] at h1
      have hbd : ε * |g y - g x| < g x := by
        have hden : 0 < |g y - g x| + 1 := by positivity
        have : ε * (|g y - g x| + 1) = g x := div_mul_cancel₀ _ hden.ne'
        nlinarith
      have hle := le_abs_self (g y - g x)
      nlinarith
    have hxseg : x ∈ openSegment ℝ y z := by
      have hden : 0 < 1 + ε := by linarith
      refine ⟨ε / (1 + ε), 1 / (1 + ε), div_pos hεpos hden, div_pos zero_lt_one hden, by
        field_simp [hden.ne']; ring, ?_⟩
      simp only [z, smul_add, smul_sub, smul_smul]
      have h1 : ε / (1 + ε) - 1 / (1 + ε) * ε = 0 := by field_simp [hden.ne']; ring
      have h2 : 1 / (1 + ε) + 1 / (1 + ε) * ε = 1 := by field_simp [hden.ne']
      calc
        (ε / (1 + ε)) • y + ((1 / (1 + ε)) • x + ((1 / (1 + ε) * ε) • x - (1 / (1 + ε) * ε) • y))
            = (ε / (1 + ε) - 1 / (1 + ε) * ε) • y + (1 / (1 + ε) + 1 / (1 + ε) * ε) • x := by
              rw [sub_smul, add_smul]; abel
        _ = x := by rw [h1, h2, zero_smul, one_smul, zero_add]
    exact hK.isExtreme.left_mem_of_mem_openSegment hy hgz hxK hxseg
  · right
    push Not at hex
    have hsub0 : K ⊆ {x : E | g x = 0} := fun x hx ↦
      le_antisymm (hex x hx) (hK.subset hx)
    have hK0 : IsExposed ℝ {x : E | g x = 0} K :=
      isExposed_of_subset_of_isExposed hK hsub0 (fun _ h ↦ h.ge)
    exact isExposed_hyperplane_eq hK0 hne

private lemma isExposed_halfspaceNeg_cases {g : E →ᴬ[ℝ] ℝ} {K : Set E}
    (hK : IsExposed ℝ {x : E | g x ≤ 0} K) (hne : K.Nonempty) :
    K = {x : E | g x ≤ 0} ∨ K = {x : E | g x = 0} := by
  have hK' : IsExposed ℝ {x : E | 0 ≤ (-g) x} K := by
    convert hK using 1; ext x; simp
  rcases isExposed_halfspacePos_cases hK' hne with h | h
  · left; convert h using 1; ext x; simp
  · right; convert h using 1; ext x; simp

lemma isExposed_sliceZero_of_nonpos {C : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hle : ∀ x ∈ C, g x ≤ 0) : IsExposed ℝ C (sliceZero C g) := by
  intro hne
  obtain ⟨z, hzC, hgz⟩ := hne
  refine ⟨g.contLinear, Set.ext fun x ↦ ?_⟩
  have hlin : ∀ u : E, g.contLinear u = g u - g 0 := fun u ↦ by
    have h := g.contLinear_apply_vsub u 0
    simpa [vsub_eq_sub] using h
  constructor
  · rintro ⟨hxC, hgx⟩
    refine ⟨hxC, fun y hyC ↦ ?_⟩
    rw [hlin y, hlin x, hgx]
    linarith [hle y hyC]
  · rintro ⟨hxC, hmax⟩
    refine ⟨hxC, le_antisymm (hle x hxC) ?_⟩
    have h := hmax z hzC
    rw [hlin z, hlin x, hgz] at h
    linarith

lemma isExposed_sliceZero_of_nonneg {C : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hge : ∀ x ∈ C, 0 ≤ g x) : IsExposed ℝ C (sliceZero C g) := by
  have h := isExposed_sliceZero_of_nonpos (C := C) (g := -g) (fun x hx ↦ by
    change -g x ≤ 0; linarith [hge x hx])
  convert h using 1
  ext x
  simp [sliceZero]

private lemma mem_slice_of_inter_halfspace {𝒞 : Set (Set E)} (h𝒞 : IsPolytopalComplex 𝒞)
    {F : Set E} (hF : F ∈ 𝒞) {g : E →ᴬ[ℝ] ℝ} :
    ((slicePos F g).Nonempty → slicePos F g ∈ slicePolytopalComplex 𝒞 g) ∧
    ((sliceNeg F g).Nonempty → sliceNeg F g ∈ slicePolytopalComplex 𝒞 g) ∧
    ((sliceZero F g).Nonempty → sliceZero F g ∈ slicePolytopalComplex 𝒞 g) := by
  by_cases hs : IsSplitBy F g
  · refine ⟨fun _ ↦ Or.inr (mem_iUnion₂.mpr ⟨F, ⟨hF, hs⟩, by simp⟩),
      fun _ ↦ Or.inr (mem_iUnion₂.mpr ⟨F, ⟨hF, hs⟩, by simp⟩),
      fun _ ↦ Or.inr (mem_iUnion₂.mpr ⟨F, ⟨hF, hs⟩, by simp⟩)⟩
  · have hsign : (∀ x ∈ F, 0 ≤ g x) ∨ (∀ x ∈ F, g x ≤ 0) := by
      by_contra h
      push Not at h
      obtain ⟨⟨y, hy, hgy⟩, ⟨x, hx, hgx⟩⟩ := h
      exact hs ⟨⟨x, hx, hgx⟩, ⟨y, hy, hgy⟩⟩
    have hnot_split_sub : ∀ G : Set E, G ⊆ F → ¬ IsSplitBy G g := fun G hGF hG ↦
      hs ⟨let ⟨x, hx, h⟩ := hG.1; ⟨x, hGF hx, h⟩, let ⟨y, hy, h⟩ := hG.2; ⟨y, hGF hy, h⟩⟩
    rcases hsign with hge | hle
    · have hpos : slicePos F g = F :=
        Subset.antisymm (fun _ h ↦ h.1) (fun x hx ↦ ⟨hx, hge x hx⟩)
      have hneg : sliceNeg F g = sliceZero F g := by
        ext x; exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, le_antisymm h (hge x hx)⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h.le⟩⟩
      have h0 : (sliceZero F g).Nonempty → sliceZero F g ∈ slicePolytopalComplex 𝒞 g := fun hne ↦
        Or.inl ⟨h𝒞.face_mem F hF _ (isExposed_sliceZero_of_nonneg hge) hne,
          hnot_split_sub _ (fun _ h ↦ h.1)⟩
      exact ⟨fun _ ↦ by rw [hpos]; exact Or.inl ⟨hF, hs⟩,
        fun hne ↦ by rw [hneg] at hne ⊢; exact h0 hne, h0⟩
    · have hneg : sliceNeg F g = F :=
        Subset.antisymm (fun _ h ↦ h.1) (fun x hx ↦ ⟨hx, hle x hx⟩)
      have hpos : slicePos F g = sliceZero F g := by
        ext x; exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, le_antisymm (hle x hx) h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h.ge⟩⟩
      have h0 : (sliceZero F g).Nonempty → sliceZero F g ∈ slicePolytopalComplex 𝒞 g := fun hne ↦
        Or.inl ⟨h𝒞.face_mem F hF _ (isExposed_sliceZero_of_nonpos hle) hne,
          hnot_split_sub _ (fun _ h ↦ h.1)⟩
      exact ⟨fun hne ↦ by rw [hpos] at hne ⊢; exact h0 hne,
        fun _ ↦ by rw [hneg]; exact Or.inl ⟨hF, hs⟩, h0⟩

private lemma isExposed_inter_of_isExposed_left {A B H : Set E}
    (hAB : IsExposed ℝ A B) : IsExposed ℝ (A ∩ H) (B ∩ H) := by
  intro hne
  obtain ⟨l, hl⟩ := hAB (hne.mono inter_subset_left)
  refine ⟨l, Set.ext fun x ↦ ?_⟩
  constructor
  · rintro ⟨hxB, hxH⟩
    have hx' : x ∈ {x ∈ A | ∀ y ∈ A, l y ≤ l x} := hl ▸ hxB
    exact ⟨⟨hx'.1, hxH⟩, fun y hy ↦ hx'.2 y hy.1⟩
  · rintro ⟨⟨hxA, hxH⟩, hmax⟩
    refine ⟨?_, hxH⟩
    rw [hl]
    refine ⟨hxA, fun y hyA ↦ ?_⟩
    obtain ⟨z, hzB, hzH⟩ := hne
    have hz' : z ∈ {x ∈ A | ∀ y ∈ A, l y ≤ l x} := hl ▸ hzB
    exact (hz'.2 y hyA).trans (hmax z ⟨hz'.1, hzH⟩)

/-- Slicing a polytopal complex by any continuous affine functional yields a polytopal complex. -/
theorem IsPolytopalComplex.slice {𝒞 : Set (Set E)} (h𝒞 : IsPolytopalComplex 𝒞)
    (g : E →ᴬ[ℝ] ℝ) : IsPolytopalComplex (slicePolytopalComplex 𝒞 g) := by
  have hHp : IsConvexPolyhedron {x : E | 0 ≤ g x} := isConvexPolyhedron_halfspacePos g
  have hHn : IsConvexPolyhedron {x : E | g x ≤ 0} := isConvexPolyhedron_halfspaceNeg g
  have hH0 : IsConvexPolyhedron {x : E | g x = 0} := isConvexPolyhedron_hyperplane g
  have hHp_cl : IsClosed {x : E | 0 ≤ g x} := isClosed_le continuous_const g.continuous
  have hHn_cl : IsClosed {x : E | g x ≤ 0} := isClosed_le g.continuous continuous_const
  have hH0_cl : IsClosed {x : E | g x = 0} := isClosed_eq g.continuous continuous_const
  have hfin : (slicePolytopalComplex 𝒞 g).Finite := by
    refine (h𝒞.finite.subset (show {C ∈ 𝒞 | ¬ IsSplitBy C g} ⊆ 𝒞 from fun _ h ↦ h.1)).union ?_
    refine (h𝒞.finite.subset
      (show {C ∈ 𝒞 | IsSplitBy C g} ⊆ 𝒞 from fun _ h ↦ h.1)).biUnion fun C _ ↦ ?_
    exact ((Set.finite_singleton _).insert _).insert _
  refine ⟨hfin, ?_, ?_, ?_, ?_, ?_⟩
  · rintro D (⟨hD, -⟩ | hD)
    · exact h𝒞.isConvexPolyhedron D hD
    · obtain ⟨C, ⟨hC, -⟩, rfl | rfl | rfl⟩ := mem_iUnion₂.mp hD
      · exact (h𝒞.isConvexPolyhedron C hC).inter hHp
      · exact (h𝒞.isConvexPolyhedron C hC).inter hHn
      · exact (h𝒞.isConvexPolyhedron C hC).inter hH0
  · rintro D (⟨hD, -⟩ | hD)
    · exact h𝒞.isCompact D hD
    · obtain ⟨C, ⟨hC, -⟩, rfl | rfl | rfl⟩ := mem_iUnion₂.mp hD
      · exact (h𝒞.isCompact C hC).inter_right hHp_cl
      · exact (h𝒞.isCompact C hC).inter_right hHn_cl
      · exact (h𝒞.isCompact C hC).inter_right hH0_cl
  · rintro D (⟨hD, -⟩ | hD)
    · exact h𝒞.nonempty D hD
    · obtain ⟨C, ⟨hC, hs⟩, rfl | rfl | rfl⟩ := mem_iUnion₂.mp hD
      · exact slicePos_nonempty_of_isSplitBy hs
      · exact sliceNeg_nonempty_of_isSplitBy hs
      · exact sliceZero_nonempty_of_isSplitBy (h𝒞.isConvexPolyhedron C hC).convex hs
  · rintro D (⟨hD, hnot⟩ | hD) G hG hGne
    · refine Or.inl ⟨h𝒞.face_mem D hD G hG hGne, fun hGs ↦ hnot ?_⟩
      exact ⟨let ⟨x, hx, h⟩ := hGs.1; ⟨x, hG.subset hx, h⟩,
        let ⟨y, hy, h⟩ := hGs.2; ⟨y, hG.subset hy, h⟩⟩
    · obtain ⟨C, ⟨hC, -⟩, rfl | rfl | rfl⟩ := mem_iUnion₂.mp hD
      · obtain ⟨F, K, hF, hK, hFne, hKne, rfl⟩ :=
          hG.exists_inter_of_isConvexPolyhedron (h𝒞.isConvexPolyhedron C hC) hHp hGne
        have hF𝒞 := h𝒞.face_mem C hC F hF hFne
        rcases isExposed_halfspacePos_cases hK hKne with rfl | rfl
        · exact (mem_slice_of_inter_halfspace h𝒞 hF𝒞).1 hGne
        · exact (mem_slice_of_inter_halfspace h𝒞 hF𝒞).2.2 hGne
      · obtain ⟨F, K, hF, hK, hFne, hKne, rfl⟩ :=
          hG.exists_inter_of_isConvexPolyhedron (h𝒞.isConvexPolyhedron C hC) hHn hGne
        have hF𝒞 := h𝒞.face_mem C hC F hF hFne
        rcases isExposed_halfspaceNeg_cases hK hKne with rfl | rfl
        · exact (mem_slice_of_inter_halfspace h𝒞 hF𝒞).2.1 hGne
        · exact (mem_slice_of_inter_halfspace h𝒞 hF𝒞).2.2 hGne
      · obtain ⟨F, K, hF, hK, hFne, hKne, rfl⟩ :=
          hG.exists_inter_of_isConvexPolyhedron (h𝒞.isConvexPolyhedron C hC) hH0 hGne
        have hF𝒞 := h𝒞.face_mem C hC F hF hFne
        rw [isExposed_hyperplane_eq hK hKne] at hGne ⊢
        exact (mem_slice_of_inter_halfspace h𝒞 hF𝒞).2.2 hGne
  · have haux_unsplit : ∀ C ∈ 𝒞, ¬ IsSplitBy C g → ∀ H : Set E,
        (H = {x : E | 0 ≤ g x} ∨ H = {x : E | g x ≤ 0} ∨ H = {x : E | g x = 0}) →
        IsExposed ℝ C (C ∩ H) := fun C _ hnot H hH ↦ by
      have hsign : (∀ x ∈ C, 0 ≤ g x) ∨ (∀ x ∈ C, g x ≤ 0) := by
        by_contra h; push Not at h
        obtain ⟨⟨y, hy, hgy⟩, ⟨x, hx, hgx⟩⟩ := h
        exact hnot ⟨⟨x, hx, hgx⟩, ⟨y, hy, hgy⟩⟩
      rcases hsign with hge | hle <;> rcases hH with rfl | rfl | rfl
      · rw [inter_eq_left.mpr fun x hx ↦ hge x hx]
      · have : C ∩ {x : E | g x ≤ 0} = sliceZero C g := by
          ext x; exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, le_antisymm h (hge x hx)⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h.le⟩⟩
        rw [this]; exact isExposed_sliceZero_of_nonneg hge
      · exact isExposed_sliceZero_of_nonneg hge
      · have : C ∩ {x : E | 0 ≤ g x} = sliceZero C g := by
          ext x; exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, le_antisymm (hle x hx) h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h.ge⟩⟩
        rw [this]; exact isExposed_sliceZero_of_nonpos hle
      · rw [inter_eq_left.mpr fun x hx ↦ hle x hx]
      · exact isExposed_sliceZero_of_nonpos hle
    have haux_piece : ∀ C ∈ 𝒞, ∀ H₁ H₂ : Set E,
        (H₁ = {x : E | 0 ≤ g x} ∨ H₁ = {x : E | g x ≤ 0} ∨ H₁ = {x : E | g x = 0}) →
        (H₂ = Set.univ ∨ H₂ = {x : E | 0 ≤ g x} ∨ H₂ = {x : E | g x ≤ 0} ∨
          H₂ = {x : E | g x = 0}) →
        IsExposed ℝ (C ∩ H₁) ((C ∩ H₁) ∩ H₂) := fun C _ H₁ H₂ hH₁ hH₂ ↦ by
      rcases hH₂ with rfl | rfl | rfl | rfl
      · rw [inter_univ]
      · rcases hH₁ with rfl | rfl | rfl
        · rw [inter_assoc, inter_self]
        · have : (C ∩ {x | g x ≤ 0}) ∩ {x | 0 ≤ g x} = sliceZero (C ∩ {x | g x ≤ 0}) g := by
            ext x
            exact ⟨fun ⟨⟨hxC, hle⟩, hge⟩ ↦ ⟨⟨hxC, hle⟩, le_antisymm hle hge⟩,
              fun ⟨⟨hxC, hle⟩, heq⟩ ↦ ⟨⟨hxC, hle⟩, heq.ge⟩⟩
          rw [this]; exact isExposed_sliceZero_of_nonpos fun _ h ↦ h.2
        · rw [inter_eq_left.mpr (show C ∩ {x | g x = 0} ⊆ {x | 0 ≤ g x} from fun _ h ↦ h.2.ge)]
      · rcases hH₁ with rfl | rfl | rfl
        · have : (C ∩ {x | 0 ≤ g x}) ∩ {x | g x ≤ 0} = sliceZero (C ∩ {x | 0 ≤ g x}) g := by
            ext x
            exact ⟨fun ⟨⟨hxC, hge⟩, hle⟩ ↦ ⟨⟨hxC, hge⟩, le_antisymm hle hge⟩,
              fun ⟨⟨hxC, hge⟩, heq⟩ ↦ ⟨⟨hxC, hge⟩, heq.le⟩⟩
          rw [this]; exact isExposed_sliceZero_of_nonneg fun _ h ↦ h.2
        · rw [inter_assoc, inter_self]
        · rw [inter_eq_left.mpr (show C ∩ {x | g x = 0} ⊆ {x | g x ≤ 0} from fun _ h ↦ h.2.le)]
      · rcases hH₁ with rfl | rfl | rfl
        · exact isExposed_sliceZero_of_nonneg fun _ h ↦ h.2
        · exact isExposed_sliceZero_of_nonpos fun _ h ↦ h.2
        · rw [inter_assoc, inter_self]
    have hrepr : ∀ D ∈ slicePolytopalComplex 𝒞 g, ∃ C ∈ 𝒞, ∃ H : Set E,
        (H = Set.univ ∨ H = {x : E | 0 ≤ g x} ∨ H = {x : E | g x ≤ 0} ∨ H = {x : E | g x = 0}) ∧
        D = C ∩ H := by
      rintro D (⟨hD, -⟩ | hD)
      · exact ⟨D, hD, Set.univ, Or.inl rfl, (inter_univ D).symm⟩
      · obtain ⟨C, ⟨hC, -⟩, rfl | rfl | rfl⟩ := mem_iUnion₂.mp hD
        · exact ⟨C, hC, _, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨C, hC, _, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨C, hC, _, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    intro D₁ hD₁ D₂ hD₂
    obtain ⟨C₂, hC₂, H₂, hH₂, rfl⟩ := hrepr D₂ hD₂
    rcases hD₁ with ⟨hD₁, hnot₁⟩ | hD₁
    · have h1 : IsExposed ℝ D₁ (D₁ ∩ C₂) := h𝒞.inter_isExposed D₁ hD₁ C₂ hC₂
      have h2 : IsExposed ℝ D₁ (D₁ ∩ H₂) := by
        rcases hH₂ with rfl | hH₂'
        · rw [inter_univ]
        · exact haux_unsplit D₁ hD₁ hnot₁ H₂ hH₂'
      have heq : D₁ ∩ (C₂ ∩ H₂) = (D₁ ∩ C₂) ∩ (D₁ ∩ H₂) := by
        ext x; simp only [mem_inter_iff]; tauto
      rw [heq]
      exact h1.inter h2
    · obtain ⟨C₁, ⟨hC₁, -⟩, hD₁eq⟩ := mem_iUnion₂.mp hD₁
      have hH₁ : ∃ H₁ : Set E,
          (H₁ = {x : E | 0 ≤ g x} ∨ H₁ = {x : E | g x ≤ 0} ∨ H₁ = {x : E | g x = 0}) ∧
          D₁ = C₁ ∩ H₁ := by
        rcases hD₁eq with rfl | rfl | rfl
        · exact ⟨_, Or.inl rfl, rfl⟩
        · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩
      obtain ⟨H₁, hH₁, rfl⟩ := hH₁
      have h1 : IsExposed ℝ (C₁ ∩ H₁) ((C₁ ∩ C₂) ∩ H₁) :=
        isExposed_inter_of_isExposed_left (h𝒞.inter_isExposed C₁ hC₁ C₂ hC₂)
      have h2 : IsExposed ℝ (C₁ ∩ H₁) ((C₁ ∩ H₁) ∩ H₂) :=
        haux_piece C₁ hC₁ H₁ H₂ hH₁ hH₂
      have heq : (C₁ ∩ H₁) ∩ (C₂ ∩ H₂) = ((C₁ ∩ C₂) ∩ H₁) ∩ ((C₁ ∩ H₁) ∩ H₂) := by
        ext x; simp only [mem_inter_iff]; tauto
      rw [heq]
      exact h1.inter h2

end PolytopalComplex

/-! ### 2. Dimension Lemmas and Combinatorial Ball Structure of Split-Cell Lower Faces -/

section SplitCellCombinatorics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Intermediate cell family during sequential hyperplane slicing: cells in `S` remain unsplit,
while split cells in `{C ∈ 𝒞 | IsSplitBy C g} \ S` have already been replaced by `C⁺, C⁻, C⁰`. -/
@[expose] def partialSlice (𝒞 : Set (Set E)) (g : E →ᴬ[ℝ] ℝ) (S : Set (Set E)) : Set (Set E) :=
  {C ∈ 𝒞 | ¬ IsSplitBy C g} ∪ S ∪
    ⋃ C ∈ {C ∈ 𝒞 | IsSplitBy C g} \ S,
      ({slicePos C g, sliceNeg C g, sliceZero C g} : Set (Set E))

/-- Upward-closed-in-dimension invariant for the remaining unsplit cells `S`. -/
@[expose] def UpwardDim (𝒞 : Set (Set E)) (g : E →ᴬ[ℝ] ℝ) (S : Set (Set E)) : Prop :=
  ∀ C ∈ S, ∀ D ∈ 𝒞, IsSplitBy D g → D ∉ S →
    Module.finrank ℝ (affineSpan ℝ D).direction ≤ Module.finrank ℝ (affineSpan ℝ C).direction

lemma partialSlice_splitSet (𝒞 : Set (Set E)) (g : E →ᴬ[ℝ] ℝ) :
    partialSlice 𝒞 g {C ∈ 𝒞 | IsSplitBy C g} = 𝒞 := by
  ext X
  simp only [partialSlice, sdiff_self, mem_union, mem_ofPred_eq, mem_iUnion, mem_empty_iff_false,
    IsEmpty.exists_iff, exists_const, or_false]
  tauto

lemma partialSlice_empty (𝒞 : Set (Set E)) (g : E →ᴬ[ℝ] ℝ) :
    partialSlice 𝒞 g ∅ = slicePolytopalComplex 𝒞 g := by
  ext X
  simp [partialSlice, slicePolytopalComplex]

lemma partialSlice_finite {𝒞 : Set (Set E)} (h𝒞 : 𝒞.Finite)
    (g : E →ᴬ[ℝ] ℝ) {S : Set (Set E)} (hS : S ⊆ {C ∈ 𝒞 | IsSplitBy C g}) :
    (partialSlice 𝒞 g S).Finite := by
  refine ((h𝒞.subset (show {C ∈ 𝒞 | ¬ IsSplitBy C g} ⊆ 𝒞 from fun _ h ↦ h.1)).union
    (h𝒞.subset fun _ h ↦ (hS h).1)).union ?_
  refine (h𝒞.subset
    (show {C ∈ 𝒞 | IsSplitBy C g} \ S ⊆ 𝒞 from fun _ h ↦ h.1.1)).biUnion fun C _ ↦ ?_
  exact ((Set.finite_singleton _).insert _).insert _

lemma affineSpan_slicePos_eq {C : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hC : Convex ℝ C) (hs : IsSplitBy C g) :
    affineSpan ℝ (slicePos C g) = affineSpan ℝ C := by
  refine le_antisymm (affineSpan_mono ℝ fun _ h ↦ h.1) (affineSpan_le.mpr fun w hw ↦ ?_)
  by_cases hgw : 0 ≤ g w
  · exact subset_affineSpan ℝ _ ⟨hw, hgw⟩
  · push Not at hgw
    obtain ⟨⟨x, hx, hgx⟩, _⟩ := hs
    obtain ⟨z, ⟨a, b, ha, hb, hab, hz_eq⟩, hzC, hgz⟩ := exists_zero_openSegment hC hx hw hgx hgw
    have hx_mem : x ∈ affineSpan ℝ (slicePos C g) := subset_affineSpan ℝ _ ⟨hx, hgx.le⟩
    have hz_mem : z ∈ affineSpan ℝ (slicePos C g) := subset_affineSpan ℝ _ ⟨hzC, hgz.ge⟩
    have hdir : (1 / a) • (z -ᵥ x) ∈ (affineSpan ℝ (slicePos C g)).direction :=
      Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hz_mem hx_mem)
    have hw_eq : (1 / a) • (z -ᵥ x) +ᵥ x = w := by
      rw [vadd_eq_add, vsub_eq_sub, ← hz_eq]
      have ha' : a ≠ 0 := ha.ne'
      have hb_eq : b = 1 - a := by linarith
      rw [smul_sub, smul_add, smul_smul, smul_smul, one_div_mul_cancel ha', one_smul]
      have hcoef : 1 / a * b - 1 / a + 1 = 0 := by rw [hb_eq]; field_simp [ha']; ring
      calc
        w + (1 / a * b) • x - (1 / a) • x + x
            = w + (1 / a * b - 1 / a + 1) • x := by rw [add_smul, sub_smul, one_smul]; abel
        _ = w := by rw [hcoef, zero_smul, add_zero]
    rw [← hw_eq]
    exact AffineSubspace.vadd_mem_of_mem_direction hdir hx_mem

lemma affineSpan_sliceNeg_eq {C : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hC : Convex ℝ C) (hs : IsSplitBy C g) :
    affineSpan ℝ (sliceNeg C g) = affineSpan ℝ C := by
  have hs' : IsSplitBy C (-g) :=
    ⟨let ⟨y, hy, h⟩ := hs.2; ⟨y, hy, by change 0 < -g y; linarith⟩,
      let ⟨x, hx, h⟩ := hs.1; ⟨x, hx, by change -g x < 0; linarith⟩⟩
  have heq : sliceNeg C g = slicePos C (-g) := by ext x; simp [sliceNeg, slicePos]
  rw [heq]
  exact affineSpan_slicePos_eq hC hs'

variable [FiniteDimensional ℝ E]

lemma one_le_finrank_of_isSplitBy {C : Set E} {g : E →ᴬ[ℝ] ℝ} (hs : IsSplitBy C g) :
    1 ≤ Module.finrank ℝ (affineSpan ℝ C).direction := by
  obtain ⟨⟨x, hx, hgx⟩, ⟨y, hy, hgy⟩⟩ := hs
  have hv_mem : x -ᵥ y ∈ (affineSpan ℝ C).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hx) (subset_affineSpan ℝ C hy)
  have hv_ne : (⟨x -ᵥ y, hv_mem⟩ : (affineSpan ℝ C).direction) ≠ 0 := by
    intro h
    have hxy : x -ᵥ y = 0 := congrArg Subtype.val h
    have heq : x = y := vsub_eq_zero_iff_eq.mp hxy
    linarith [heq ▸ hgx]
  have hnt : Nontrivial (affineSpan ℝ C).direction := ⟨⟨_, 0, hv_ne⟩⟩
  exact Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr hnt)

private lemma exists_ball_in_C_of_convex {C : Set E} (hC : Convex ℝ C) (hCne : C.Nonempty) :
    ∃ u ∈ C, ∃ r : ℝ, 0 < r ∧
      ∀ v ∈ (affineSpan ℝ C).direction, ‖v‖ < r → u + v ∈ C := by
  obtain ⟨u, hu⟩ := hCne.intrinsicInterior hC
  rw [mem_intrinsicInterior] at hu
  obtain ⟨⟨y, hy_span⟩, hy_int, hy_eq⟩ := hu
  change y = u at hy_eq
  subst hy_eq
  have hyC : y ∈ C := interior_subset (s := ((↑) ⁻¹' C : Set (affineSpan ℝ C))) hy_int
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_interior (s := ((↑) ⁻¹' C : Set (affineSpan ℝ C))))
      ⟨y, hy_span⟩ hy_int
  refine ⟨y, hyC, r, hr, fun v hv hvr ↦ ?_⟩
  have hmem_span : y + v ∈ affineSpan ℝ C := by
    have := AffineSubspace.vadd_mem_of_mem_direction hv hy_span
    simpa [vadd_eq_add, add_comm] using this
  have hdist : dist (⟨y + v, hmem_span⟩ : affineSpan ℝ C) ⟨y, hy_span⟩ < r := by
    change dist (y + v) y < r
    simpa [dist_eq_norm] using hvr
  exact interior_subset (s := ((↑) ⁻¹' C : Set (affineSpan ℝ C))) (hball hdist)

private lemma direction_affineSpan_sliceZero_eq {C : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hC : Convex ℝ C) (hs : IsSplitBy C g) :
    (affineSpan ℝ (sliceZero C g)).direction =
      (affineSpan ℝ C).direction ⊓ LinearMap.ker g.contLinear.toLinearMap := by
  refine le_antisymm ?_ ?_
  · refine le_inf (AffineSubspace.direction_le (affineSpan_mono ℝ fun _ h ↦ h.1)) ?_
    rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
    rintro v ⟨a, ha, b, hb, rfl⟩
    change g.contLinear (a -ᵥ b) = 0
    rw [g.contLinear_apply_vsub, vsub_eq_sub, ha.2, hb.2, sub_self]
  · obtain ⟨u, huC, r, hr, hball⟩ := exists_ball_in_C_of_convex hC (hs.1.imp fun _ h ↦ h.1)
    have hz_ball : ∃ z ∈ C, g z = 0 ∧ ∃ r' : ℝ, 0 < r' ∧
        ∀ v ∈ (affineSpan ℝ C).direction, ‖v‖ < r' → z + v ∈ C := by
      rcases lt_trichotomy (g u) 0 with hgu | hgu | hgu
      · obtain ⟨⟨x, hxC, hgx⟩, _⟩ := hs
        obtain ⟨z, ⟨a, b, ha, hb, hab, hz_eq⟩, hzC, hgz⟩ :=
          exists_zero_openSegment hC hxC huC hgx hgu
        refine ⟨z, hzC, hgz, a * r, mul_pos ha hr, fun v hv hvr ↦ ?_⟩
        have hv' : a⁻¹ • v ∈ (affineSpan ℝ C).direction := Submodule.smul_mem _ _ hv
        have hnorm : ‖a⁻¹ • v‖ < r := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
          have : a * (a⁻¹ * ‖v‖) < a * r := by
            rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]; exact hvr
          exact lt_of_mul_lt_mul_left this ha.le
        have hu_mem : u + a⁻¹ • v ∈ C := hball _ hv' hnorm
        have hzv : z + v = a • (u + a⁻¹ • v) + b • x := by
          rw [← hz_eq, smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]; abel
        rw [hzv]
        exact hC hu_mem hxC ha.le hb.le hab
      · exact ⟨u, huC, hgu, r, hr, hball⟩
      · obtain ⟨_, ⟨y, hyC, hgy⟩⟩ := hs
        obtain ⟨z, ⟨a, b, ha, hb, hab, hz_eq⟩, hzC, hgz⟩ :=
          exists_zero_openSegment hC huC hyC hgu hgy
        refine ⟨z, hzC, hgz, b * r, mul_pos hb hr, fun v hv hvr ↦ ?_⟩
        have hv' : b⁻¹ • v ∈ (affineSpan ℝ C).direction := Submodule.smul_mem _ _ hv
        have hnorm : ‖b⁻¹ • v‖ < r := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
          have : b * (b⁻¹ * ‖v‖) < b * r := by
            rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]; exact hvr
          exact lt_of_mul_lt_mul_left this hb.le
        have hu_mem : u + b⁻¹ • v ∈ C := hball _ hv' hnorm
        have hzv : z + v = a • y + b • (u + b⁻¹ • v) := by
          rw [← hz_eq, smul_add, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]; abel
        rw [hzv]
        exact hC hyC hu_mem ha.le hb.le hab
    obtain ⟨z, hzC, hgz, r', hr', hball'⟩ := hz_ball
    intro v ⟨hv_dir, hv_ker⟩
    by_cases hv0 : v = 0
    · rw [hv0]; exact Submodule.zero_mem _
    · let c : ℝ := r' / (2 * ‖v‖)
      have hc : 0 < c := div_pos hr' (mul_pos two_pos (norm_pos_iff.mpr hv0))
      have hnorm : ‖c • v‖ < r' := by
        rw [norm_smul, Real.norm_of_nonneg hc.le]
        have : c * ‖v‖ = r' / 2 := by
          dsimp only [c]; field_simp [(norm_pos_iff.mpr hv0).ne']
        linarith
      have hzvC : z + c • v ∈ C := hball' (c • v) (Submodule.smul_mem _ _ hv_dir) hnorm
      have hgzv : g (z + c • v) = 0 := by
        have h1 := g.contLinear_apply_vsub (z + c • v) z
        rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left] at h1
        have hker : g.contLinear (c • v) = 0 := by
          rw [map_smul]; change c • g.contLinear.toLinearMap v = 0
          rw [LinearMap.mem_ker.mp hv_ker, smul_zero]
        linarith
      have hcv_mem : c • v ∈ (affineSpan ℝ (sliceZero C g)).direction := by
        have h := AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ (sliceZero C g) ⟨hzvC, hgzv⟩)
          (subset_affineSpan ℝ (sliceZero C g) ⟨hzC, hgz⟩)
        simpa [vsub_eq_sub] using h
      have hv_eq : v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      rw [hv_eq]
      exact Submodule.smul_mem _ _ hcv_mem

lemma finrank_sliceZero_add_one {C : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hC : Convex ℝ C) (hs : IsSplitBy C g) :
    Module.finrank ℝ (affineSpan ℝ (sliceZero C g)).direction + 1 =
      Module.finrank ℝ (affineSpan ℝ C).direction := by
  set W := (affineSpan ℝ C).direction
  let φ : W →ₗ[ℝ] ℝ := g.contLinear.toLinearMap.domRestrict W
  have hker_eq : (LinearMap.ker φ).map W.subtype =
      W ⊓ LinearMap.ker g.contLinear.toLinearMap := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf]
    constructor
    · rintro ⟨⟨u, hu⟩, hφu, rfl⟩; exact ⟨hu, hφu⟩
    · rintro ⟨hvW, hvker⟩; exact ⟨⟨v, hvW⟩, hvker, rfl⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) =
      Module.finrank ℝ (affineSpan ℝ (sliceZero C g)).direction := by
    rw [direction_affineSpan_sliceZero_eq hC hs, ← hker_eq]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective W.subtype Subtype.val_injective (LinearMap.ker φ))
  have hrange_top : LinearMap.range φ = ⊤ := by
    obtain ⟨⟨x, hx, hgx⟩, ⟨y, hy, hgy⟩⟩ := hs
    have hv_mem : x -ᵥ y ∈ W :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hx) (subset_affineSpan ℝ C hy)
    have hval : φ ⟨x -ᵥ y, hv_mem⟩ = g x - g y := by
      change g.contLinear (x -ᵥ y) = g x - g y
      rw [g.contLinear_apply_vsub, vsub_eq_sub]
    have hne : g x - g y ≠ 0 := by linarith
    refine eq_top_iff.mpr fun t _ ↦ ?_
    refine ⟨(t / (g x - g y)) • ⟨x -ᵥ y, hv_mem⟩, ?_⟩
    rw [map_smul, hval, smul_eq_mul, div_mul_cancel₀ _ hne]
  have hrange_dim : Module.finrank ℝ (LinearMap.range φ) = 1 := by
    rw [hrange_top, finrank_top, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange_dim, hker_dim] at hrn
  omega

/-- Every proper exposed face of `slicePos C g` is either `sliceZero C g` or a piece of a proper
exposed face of `C` lying in `partialSlice 𝒞 g S`, provided no proper face of `C` lies in `S`. -/
lemma polytopeProperFaces_slicePos_sdiff_eq {𝒞 : Set (Set E)} (h𝒞 : IsPolytopalComplex 𝒞)
    {g : E →ᴬ[ℝ] ℝ} {S : Set (Set E)} (hS : S ⊆ {C ∈ 𝒞 | IsSplitBy C g})
    {C : Set E} (hCS : C ∈ S)
    (hmin : ∀ D ∈ S,
      Module.finrank ℝ (affineSpan ℝ C).direction ≤ Module.finrank ℝ (affineSpan ℝ D).direction) :
    {X ∈ partialSlice 𝒞 g S | X ⊂ C ∧ X ⊆ slicePos C g} =
      polytopeProperFaces (slicePos C g) \ {sliceZero C g} := by
  have hC : C ∈ 𝒞 := (hS hCS).1
  have hsC : IsSplitBy C g := (hS hCS).2
  have hCpoly := h𝒞.isConvexPolyhedron C hC
  have hHp : IsConvexPolyhedron {x : E | 0 ≤ g x} := isConvexPolyhedron_halfspacePos g
  have hnotS_proper : ∀ D ∈ polytopeProperFaces C, D ∉ S := fun D hD hDS ↦ by
    have hlt := finrank_direction_lt_of_isExposed_ssubset hCpoly hD.1 hD.2.1 hD.2.2
    linarith [hmin D hDS]
  ext X
  simp only [mem_ofPred_eq, mem_sdiff, mem_polytopeProperFaces_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hXP, hXC, hXpos⟩
    have hXne : X.Nonempty := by
      rcases hXP with (⟨hX𝒞, -⟩ | hXS) | hXpiece
      · exact h𝒞.nonempty X hX𝒞
      · exact h𝒞.nonempty X (hS hXS).1
      · obtain ⟨D, ⟨⟨hD𝒞, hsD⟩, -⟩, rfl | rfl | rfl⟩ := mem_iUnion₂.mp hXpiece
        · exact slicePos_nonempty_of_isSplitBy hsD
        · exact sliceNeg_nonempty_of_isSplitBy hsD
        · exact sliceZero_nonempty_of_isSplitBy (h𝒞.isConvexPolyhedron D hD𝒞).convex hsD
    have hX_ne_C0 : X ≠ sliceZero C g := fun h ↦ by
      rw [h] at hXP
      rcases hXP with (⟨h0, -⟩ | h0) | h0
      · exact sliceZero_notMem h𝒞 hC hsC h0
      · exact sliceZero_notMem h𝒞 hC hsC (hS h0).1
      · obtain ⟨D, ⟨⟨hD𝒞, hsD⟩, hDnS⟩, heq | heq | heq⟩ := mem_iUnion₂.mp h0
        · exact slicePos_ne_sliceZero hsD heq.symm
        · exact sliceNeg_ne_sliceZero hsD heq.symm
        · have h1 : C ⊆ D := eq_of_sliceZero_subset_inter h𝒞 hC hD𝒞 hsC (heq ▸ fun _ h ↦ h.1)
          have h2 : D ⊆ C := eq_of_sliceZero_subset_inter h𝒞 hD𝒞 hC hsD (heq.symm ▸ fun _ h ↦ h.1)
          exact hDnS ((Subset.antisymm h1 h2) ▸ hCS)
    have hX_ne_Cp : X ≠ slicePos C g := fun h ↦ by
      rw [h] at hXP
      rcases hXP with (⟨h0, -⟩ | h0) | h0
      · exact slicePos_notMem h𝒞 hC hsC h0
      · exact slicePos_notMem h𝒞 hC hsC (hS h0).1
      · obtain ⟨D, ⟨⟨hD𝒞, hsD⟩, hDnS⟩, heq | heq | heq⟩ := mem_iUnion₂.mp h0
        · have h0eq : sliceZero C g = sliceZero D g := by
            ext x
            constructor
            · rintro ⟨hxC, hgx⟩
              have hx : x ∈ slicePos D g := by rw [← heq]; exact ⟨hxC, hgx.ge⟩
              exact ⟨hx.1, hgx⟩
            · rintro ⟨hxD, hgx⟩
              have hx : x ∈ slicePos C g := by rw [heq]; exact ⟨hxD, hgx.ge⟩
              exact ⟨hx.1, hgx⟩
          have h1 := eq_of_sliceZero_subset_inter h𝒞 hC hD𝒞 hsC (h0eq ▸ fun _ h ↦ h.1)
          have h2 := eq_of_sliceZero_subset_inter h𝒞 hD𝒞 hC hsD (h0eq.symm ▸ fun _ h ↦ h.1)
          exact hDnS ((Subset.antisymm h1 h2) ▸ hCS)
        · exact slicePos_ne_sliceNeg hsC heq
        · exact slicePos_ne_sliceZero hsC heq
    have hX_exp : IsExposed ℝ (slicePos C g) X := by
      rcases hXP with (⟨hX𝒞, -⟩ | hXS) | hXpiece
      · have h1 := h𝒞.inter_isExposed C hC X hX𝒞
        rw [inter_eq_right.mpr hXC.subset] at h1
        exact isExposed_of_subset_of_isExposed h1 hXpos (fun _ h ↦ h.1)
      · exact False.elim (hnotS_proper X
          ⟨inter_eq_right.mpr hXC.subset ▸ h𝒞.inter_isExposed C hC X (hS hXS).1, hXne, hXC.ne⟩ hXS)
      · obtain ⟨D, ⟨⟨hD𝒞, hsD⟩, -⟩, rfl | rfl | rfl⟩ := mem_iUnion₂.mp hXpiece
        · have hDC : D ⊆ C := eq_of_sliceZero_subset_inter h𝒞 hD𝒞 hC hsD
            ((sliceZero_subset_slicePos D g).trans hXC.subset)
          have h1 := h𝒞.inter_isExposed C hC D hD𝒞
          rw [inter_eq_right.mpr hDC] at h1
          exact isExposed_inter_of_isExposed_left (H := {x : E | 0 ≤ g x}) h1
        · have hneg_zero : sliceNeg D g = sliceZero D g :=
            Subset.antisymm (fun x hx ↦ ⟨hx.1, le_antisymm hx.2 (hXpos hx).2⟩)
              (sliceZero_subset_sliceNeg D g)
          exact False.elim (sliceNeg_ne_sliceZero hsD hneg_zero)
        · have hDC : D ⊆ C := eq_of_sliceZero_subset_inter h𝒞 hD𝒞 hC hsD hXC.subset
          have h1 := h𝒞.inter_isExposed C hC D hD𝒞
          rw [inter_eq_right.mpr hDC] at h1
          have h2 : IsExposed ℝ (slicePos C g) (slicePos D g) :=
            isExposed_inter_of_isExposed_left (H := {x : E | 0 ≤ g x}) h1
          have hC0_eq : sliceZero (slicePos C g) g = sliceZero C g := by
            ext x; exact ⟨fun ⟨⟨hxC, _⟩, hgx⟩ ↦ ⟨hxC, hgx⟩, fun ⟨hxC, hgx⟩ ↦ ⟨⟨hxC, hgx.ge⟩, hgx⟩⟩
          have h3 : IsExposed ℝ (slicePos C g) (sliceZero C g) :=
            hC0_eq ▸ isExposed_sliceZero_of_nonneg (C := slicePos C g) fun _ h ↦ h.2
          have heq : sliceZero D g = slicePos D g ∩ sliceZero C g := by
            ext x
            exact ⟨fun ⟨hxD, hgx⟩ ↦ ⟨⟨hxD, hgx.ge⟩, ⟨hDC hxD, hgx⟩⟩,
              fun ⟨⟨hxD, _⟩, ⟨_, hgx⟩⟩ ↦ ⟨hxD, hgx⟩⟩
          rw [heq]; exact h2.inter h3
    exact ⟨⟨hX_exp, hXne, hX_ne_Cp⟩, hX_ne_C0⟩
  · rintro ⟨⟨hXexp, hXne, hXneCp⟩, hXne0⟩
    have hXssub : X ⊂ slicePos C g := ssubset_iff_subset_ne.mpr ⟨hXexp.subset, hXneCp⟩
    refine ⟨?_, hXssub.trans_subset (fun _ h ↦ h.1), hXexp.subset⟩
    obtain ⟨F, K, hF, hK, hFne, hKne, rfl⟩ :=
      hXexp.exists_inter_of_isConvexPolyhedron hCpoly hHp hXne
    have hF𝒞 : F ∈ 𝒞 := h𝒞.face_mem C hC F hF hFne
    have hFneC : F ≠ C := fun hFC ↦ by
      subst hFC
      rcases isExposed_halfspacePos_cases hK hKne with rfl | rfl
      · exact hXneCp rfl
      · exact hXne0 rfl
    have hFnS : F ∉ S := hnotS_proper F ⟨hF, hFne, hFneC⟩
    rcases isExposed_halfspacePos_cases hK hKne with rfl | rfl
    · by_cases hsF : IsSplitBy F g
      · exact Or.inr (mem_iUnion₂.mpr ⟨F, ⟨⟨hF𝒞, hsF⟩, hFnS⟩, Or.inl rfl⟩)
      · have hsign : (∀ x ∈ F, 0 ≤ g x) ∨ (∀ x ∈ F, g x ≤ 0) := by
          by_contra h; push Not at h
          obtain ⟨⟨y, hy, hgy⟩, ⟨x, hx, hgx⟩⟩ := h
          exact hsF ⟨⟨x, hx, hgx⟩, ⟨y, hy, hgy⟩⟩
        rcases hsign with hge | hle
        · have heq : F ∩ {x : E | 0 ≤ g x} = F := inter_eq_left.mpr fun x hx ↦ hge x hx
          rw [heq]; exact Or.inl (Or.inl ⟨hF𝒞, hsF⟩)
        · have heq : F ∩ {x : E | 0 ≤ g x} = sliceZero F g := by
            ext x; exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, le_antisymm (hle x hx) h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h.ge⟩⟩
          rw [heq] at hXne ⊢
          refine Or.inl (Or.inl ⟨h𝒞.face_mem F hF𝒞 _ (isExposed_sliceZero_of_nonpos hle) hXne,
            fun hGs ↦ hsF ⟨let ⟨x, hx, h⟩ := hGs.1; ⟨x, hx.1, h⟩,
              let ⟨y, hy, h⟩ := hGs.2; ⟨y, hy.1, h⟩⟩⟩)
    · by_cases hsF : IsSplitBy F g
      · exact Or.inr (mem_iUnion₂.mpr ⟨F, ⟨⟨hF𝒞, hsF⟩, hFnS⟩, Or.inr (Or.inr rfl)⟩)
      · have hsign : (∀ x ∈ F, 0 ≤ g x) ∨ (∀ x ∈ F, g x ≤ 0) := by
          by_contra h; push Not at h
          obtain ⟨⟨y, hy, hgy⟩, ⟨x, hx, hgx⟩⟩ := h
          exact hsF ⟨⟨x, hx, hgx⟩, ⟨y, hy, hgy⟩⟩
        have hF0exp : IsExposed ℝ F (sliceZero F g) := by
          rcases hsign with hge | hle
          · exact isExposed_sliceZero_of_nonneg hge
          · exact isExposed_sliceZero_of_nonpos hle
        exact Or.inl (Or.inl ⟨h𝒞.face_mem F hF𝒞 _ hF0exp hXne,
          fun hGs ↦ hsF ⟨let ⟨x, hx, h⟩ := hGs.1; ⟨x, hx.1, h⟩,
            let ⟨y, hy, h⟩ := hGs.2; ⟨y, hy.1, h⟩⟩⟩)

lemma polytopeProperFaces_sliceNeg_sdiff_eq {𝒞 : Set (Set E)} (h𝒞 : IsPolytopalComplex 𝒞)
    {g : E →ᴬ[ℝ] ℝ} {S : Set (Set E)} (hS : S ⊆ {C ∈ 𝒞 | IsSplitBy C g})
    {C : Set E} (hCS : C ∈ S)
    (hmin : ∀ D ∈ S,
      Module.finrank ℝ (affineSpan ℝ C).direction ≤ Module.finrank ℝ (affineSpan ℝ D).direction) :
    {X ∈ partialSlice 𝒞 g S | X ⊂ C ∧ X ⊆ sliceNeg C g} =
      polytopeProperFaces (sliceNeg C g) \ {sliceZero C g} := by
  have hsplit_iff : ∀ D : Set E, IsSplitBy D (-g) ↔ IsSplitBy D g := fun D ↦ by
    constructor
    · rintro ⟨⟨x, hx, hgx⟩, ⟨y, hy, hgy⟩⟩
      exact ⟨⟨y, hy, by change -g y < 0 at hgy; linarith⟩,
        ⟨x, hx, by change 0 < -g x at hgx; linarith⟩⟩
    · rintro ⟨⟨x, hx, hgx⟩, ⟨y, hy, hgy⟩⟩
      exact ⟨⟨y, hy, by change 0 < -g y; linarith⟩,
        ⟨x, hx, by change -g x < 0; linarith⟩⟩
  have hS' : S ⊆ {D ∈ 𝒞 | IsSplitBy D (-g)} := fun D hD ↦
    ⟨(hS hD).1, (hsplit_iff D).mpr (hS hD).2⟩
  have hpos_eq : ∀ D : Set E, slicePos D (-g) = sliceNeg D g := fun D ↦ by
    ext x; simp [slicePos, sliceNeg]
  have hneg_eq : ∀ D : Set E, sliceNeg D (-g) = slicePos D g := fun D ↦ by
    ext x; simp [slicePos, sliceNeg]
  have hzero_eq : ∀ D : Set E, sliceZero D (-g) = sliceZero D g := fun D ↦ by
    ext x; simp [sliceZero]
  have hpart_eq : partialSlice 𝒞 (-g) S = partialSlice 𝒞 g S := by
    ext X
    simp only [partialSlice, hsplit_iff, hpos_eq, hneg_eq, hzero_eq, mem_union, mem_iUnion,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (h | ⟨D, hD, hX⟩)
      · exact Or.inl h
      · exact Or.inr ⟨D, hD, by tauto⟩
    · rintro (h | ⟨D, hD, hX⟩)
      · exact Or.inl h
      · exact Or.inr ⟨D, hD, by tauto⟩
  have h := polytopeProperFaces_slicePos_sdiff_eq h𝒞 (g := -g) hS' hCS hmin
  rwa [hpart_eq, hpos_eq, hzero_eq] at h

lemma polytopeProperFaces_sliceZero_eq {𝒞 : Set (Set E)} (h𝒞 : IsPolytopalComplex 𝒞)
    {g : E →ᴬ[ℝ] ℝ} {S : Set (Set E)} (hS : S ⊆ {C ∈ 𝒞 | IsSplitBy C g})
    {C : Set E} (hCS : C ∈ S)
    (hmin : ∀ D ∈ S,
      Module.finrank ℝ (affineSpan ℝ C).direction ≤ Module.finrank ℝ (affineSpan ℝ D).direction) :
    {X ∈ partialSlice 𝒞 g S | X ⊂ C ∧ X ⊆ sliceZero C g} =
      polytopeProperFaces (sliceZero C g) := by
  have hC : C ∈ 𝒞 := (hS hCS).1
  have hsC : IsSplitBy C g := (hS hCS).2
  have hCpoly := h𝒞.isConvexPolyhedron C hC
  have hCp_poly : IsConvexPolyhedron (slicePos C g) :=
    hCpoly.inter (isConvexPolyhedron_halfspacePos g)
  have hpos := polytopeProperFaces_slicePos_sdiff_eq h𝒞 hS hCS hmin
  have hC0_eq : sliceZero (slicePos C g) g = sliceZero C g := by
    ext x; exact ⟨fun ⟨⟨hxC, _⟩, hgx⟩ ↦ ⟨hxC, hgx⟩, fun ⟨hxC, hgx⟩ ↦ ⟨⟨hxC, hgx.ge⟩, hgx⟩⟩
  have hC0_face : sliceZero C g ∈ polytopeProperFaces (slicePos C g) :=
    ⟨hC0_eq ▸ isExposed_sliceZero_of_nonneg (C := slicePos C g) fun _ h ↦ h.2,
      sliceZero_nonempty_of_isSplitBy hCpoly.convex hsC,
      (slicePos_ne_sliceZero hsC).symm⟩
  ext X
  constructor
  · rintro ⟨hXP, hXC, hX0⟩
    have hXpos : X ∈ polytopeProperFaces (slicePos C g) \ {sliceZero C g} :=
      hpos ▸ ⟨hXP, hXC, hX0.trans (sliceZero_subset_slicePos C g)⟩
    have hXmem : X ∈ polytopeFaces (slicePos C g) := ⟨hXpos.1.1, hXpos.1.2.1⟩
    have hXface0 : X ∈ polytopeFaces (sliceZero C g) :=
      (mem_polytopeFaces_of_mem_polytopeFaces_iff hCp_poly
        ⟨hC0_face.1, hC0_face.2.1⟩).mpr ⟨hXmem, hX0⟩
    exact ⟨hXface0.1, hXface0.2, hXpos.2⟩
  · intro hX0
    have hXmem0 : X ∈ polytopeFaces (sliceZero C g) := ⟨hX0.1, hX0.2.1⟩
    have hXmemP : X ∈ polytopeFaces (slicePos C g) :=
      ((mem_polytopeFaces_of_mem_polytopeFaces_iff hCp_poly
        ⟨hC0_face.1, hC0_face.2.1⟩).mp hXmem0).1
    have hXneP : X ≠ slicePos C g := fun h ↦ by
      have : slicePos C g ⊆ sliceZero C g := h ▸ hX0.1.subset
      exact slicePos_ne_sliceZero hsC (Subset.antisymm this (sliceZero_subset_slicePos C g))
    have hXpos : X ∈ {X ∈ partialSlice 𝒞 g S | X ⊂ C ∧ X ⊆ slicePos C g} :=
      hpos.symm ▸ ⟨⟨hXmemP.1, hXmemP.2, hXneP⟩, hX0.2.2⟩
    exact ⟨hXpos.1, hXpos.2.1, hX0.1.subset⟩

/-- For a split cell `C` of dimension `k = m + 1`, the order complex of
`polytopeProperFaces (slicePos C g) \ {sliceZero C g}` is a combinatorial `m`-ball whose
`ballBoundary` equals `faceOrderComplex (polytopeProperFaces (sliceZero C g))`. -/
lemma isCombinatorialBall_belowPos {C : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hCpoly : IsConvexPolyhedron C) (hCcpt : IsCompact C) (hsC : IsSplitBy C g) :
    let m := Module.finrank ℝ (affineSpan ℝ C).direction - 1
    IsCombinatorialBall
      (faceOrderComplex (polytopeProperFaces (slicePos C g) \ {sliceZero C g})) m ∧
    ballBoundary
      (faceOrderComplex (polytopeProperFaces (slicePos C g) \ {sliceZero C g})) m =
      faceOrderComplex (polytopeProperFaces (sliceZero C g)) := by
  classical
  set k := Module.finrank ℝ (affineSpan ℝ C).direction
  have hk1 : 1 ≤ k := one_le_finrank_of_isSplitBy hsC
  set m := k - 1
  have hCp_poly : IsConvexPolyhedron (slicePos C g) :=
    hCpoly.inter (isConvexPolyhedron_halfspacePos g)
  have hCp_cpt : IsCompact (slicePos C g) :=
    hCcpt.inter_right (isClosed_le continuous_const g.continuous)
  have hCp_ne : (slicePos C g).Nonempty := slicePos_nonempty_of_isSplitBy hsC
  have hCp_dim : Module.finrank ℝ (affineSpan ℝ (slicePos C g)).direction = k := by
    rw [affineSpan_slicePos_eq hCpoly.convex hsC]
  have hC0_poly : IsConvexPolyhedron (sliceZero C g) :=
    hCpoly.inter (isConvexPolyhedron_hyperplane g)
  have hC0_cpt : IsCompact (sliceZero C g) :=
    hCcpt.inter_right (isClosed_eq g.continuous continuous_const)
  have hC0_ne : (sliceZero C g).Nonempty := sliceZero_nonempty_of_isSplitBy hCpoly.convex hsC
  have hC0_dim : Module.finrank ℝ (affineSpan ℝ (sliceZero C g)).direction = m := by
    have h := finrank_sliceZero_add_one hCpoly.convex hsC; omega
  have hC0_eq : sliceZero (slicePos C g) g = sliceZero C g := by
    ext x; exact ⟨fun ⟨⟨hxC, _⟩, hgx⟩ ↦ ⟨hxC, hgx⟩, fun ⟨hxC, hgx⟩ ↦ ⟨⟨hxC, hgx.ge⟩, hgx⟩⟩
  have hC0_mem_prop : sliceZero C g ∈ polytopeProperFaces (slicePos C g) :=
    ⟨hC0_eq ▸ isExposed_sliceZero_of_nonneg (C := slicePos C g) fun _ h ↦ h.2, hC0_ne,
      (slicePos_ne_sliceZero hsC).symm⟩
  set Spos := faceOrderComplex (polytopeProperFaces (slicePos C g))
  set Bpos := faceOrderComplex (polytopeProperFaces (slicePos C g) \ {sliceZero C g})
  set A0 := faceOrderComplex (polytopeFaces (sliceZero C g))
  set B0 := faceOrderComplex (polytopeProperFaces (sliceZero C g))
  have hSpos : IsCombinatorialSphere Spos m := by
    have h := isCombinatorialSphere_faceOrderComplex_polytopeProperFaces hCp_poly hCp_cpt hCp_ne
      (by omega : 1 ≤ Module.finrank ℝ (affineSpan ℝ (slicePos C g)).direction)
    simpa [Spos, hCp_dim, m] using h
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · rw [hm0] at hSpos hC0_dim ⊢
    obtain ⟨V, hVcard, hS0V⟩ := IsCombinatorialSphere.zero_iff.mp hSpos
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hVcard
    have hS0 : Spos = simplexBoundary {u, v} := hS0V
    have hC0_mem : ({sliceZero C g} : Finset (Set E)) ∈ Spos :=
      mem_faceOrderComplex_iff.mpr ⟨by simp,
        fun _ h ↦ (Finset.mem_singleton.mp h) ▸ hC0_mem_prop,
        fun _ ha _ hb _ ↦ by
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact Or.inl Subset.rfl⟩
    have hS0_mem : ∀ X : Set E, ({X} : Finset (Set E)) ∈ Spos ↔ X = u ∨ X = v := fun X ↦ by
      rw [hS0, mem_simplexBoundary]
      constructor
      · rintro ⟨_, hsub⟩
        simpa using hsub.subset (Finset.mem_singleton_self X)
      · rintro (rfl | rfl)
        · exact ⟨by simp, Finset.ssubset_iff_subset_ne.mpr ⟨by simp, fun h ↦ huv
            (Finset.mem_singleton.mp (h ▸ (by simp : v ∈ ({X, v} : Finset (Set E))))).symm⟩⟩
        · exact ⟨by simp, Finset.ssubset_iff_subset_ne.mpr ⟨by simp, fun h ↦ huv
            (Finset.mem_singleton.mp (h ▸ (by simp : u ∈ ({u, X} : Finset (Set E)))))⟩⟩
    have hBpos_eq : ∃ w : Set E, Bpos = simplex {w} := by
      rcases (hS0_mem (sliceZero C g)).mp hC0_mem with hCu | hCv
      · refine ⟨v, SetLike.ext fun σ ↦ ?_⟩
        rw [mem_simplex]
        constructor
        · intro hσ
          have hσS : σ ∈ Spos := faceOrderComplex_mono sdiff_subset hσ
          rw [hS0, mem_simplexBoundary] at hσS
          obtain ⟨hσne, hσssub⟩ := hσS
          have hu_not : u ∉ σ := hCu ▸ fun hc ↦ ((mem_faceOrderComplex_iff.mp hσ).2.1 hc).2 rfl
          exact ⟨hσne, fun x hx ↦ by
            rcases Finset.mem_insert.mp (hσssub.subset hx) with rfl | hx'
            · exact False.elim (hu_not hx)
            · exact hx'⟩
        · rintro ⟨hσne, hσsub⟩
          have hv_prop : v ∈ polytopeProperFaces (slicePos C g) :=
            (mem_faceOrderComplex_iff.mp ((hS0_mem v).mpr (Or.inr rfl))).2.1
              (Finset.mem_singleton_self v)
          exact mem_faceOrderComplex_iff.mpr ⟨hσne, fun x hx ↦
            (Finset.mem_singleton.mp (hσsub hx)) ▸ ⟨hv_prop, fun h ↦ huv (hCu.symm.trans h.symm)⟩,
            fun _ ha _ hb _ ↦ by
              rw [Finset.mem_singleton.mp (hσsub ha), Finset.mem_singleton.mp (hσsub hb)]
              exact Or.inl Subset.rfl⟩
      · refine ⟨u, SetLike.ext fun σ ↦ ?_⟩
        rw [mem_simplex]
        constructor
        · intro hσ
          have hσS : σ ∈ Spos := faceOrderComplex_mono sdiff_subset hσ
          rw [hS0, mem_simplexBoundary] at hσS
          obtain ⟨hσne, hσssub⟩ := hσS
          have hv_not : v ∉ σ := hCv ▸ fun hc ↦ ((mem_faceOrderComplex_iff.mp hσ).2.1 hc).2 rfl
          exact ⟨hσne, fun x hx ↦ by
            rcases Finset.mem_insert.mp (hσssub.subset hx) with rfl | hx'
            · exact Finset.mem_singleton_self _
            · exact False.elim (hv_not (Finset.mem_singleton.mp hx' ▸ hx))⟩
        · rintro ⟨hσne, hσsub⟩
          have hu_prop : u ∈ polytopeProperFaces (slicePos C g) :=
            (mem_faceOrderComplex_iff.mp ((hS0_mem u).mpr (Or.inl rfl))).2.1
              (Finset.mem_singleton_self u)
          exact mem_faceOrderComplex_iff.mpr ⟨hσne, fun x hx ↦
            (Finset.mem_singleton.mp (hσsub hx)) ▸ ⟨hu_prop, fun h ↦ huv (h.trans hCv)⟩,
            fun _ ha _ hb _ ↦ by
              rw [Finset.mem_singleton.mp (hσsub ha), Finset.mem_singleton.mp (hσsub hb)]
              exact Or.inl Subset.rfl⟩
    obtain ⟨w, hw⟩ := hBpos_eq
    have hB0_bot : B0 = ⊥ := by
      refine SetLike.ext fun σ ↦ iff_of_false (fun hσ ↦ ?_) (fun h ↦ h)
      obtain ⟨hσne, hσsub, -⟩ := mem_faceOrderComplex_iff.mp hσ
      obtain ⟨F, hF⟩ := hσne
      have hFp := hσsub hF
      have hlt := finrank_direction_lt_of_isExposed_ssubset hC0_poly hFp.1 hFp.2.1 hFp.2.2
      omega
    refine ⟨hw ▸ isCombinatorialBall_simplex (by simp : ({w} : Finset (Set E)).card = 0 + 1), ?_⟩
    rw [ballBoundary_zero, hB0_bot]
  · have hm1 : 1 ≤ m := hmpos
    have hA0 : IsCombinatorialBall A0 m := by
      have h := isCombinatorialBall_faceOrderComplex_polytopeFaces hC0_poly hC0_cpt hC0_ne
      simpa [A0, hC0_dim] using h
    have hA0_le : A0 ≤ Spos := faceOrderComplex_mono fun F hF ↦
      ⟨((mem_polytopeFaces_of_mem_polytopeFaces_iff hCp_poly
          ⟨hC0_mem_prop.1, hC0_mem_prop.2.1⟩).mp hF).1.1,
        hF.2, fun h ↦ hC0_mem_prop.2.2
          (Subset.antisymm (sliceZero_subset_slicePos C g) (h ▸ hF.1.subset))⟩
    have hA0_bdry : A0.pseudomanifoldBoundary m = B0 := by
      have h := pseudomanifoldBoundary_faceOrderComplex_polytopeFaces hC0_poly hC0_cpt hC0_ne
        (by omega : 1 ≤ Module.finrank ℝ (affineSpan ℝ (sliceZero C g)).direction)
      simpa [A0, B0, hC0_dim] using h
    have hBpos_eq : Bpos = sdiffFacets Spos A0 m := by
      refine le_antisymm ?_ ?_
      · intro σ hσ
        have hσS : σ ∈ Spos := faceOrderComplex_mono sdiff_subset hσ
        by_cases hσA : σ ∈ A0
        · have hσB0 : σ ∈ B0 := by
            obtain ⟨hσne, hσsub, hσch⟩ := mem_faceOrderComplex_iff.mp hσ
            obtain ⟨_, hσAsub, _⟩ := mem_faceOrderComplex_iff.mp hσA
            exact mem_faceOrderComplex_iff.mpr ⟨hσne, fun _ hF ↦
              ⟨(hσAsub hF).1, (hσAsub hF).2, (hσsub hF).2⟩, hσch⟩
          have hinf := inf_eraseFacets_eq_pseudomanifoldBoundary hm1 hSpos
            (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialManifold hA0)
            hA0_le
          rw [hA0_bdry] at hinf
          exact (PreAbstractSimplicialComplex.mem_inf.mp (hinf.symm ▸ hσB0)).1
        · obtain ⟨F, hFS, hσF, hFc⟩ := hSpos.isPure.exists_coface hσS
          have hFA : F ∉ A0 := fun h ↦
            hσA ((A0.isRelLowerSet_faces h).2 hσF (Spos.isRelLowerSet_faces hσS).1)
          exact mem_sdiffFacets_iff.mpr ⟨(Spos.isRelLowerSet_faces hσS).1, F, hFS, hFc, hFA, hσF⟩
      · intro σ hσ
        obtain ⟨hσne, F, hFS, _, hFA, hσF⟩ := mem_sdiffFacets_iff.mp hσ
        have hC0_not : sliceZero C g ∉ F := by
          intro hC0F
          apply hFA
          obtain ⟨hFne, hFsub, hFch⟩ := mem_faceOrderComplex_iff.mp hFS
          refine mem_faceOrderComplex_iff.mpr ⟨hFne, fun G hG ↦ ?_, hFch⟩
          have hGC0 : G ⊆ sliceZero C g := by
            by_cases hGeq : G = sliceZero C g
            · exact hGeq.subset
            · rcases hFch hG hC0F hGeq with h | h
              · exact h
              · by_contra hnot
                have hne : sliceZero C g ≠ G := Ne.symm hGeq
                have hGprop := hFsub hG
                have hGpoly : IsConvexPolyhedron G :=
                  hGprop.1.isExtreme.isConvexPolyhedron hCp_poly
                    (hGprop.1.convex hCp_poly.convex)
                have hlt1 := finrank_direction_lt_of_isExposed_ssubset hGpoly
                  (isExposed_of_subset_of_isExposed hC0_mem_prop.1 h hGprop.1.subset) hC0_ne hne
                have hlt2 := finrank_direction_lt_of_isExposed_ssubset
                  hCp_poly hGprop.1 hGprop.2.1 hGprop.2.2
                omega
          exact (mem_polytopeFaces_of_mem_polytopeFaces_iff hCp_poly
            ⟨hC0_mem_prop.1, hC0_mem_prop.2.1⟩).mpr ⟨⟨(hFsub hG).1, (hFsub hG).2.1⟩, hGC0⟩
        obtain ⟨_, hFsub, hFch⟩ := mem_faceOrderComplex_iff.mp hFS
        exact mem_faceOrderComplex_iff.mpr ⟨hσne, fun G hG ↦
          ⟨hFsub (hσF hG), fun h ↦ hC0_not (h ▸ hσF hG)⟩,
          hFch.mono (Finset.coe_subset.mpr hσF)⟩
    refine ⟨hBpos_eq ▸ hSpos.isCombinatorialBall_eraseFacets hm1 hA0 hA0_le, ?_⟩
    rw [ballBoundary_of_ne_zero _ (by omega), hBpos_eq,
      pseudomanifoldBoundary_eraseFacets hm1 hSpos hA0_le, hA0_bdry]

/-- Symmetric combinatorial ball and boundary characterization for `sliceNeg C g`. -/
lemma isCombinatorialBall_belowNeg {C : Set E} {g : E →ᴬ[ℝ] ℝ}
    (hCpoly : IsConvexPolyhedron C) (hCcpt : IsCompact C) (hsC : IsSplitBy C g) :
    let m := Module.finrank ℝ (affineSpan ℝ C).direction - 1
    IsCombinatorialBall
      (faceOrderComplex (polytopeProperFaces (sliceNeg C g) \ {sliceZero C g})) m ∧
    ballBoundary
      (faceOrderComplex (polytopeProperFaces (sliceNeg C g) \ {sliceZero C g})) m =
      faceOrderComplex (polytopeProperFaces (sliceZero C g)) := by
  have hs' : IsSplitBy C (-g) :=
    ⟨let ⟨y, hy, h⟩ := hsC.2; ⟨y, hy, by change 0 < -g y; linarith⟩,
      let ⟨x, hx, h⟩ := hsC.1; ⟨x, hx, by change -g x < 0; linarith⟩⟩
  have h := isCombinatorialBall_belowPos (g := -g) hCpoly hCcpt hs'
  have hpos : slicePos C (-g) = sliceNeg C g := by ext x; simp [slicePos, sliceNeg]
  have hzero : sliceZero C (-g) = sliceZero C g := by ext x; simp [sliceZero]
  simpa [hpos, hzero] using h

end SplitCellCombinatorics

end PaperLib
