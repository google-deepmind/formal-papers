module

public import PaperLib.Topology.SurfaceMappingClass.BoundaryOrientation
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Sides

/-!
# Abstract Glued Right-Angled Hexagon Space for Hyperbolic Pants Decompositions

Given a discrete subgroup `Γ ≤ PSL(2, ℝ)` and a finite combinatorial/geometric hyperbolic pants
decomposition `P : PantsDecomposition Γ ι` (consisting of triples `(g₀, g₁, g₂)` of hyperbolic
elements with `g₂ * g₁ * g₀ = 1`, counterclockwise inward axes `IsCCWInwardTriple`, and involutive
cuff pairings `partner / partnerSlot / glueElt`), this module constructs the abstract glued space
`P.GluedSpace` of right-angled hyperbolic hexagons (`Tile := Σ γ p b, (P.hex p).carrier`) and
proves a general global-homeomorphism theorem:

* `TauCeti.UpperHalfPlane.pantsGraph_connected_of_tree_glue_one`: convenience criterion for the
  pants-graph connectedness axiom when the `glueElt = 1` edges span `ι`.
* `TauCeti.UpperHalfPlane.PantsDecomposition.GluedSpace`: the quotient of `P.Tile` by the three
  seam identifications and the cuff identifications.
* `TauCeti.UpperHalfPlane.PantsDecomposition.sourceProj`: the canonical continuous `Γ`-equivariant
  projection `P.GluedSpace → ℍ`.
* `TauCeti.UpperHalfPlane.PantsDecomposition.exists_cuff_cover`: cuff-side covering of every axis.
* `TauCeti.UpperHalfPlane.PantsDecomposition.glueElt_smul_axis_range`: cuff-axis reversal under
  `P.glueElt p s`.
* `TauCeti.UpperHalfPlane.PantsDecomposition.pathConnectedSpace_gluedSpace`: `P.GluedSpace` is
  path-connected.
-/

open scoped MatrixGroups UpperHalfPlane Topology Pointwise
open Matrix.SpecialLinearGroup Metric Set Filter

namespace TauCeti.UpperHalfPlane

/-! ### 1. Right-angled hexagon geometry helpers -/

section HexagonHelpers

/-- The even side index `0, 2, 4` corresponding to cuff slot `s : Fin 3`. -/
public def cuffSide (s : Fin 3) : Fin 6 :=
  match s with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4

/-- Unfolding lemma for `cuffSide`. -/
@[simp]
public theorem cuffSide_def (s : Fin 3) :
    cuffSide s = match s with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4 := by rfl

/-- The odd side index `1, 3, 5` corresponding to seam slot `k : Fin 3`. -/
public def seamSide (k : Fin 3) : Fin 6 :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 5

/-- Unfolding lemma for `seamSide`. -/
@[simp]
public theorem seamSide_def (k : Fin 3) :
    seamSide k = match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 5 := by rfl

/-- Non-adjacent distinct sides of a compact convex 6-gon are disjoint. -/
public theorem disjoint_nonadjacent_side (H : CompactConvexPolygon 6) {i j : Fin 6}
    (h0 : i ≠ j) (h1 : i ≠ j + 1) (h2 : i + 1 ≠ j) : Disjoint (H.side i) (H.side j) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have hs1 : z ∈ H.toConvexPolygon.side i := by simpa using hz₁
  have hs2 : z ∈ H.toConvexPolygon.side j := by simpa using hz₂
  have hv : z = H.vertex i ∨ z = H.vertex (i + 1) := by
    by_contra hne; push Not at hne
    exact h0 (H.toConvexPolygon.eq_of_mem_side_of_mem_side hs1
      (fun e ↦ hne.1 (Sum.inl.inj (H.vertex_toConvexPolygon _ ▸ e).symm))
      (fun e ↦ hne.2 (Sum.inl.inj (H.vertex_toConvexPolygon _ ▸ e).symm)) hs2)
  rcases hv with rfl | rfl
  · rcases H.toConvexPolygon.eq_or_eq_add_one_of_vertex_eq_inl_of_mem_side
        (H.vertex_toConvexPolygon _) hs2 with e | e
    · exact h0 e
    · exact h1 e
  · rcases H.toConvexPolygon.eq_or_eq_add_one_of_vertex_eq_inl_of_mem_side
        (H.vertex_toConvexPolygon _) hs2 with e | e
    · exact h2 e
    · exact h0 (add_right_cancel e)

/-- Distinct cuff sides of any 6-gon are disjoint (no two even sides share a vertex). -/
public theorem disjoint_cuffSide (H : CompactConvexPolygon 6) {s₁ s₂ : Fin 3} (h : s₁ ≠ s₂) :
    Disjoint (H.side (cuffSide s₁)) (H.side (cuffSide s₂)) := by
  refine disjoint_nonadjacent_side H ?_ ?_ ?_ <;>
    fin_cases s₁ <;> fin_cases s₂ <;> simp at h ⊢

/-- Distinct seam sides of any 6-gon are disjoint (no two odd sides share a vertex). -/
public theorem disjoint_seamSide (H : CompactConvexPolygon 6) {k₁ k₂ : Fin 3} (h : k₁ ≠ k₂) :
    Disjoint (H.side (seamSide k₁)) (H.side (seamSide k₂)) := by
  refine disjoint_nonadjacent_side H ?_ ?_ ?_ <;>
    fin_cases k₁ <;> fin_cases k₂ <;> simp at h ⊢

/-- Every point of a compact convex 6-gon lies either in its interior, on a cuff side, or on a
seam side. -/
public theorem mem_carrier_six_trichotomy (H : CompactConvexPolygon 6) {z : ℍ}
    (hz : z ∈ H.carrier) :
    z ∈ interior H.carrier ∨ (∃ s : Fin 3, z ∈ H.side (cuffSide s)) ∨
      (∃ k : Fin 3, z ∈ H.side (seamSide k)) := by
  by_cases hi : z ∈ interior H.carrier
  · exact Or.inl hi
  · right
    have hfr : z ∈ frontier H.toConvexPolygon.carrier := by
      rw [H.toConvexPolygon.isClosed_carrier.frontier_eq]
      exact ⟨by simpa using hz, by simpa using hi⟩
    rw [H.toConvexPolygon.frontier_carrier] at hfr
    obtain ⟨i, hi_mem⟩ := Set.mem_iUnion.1 hfr
    have his : z ∈ H.side i := by simpa using hi_mem
    fin_cases i
    · exact Or.inl ⟨0, his⟩
    · exact Or.inr ⟨0, his⟩
    · exact Or.inl ⟨1, his⟩
    · exact Or.inr ⟨1, his⟩
    · exact Or.inl ⟨2, his⟩
    · exact Or.inr ⟨2, his⟩

/-- If `z ∈ H.carrier` is not on side `i`, then `z` lies in the open left half-plane of side `i`. -/
public theorem mem_leftHalfPlane_side_of_notMem_side {n : ℕ} [NeZero n]
    (H : CompactConvexPolygon n) {z : ℍ} (hz : z ∈ H.carrier) {i : Fin n}
    (hni : z ∉ H.side i) :
    z ∈ leftHalfPlane (geodesicBetween (H.vertex i) (H.vertex (i + 1))) := by
  have hcl := (H.mem_carrier_iff z).1 hz i
  rw [closure_leftHalfPlane] at hcl
  rcases hcl with hl | hr
  · exact hl
  · exfalso
    have hrange : Set.range (geodesicLine (H.toConvexPolygon.sideGeodesic i)) =
        Set.range (geodesicLine (geodesicBetween (H.vertex i) (H.vertex (i + 1)))) := by
      refine range_geodesicLine_eq_of_mem (H.vertex_ne_vertex_add_one i) ?_ ?_
        (mem_range_geodesicLine_geodesicBetween_left _ _)
        (mem_range_geodesicLine_geodesicBetween_right _ _)
      · exact H.toConvexPolygon.side_subset_range_sideGeodesic i
          (H.toConvexPolygon.mem_side_of_vertex_eq_inl (H.vertex_toConvexPolygon i))
      · exact H.toConvexPolygon.side_subset_range_sideGeodesic i
          (H.toConvexPolygon.mem_side_of_vertex_add_one_eq_inl (H.vertex_toConvexPolygon (i + 1)))
    have hmem : z ∈ H.toConvexPolygon.side i := by
      rw [← H.toConvexPolygon.carrier_inter_range_sideGeodesic i]
      exact ⟨by simpa using hz, hrange.symm ▸ hr⟩
    exact hni (by simpa using hmem)

/-- Two geodesics with equal range that share a point in their left half-planes have equal left
half-planes, and differ by a positive-direction dilation along the geodesic. -/
public theorem exists_eq_mul_dilation_of_range_eq_of_mem_leftHalfPlane {g k : PSL(2, ℝ)}
    (hrange : Set.range (geodesicLine g) = Set.range (geodesicLine k))
    {w : ℍ} (hwg : w ∈ leftHalfPlane g) (hwk : w ∈ leftHalfPlane k) :
    ∃ s : ℝ, g = k * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
  rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq hrange.symm with
    ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact ⟨s, rfl⟩
  · exfalso
    rw [leftHalfPlane_mul_dilation, leftHalfPlane_mul_pslS] at hwg
    exact Set.disjoint_left.1 (disjoint_rightHalfPlane_leftHalfPlane k) hwg hwk

/-- If `EndpointsInLeft g₁ g₂`, then the entire geodesic `range (geodesicLine g₂)` lies in
`leftHalfPlane g₁`. -/
public theorem range_geodesicLine_subset_leftHalfPlane_of_endpointsInLeft {g₁ g₂ : PSL(2, ℝ)}
    (h : EndpointsInLeft g₁ g₂) : Set.range (geodesicLine g₂) ⊆ leftHalfPlane g₁ := by
  intro z hz
  have h1 : g₂ • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryLeftHalfPlane g₁ :=
    ((endpointsInLeft_def g₁ g₂).1 h).1
  have h2 : g₂ • (OnePoint.infty : OnePoint ℝ) ∈ boundaryLeftHalfPlane g₁ :=
    ((endpointsInLeft_def g₁ g₂).1 h).2
  have hcl : z ∈ closure (leftHalfPlane g₁) :=
    range_geodesicLine_subset_closure_leftHalfPlane
      (inr_mem_extClosedLeftHalfPlane_iff.2 (Or.inr (Or.inr h1)))
      (inr_mem_extClosedLeftHalfPlane_iff.2 (Or.inr (Or.inr h2))) hz
  rw [closure_leftHalfPlane] at hcl
  rcases hcl with hl | hr
  · exact hl
  · have hdisj :=
      ((areUltraparallel_iff_disjoint g₁ g₂).1 ((areUltraparallel_def g₁ g₂).2 (Or.inl h))).1
    exact absurd hz (Set.disjoint_left.1 hdisj hr)

/-- `geodesicBetween (H.vertex (cuffSide s)) (H.vertex (cuffSide s + 1))` has the same oriented
left half-plane as the corresponding axis `g₀, g₁, g₂` of `IsCCWInwardTriple g₀ g₁ g₂`. -/
public theorem leftHalfPlane_rightAngledHexagon_cuff {g₀ g₁ g₂ : PSL(2, ℝ)}
    (h : IsCCWInwardTriple g₀ g₁ g₂) :
    leftHalfPlane (geodesicBetween ((rightAngledHexagon h).vertex 0)
        ((rightAngledHexagon h).vertex 1)) = leftHalfPlane g₀ ∧
    leftHalfPlane (geodesicBetween ((rightAngledHexagon h).vertex 2)
        ((rightAngledHexagon h).vertex 3)) = leftHalfPlane g₁ ∧
    leftHalfPlane (geodesicBetween ((rightAngledHexagon h).vertex 4)
        ((rightAngledHexagon h).vertex 5)) = leftHalfPlane g₂ := by
  have hsub := rightAngledHexagon_side_subset h
  have hinw := (areInwardTriple_def g₀ g₁ g₂).1 h.areInwardTriple
  have hmatch : ∀ (i j : Fin 6) (a b : PSL(2, ℝ)),
      j ≠ i → j ≠ i + 1 →
      (rightAngledHexagon h).side i ⊆ Set.range (geodesicLine a) →
      (rightAngledHexagon h).vertex j ∈ Set.range (geodesicLine b) →
      EndpointsInLeft a b →
      leftHalfPlane (geodesicBetween ((rightAngledHexagon h).vertex i)
        ((rightAngledHexagon h).vertex (i + 1))) = leftHalfPlane a := by
    intro i j a b hji hji' hsi hvj hab
    have hv0 : (rightAngledHexagon h).vertex i ∈ Set.range (geodesicLine a) :=
      hsi (by rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _)
    have hv1 : (rightAngledHexagon h).vertex (i + 1) ∈ Set.range (geodesicLine a) :=
      hsi (by
        rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.right_mem_geodesicSegment _ _)
    have hrange := range_geodesicLine_geodesicBetween_of_mem hv0 hv1
      ((rightAngledHexagon h).vertex_ne_vertex_add_one i)
    have hvj_H := (rightAngledHexagon h).vertex_mem_leftHalfPlane i j hji hji'
    have hvj_a := range_geodesicLine_subset_leftHalfPlane_of_endpointsInLeft hab hvj
    obtain ⟨s, hs⟩ := exists_eq_mul_dilation_of_range_eq_of_mem_leftHalfPlane hrange hvj_H hvj_a
    rw [hs, leftHalfPlane_mul_dilation]
  refine ⟨hmatch 0 2 g₀ g₁ (by decide) (by decide) hsub.1
      (hsub.2.2.1 (by
        rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _))
      hinw.1,
    hmatch 2 4 g₁ g₂ (by decide) (by decide) hsub.2.2.1
      (hsub.2.2.2.2.1 (by
        rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _))
      hinw.2.2.2.1,
    hmatch 4 0 g₂ g₀ (by decide) (by decide) hsub.2.2.2.2.1
      (hsub.1 (by
        rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _))
      hinw.2.2.2.2.1⟩

/-- `rightAngledHexagon h` is contained in `closure (leftHalfPlane g_s)` for all three cuff axes
`g₀, g₁, g₂`. -/
public theorem rightAngledHexagon_subset_closure_leftHalfPlane {g₀ g₁ g₂ : PSL(2, ℝ)}
    (h : IsCCWInwardTriple g₀ g₁ g₂) :
    (rightAngledHexagon h).carrier ⊆ closure (leftHalfPlane g₀) ∧
    (rightAngledHexagon h).carrier ⊆ closure (leftHalfPlane g₁) ∧
    (rightAngledHexagon h).carrier ⊆ closure (leftHalfPlane g₂) := by
  obtain ⟨h0, h1, h2⟩ := leftHalfPlane_rightAngledHexagon_cuff h
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← h0]; exact ((rightAngledHexagon h).mem_carrier_iff z).1 hz 0
  · rw [← h1]; exact ((rightAngledHexagon h).mem_carrier_iff z).1 hz 2
  · rw [← h2]; exact ((rightAngledHexagon h).mem_carrier_iff z).1 hz 4

/-- Cuff side `cuffSide k` of `rightAngledHexagon h` runs forward along `geodesicLine l_k` from
some `t₀` to `t₀ + dist v_{2k} v_{2k+1}`. -/
public theorem geodesicBetween_cuffSide_eq_mul_dilation {g₀ g₁ g₂ : PSL(2, ℝ)}
    (h : IsCCWInwardTriple g₀ g₁ g₂) {k : Fin 3} :
    let H := rightAngledHexagon h
    let l := match k with | ⟨0, _⟩ => g₀ | ⟨1, _⟩ => g₁ | ⟨2, _⟩ => g₂
    ∃ t₀ : ℝ,
      (∀ t : ℝ, geodesicLine (geodesicBetween (H.vertex (cuffSide k))
          (H.vertex (cuffSide k + 1))) t = geodesicLine l (t₀ + t)) ∧
      H.vertex (cuffSide k) = geodesicLine l t₀ ∧
      H.vertex (cuffSide k + 1) = geodesicLine l (t₀ + dist (H.vertex (cuffSide k))
        (H.vertex (cuffSide k + 1))) := by
  intro H l
  have hlhp : leftHalfPlane (geodesicBetween (H.vertex (cuffSide k))
      (H.vertex (cuffSide k + 1))) = leftHalfPlane l := by
    obtain ⟨h0, h1, h2⟩ := leftHalfPlane_rightAngledHexagon_cuff h
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  have hrange : Set.range (geodesicLine (geodesicBetween (H.vertex (cuffSide k))
      (H.vertex (cuffSide k + 1)))) = Set.range (geodesicLine l) := by
    rw [← frontier_leftHalfPlane, ← frontier_leftHalfPlane, hlhp]
  obtain ⟨w, hw⟩ := leftHalfPlane_nonempty l
  obtain ⟨t₀, ht₀⟩ := exists_eq_mul_dilation_of_range_eq_of_mem_leftHalfPlane hrange
    (hlhp.symm ▸ hw) hw
  have hline : ∀ t : ℝ, geodesicLine (geodesicBetween (H.vertex (cuffSide k))
      (H.vertex (cuffSide k + 1))) t = geodesicLine l (t₀ + t) := fun t ↦ by
    rw [ht₀, geodesicLine_mul_dilation]
  refine ⟨t₀, hline, ?_, ?_⟩
  · simpa [geodesicLine_geodesicBetween_zero] using hline 0
  · simpa [geodesicLine_geodesicBetween_dist] using
      hline (dist (H.vertex (cuffSide k)) (H.vertex (cuffSide k + 1)))

end HexagonHelpers

/-! ### 2. Abstract hyperbolic pants decompositions -/

public section PantsDecompositionSection

/-- A finite hyperbolic pants decomposition of a discrete subgroup `Γ ≤ PSL(2, ℝ)`.

Each index `p : ι` represents a pair of pants with three hyperbolic boundary transformations
`gen p 0, gen p 1, gen p 2 : Γ` satisfying `gen p 2 * gen p 1 * gen p 0 = 1` (equivalently
`(gen p 0)⁻¹ * (gen p 1)⁻¹ * (gen p 2)⁻¹ = 1`) whose oriented axes
`hyperbolicAxis (isHyperbolic p s)` form a counterclockwise inward triple `IsCCWInwardTriple`. The
cuff slots `(p, s) : ι × Fin 3` are paired involutively by `(partner p s, partnerSlot p s)` via
`glueElt p s : Γ` reversing boundary orientation (`glueElt p s * gen p' s' * (glueElt p s)⁻¹ =
(gen p s)⁻¹`). -/
structure PantsDecomposition (Γ : Subgroup PSL(2, ℝ)) (ι : Type*) [Fintype ι] [Nonempty ι] where
  /-- The three hyperbolic boundary elements `(g₀, g₁, g₂)` of pants `p`. -/
  gen : ι → Fin 3 → Γ
  /-- Every boundary element is hyperbolic. -/
  isHyperbolic : ∀ p s, IsHyperbolic (gen p s : PSL(2, ℝ))
  /-- The pants boundary relation `g₂ * g₁ * g₀ = 1`. -/
  mul_eq_one : ∀ p, gen p 2 * gen p 1 * gen p 0 = 1
  /-- The three oriented boundary axes form a counterclockwise inward triple. -/
  isCCW : ∀ p, IsCCWInwardTriple
    (hyperbolicAxis (isHyperbolic p 0))
    (hyperbolicAxis (isHyperbolic p 1))
    (hyperbolicAxis (isHyperbolic p 2))
  /-- Partner pants across cuff `(p, s)`. -/
  partner : ι → Fin 3 → ι
  /-- Partner cuff slot across cuff `(p, s)`. -/
  partnerSlot : ι → Fin 3 → Fin 3
  /-- Deck transformation gluing partner `(partner p s, partnerSlot p s)` onto `(p, s)`. -/
  glueElt : ι → Fin 3 → Γ
  /-- `partner` is involutive on `ι × Fin 3`. -/
  partner_partner : ∀ p s, partner (partner p s) (partnerSlot p s) = p
  /-- `partnerSlot` is involutive on `ι × Fin 3`. -/
  partnerSlot_partner : ∀ p s, partnerSlot (partner p s) (partnerSlot p s) = s
  /-- The gluing element of the partner slot is the inverse gluing element. -/
  glueElt_partner : ∀ p s, glueElt (partner p s) (partnerSlot p s) = (glueElt p s)⁻¹
  /-- Conjugation by `glueElt p s` carries the partner generator to `(gen p s)⁻¹`. -/
  glueElt_conj_gen : ∀ p s,
    glueElt p s * gen (partner p s) (partnerSlot p s) * (glueElt p s)⁻¹ = (gen p s)⁻¹
  /-- Transitivity of the pants-and-gluing graph on `Γ × ι`. -/
  connected : ∀ (γ : Γ) (p q : ι),
    Relation.EqvGen
      (fun a b : Γ × ι ↦
        (∃ s : Fin 3, b = (a.1 * gen a.2 s, a.2)) ∨
        (∃ s : Fin 3, b = (a.1 * glueElt a.2 s, partner a.2 s)))
      (1, p) (γ, q)

/-- Convenience criterion for the `connected` axiom of `PantsDecomposition`: if the subgraph of
edges with `glueElt p s = 1` connects all of `ι`, and the generators `gen p s` and `glueElt p s`
generate `Γ`, then the pants-and-gluing graph on `Γ × ι` is connected. -/
theorem pantsGraph_connected_of_tree_glue_one {Γ : Subgroup PSL(2, ℝ)} {ι : Type*}
    (gen : ι → Fin 3 → Γ) (partner : ι → Fin 3 → ι) (glueElt : ι → Fin 3 → Γ)
    (htree : ∀ p q : ι,
      Relation.EqvGen (fun a b : ι ↦ ∃ s : Fin 3, glueElt a s = 1 ∧ partner a s = b) p q)
    (hgen : Subgroup.closure
      ({g : Γ | ∃ p s, g = gen p s} ∪ {g : Γ | ∃ p s, g = glueElt p s}) = ⊤) :
    ∀ (γ : Γ) (p q : ι),
      Relation.EqvGen
        (fun a b : Γ × ι ↦
          (∃ s : Fin 3, b = (a.1 * gen a.2 s, a.2)) ∨
          (∃ s : Fin 3, b = (a.1 * glueElt a.2 s, partner a.2 s)))
        (1, p) (γ, q) := by
  let R : Γ × ι → Γ × ι → Prop := fun a b ↦
    (∃ s : Fin 3, b = (a.1 * gen a.2 s, a.2)) ∨
    (∃ s : Fin 3, b = (a.1 * glueElt a.2 s, partner a.2 s))
  have hleft : ∀ (g : Γ) {a b : Γ × ι}, Relation.EqvGen R a b →
      Relation.EqvGen R (g * a.1, a.2) (g * b.1, b.2) := by
    intro g a b h
    induction h with
    | rel x y hxy =>
      apply Relation.EqvGen.rel
      rcases hxy with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact Or.inl ⟨s, by simp [mul_assoc]⟩
      · exact Or.inr ⟨s, by simp [mul_assoc]⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hsame : ∀ (g : Γ) (p q : ι), Relation.EqvGen R (g, p) (g, q) := by
    intro g p q
    induction htree p q with
    | rel a b hab =>
      obtain ⟨s, h1, rfl⟩ := hab
      exact Relation.EqvGen.rel _ _ (Or.inr ⟨s, by simp [h1]⟩)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  intro γ p q
  have hmem : γ ∈ Subgroup.closure
      ({g : Γ | ∃ p s, g = gen p s} ∪ {g : Γ | ∃ p s, g = glueElt p s}) := by
    rw [hgen]; trivial
  have hγ : Relation.EqvGen R (1, p) (γ, p) := by
    refine Subgroup.closure_induction (p := fun g _ ↦ Relation.EqvGen R (1, p) (g, p))
      ?_ (Relation.EqvGen.refl _) ?_ ?_ hmem
    · rintro g (⟨r, s, rfl⟩ | ⟨r, s, rfl⟩)
      · exact (hsame 1 p r).trans _ _ _
          ((Relation.EqvGen.rel (r := R) (1, r) (gen r s, r) (Or.inl ⟨s, by simp⟩)).trans
            _ _ _ (hsame _ r p))
      · exact (hsame 1 p r).trans _ _ _
          ((Relation.EqvGen.rel (r := R) (1, r) (glueElt r s, partner r s)
            (Or.inr ⟨s, by simp⟩)).trans _ _ _ (hsame _ _ p))
    · intro x y _ _ hx hy
      have hy' := hleft x hy
      simp only [mul_one] at hy'
      exact hx.trans _ _ _ hy'
    · intro x _ hx
      have hx' := hleft x⁻¹ hx
      simp only [mul_one, inv_mul_cancel] at hx'
      exact hx'.symm
  exact hγ.trans _ _ _ (hsame γ p q)

namespace PantsDecomposition

noncomputable section

variable {Γ : Subgroup PSL(2, ℝ)} {ι : Type*} [Fintype ι] [Nonempty ι]
variable (P : PantsDecomposition Γ ι)

/-- The oriented boundary axis of cuff `(p, s)`. -/
def axis (p : ι) (s : Fin 3) : PSL(2, ℝ) :=
  hyperbolicAxis (P.isHyperbolic p s)

/-- Unfolding lemma for `PantsDecomposition.axis`. -/
theorem axis_def (p : ι) (s : Fin 3) :
    P.axis p s = hyperbolicAxis (P.isHyperbolic p s) := by rfl

/-- The right-angled hyperbolic hexagon associated to pants `p`. -/
def hex (p : ι) : CompactConvexPolygon 6 :=
  rightAngledHexagon (P.isCCW p)

/-- Unfolding lemma for `PantsDecomposition.hex`. -/
theorem hex_def (p : ι) : P.hex p = rightAngledHexagon (P.isCCW p) := by rfl

/-- The primary reflection seam `m₀₁` (connecting cuff `0` and cuff `1`) of pants `p`. -/
def seam (p : ι) : PSL(2, ℝ) :=
  commonPerpendicular (P.isCCW p).areUltraparallel_01

/-- Unfolding lemma for `PantsDecomposition.seam`. -/
theorem seam_def (p : ι) :
    P.seam p = commonPerpendicular (P.isCCW p).areUltraparallel_01 := by rfl

/-- The inverse pants relation `(gen p 0)⁻¹ * (gen p 1)⁻¹ * (gen p 2)⁻¹ = 1`. -/
theorem inv_mul_eq_one (p : ι) : (P.gen p 0)⁻¹ * (P.gen p 1)⁻¹ * (P.gen p 2)⁻¹ = 1 := by
  have h := congrArg Inv.inv (P.mul_eq_one p)
  simpa [mul_assoc] using h

/-- Reflection-gluing identities for `P.hex p` across its three seams and cuff lengths. -/
theorem reflection_gluing (p : ι) :
    (∀ z ∈ (P.hex p).side 5, ((P.gen p 0)⁻¹ : PSL(2, ℝ)) • geodesicReflection (P.seam p) z = z) ∧
    (∀ z ∈ (P.hex p).side 3, ((P.gen p 1)⁻¹ : PSL(2, ℝ)) • z = geodesicReflection (P.seam p) z) ∧
    dist ((P.hex p).vertex 0) ((P.hex p).vertex 1) = translationLength (P.isHyperbolic p 0) / 2 ∧
    dist ((P.hex p).vertex 2) ((P.hex p).vertex 3) = translationLength (P.isHyperbolic p 1) / 2 ∧
    dist ((P.hex p).vertex 4) ((P.hex p).vertex 5) =
      translationLength (P.isHyperbolic p 2) / 2 := by
  have hinv_conj : ∀ s : Fin 3,
      ((P.gen p s)⁻¹ : PSL(2, ℝ)) =
        P.axis p s * ((dilation (-(translationLength (P.isHyperbolic p s))) : SL(2, ℝ)) :
          PSL(2, ℝ)) * (P.axis p s)⁻¹ := by
    intro s
    have hg := eq_conj_dilation_translationLength (P.isHyperbolic p s)
    have hinv := congrArg Inv.inv hg
    have hdil :
        (((dilation (translationLength (P.isHyperbolic p s)) : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
        ((dilation (-(translationLength (P.isHyperbolic p s))) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      have hmul :
          ((dilation (translationLength (P.isHyperbolic p s)) : SL(2, ℝ)) : PSL(2, ℝ)) *
            ((dilation (-(translationLength (P.isHyperbolic p s))) : SL(2, ℝ)) : PSL(2, ℝ)) =
            1 := by
        rw [← QuotientGroup.mk_mul, ← dilation_add, add_neg_cancel, dilation_zero,
          QuotientGroup.mk_one]
      exact eq_inv_of_mul_eq_one_right hmul |>.symm
    simpa [axis, mul_assoc, hdil] using hinv
  have hprod : ((P.gen p 0)⁻¹ : PSL(2, ℝ)) * ((P.gen p 1)⁻¹ : PSL(2, ℝ)) *
      ((P.gen p 2)⁻¹ : PSL(2, ℝ)) = 1 := by
    exact_mod_cast congrArg Subtype.val (P.inv_mul_eq_one p)
  have hτ2 : -(translationLength (P.isHyperbolic p 2)) ≠ 0 :=
    neg_ne_zero.2 (translationLength_pos (P.isHyperbolic p 2)).ne'
  have hrg := rightAngledHexagon_reflection_gluing (P.isCCW p) hτ2
    (hinv_conj 0) (hinv_conj 1) (hinv_conj 2) hprod
  have habs : ∀ s : Fin 3, |-(translationLength (P.isHyperbolic p s))| =
      translationLength (P.isHyperbolic p s) := fun s ↦ by
    rw [abs_neg, abs_of_pos (translationLength_pos (P.isHyperbolic p s))]
  simpa [hex, seam, habs] using hrg

/-- The group shift `cuffBase p s b : Γ` such that cuff side `cuffSide s` of tile `(γ, p, b)`
lies on `(γ * cuffBase p s b) • P.axis p s`. It equals `1` except at slot `2` on the reflected
copy `b = true`, where `R_{m₀₁}(l₂) = (gen p 0) • l₂`. -/
def cuffBase (p : ι) (s : Fin 3) (b : Bool) : Γ :=
  if s = 2 ∧ b = true then P.gen p 0 else 1

/-- Unfolding lemma for `PantsDecomposition.cuffBase`. -/
@[simp]
theorem cuffBase_def (p : ι) (s : Fin 3) (b : Bool) :
    P.cuffBase p s b = if s = 2 ∧ b = true then P.gen p 0 else 1 := by rfl

/-- The disjoint union of all hexagonal tiles `(γ, p, b)` (`γ : Γ`, `p : ι`, `b : Bool`). -/
abbrev Tile := Σ (_ : Γ) (p : ι) (_ : Bool), (P.hex p).carrier

/-- Canonical source immersion `P.sourceMap : P.Tile → ℍ`, mapping `⟨γ, p, false, x⟩` to `γ • x`
and `⟨γ, p, true, x⟩` to `γ • R_{m₀₁}(x)`. -/
def sourceMap (t : P.Tile) : ℍ :=
  match t with
  | ⟨γ, _, false, x⟩ => (γ : PSL(2, ℝ)) • (x : ℍ)
  | ⟨γ, p, true, x⟩ => (γ : PSL(2, ℝ)) • geodesicReflection (P.seam p) (x : ℍ)

/-- Unfolding lemma for `PantsDecomposition.sourceMap`. -/
theorem sourceMap_def (t : P.Tile) :
    P.sourceMap t = match t with
      | ⟨γ, _, false, x⟩ => (γ : PSL(2, ℝ)) • (x : ℍ)
      | ⟨γ, p, true, x⟩ => (γ : PSL(2, ℝ)) • geodesicReflection (P.seam p) (x : ℍ) := by rfl

/-- Evaluation of `P.sourceMap` on an unreflected tile (`b = false`). -/
@[simp]
theorem sourceMap_false (γ : Γ) (p : ι) (x : (P.hex p).carrier) :
    P.sourceMap ⟨γ, p, false, x⟩ = (γ : PSL(2, ℝ)) • (x : ℍ) := by rfl

/-- Evaluation of `P.sourceMap` on a reflected tile (`b = true`). -/
@[simp]
theorem sourceMap_true (γ : Γ) (p : ι) (x : (P.hex p).carrier) :
    P.sourceMap ⟨γ, p, true, x⟩ = (γ : PSL(2, ℝ)) • geodesicReflection (P.seam p) (x : ℍ) := by rfl

/-- Left `Γ`-action on tiles `g • ⟨γ, p, b, x⟩ = ⟨g * γ, p, b, x⟩`. -/
def tileSmul (g : Γ) (t : P.Tile) : P.Tile :=
  ⟨g * t.1, t.2.1, t.2.2.1, t.2.2.2⟩

/-- Unfolding lemma for `PantsDecomposition.tileSmul`. -/
@[simp]
theorem tileSmul_def (g : Γ) (t : P.Tile) :
    P.tileSmul g t = ⟨g * t.1, t.2.1, t.2.2.1, t.2.2.2⟩ := by rfl

/-- `sourceMap` is `Γ`-equivariant. -/
theorem sourceMap_tileSmul (g : Γ) (t : P.Tile) :
    P.sourceMap (P.tileSmul g t) = (g : PSL(2, ℝ)) • P.sourceMap t := by
  rcases t with ⟨γ, p, b, x⟩
  cases b <;> simp [mul_smul]

/-- Elementary gluing step between two tiles: either across one of the three reflection seams
(`side 1`, `side 3`, `side 5`) or across a paired cuff geodesic (`side 0`, `side 2`, `side 4`)
where `sourceMap` agrees. -/
inductive TileStep : P.Tile → P.Tile → Prop
  | seam1 (γ : Γ) (p : ι) (x : (P.hex p).carrier) (hx : (x : ℍ) ∈ (P.hex p).side 1) :
      TileStep ⟨γ, p, false, x⟩ ⟨γ, p, true, x⟩
  | seam3 (γ : Γ) (p : ι) (x : (P.hex p).carrier) (hx : (x : ℍ) ∈ (P.hex p).side 3) :
      TileStep ⟨γ, p, false, x⟩ ⟨γ * P.gen p 1, p, true, x⟩
  | seam5 (γ : Γ) (p : ι) (x : (P.hex p).carrier) (hx : (x : ℍ) ∈ (P.hex p).side 5) :
      TileStep ⟨γ, p, false, x⟩ ⟨γ * (P.gen p 0)⁻¹, p, true, x⟩
  | cuff (γ₁ γ₂ : Γ) (p : ι) (s : Fin 3) (b₁ b₂ : Bool)
      (x₁ : (P.hex p).carrier) (x₂ : (P.hex (P.partner p s)).carrier)
      (hx₁ : (x₁ : ℍ) ∈ (P.hex p).side (cuffSide s))
      (hx₂ : (x₂ : ℍ) ∈ (P.hex (P.partner p s)).side (cuffSide (P.partnerSlot p s)))
      (n : ℤ)
      (hγ : γ₂ * P.cuffBase (P.partner p s) (P.partnerSlot p s) b₂ =
        γ₁ * P.cuffBase p s b₁ * (P.gen p s) ^ n * P.glueElt p s)
      (hmap : P.sourceMap ⟨γ₁, p, b₁, x₁⟩ = P.sourceMap ⟨γ₂, P.partner p s, b₂, x₂⟩) :
      TileStep ⟨γ₁, p, b₁, x₁⟩ ⟨γ₂, P.partner p s, b₂, x₂⟩

/-- Equivalence relation generated by `TileStep`. -/
def tileRel : P.Tile → P.Tile → Prop :=
  Relation.EqvGen P.TileStep

/-- Unfolding lemma for `PantsDecomposition.tileRel`. -/
theorem tileRel_def : P.tileRel = Relation.EqvGen P.TileStep := by rfl

/-- The abstract glued space of right-angled hexagons for `P`. -/
abbrev GluedSpace : Type _ := Quot P.TileStep

/-- Quotient projection `P.Tile → P.GluedSpace`. -/
def mkGlued (t : P.Tile) : P.GluedSpace := Quot.mk P.TileStep t

/-- Unfolding lemma for `PantsDecomposition.mkGlued`. -/
theorem mkGlued_def (t : P.Tile) : P.mkGlued t = Quot.mk P.TileStep t := by rfl

/-- Induction principle on `P.GluedSpace`. -/
theorem gluedSpace_ind {motive : P.GluedSpace → Prop}
    (h : ∀ t : P.Tile, motive (P.mkGlued t)) (q : P.GluedSpace) : motive q :=
  Quot.ind h q

/-- Soundness of `P.mkGlued` with respect to `P.TileStep`. -/
theorem mkGlued_sound {t₁ t₂ : P.Tile} (h : P.TileStep t₁ t₂) :
    P.mkGlued t₁ = P.mkGlued t₂ :=
  Quot.sound h

/-- Equality criterion in `P.GluedSpace`. -/
theorem mkGlued_eq_iff {t₁ t₂ : P.Tile} :
    P.mkGlued t₁ = P.mkGlued t₂ ↔ Relation.EqvGen P.TileStep t₁ t₂ :=
  Quot.eq

/-- Quotient-topology characterization of open sets in `P.GluedSpace`. -/
theorem isOpen_gluedSpace_iff {U : Set P.GluedSpace} :
    IsOpen U ↔ IsOpen (P.mkGlued ⁻¹' U) :=
  isOpen_coinduced

/-- Continuity of `P.mkGlued`. -/
theorem continuous_mkGlued : Continuous P.mkGlued :=
  continuous_quot_mk

/-- Descend a map `P.Tile → α` respecting `P.TileStep` to `P.GluedSpace → α`. -/
def gluedLift {α : Type*} (f : P.Tile → α)
    (hf : ∀ t₁ t₂ : P.Tile, P.TileStep t₁ t₂ → f t₁ = f t₂) : P.GluedSpace → α :=
  Quot.lift f hf

/-- Evaluation of `P.gluedLift` on `P.mkGlued t`. -/
@[simp]
theorem gluedLift_mk {α : Type*} (f : P.Tile → α)
    (hf : ∀ t₁ t₂ : P.Tile, P.TileStep t₁ t₂ → f t₁ = f t₂) (t : P.Tile) :
    P.gluedLift f hf (P.mkGlued t) = f t := by rfl

/-- Continuity of `P.gluedLift`. -/
theorem continuous_gluedLift {α : Type*} [TopologicalSpace α] {f : P.Tile → α}
    (hf : ∀ t₁ t₂ : P.Tile, P.TileStep t₁ t₂ → f t₁ = f t₂) (hcont : Continuous f) :
    Continuous (P.gluedLift f hf) :=
  continuous_quot_lift hf hcont

/-- `TileStep` is preserved by left `Γ`-multiplication. -/
theorem tileStep_tileSmul (g : Γ) {t₁ t₂ : P.Tile} (h : P.TileStep t₁ t₂) :
    P.TileStep (P.tileSmul g t₁) (P.tileSmul g t₂) := by
  cases h with
  | seam1 γ p x hx => exact TileStep.seam1 (g * γ) p x hx
  | seam3 γ p x hx =>
    simpa [tileSmul, mul_assoc] using TileStep.seam3 (g * γ) p x hx
  | seam5 γ p x hx =>
    simpa [tileSmul, mul_assoc] using TileStep.seam5 (g * γ) p x hx
  | cuff γ₁ γ₂ p s b₁ b₂ x₁ x₂ hx₁ hx₂ n hγ hmap =>
    refine TileStep.cuff (g * γ₁) (g * γ₂) p s b₁ b₂ x₁ x₂ hx₁ hx₂ n ?_ ?_
    · simp only [mul_assoc, hγ]
    · change P.sourceMap (P.tileSmul g ⟨γ₁, p, b₁, x₁⟩) =
        P.sourceMap (P.tileSmul g ⟨γ₂, P.partner p s, b₂, x₂⟩)
      rw [sourceMap_tileSmul, sourceMap_tileSmul, hmap]

/-- Left `Γ`-action on `P.GluedSpace`. -/
def gluedSmul (g : Γ) : P.GluedSpace → P.GluedSpace :=
  Quot.lift (fun t ↦ P.mkGlued (P.tileSmul g t))
    (fun _ _ h ↦ Quot.sound (P.tileStep_tileSmul g h))

/-- Unfolding lemma for `PantsDecomposition.gluedSmul`. -/
@[simp]
theorem gluedSmul_mk (g : Γ) (t : P.Tile) :
    P.gluedSmul g (P.mkGlued t) = P.mkGlued (P.tileSmul g t) := by rfl

/-- `sourceMap` respects `TileStep`. -/
theorem sourceMap_eq_of_tileStep {t₁ t₂ : P.Tile} (h : P.TileStep t₁ t₂) :
    P.sourceMap t₁ = P.sourceMap t₂ := by
  cases h with
  | seam1 γ p x hx =>
    simp only [sourceMap]
    congr 1
    exact ((geodesicReflection_apply_eq_self_iff (P.seam p) x.val).2
      ((rightAngledHexagon_side_subset (P.isCCW p)).2.1 hx)).symm
  | seam3 γ p x hx =>
    simp only [sourceMap, Subgroup.coe_mul, mul_smul]
    congr 1
    have h3 := (P.reflection_gluing p).2.1 x.val hx
    calc (x : ℍ) = (P.gen p 1 : PSL(2, ℝ)) • (((P.gen p 1)⁻¹ : PSL(2, ℝ)) • (x : ℍ)) := by
          simp [← mul_smul]
      _ = (P.gen p 1 : PSL(2, ℝ)) • geodesicReflection (P.seam p) (x : ℍ) := by rw [h3]
  | seam5 γ p x hx =>
    simp only [sourceMap, Subgroup.coe_mul, mul_smul]
    congr 1
    exact ((P.reflection_gluing p).1 x.val hx).symm
  | cuff _ _ _ _ _ _ _ _ _ _ _ _ hmap => exact hmap

/-- The induced canonical projection `P.sourceProj : P.GluedSpace → ℍ`. -/
def sourceProj : P.GluedSpace → ℍ :=
  Quot.lift P.sourceMap (fun _ _ h ↦ P.sourceMap_eq_of_tileStep h)

/-- Unfolding lemma for `PantsDecomposition.sourceProj`. -/
@[simp]
theorem sourceProj_mk (t : P.Tile) : P.sourceProj (P.mkGlued t) = P.sourceMap t := by rfl

/-- `sourceProj` is continuous. -/
theorem continuous_sourceProj : Continuous P.sourceProj := by
  refine continuous_quot_lift _ ?_
  refine continuous_sigma fun γ ↦ continuous_sigma fun p ↦ continuous_sigma fun b ↦ ?_
  cases b
  · exact (continuous_const_smul (γ : PSL(2, ℝ))).comp continuous_subtypeVal
  · exact (continuous_const_smul (γ : PSL(2, ℝ))).comp
      ((geodesicReflection (P.seam p)).continuous.comp continuous_subtypeVal)

/-! ### 3. Cuff parametrization and path-connectedness of `GluedSpace` -/

/-- The starting arclength parameter `t₀` of `(P.hex p).side (cuffSide s)` along
`geodesicLine (P.axis p s)`. -/
def cuffOrigin (p : ι) (s : Fin 3) : ℝ :=
  (geodesicBetween_cuffSide_eq_mul_dilation (P.isCCW p) (k := s)).choose

/-- The cuff axis `P.axis p s` matches the `Fin 3` match in
`geodesicBetween_cuffSide_eq_mul_dilation`. -/
private theorem axis_eq_match (p : ι) (s : Fin 3) :
    (match s with
      | ⟨0, _⟩ => hyperbolicAxis (P.isHyperbolic p 0)
      | ⟨1, _⟩ => hyperbolicAxis (P.isHyperbolic p 1)
      | ⟨2, _⟩ => hyperbolicAxis (P.isHyperbolic p 2)) = P.axis p s := by
  fin_cases s <;> rfl

/-- Length of cuff side `cuffSide s` of `P.hex p` is half the translation length of `P.gen p s`. -/
theorem dist_cuffSide (p : ι) (s : Fin 3) :
    dist ((P.hex p).vertex (cuffSide s)) ((P.hex p).vertex (cuffSide s + 1)) =
      translationLength (P.isHyperbolic p s) / 2 := by
  have hrg := P.reflection_gluing p
  fin_cases s
  · exact hrg.2.2.1
  · exact hrg.2.2.2.1
  · exact hrg.2.2.2.2

/-- Exact geodesic-line formula for `geodesicBetween` on cuff side `cuffSide s`. -/
theorem geodesicLine_cuffSide (p : ι) (s : Fin 3) (t : ℝ) :
    geodesicLine (geodesicBetween ((P.hex p).vertex (cuffSide s))
        ((P.hex p).vertex (cuffSide s + 1))) t =
      geodesicLine (P.axis p s) (P.cuffOrigin p s + t) := by
  have hspec := (geodesicBetween_cuffSide_eq_mul_dilation (P.isCCW p) (k := s)).choose_spec.1 t
  rw [P.hex_def, ← P.axis_eq_match p s]
  exact hspec

/-- Cuff side `cuffSide s` of `P.hex p` is the image of `[t₀, t₀ + τ/2]` under
`geodesicLine (P.axis p s)`. -/
theorem side_cuffSide_eq_image (p : ι) (s : Fin 3) :
    (P.hex p).side (cuffSide s) =
      geodesicLine (P.axis p s) ''
        Icc (P.cuffOrigin p s) (P.cuffOrigin p s + translationLength (P.isHyperbolic p s) / 2) := by
  ext z
  rw [CompactConvexPolygon.side_def, UpperHalfPlane.mem_geodesicSegment_iff, P.dist_cuffSide p s]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨P.cuffOrigin p s + t, ⟨by linarith, by linarith⟩, (P.geodesicLine_cuffSide p s t).symm⟩
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    refine ⟨u - P.cuffOrigin p s, ⟨by linarith, by linarith⟩, ?_⟩
    rw [P.geodesicLine_cuffSide p s, add_sub_cancel]

/-- Starting vertex `vertex (cuffSide s)` on `geodesicLine (P.axis p s)`. -/
theorem vertex_cuffSide_start (p : ι) (s : Fin 3) :
    (P.hex p).vertex (cuffSide s) = geodesicLine (P.axis p s) (P.cuffOrigin p s) := by
  simpa [geodesicLine_geodesicBetween_zero] using P.geodesicLine_cuffSide p s 0

/-- Ending vertex `vertex (cuffSide s + 1)` on `geodesicLine (P.axis p s)`. -/
theorem vertex_cuffSide_end (p : ι) (s : Fin 3) :
    (P.hex p).vertex (cuffSide s + 1) =
      geodesicLine (P.axis p s)
        (P.cuffOrigin p s + translationLength (P.isHyperbolic p s) / 2) := by
  rw [← P.dist_cuffSide p s, ← P.geodesicLine_cuffSide p s, geodesicLine_geodesicBetween_dist]

/-- Action of `P.gen p s` along its axis `P.axis p s` shifts parameter by `+translationLength`. -/
theorem gen_smul_geodesicLine_axis (p : ι) (s : Fin 3) (u : ℝ) :
    (P.gen p s : PSL(2, ℝ)) • geodesicLine (P.axis p s) u =
      geodesicLine (P.axis p s) (u + translationLength (P.isHyperbolic p s)) := by
  simpa [axis] using smul_geodesicLine_hyperbolicAxis (P.isHyperbolic p s) u

/-- Action of `(P.gen p s) ^ n` along `P.axis p s` shifts parameter by `n * translationLength`. -/
theorem gen_zpow_smul_geodesicLine_axis (p : ι) (s : Fin 3) (n : ℤ) (u : ℝ) :
    ((P.gen p s ^ n : Γ) : PSL(2, ℝ)) • geodesicLine (P.axis p s) u =
      geodesicLine (P.axis p s) (u + n * translationLength (P.isHyperbolic p s)) := by
  induction n using Int.induction_on generalizing u with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Subgroup.coe_mul, mul_smul, P.gen_smul_geodesicLine_axis, ih]
    congr 1; push_cast; ring
  | pred k ih =>
    have hinv : ((P.gen p s)⁻¹ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u =
        geodesicLine (P.axis p s) (u - translationLength (P.isHyperbolic p s)) := by
      have h1 := P.gen_smul_geodesicLine_axis p s (u - translationLength (P.isHyperbolic p s))
      rw [sub_add_cancel] at h1
      calc ((P.gen p s)⁻¹ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u
          = ((P.gen p s)⁻¹ : PSL(2, ℝ)) • ((P.gen p s : PSL(2, ℝ)) •
              geodesicLine (P.axis p s) (u - translationLength (P.isHyperbolic p s))) := by
            rw [h1]
        _ = geodesicLine (P.axis p s) (u - translationLength (P.isHyperbolic p s)) := by
            simp
    rw [zpow_sub, zpow_one, Subgroup.coe_mul, mul_smul]
    have hsub : (((P.gen p s : Γ)⁻¹ : Γ) : PSL(2, ℝ)) = ((P.gen p s : PSL(2, ℝ)))⁻¹ := rfl
    rw [hsub, hinv, ih]
    congr 1; push_cast; ring

/-- Exact reflected-cuff formula for `b = true` on all three cuff slots `s : Fin 3`. -/
theorem sourceMap_cuffSide_true (p : ι) (s : Fin 3) (u : ℝ) :
    ((P.cuffBase p s true)⁻¹ : PSL(2, ℝ)) •
      geodesicReflection (P.seam p) (geodesicLine (P.axis p s) u) =
    geodesicLine (P.axis p s)
      (if s = 1 then 2 * P.cuffOrigin p 1 - u
       else 2 * P.cuffOrigin p s + translationLength (P.isHyperbolic p s) - u) := by
  set τ := translationLength (P.isHyperbolic p s)
  have hτ : 0 < τ := translationLength_pos (P.isHyperbolic p s)
  have hrg := P.reflection_gluing p
  have hsub := rightAngledHexagon_side_subset (P.isCCW p)
  let φ : ℍ → ℍ := fun z ↦
    ((P.cuffBase p s true)⁻¹ : PSL(2, ℝ)) • geodesicReflection (P.seam p) z
  have hends : ∃ a b : ℝ, b ≠ a ∧
      φ (geodesicLine (P.axis p s) a) = geodesicLine (P.axis p s) a ∧
      φ (geodesicLine (P.axis p s) b) = geodesicLine (P.axis p s) (2 * a - b) ∧
      2 * a = if s = 1 then 2 * P.cuffOrigin p 1 else 2 * P.cuffOrigin p s + τ := by
    fin_cases s <;> dsimp only
    · refine ⟨P.cuffOrigin p 0 + τ / 2, P.cuffOrigin p 0, by linarith, ?_, ?_, by simp; ring⟩
      · have hv1 : (P.hex p).vertex 1 ∈ (P.hex p).side 1 := by
          rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _
        have hfix : geodesicReflection (P.seam p) ((P.hex p).vertex 1) = (P.hex p).vertex 1 :=
          (geodesicReflection_apply_eq_self_iff (P.seam p) _).2 (hsub.2.1 hv1)
        have hve : (P.hex p).vertex 1 = geodesicLine (P.axis p 0) (P.cuffOrigin p 0 + τ / 2) :=
          P.vertex_cuffSide_end p 0
        change φ (geodesicLine (P.axis p 0) (P.cuffOrigin p 0 + τ / 2)) =
          geodesicLine (P.axis p 0) (P.cuffOrigin p 0 + τ / 2)
        rw [← hve]
        simpa [φ, cuffBase] using hfix
      · have hv0 : (P.hex p).vertex 0 ∈ (P.hex p).side 5 := by
          rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.right_mem_geodesicSegment _ _
        have h5 := hrg.1 _ hv0
        have href : geodesicReflection (P.seam p) ((P.hex p).vertex 0) =
            (P.gen p 0 : PSL(2, ℝ)) • (P.hex p).vertex 0 := by
          calc geodesicReflection (P.seam p) ((P.hex p).vertex 0)
              = (P.gen p 0 : PSL(2, ℝ)) • (((P.gen p 0)⁻¹ : PSL(2, ℝ)) •
                  geodesicReflection (P.seam p) ((P.hex p).vertex 0)) := by simp [← mul_smul]
            _ = (P.gen p 0 : PSL(2, ℝ)) • (P.hex p).vertex 0 := by rw [h5]
        have hlin : 2 * (P.cuffOrigin p 0 + τ / 2) - P.cuffOrigin p 0 =
            P.cuffOrigin p 0 + τ := by ring
        have hvs : (P.hex p).vertex 0 = geodesicLine (P.axis p 0) (P.cuffOrigin p 0) :=
          P.vertex_cuffSide_start p 0
        change φ (geodesicLine (P.axis p 0) (P.cuffOrigin p 0)) =
          geodesicLine (P.axis p 0) (2 * (P.cuffOrigin p 0 + τ / 2) - P.cuffOrigin p 0)
        rw [hlin, ← P.gen_smul_geodesicLine_axis p 0, ← hvs]
        simpa [φ, cuffBase] using href
    · refine ⟨P.cuffOrigin p 1, P.cuffOrigin p 1 + τ / 2, by linarith, ?_, ?_, by simp⟩
      · have hv2 : (P.hex p).vertex 2 ∈ (P.hex p).side 1 := by
          rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.right_mem_geodesicSegment _ _
        have hfix : geodesicReflection (P.seam p) ((P.hex p).vertex 2) = (P.hex p).vertex 2 :=
          (geodesicReflection_apply_eq_self_iff (P.seam p) _).2 (hsub.2.1 hv2)
        have hvs : (P.hex p).vertex 2 = geodesicLine (P.axis p 1) (P.cuffOrigin p 1) :=
          P.vertex_cuffSide_start p 1
        change φ (geodesicLine (P.axis p 1) (P.cuffOrigin p 1)) =
          geodesicLine (P.axis p 1) (P.cuffOrigin p 1)
        rw [← hvs]
        simpa [φ, cuffBase] using hfix
      · have hv3 : (P.hex p).vertex 3 ∈ (P.hex p).side 3 := by
          rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _
        have h3 := (hrg.2.1 _ hv3).symm
        have hlin : 2 * P.cuffOrigin p 1 - (P.cuffOrigin p 1 + τ / 2) =
            (P.cuffOrigin p 1 + τ / 2) + (-1 : ℤ) * τ := by push_cast; ring
        have hve : (P.hex p).vertex 3 = geodesicLine (P.axis p 1) (P.cuffOrigin p 1 + τ / 2) :=
          P.vertex_cuffSide_end p 1
        change φ (geodesicLine (P.axis p 1) (P.cuffOrigin p 1 + τ / 2)) =
          geodesicLine (P.axis p 1) (2 * P.cuffOrigin p 1 - (P.cuffOrigin p 1 + τ / 2))
        rw [hlin, ← P.gen_zpow_smul_geodesicLine_axis p 1 (-1), zpow_neg_one, ← hve]
        simpa [φ, cuffBase] using h3
    · refine ⟨P.cuffOrigin p 2 + τ / 2, P.cuffOrigin p 2, by linarith, ?_, ?_, by simp; ring⟩
      · have hv5 : (P.hex p).vertex 5 ∈ (P.hex p).side 5 := by
          rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _
        have h5 := hrg.1 _ hv5
        have hve : (P.hex p).vertex 5 = geodesicLine (P.axis p 2) (P.cuffOrigin p 2 + τ / 2) :=
          P.vertex_cuffSide_end p 2
        change ((P.gen p 0)⁻¹ : PSL(2, ℝ)) •
            geodesicReflection (P.seam p) (geodesicLine (P.axis p 2) (P.cuffOrigin p 2 + τ / 2)) =
          geodesicLine (P.axis p 2) (P.cuffOrigin p 2 + τ / 2)
        rw [← hve]
        exact h5
      · have hv4 : (P.hex p).vertex 4 ∈ (P.hex p).side 3 := by
          rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.right_mem_geodesicSegment _ _
        have h3 := (hrg.2.1 _ hv4).symm
        have hprod : ((P.gen p 0)⁻¹ : PSL(2, ℝ)) * ((P.gen p 1)⁻¹ : PSL(2, ℝ)) =
            (P.gen p 2 : PSL(2, ℝ)) := by
          have h1 := P.inv_mul_eq_one p
          have h2 : (P.gen p 0)⁻¹ * (P.gen p 1)⁻¹ = P.gen p 2 := by
            calc (P.gen p 0)⁻¹ * (P.gen p 1)⁻¹
                = (P.gen p 0)⁻¹ * (P.gen p 1)⁻¹ * (P.gen p 2)⁻¹ * P.gen p 2 := by group
              _ = 1 * P.gen p 2 := by rw [h1]
              _ = P.gen p 2 := one_mul _
          exact_mod_cast congrArg Subtype.val h2
        have hlin : 2 * (P.cuffOrigin p 2 + τ / 2) - P.cuffOrigin p 2 =
            P.cuffOrigin p 2 + τ := by ring
        have hvs : (P.hex p).vertex 4 = geodesicLine (P.axis p 2) (P.cuffOrigin p 2) :=
          P.vertex_cuffSide_start p 2
        change φ (geodesicLine (P.axis p 2) (P.cuffOrigin p 2)) =
          geodesicLine (P.axis p 2) (2 * (P.cuffOrigin p 2 + τ / 2) - P.cuffOrigin p 2)
        rw [hlin, ← P.gen_smul_geodesicLine_axis p 2, ← hvs]
        change ((P.gen p 0)⁻¹ : PSL(2, ℝ)) • geodesicReflection (P.seam p) ((P.hex p).vertex 4) =
          (P.gen p 2 : PSL(2, ℝ)) • (P.hex p).vertex 4
        rw [h3, ← mul_smul, hprod]
  obtain ⟨a, b, hab, hfa, hfb, h2a⟩ := hends
  let k : PSL(2, ℝ) :=
    ((P.cuffBase p s true)⁻¹ : PSL(2, ℝ)) * P.seam p * pslConjJ ((P.seam p)⁻¹ * P.axis p s)
  have hφ_line : ∀ t : ℝ, φ (geodesicLine (P.axis p s) t) = geodesicLine k t := fun t ↦ by
    dsimp only [φ]
    rw [geodesicReflection_apply, smul_geodesicLine, ← geodesicLine_pslConjJ,
      smul_geodesicLine, smul_geodesicLine]
    simp [k, mul_assoc]
  have hne_pts : geodesicLine (P.axis p s) a ≠ geodesicLine (P.axis p s) (2 * a - b) := by
    intro heq
    exact hab (by linarith [(isometry_geodesicLine (P.axis p s)).injective heq])
  have hrange : Set.range (geodesicLine k) = Set.range (geodesicLine (P.axis p s)) :=
    range_geodesicLine_eq_of_mem hne_pts
      ⟨a, (hφ_line a).symm.trans hfa⟩ ⟨b, (hφ_line b).symm.trans hfb⟩
      (mem_range_self _) (mem_range_self _)
  rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq hrange.symm with
    ⟨c, hk⟩ | ⟨c, hk⟩
  · exfalso
    have ha' : c + a = a := by
      have := (hφ_line a).symm.trans hfa
      rw [hk, geodesicLine_mul_dilation] at this
      exact (isometry_geodesicLine (P.axis p s)).injective this
    have hb' : c + b = 2 * a - b := by
      have := (hφ_line b).symm.trans hfb
      rw [hk, geodesicLine_mul_dilation] at this
      exact (isometry_geodesicLine (P.axis p s)).injective this
    exact hab (by linarith)
  · have ha' : -(c + a) = a := by
      have := (hφ_line a).symm.trans hfa
      rw [hk, geodesicLine_mul_dilation, geodesicLine_mul_pslS] at this
      exact (isometry_geodesicLine (P.axis p s)).injective this
    have hres : φ (geodesicLine (P.axis p s) u) =
        geodesicLine (P.axis p s) (-(c + u)) := by
      rw [hφ_line u, hk, geodesicLine_mul_dilation, geodesicLine_mul_pslS]
    dsimp only [φ] at hres
    rw [hres]
    congr 1
    split_ifs at h2a ⊢ <;> linarith

/-- Every point on `range (geodesicLine (P.axis p s))` is covered by some `(P.gen p s)^n`-translate
of cuff side `cuffSide s` on tile `b = false` or `b = true`. -/
theorem exists_cuff_cover (p : ι) (s : Fin 3) (u : ℝ) :
    ∃ (n : ℤ) (b : Bool) (x : (P.hex p).carrier),
      (x : ℍ) ∈ (P.hex p).side (cuffSide s) ∧
      P.sourceMap ⟨(P.gen p s) ^ n * (P.cuffBase p s b)⁻¹, p, b, x⟩ =
        geodesicLine (P.axis p s) u := by
  set τ := translationLength (P.isHyperbolic p s)
  have hτ : 0 < τ := translationLength_pos (P.isHyperbolic p s)
  set t₀ := P.cuffOrigin p s
  set n : ℤ := ⌊(u - t₀) / τ⌋
  set r : ℝ := u - t₀ - n * τ
  have hr0 : 0 ≤ r := by
    have hfl : (n : ℝ) ≤ (u - t₀) / τ := Int.floor_le _
    have := (le_div_iff₀ hτ).1 hfl
    linarith
  have hr1 : r < τ := by
    have hfl : (u - t₀) / τ < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ hτ).1 hfl
    linarith
  by_cases hr_half : r ≤ τ / 2
  · have hx_side : geodesicLine (P.axis p s) (t₀ + r) ∈ (P.hex p).side (cuffSide s) := by
      rw [P.side_cuffSide_eq_image p s]
      exact ⟨t₀ + r, ⟨by linarith, by linarith⟩, rfl⟩
    refine ⟨n, false, ⟨geodesicLine (P.axis p s) (t₀ + r),
      (P.hex p).side_subset_carrier _ hx_side⟩, hx_side, ?_⟩
    simp only [sourceMap, cuffBase, Bool.false_eq_true, and_false, ↓reduceIte, inv_one, mul_one,
      P.gen_zpow_smul_geodesicLine_axis]
    congr 1; linarith
  · push Not at hr_half
    have hx_side : geodesicLine (P.axis p s) (t₀ + τ - r) ∈ (P.hex p).side (cuffSide s) := by
      rw [P.side_cuffSide_eq_image p s]
      exact ⟨t₀ + τ - r, ⟨by linarith, by linarith⟩, rfl⟩
    by_cases hs1 : s = 1
    · subst hs1
      refine ⟨n + 1, true, ⟨geodesicLine (P.axis p 1) (t₀ + τ - r),
        (P.hex p).side_subset_carrier _ hx_side⟩, hx_side, ?_⟩
      simp only [sourceMap, Subgroup.coe_mul, mul_smul]
      have hcb : (((P.cuffBase p 1 true)⁻¹ : Γ) : PSL(2, ℝ)) =
          ((P.cuffBase p 1 true : PSL(2, ℝ)))⁻¹ := rfl
      rw [hcb, P.sourceMap_cuffSide_true p 1, ite_eq_left rfl, P.gen_zpow_smul_geodesicLine_axis]
      congr 1; push_cast; linarith
    · refine ⟨n, true, ⟨geodesicLine (P.axis p s) (t₀ + τ - r),
        (P.hex p).side_subset_carrier _ hx_side⟩, hx_side, ?_⟩
      simp only [sourceMap, Subgroup.coe_mul, mul_smul]
      have hcb : (((P.cuffBase p s true)⁻¹ : Γ) : PSL(2, ℝ)) =
          ((P.cuffBase p s true : PSL(2, ℝ)))⁻¹ := rfl
      rw [hcb, P.sourceMap_cuffSide_true p s, ite_eq_right hs1, P.gen_zpow_smul_geodesicLine_axis]
      congr 1; linarith

/-- Conjugation by `P.glueElt p s` carries the axis of `(partner p s, partnerSlot p s)` to the
reverse of `P.axis p s`. -/
theorem glueElt_smul_axis_range (p : ι) (s : Fin 3) :
    Set.range (geodesicLine ((P.glueElt p s : PSL(2, ℝ)) *
        P.axis (P.partner p s) (P.partnerSlot p s))) =
      Set.range (geodesicLine (P.axis p s)) ∧
    leftHalfPlane ((P.glueElt p s : PSL(2, ℝ)) *
        P.axis (P.partner p s) (P.partnerSlot p s)) =
      rightHalfPlane (P.axis p s) := by
  set p' := P.partner p s
  set s' := P.partnerSlot p s
  set c : PSL(2, ℝ) := (P.glueElt p s : PSL(2, ℝ))
  have hconj : c * (P.gen p' s' : PSL(2, ℝ)) * c⁻¹ = ((P.gen p s : PSL(2, ℝ)))⁻¹ := by
    simpa [c] using congrArg Subtype.val (P.glueElt_conj_gen p s)
  have hpslS_sq : pslS * pslS = (1 : PSL(2, ℝ)) := by
    calc pslS * pslS = pslS * pslS⁻¹ := by rw [pslS_inv]
      _ = 1 := mul_inv_cancel _
  have hneg : (P.gen p s : PSL(2, ℝ)) =
      (c * P.axis p' s' * pslS) *
        ((dilation (translationLength (P.isHyperbolic p' s')) : SL(2, ℝ)) : PSL(2, ℝ)) *
        (c * P.axis p' s' * pslS)⁻¹ := by
    have h1 := eq_conj_dilation_translationLength (P.isHyperbolic p' s')
    have h2 := congrArg Inv.inv hconj
    have hinv_dil :
        (((dilation (translationLength (P.isHyperbolic p' s')) : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
        pslS * ((dilation (translationLength (P.isHyperbolic p' s')) : SL(2, ℝ)) : PSL(2, ℝ)) *
          pslS⁻¹ := by
      have hmul :
          ((dilation (translationLength (P.isHyperbolic p' s')) : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((dilation (-(translationLength (P.isHyperbolic p' s'))) : SL(2, ℝ)) : PSL(2, ℝ)) =
            1 := by
        rw [← QuotientGroup.mk_mul, ← dilation_add, add_neg_cancel, dilation_zero,
          QuotientGroup.mk_one]
      rw [(eq_inv_of_mul_eq_one_right hmul).symm, pslS_inv, pslS_mul_dilation_mul_pslS]
    have h3 : (P.gen p s : PSL(2, ℝ)) = c * ((P.gen p' s' : PSL(2, ℝ)))⁻¹ * c⁻¹ := by
      simpa [mul_assoc] using h2.symm
    have h1_inv : ((P.gen p' s' : PSL(2, ℝ)))⁻¹ =
        P.axis p' s' * pslS *
          ((dilation (translationLength (P.isHyperbolic p' s')) : SL(2, ℝ)) : PSL(2, ℝ)) *
          pslS⁻¹ * (P.axis p' s')⁻¹ := by
      have := congrArg Inv.inv h1
      simpa [axis, hinv_dil, mul_assoc] using this
    rw [h3, h1_inv]
    simp only [mul_inv_rev, mul_assoc]
  have h_att : (c * P.axis p' s' * pslS) • (OnePoint.infty : OnePoint ℝ) =
      P.axis p s • (OnePoint.infty : OnePoint ℝ) := by
    rw [P.axis_def p s, hyperbolicAxis_smul_infty (P.isHyperbolic p s)]
    exact (attractingFixedPoint_eq_of_conj_dilation (translationLength_pos _) hneg
      (P.isHyperbolic p s)).symm
  have hrange_k : Set.range (geodesicLine (c * P.axis p' s' * pslS)) =
      Set.range (geodesicLine (P.axis p s)) := by
    have hsm : (P.gen p s : PSL(2, ℝ)) • Set.range (geodesicLine (c * P.axis p' s' * pslS)) =
        Set.range (geodesicLine (c * P.axis p' s' * pslS)) := by
      ext z
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      constructor <;> rintro ⟨t, ht⟩
      · refine ⟨t + translationLength (P.isHyperbolic p' s'), ?_⟩
        have hstep : (P.gen p s : PSL(2, ℝ)) * (c * P.axis p' s' * pslS) =
            (c * P.axis p' s' * pslS) *
              ((dilation (translationLength (P.isHyperbolic p' s')) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          rw [hneg]; group
        have hz : z = (P.gen p s : PSL(2, ℝ)) •
            geodesicLine (c * P.axis p' s' * pslS) t := by
          rw [ht, smul_inv_smul]
        rw [hz, smul_geodesicLine, hstep, geodesicLine_mul_dilation, add_comm]
      · refine ⟨t - translationLength (P.isHyperbolic p' s'), ?_⟩
        have hstep : ((P.gen p s : PSL(2, ℝ)))⁻¹ * (c * P.axis p' s' * pslS) =
            (c * P.axis p' s' * pslS) *
              ((dilation (-(translationLength (P.isHyperbolic p' s'))) : SL(2, ℝ)) :
                PSL(2, ℝ)) := by
          have hmul :
              ((dilation (translationLength (P.isHyperbolic p' s')) : SL(2, ℝ)) : PSL(2, ℝ)) *
              ((dilation (-(translationLength (P.isHyperbolic p' s'))) : SL(2, ℝ)) : PSL(2, ℝ)) =
                1 := by
            rw [← QuotientGroup.mk_mul, ← dilation_add, add_neg_cancel, dilation_zero,
              QuotientGroup.mk_one]
          have hdinv := (eq_inv_of_mul_eq_one_right hmul).symm
          have hni := congrArg Inv.inv hneg
          simp only [mul_inv_rev, inv_inv, hdinv, mul_assoc] at hni
          rw [hni]; group
        rw [← ht, smul_geodesicLine, hstep, geodesicLine_mul_dilation]
        congr 1; ring
    simpa [axis] using
      range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq (P.isHyperbolic p s) hsm
  have hsame : ∃ d : ℝ, c * P.axis p' s' * pslS =
      P.axis p s * ((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq hrange_k.symm with
      ⟨d, hd⟩ | ⟨d, hd⟩
    · exact ⟨d, hd⟩
    · exfalso
      have h0 : P.axis p s • (OnePoint.infty : OnePoint ℝ) =
          P.axis p s • ((0 : ℝ) : OnePoint ℝ) := by
        calc P.axis p s • (OnePoint.infty : OnePoint ℝ)
            = (c * P.axis p' s' * pslS) • (OnePoint.infty : OnePoint ℝ) := h_att.symm
          _ = (P.axis p s * pslS * ↑(dilation d)) • (OnePoint.infty : OnePoint ℝ) := by rw [hd]
          _ = P.axis p s • (pslS • (((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) •
                (OnePoint.infty : OnePoint ℝ))) := by rw [mul_smul, mul_smul]
          _ = P.axis p s • ((0 : ℝ) : OnePoint ℝ) := by
              rw [dilation_smul_infty, pslS_smul_infty]
      exact (OnePoint.coe_ne_infty 0).symm (MulAction.injective _ h0)
  obtain ⟨d, hd⟩ := hsame
  have hc : c * P.axis p' s' = P.axis p s * pslS * ((dilation (-d) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    have hd_swap : ((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) * pslS =
        pslS * ((dilation (-d) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      have h1 := pslS_mul_dilation_mul_pslS d
      calc ((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) * pslS
          = (pslS * pslS) * ((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) * pslS := by
            rw [hpslS_sq, one_mul]
        _ = pslS * (pslS * ((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) * pslS) := by group
        _ = pslS * ((dilation (-d) : SL(2, ℝ)) : PSL(2, ℝ)) := by rw [h1]
    calc c * P.axis p' s'
        = (c * P.axis p' s' * pslS) * pslS := by rw [mul_assoc, hpslS_sq, mul_one]
      _ = P.axis p s * ((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) * pslS := by rw [hd]
      _ = P.axis p s * (((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) * pslS) := mul_assoc _ _ _
      _ = P.axis p s * pslS * ((dilation (-d) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          rw [hd_swap, ← mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hc, range_geodesicLine_mul_dilation, range_geodesicLine_mul_pslS]
  · rw [hc, leftHalfPlane_mul_dilation, leftHalfPlane_mul_pslS]

/-- `P.GluedSpace` is path-connected. -/
instance pathConnectedSpace_gluedSpace : PathConnectedSpace P.GluedSpace := by
  have htile_pc : ∀ (γ : Γ) (p : ι) (b : Bool) (x y : (P.hex p).carrier),
      Joined (P.mkGlued ⟨γ, p, b, x⟩) (P.mkGlued ⟨γ, p, b, y⟩) := by
    intro γ p b x y
    have hpc : IsPathConnected (P.hex p).carrier := by
      simpa using (P.hex p).toConvexPolygon.isPathConnected_carrier
    obtain ⟨γp, hγp⟩ := hpc.joinedIn x.val x.property y.val y.property
    let f : (P.hex p).carrier → P.GluedSpace := fun z ↦ P.mkGlued ⟨γ, p, b, z⟩
    have hf : Continuous f := by
      have hinc : Continuous (fun z : (P.hex p).carrier ↦ (⟨γ, p, b, z⟩ : P.Tile)) := by
        exact continuous_sigmaMk.comp
          (continuous_sigmaMk.comp (continuous_sigmaMk.comp continuous_id))
      exact continuous_quot_mk.comp hinc
    let pathCar : Path x y :=
      { toFun := fun t ↦ ⟨γp t, hγp t⟩
        continuous_toFun := γp.continuous.subtype_mk _
        source' := Subtype.ext γp.source
        target' := Subtype.ext γp.target }
    exact ⟨pathCar.map hf⟩
  let basePt (p : ι) : (P.hex p).carrier := ⟨(P.hex p).vertex 0, (P.hex p).vertex_mem_carrier 0⟩
  have hbase_same : ∀ (γ : Γ) (p : ι),
      Joined (P.mkGlued ⟨γ, p, false, basePt p⟩) (P.mkGlued ⟨γ, p, true, basePt p⟩) := by
    intro γ p
    let v1 : (P.hex p).carrier := ⟨(P.hex p).vertex 1, (P.hex p).vertex_mem_carrier 1⟩
    have hv1 : (v1 : ℍ) ∈ (P.hex p).side 1 := by
      rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _
    have hstep : P.mkGlued ⟨γ, p, false, v1⟩ = P.mkGlued ⟨γ, p, true, v1⟩ :=
      Quot.sound (TileStep.seam1 γ p v1 hv1)
    exact (htile_pc γ p false (basePt p) v1).trans
      (hstep ▸ htile_pc γ p true v1 (basePt p))
  have hbase_gen : ∀ (γ : Γ) (p : ι) (s : Fin 3),
      Joined (P.mkGlued ⟨γ, p, false, basePt p⟩)
        (P.mkGlued ⟨γ * P.gen p s, p, false, basePt p⟩) := by
    have h0_inv : ∀ g : Γ, ∀ p : ι,
        Joined (P.mkGlued ⟨g, p, false, basePt p⟩)
          (P.mkGlued ⟨g * (P.gen p 0)⁻¹, p, false, basePt p⟩) := by
      intro g p
      have hv0 : (basePt p : ℍ) ∈ (P.hex p).side 5 := by
        rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.right_mem_geodesicSegment _ _
      have hstep : P.mkGlued ⟨g, p, false, basePt p⟩ =
          P.mkGlued ⟨g * (P.gen p 0)⁻¹, p, true, basePt p⟩ :=
        Quot.sound (TileStep.seam5 g p (basePt p) hv0)
      exact hstep ▸ (hbase_same (g * (P.gen p 0)⁻¹) p).symm
    have h0 : ∀ g : Γ, ∀ p : ι,
        Joined (P.mkGlued ⟨g, p, false, basePt p⟩)
          (P.mkGlued ⟨g * P.gen p 0, p, false, basePt p⟩) := by
      intro g p
      simpa [mul_assoc] using (h0_inv (g * P.gen p 0) p).symm
    have h1 : ∀ g : Γ, ∀ p : ι,
        Joined (P.mkGlued ⟨g, p, false, basePt p⟩)
          (P.mkGlued ⟨g * P.gen p 1, p, false, basePt p⟩) := by
      intro g p
      let v3 : (P.hex p).carrier := ⟨(P.hex p).vertex 3, (P.hex p).vertex_mem_carrier 3⟩
      have hv3 : (v3 : ℍ) ∈ (P.hex p).side 3 := by
        rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _
      have hstep : P.mkGlued ⟨g, p, false, v3⟩ = P.mkGlued ⟨g * P.gen p 1, p, true, v3⟩ :=
        Quot.sound (TileStep.seam3 g p v3 hv3)
      exact (htile_pc g p false (basePt p) v3).trans
        ((hstep ▸ htile_pc (g * P.gen p 1) p true v3 (basePt p)).trans
          (hbase_same (g * P.gen p 1) p).symm)
    intro γ p s
    fin_cases s
    · exact h0 γ p
    · exact h1 γ p
    · have h2_eq : P.gen p 2 = (P.gen p 0)⁻¹ * (P.gen p 1)⁻¹ := by
        have h := P.inv_mul_eq_one p
        calc P.gen p 2 = (P.gen p 0)⁻¹ * (P.gen p 1)⁻¹ * (P.gen p 2)⁻¹ * P.gen p 2 := by
              rw [h, one_mul]
          _ = (P.gen p 0)⁻¹ * (P.gen p 1)⁻¹ := by group
      have h1_inv : ∀ g : Γ, Joined (P.mkGlued ⟨g, p, false, basePt p⟩)
          (P.mkGlued ⟨g * (P.gen p 1)⁻¹, p, false, basePt p⟩) := fun g ↦ by
        simpa [mul_assoc] using (h1 (g * (P.gen p 1)⁻¹) p).symm
      change Joined (P.mkGlued ⟨γ, p, false, basePt p⟩)
        (P.mkGlued ⟨γ * P.gen p 2, p, false, basePt p⟩)
      rw [h2_eq, ← mul_assoc]
      exact (h0_inv γ p).trans (h1_inv (γ * (P.gen p 0)⁻¹))
  have hbase_gen_zpow : ∀ (γ : Γ) (p : ι) (s : Fin 3) (n : ℤ),
      Joined (P.mkGlued ⟨γ, p, false, basePt p⟩)
        (P.mkGlued ⟨γ * (P.gen p s) ^ n, p, false, basePt p⟩) := by
    intro γ p s n
    induction n using Int.induction_on generalizing γ with
    | zero => simpa using Joined.refl _
    | succ k ih =>
      rw [zpow_add, zpow_one, ← mul_assoc]
      exact (ih γ).trans (hbase_gen (γ * P.gen p s ^ (k : ℤ)) p s)
    | pred k ih =>
      rw [zpow_sub, zpow_one, ← mul_assoc]
      have hinv : Joined (P.mkGlued ⟨γ * P.gen p s ^ (-(k : ℤ)), p, false, basePt p⟩)
          (P.mkGlued ⟨γ * P.gen p s ^ (-(k : ℤ)) * (P.gen p s)⁻¹, p, false, basePt p⟩) := by
        simpa [mul_assoc] using (hbase_gen (γ * P.gen p s ^ (-(k : ℤ)) * (P.gen p s)⁻¹) p s).symm
      exact (ih γ).trans hinv
  have hbase_glue : ∀ (γ : Γ) (p : ι) (s : Fin 3),
      Joined (P.mkGlued ⟨γ, p, false, basePt p⟩)
        (P.mkGlued ⟨γ * P.glueElt p s, P.partner p s, false, basePt (P.partner p s)⟩) := by
    intro γ p s
    set p' := P.partner p s
    set s' := P.partnerSlot p s
    let v : (P.hex p).carrier :=
      ⟨(P.hex p).vertex (cuffSide s), (P.hex p).vertex_mem_carrier _⟩
    have hv : (v : ℍ) ∈ (P.hex p).side (cuffSide s) := by
      rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _
    have hv_range : ((P.glueElt p s)⁻¹ : PSL(2, ℝ)) • (v : ℍ) ∈
        Set.range (geodesicLine (P.axis p' s')) := by
      have h1 : (v : ℍ) ∈ Set.range (geodesicLine (P.axis p s)) := by
        dsimp only [v]; rw [P.vertex_cuffSide_start]; exact mem_range_self _
      rw [← (P.glueElt_smul_axis_range p s).1] at h1
      obtain ⟨u, hu⟩ := h1
      refine ⟨u, ?_⟩
      rw [← hu, ← smul_geodesicLine, inv_smul_smul]
    obtain ⟨u, hu⟩ := hv_range
    obtain ⟨n, b', x', hx', hmap'⟩ := P.exists_cuff_cover p' s' u
    set γ₂ := γ * P.glueElt p s * (P.gen p' s') ^ n * (P.cuffBase p' s' b')⁻¹
    have hγ_rel : γ₂ * P.cuffBase p' s' b' =
        γ * P.cuffBase p s false * (P.gen p s) ^ (-n) * P.glueElt p s := by
      have hconj : (P.gen p s) ^ (-n) * P.glueElt p s = P.glueElt p s * (P.gen p' s') ^ n := by
        have h1 := P.glueElt_conj_gen p s
        have hpow : P.glueElt p s * (P.gen p' s') ^ n * (P.glueElt p s)⁻¹ =
            ((P.gen p s)⁻¹) ^ n := by
          simpa [conj_zpow] using congrArg (· ^ n) h1
        rw [inv_zpow'] at hpow
        calc (P.gen p s) ^ (-n) * P.glueElt p s
            = (P.glueElt p s * (P.gen p' s') ^ n * (P.glueElt p s)⁻¹) * P.glueElt p s := by
              rw [hpow]
          _ = P.glueElt p s * (P.gen p' s') ^ n := by group
      simp only [γ₂, cuffBase, Bool.false_eq_true, and_false, ↓reduceIte, mul_one, mul_assoc]
      rw [inv_mul_cancel, mul_one, ← mul_assoc _ (P.glueElt p s), hconj, mul_assoc]
    have hmap_eq : P.sourceMap ⟨γ, p, false, v⟩ = P.sourceMap ⟨γ₂, p', b', x'⟩ := by
      have hsm : P.sourceMap ⟨γ₂, p', b', x'⟩ =
          ((γ * P.glueElt p s : Γ) : PSL(2, ℝ)) •
            P.sourceMap ⟨(P.gen p' s') ^ n * (P.cuffBase p' s' b')⁻¹, p', b', x'⟩ := by
        rw [← P.sourceMap_tileSmul]; simp [tileSmul, γ₂, mul_assoc]
      rw [hsm, hmap', hu, Subgroup.coe_mul, mul_smul]
      have : (P.glueElt p s : PSL(2, ℝ)) • (((P.glueElt p s)⁻¹ : PSL(2, ℝ)) • (v : ℍ)) =
          (v : ℍ) := by simp [← mul_smul]
      rw [this]; rfl
    have hcuff_step : P.mkGlued ⟨γ, p, false, v⟩ = P.mkGlued ⟨γ₂, p', b', x'⟩ :=
      Quot.sound (TileStep.cuff γ γ₂ p s false b' v x' hv hx' (-n) hγ_rel hmap_eq)
    have hjoin_b' : Joined (P.mkGlued ⟨γ₂, p', b', x'⟩) (P.mkGlued ⟨γ₂, p', false, basePt p'⟩) := by
      cases b'
      · exact htile_pc γ₂ p' false x' (basePt p')
      · exact (htile_pc γ₂ p' true x' (basePt p')).trans (hbase_same γ₂ p').symm
    have hjoin_cb : Joined (P.mkGlued ⟨γ₂, p', false, basePt p'⟩)
        (P.mkGlued ⟨γ * P.glueElt p s * (P.gen p' s') ^ n, p', false, basePt p'⟩) := by
      simp only [γ₂, cuffBase]
      split_ifs
      · simpa [mul_assoc] using
          hbase_gen (γ * P.glueElt p s * (P.gen p' s') ^ n * (P.gen p' 0)⁻¹) p' 0
      · simpa using Joined.refl _
    have hjoin_n : Joined
        (P.mkGlued ⟨γ * P.glueElt p s * (P.gen p' s') ^ n, p', false, basePt p'⟩)
        (P.mkGlued ⟨γ * P.glueElt p s, p', false, basePt p'⟩) := by
      simpa [mul_assoc, ← zpow_add] using
        hbase_gen_zpow (γ * P.glueElt p s * (P.gen p' s') ^ n) p' s' (-n)
    exact (htile_pc γ p false (basePt p) v).trans
      ((hcuff_step ▸ hjoin_b').trans (hjoin_cb.trans hjoin_n))
  have p₀ : ι := Classical.arbitrary ι
  refine ⟨⟨P.mkGlued ⟨1, p₀, false, basePt p₀⟩⟩, fun q₁ q₂ ↦ ?_⟩
  have hrel_join : ∀ a b : Γ × ι,
      Relation.EqvGen
        (fun x y : Γ × ι ↦
          (∃ s : Fin 3, y = (x.1 * P.gen x.2 s, x.2)) ∨
          (∃ s : Fin 3, y = (x.1 * P.glueElt x.2 s, P.partner x.2 s))) a b →
      Joined (P.mkGlued ⟨a.1, a.2, false, basePt a.2⟩)
        (P.mkGlued ⟨b.1, b.2, false, basePt b.2⟩) := by
    intro a b h
    induction h with
    | rel x y hxy =>
      rcases hxy with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact hbase_gen x.1 x.2 s
      · exact hbase_glue x.1 x.2 s
    | refl _ => exact Joined.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hto_base : ∀ q : P.GluedSpace, Joined (P.mkGlued ⟨1, p₀, false, basePt p₀⟩) q := by
    intro q
    induction q using Quot.ind with
    | _ t =>
      rcases t with ⟨γ, p, b, x⟩
      have hconn := hrel_join (1, p₀) (γ, p) (P.connected γ p₀ p)
      cases b
      · exact hconn.trans (htile_pc γ p false (basePt p) x)
      · exact hconn.trans ((hbase_same γ p).trans (htile_pc γ p true (basePt p) x))
  exact (hto_base q₁).symm.trans (hto_base q₂)

end

end PantsDecomposition

end PantsDecompositionSection

end TauCeti.UpperHalfPlane
