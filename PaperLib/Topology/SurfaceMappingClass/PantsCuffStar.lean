module

public import PaperLib.Topology.SurfaceMappingClass.PantsTileHomeo

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment

/-!
# Cuff-Axis Star Geometry for Hyperbolic Pants Decompositions

This module develops the reflection, half-plane, hexagon-side, and transparent cuff-star machinery
needed to construct the canonical source realization homeomorphism `P.GluedSpace ≃ₜ ℍ` and prove
exact cuff-axis intersection criteria for any hyperbolic pants decomposition
`P : PantsDecomposition Γ ι`.

## Main definitions and theorems

* `TauCeti.UpperHalfPlane.PantsDecomposition.sideLine`: the oriented geodesic along side `i` of
  `P.hex p`.
* `TauCeti.UpperHalfPlane.PantsDecomposition.seamShift_smul_reflection`: the deck-shifted seam
  reflection acts as hyperbolic reflection in the `k`-th seam side.
* `TauCeti.UpperHalfPlane.PantsDecomposition.cuffAxisStar`: transparent set of tile indices on one
  side of a cuff axis meeting parameter `w₀ : ℝ`.
* `TauCeti.UpperHalfPlane.PantsDecomposition.localCuffIcc`: explicit closed interval along a cuff
  axis covered by tile `(n, b')`.
* `TauCeti.UpperHalfPlane.PantsDecomposition.starTiles_cuff_eq`: exact decomposition of
  `P.starTiles` at a cuff-side point into the union of `cuffAxisStar` on both sides of the axis.
-/

open scoped MatrixGroups UpperHalfPlane Topology Pointwise
open Matrix.SpecialLinearGroup Metric Set

namespace TauCeti.UpperHalfPlane

/-! ### 1. Half-plane, reflection, and hexagon-side helpers -/

public section

/-- Reflection in `g` preserves membership in the geodesic line `range (geodesicLine g)`. -/
theorem geodesicReflection_mem_range_iff (g : PSL(2, ℝ)) (z : ℍ) :
    geodesicReflection g z ∈ Set.range (geodesicLine g) ↔ z ∈ Set.range (geodesicLine g) := by
  constructor
  · intro h
    have hfix := (geodesicReflection_apply_eq_self_iff g _).2 h
    rw [geodesicReflection_geodesicReflection] at hfix
    exact (geodesicReflection_apply_eq_self_iff g z).1 hfix.symm
  · intro h
    rwa [(geodesicReflection_apply_eq_self_iff g z).2 h]

/-- Reflection in `g` exchanges `closure (leftHalfPlane g)` and `closure (rightHalfPlane g)`. -/
theorem geodesicReflection_mem_closure_leftHalfPlane_iff (g : PSL(2, ℝ)) (z : ℍ) :
    geodesicReflection g z ∈ closure (leftHalfPlane g) ↔ z ∈ closure (rightHalfPlane g) := by
  rw [closure_leftHalfPlane, closure_rightHalfPlane, Set.mem_union, Set.mem_union,
    geodesicReflection_mem_leftHalfPlane_iff, geodesicReflection_mem_range_iff]

/-- Left translation `h • ·` maps `closure (leftHalfPlane g)` to
`closure (leftHalfPlane (h * g))`. -/
theorem smul_closure_leftHalfPlane (h g : PSL(2, ℝ)) :
    h • closure (leftHalfPlane g) = closure (leftHalfPlane (h * g)) := by
  have heq : (h • · : ℍ → ℍ) = (Homeomorph.smul h : ℍ ≃ₜ ℍ) := rfl
  change (h • · : ℍ → ℍ) '' closure (leftHalfPlane g) = closure (leftHalfPlane (h * g))
  rw [heq, Homeomorph.image_closure, ← smul_leftHalfPlane h g]; rfl

private lemma mem_closure_leftHalfPlane_smul_iff (h g : PSL(2, ℝ)) (z : ℍ) :
    z ∈ closure (leftHalfPlane (h * g)) ↔ h⁻¹ • z ∈ closure (leftHalfPlane g) := by
  rw [← smul_closure_leftHalfPlane h g, Set.mem_smul_set_iff_inv_smul_mem]

/-- Near a point `x ∈ H.carrier` avoiding all sides outside `S`, membership in `H.carrier` is
equivalent to membership in the closed left half-planes of the sides in `S`. -/
theorem mem_carrier_near_of_sides (H : CompactConvexPolygon 6) (x : H.carrier)
    (S : Finset (Fin 6)) (hS : ∀ i : Fin 6, i ∉ S → (x : ℍ) ∉ H.side i) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.ball (x : ℍ) r,
      (w ∈ H.carrier ↔ ∀ i ∈ S,
        w ∈ closure (leftHalfPlane (geodesicBetween (H.vertex i) (H.vertex (i + 1))))) := by
  set U : Set ℍ := ⋂ i : Fin 6, ⋂ (_ : i ∉ S),
    leftHalfPlane (geodesicBetween (H.vertex i) (H.vertex (i + 1)))
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦ isOpen_leftHalfPlane _
  have hxU : (x : ℍ) ∈ U := by
    simp only [U, Set.mem_iInter]
    intro i hi
    exact mem_leftHalfPlane_side_of_notMem_side H x.property (hS i hi)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU_open x hxU
  refine ⟨r, hr, fun w hw ↦ ?_⟩
  constructor
  · intro hwH i _
    exact (H.mem_carrier_iff w).1 hwH i
  · intro hwS
    rw [H.mem_carrier_iff]
    intro i
    by_cases hi : i ∈ S
    · exact hwS i hi
    · have hwU := hball hw
      simp only [U, Set.mem_iInter] at hwU
      exact subset_closure (hwU i hi)

/-- Adjacent sides `i` and `i + 1` of a convex hexagon intersect only at `H.vertex (i + 1)`. -/
theorem eq_vertex_of_mem_adjacent_side (H : CompactConvexPolygon 6) (i : Fin 6) {z : ℍ}
    (h1 : z ∈ H.side i) (h2 : z ∈ H.side (i + 1)) : z = H.vertex (i + 1) := by
  by_contra hne
  rw [CompactConvexPolygon.side_def] at h1 h2
  have h1' := UpperHalfPlane.geodesicSegment_subset_range_geodesicLine _ _ h1
  have h2' := UpperHalfPlane.geodesicSegment_subset_range_geodesicLine _ _ h2
  have hv1 : H.vertex (i + 1) ∈
      Set.range (geodesicLine (geodesicBetween (H.vertex i) (H.vertex (i + 1)))) :=
    mem_range_geodesicLine_geodesicBetween_right _ _
  have hv1' : H.vertex (i + 1) ∈
      Set.range (geodesicLine (geodesicBetween (H.vertex (i + 1)) (H.vertex (i + 1 + 1)))) :=
    mem_range_geodesicLine_geodesicBetween_left _ _
  have hrange := range_geodesicLine_eq_of_mem hne h1' hv1 h2' hv1'
  have hv2_on : H.vertex (i + 1 + 1) ∈
      Set.range (geodesicLine (geodesicBetween (H.vertex i) (H.vertex (i + 1)))) :=
    hrange.symm ▸ mem_range_geodesicLine_geodesicBetween_right _ _
  have hne1 : i + 1 + 1 ≠ i := by fin_cases i <;> decide
  have hne2 : i + 1 + 1 ≠ i + 1 := by fin_cases i <;> decide
  have hv2_lhp := H.vertex_mem_leftHalfPlane i (i + 1 + 1) hne1 hne2
  exact Set.disjoint_left.1 (disjoint_leftHalfPlane_range_geodesicLine _) hv2_lhp hv2_on

/-- Vertex `H.vertex (i + 1)` avoids every side `j ∉ {i, i + 1}`. -/
theorem notMem_side_of_vertex (H : CompactConvexPolygon 6) (i : Fin 6) :
    ∀ j : Fin 6, j ≠ i → j ≠ i + 1 → H.vertex (i + 1) ∉ H.side j := by
  intro j hji hji1 hmem
  have hv_i : H.vertex (i + 1) ∈ H.side i := by
    rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.right_mem_geodesicSegment _ _
  have hv_i1 : H.vertex (i + 1) ∈ H.side (i + 1) := by
    rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _
  have hcase : (i ≠ j ∧ i ≠ j + 1 ∧ i + 1 ≠ j) ∨
      (i + 1 ≠ j ∧ i + 1 ≠ j + 1 ∧ i + 1 + 1 ≠ j) := by
    fin_cases i <;> fin_cases j <;> simp_all
  rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Set.disjoint_left.1 (disjoint_nonadjacent_side H h1 h2 h3) hv_i hmem
  · exact Set.disjoint_left.1 (disjoint_nonadjacent_side H h1 h2 h3) hv_i1 hmem

/-- An interior point of side `i` (different from both endpoints) avoids all other sides `j ≠ i`. -/
theorem notMem_other_side_of_ne_vertices (H : CompactConvexPolygon 6) (i : Fin 6) {z : ℍ}
    (hz : z ∈ H.side i) (hne0 : z ≠ H.vertex i) (hne1 : z ≠ H.vertex (i + 1)) :
    ∀ j : Fin 6, j ≠ i → z ∉ H.side j := by
  intro j hji hj
  by_cases h1 : i + 1 = j
  · subst h1; exact hne1 (eq_vertex_of_mem_adjacent_side H i hz hj)
  · by_cases h2 : i = j + 1
    · subst h2; exact hne0 (eq_vertex_of_mem_adjacent_side H j hj hz)
    · exact Set.disjoint_left.1 (disjoint_nonadjacent_side H hji.symm h2 h1) hz hj

/-- A carrier point lying on the geodesic line supporting side `i` belongs to `H.side i`. -/
theorem mem_side_of_mem_carrier_and_range (H : CompactConvexPolygon 6) (i : Fin 6)
    {z : ℍ} (hzC : z ∈ H.carrier)
    (hzR : z ∈ Set.range (geodesicLine (geodesicBetween (H.vertex i) (H.vertex (i + 1))))) :
    z ∈ H.side i := by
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
    exact ⟨by simpa using hzC, hrange.symm ▸ hzR⟩
  simpa using hmem

end

namespace PantsDecomposition

noncomputable section

variable {Γ : Subgroup PSL(2, ℝ)} {ι : Type*} [Fintype ι] [Nonempty ι]
variable (P : PantsDecomposition Γ ι)

public section

/-- The oriented geodesic line along side `i` of `P.hex p`. -/
def sideLine (p : ι) (i : Fin 6) : PSL(2, ℝ) :=
  geodesicBetween ((P.hex p).vertex i) ((P.hex p).vertex (i + 1))

/-- Unfolding lemma for `PantsDecomposition.sideLine`. -/
theorem sideLine_def (p : ι) (i : Fin 6) :
    P.sideLine p i = geodesicBetween ((P.hex p).vertex i) ((P.hex p).vertex (i + 1)) := by rfl

/-- The left half-plane of cuff side `cuffSide s` equals `leftHalfPlane (P.axis p s)`. -/
theorem leftHalfPlane_sideLine_cuffSide (p : ι) (s : Fin 3) :
    leftHalfPlane (P.sideLine p (cuffSide s)) = leftHalfPlane (P.axis p s) := by
  obtain ⟨h0, h1, h2⟩ := leftHalfPlane_rightAngledHexagon_cuff (P.isCCW p)
  fin_cases s <;> dsimp only
  · simpa [sideLine_def, hex_def, axis_def, cuffSide_def] using h0
  · simpa [sideLine_def, hex_def, axis_def, cuffSide_def] using h1
  · simpa [sideLine_def, hex_def, axis_def, cuffSide_def] using h2

/-- Deck-shifted seam reflection `P.seamShift p k • geodesicReflection (P.seam p)` equals
hyperbolic reflection in the `k`-th seam side `P.sideLine p (seamSide k)`. -/
theorem seamShift_smul_reflection (p : ι) (k : Fin 3) (z : ℍ) :
    (P.seamShift p k : PSL(2, ℝ)) • geodesicReflection (P.seam p) z =
      geodesicReflection (P.sideLine p (seamSide k)) z := by
  set L := P.sideLine p (seamSide k)
  have hfix_side : ∀ w ∈ (P.hex p).side (seamSide k),
      (P.seamShift p k : PSL(2, ℝ)) • geodesicReflection (P.seam p) w = w := by
    intro w hw
    obtain ⟨h5, h3, _⟩ := P.reflection_gluing p
    fin_cases k <;> dsimp only at hw ⊢
    · simp only [seamShift_def, OneMemClass.coe_one, one_smul]
      have hsub := (rightAngledHexagon_side_subset (P.isCCW p)).2.1
      have hw1 : w ∈ (rightAngledHexagon (P.isCCW p)).side 1 := by
        simpa [hex_def, seamSide_def] using hw
      exact (geodesicReflection_apply_eq_self_iff (P.seam p) w).2
        (by simpa [seam_def] using hsub hw1)
    · simp only [seamShift_def]
      have hw3 : w ∈ (P.hex p).side 3 := by simpa [seamSide_def] using hw
      rw [← h3 w hw3, ← mul_smul, mul_inv_cancel, one_smul]
    · simp only [seamShift_def]
      exact h5 w (by simpa [seamSide_def] using hw)
  have hv0 : (P.hex p).vertex (seamSide k) ∈ (P.hex p).side (seamSide k) := by
    rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _
  have hv1 : (P.hex p).vertex (seamSide k + 1) ∈ (P.hex p).side (seamSide k) := by
    rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.right_mem_geodesicSegment _ _
  set h : PSL(2, ℝ) := (P.seamShift p k : PSL(2, ℝ)) * geodesicReflectionComp (P.seam p) L
  have hfix0 : h • (P.hex p).vertex (seamSide k) = (P.hex p).vertex (seamSide k) := by
    rw [mul_smul, geodesicReflectionComp_smul,
      (geodesicReflection_apply_eq_self_iff L _).2
        (mem_range_geodesicLine_geodesicBetween_left _ _)]
    exact hfix_side _ hv0
  have hfix1 : h • (P.hex p).vertex (seamSide k + 1) = (P.hex p).vertex (seamSide k + 1) := by
    rw [mul_smul, geodesicReflectionComp_smul,
      (geodesicReflection_apply_eq_self_iff L _).2
        (mem_range_geodesicLine_geodesicBetween_right _ _)]
    exact hfix_side _ hv1
  have hone : h = 1 :=
    Matrix.ProjectiveSpecialLinearGroup.eq_one_of_smul_eq_self_of_smul_eq_self hfix0 hfix1
      ((P.hex p).vertex_ne_vertex_add_one (seamSide k)).symm
  have hact := congrArg (fun g : PSL(2, ℝ) ↦ g • geodesicReflection L z) hone
  simpa only [h, mul_smul, geodesicReflectionComp_smul, geodesicReflection_geodesicReflection,
    one_smul] using hact

/-- Powers of `P.gen p s` preserve `leftHalfPlane (P.axis p s)`. -/
theorem gen_zpow_smul_leftHalfPlane (p : ι) (s : Fin 3) (n : ℤ) :
    ((P.gen p s ^ n : Γ) : PSL(2, ℝ)) • leftHalfPlane (P.axis p s) =
      leftHalfPlane (P.axis p s) := by
  have hdil : ∀ m : ℤ,
      (((dilation (translationLength (P.isHyperbolic p s)) : SL(2, ℝ)) : PSL(2, ℝ)) ^ m) =
      ((dilation ((m : ℝ) * translationLength (P.isHyperbolic p s)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    intro m
    induction m using Int.induction_on with
    | zero => simp [dilation_zero]
    | succ k ih =>
      rw [zpow_add_one, ih, ← QuotientGroup.mk_mul, ← dilation_add]
      push_cast; ring_nf
    | pred k ih =>
      rw [zpow_sub_one, ih]
      have hinv :
          (((dilation (translationLength (P.isHyperbolic p s)) : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
          ((dilation (-(translationLength (P.isHyperbolic p s))) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        refine (eq_inv_of_mul_eq_one_right ?_).symm
        rw [← QuotientGroup.mk_mul, ← dilation_add, add_neg_cancel, dilation_zero,
          QuotientGroup.mk_one]
      rw [hinv, ← QuotientGroup.mk_mul, ← dilation_add]
      push_cast; ring_nf
  have hpow : ((P.gen p s : PSL(2, ℝ)) ^ n) =
      P.axis p s *
        ((dilation ((n : ℝ) * translationLength (P.isHyperbolic p s)) : SL(2, ℝ)) : PSL(2, ℝ)) *
        (P.axis p s)⁻¹ := by
    have h1 := congrArg (fun x : PSL(2, ℝ) ↦ x ^ n)
      (eq_conj_dilation_translationLength (P.isHyperbolic p s))
    rw [conj_zpow, hdil n, ← P.axis_def] at h1
    exact h1
  have hstep : ((P.gen p s : PSL(2, ℝ)) ^ n) * P.axis p s =
      P.axis p s * ((dilation ((n : ℝ) * translationLength (P.isHyperbolic p s)) : SL(2, ℝ)) :
        PSL(2, ℝ)) := by
    rw [hpow]; group
  rw [Subgroup.coe_zpow, smul_leftHalfPlane, hstep, leftHalfPlane_mul_dilation]

/-- Powers of `P.gen p s` preserve `closure (leftHalfPlane (P.axis p s))`. -/
theorem gen_zpow_smul_closure_leftHalfPlane (p : ι) (s : Fin 3) (n : ℤ) :
    ((P.gen p s ^ n : Γ) : PSL(2, ℝ)) • closure (leftHalfPlane (P.axis p s)) =
      closure (leftHalfPlane (P.axis p s)) := by
  have heq : (((P.gen p s ^ n : Γ) : PSL(2, ℝ)) • · : ℍ → ℍ) =
      (Homeomorph.smul ((P.gen p s ^ n : Γ) : PSL(2, ℝ)) : ℍ ≃ₜ ℍ) := rfl
  change (((P.gen p s ^ n : Γ) : PSL(2, ℝ)) • · : ℍ → ℍ) ''
      closure (leftHalfPlane (P.axis p s)) = closure (leftHalfPlane (P.axis p s))
  rw [heq, Homeomorph.image_closure]
  exact congrArg closure (P.gen_zpow_smul_leftHalfPlane p s n)

/-- Reflection in a seam side adjacent to cuff `s` preserves
`closure (leftHalfPlane (P.axis p s))`. -/
theorem reflection_seamLine_preserves_closure_leftHalfPlane (p : ι) (s k : Fin 3)
    (hadj : (s = 0 ∧ (k = 0 ∨ k = 2)) ∨ (s = 1 ∧ (k = 0 ∨ k = 1)) ∨ (s = 2 ∧ (k = 1 ∨ k = 2)))
    (z : ℍ) :
    geodesicReflection (P.sideLine p (seamSide k)) z ∈ closure (leftHalfPlane (P.axis p s)) ↔
      z ∈ closure (leftHalfPlane (P.axis p s)) := by
  set L := P.sideLine p (seamSide k)
  have hprod_zpow : ∃ e : ℤ, P.seamShift p k * P.cuffBase p s true = P.gen p s ^ e := by
    rcases hadj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact ⟨0, by simp [seamShift_def, cuffBase_def]⟩
    · exact ⟨-1, by simp [seamShift_def, cuffBase_def]⟩
    · exact ⟨0, by simp [seamShift_def, cuffBase_def]⟩
    · exact ⟨1, by simp [seamShift_def, cuffBase_def]⟩
    · refine ⟨-1, ?_⟩
      simp only [seamShift_def, cuffBase_def, and_true, ↓reduceIte, zpow_neg_one]
      exact eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using P.mul_eq_one p)
    · exact ⟨0, by simp [seamShift_def, cuffBase_def]⟩
  obtain ⟨e, he⟩ := hprod_zpow
  have hpres_range : ∀ w, w ∈ Set.range (geodesicLine (P.axis p s)) →
      geodesicReflection L w ∈ Set.range (geodesicLine (P.axis p s)) := by
    rintro _ ⟨u, rfl⟩
    have hsplit : (P.seamShift p k : PSL(2, ℝ)) =
        ((P.gen p s ^ e : Γ) : PSL(2, ℝ)) * ((P.cuffBase p s true)⁻¹ : PSL(2, ℝ)) := by
      rw [← he, Subgroup.coe_mul, mul_inv_cancel_right]
    rw [← P.seamShift_smul_reflection p k, hsplit, mul_smul, P.sourceMap_cuffSide_true p s u,
      P.gen_zpow_smul_geodesicLine_axis p s e]
    exact Set.mem_range_self _
  have hwitness : ∃ w : ℍ, w ∈ leftHalfPlane (P.axis p s) ∧ geodesicReflection L w = w := by
    have hmk : ∀ v : ℍ, v ∈ (P.hex p).carrier → v ∈ (P.hex p).side (seamSide k) →
        v ∉ (P.hex p).side (cuffSide s) →
        v ∈ leftHalfPlane (P.axis p s) ∧ geodesicReflection L v = v := by
      intro v hvC hvS hvNC
      refine ⟨?_, (geodesicReflection_apply_eq_self_iff L v).2 ?_⟩
      · rw [← P.leftHalfPlane_sideLine_cuffSide p s, P.sideLine_def]
        exact mem_leftHalfPlane_side_of_notMem_side (P.hex p) hvC hvNC
      · rw [CompactConvexPolygon.side_def] at hvS
        exact UpperHalfPlane.geodesicSegment_subset_range_geodesicLine _ _ hvS
    have hnot : ∀ (i : Fin 6) (s' : Fin 3), s' ≠ s →
        (P.hex p).vertex i ∈ (P.hex p).side (cuffSide s') →
        (P.hex p).vertex i ∉ (P.hex p).side (cuffSide s) := fun i s' hne hmem hbad ↦
      Set.disjoint_left.1 (disjoint_cuffSide (P.hex p) hne) hmem hbad
    have hvL : ∀ i : Fin 6, (P.hex p).vertex i ∈ (P.hex p).side i := fun i ↦ by
      rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _
    have hvR : ∀ i : Fin 6, (P.hex p).vertex (i + 1) ∈ (P.hex p).side i := fun i ↦ by
      rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.right_mem_geodesicSegment _ _
    rcases hadj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact ⟨(P.hex p).vertex 2, hmk _ ((P.hex p).vertex_mem_carrier 2)
        (by simpa [seamSide_def] using hvR 1)
        (hnot 2 1 (by decide) (by simpa [cuffSide_def] using hvL 2))⟩
    · exact ⟨(P.hex p).vertex 5, hmk _ ((P.hex p).vertex_mem_carrier 5)
        (by simpa [seamSide_def] using hvL 5)
        (hnot 5 2 (by decide) (by simpa [cuffSide_def] using hvR 4))⟩
    · exact ⟨(P.hex p).vertex 1, hmk _ ((P.hex p).vertex_mem_carrier 1)
        (by simpa [seamSide_def] using hvL 1)
        (hnot 1 0 (by decide) (by simpa [cuffSide_def] using hvR 0))⟩
    · exact ⟨(P.hex p).vertex 4, hmk _ ((P.hex p).vertex_mem_carrier 4)
        (by simpa [seamSide_def] using hvR 3)
        (hnot 4 2 (by decide) (by simpa [cuffSide_def] using hvL 4))⟩
    · exact ⟨(P.hex p).vertex 3, hmk _ ((P.hex p).vertex_mem_carrier 3)
        (by simpa [seamSide_def] using hvL 3)
        (hnot 3 1 (by decide) (by simpa [cuffSide_def] using hvR 2))⟩
    · exact ⟨(P.hex p).vertex 0, hmk _ ((P.hex p).vertex_mem_carrier 0)
        (by simpa [seamSide_def] using hvR 5)
        (hnot 0 0 (by decide) (by simpa [cuffSide_def] using hvL 0))⟩
  have hdisj_lr : Disjoint (leftHalfPlane (P.axis p s)) (rightHalfPlane (P.axis p s)) :=
    Set.disjoint_left.2 fun w h1 h2 ↦ by
      rw [mem_leftHalfPlane_iff] at h1; rw [mem_rightHalfPlane_iff] at h2; linarith
  have hpres_open : ∀ w ∈ leftHalfPlane (P.axis p s),
      geodesicReflection L w ∈ leftHalfPlane (P.axis p s) := by
    have hconn : IsPreconnected (geodesicReflection L '' leftHalfPlane (P.axis p s)) :=
      (isPreconnected_leftHalfPlane _).image _ (geodesicReflection L).continuous.continuousOn
    have hsub : geodesicReflection L '' leftHalfPlane (P.axis p s) ⊆
        leftHalfPlane (P.axis p s) ∪ rightHalfPlane (P.axis p s) := by
      rintro _ ⟨w, hw, rfl⟩
      have hnr : geodesicReflection L w ∉ Set.range (geodesicLine (P.axis p s)) := by
        intro hr
        have hwr := hpres_range _ hr
        rw [geodesicReflection_geodesicReflection] at hwr
        exact Set.disjoint_left.1 (disjoint_leftHalfPlane_range_geodesicLine (P.axis p s)) hw hwr
      have huniv : geodesicReflection L w ∈
          closure (leftHalfPlane (P.axis p s)) ∪ closure (rightHalfPlane (P.axis p s)) := by
        rw [closure_leftHalfPlane_union_closure_rightHalfPlane]; trivial
      rcases huniv with h1 | h2
      · rw [closure_leftHalfPlane] at h1; exact Or.inl (h1.resolve_right hnr)
      · rw [closure_rightHalfPlane] at h2; exact Or.inr (h2.resolve_right hnr)
    obtain ⟨w₀, hw₀L, hw₀fix⟩ := hwitness
    have hsubL := hconn.subset_left_of_subset_union (isOpen_leftHalfPlane _)
      (isOpen_rightHalfPlane _) hdisj_lr hsub ⟨w₀, ⟨w₀, hw₀L, hw₀fix⟩, hw₀L⟩
    exact fun w hw ↦ hsubL ⟨w, hw, rfl⟩
  have hfwd : ∀ w ∈ closure (leftHalfPlane (P.axis p s)),
      geodesicReflection L w ∈ closure (leftHalfPlane (P.axis p s)) := by
    intro w hw
    rw [closure_leftHalfPlane] at hw ⊢
    rcases hw with hl | hr
    · exact Or.inl (hpres_open w hl)
    · exact Or.inr (hpres_range w hr)
  exact ⟨fun h ↦ by simpa [geodesicReflection_geodesicReflection] using hfwd _ h, hfwd z⟩

/-- The reflected cuff base map `(P.cuffBase p s true)⁻¹ • geodesicReflection (P.seam p)` preserves
`closure (leftHalfPlane (P.axis p s))`. -/
theorem cuffBase_inv_smul_reflection_preserves (p : ι) (s : Fin 3) (z : ℍ) :
    (((P.cuffBase p s true)⁻¹ : Γ) : PSL(2, ℝ)) • geodesicReflection (P.seam p) z ∈
      closure (leftHalfPlane (P.axis p s)) ↔ z ∈ closure (leftHalfPlane (P.axis p s)) := by
  fin_cases s
  · change (((P.cuffBase p 0 true)⁻¹ : Γ) : PSL(2, ℝ)) • geodesicReflection (P.seam p) z ∈
        closure (leftHalfPlane (P.axis p 0)) ↔ z ∈ closure (leftHalfPlane (P.axis p 0))
    have h1 : (((P.cuffBase p 0 true)⁻¹ : Γ) : PSL(2, ℝ)) = (P.seamShift p 0 : PSL(2, ℝ)) := by
      simp [cuffBase_def, seamShift_def]
    rw [h1, P.seamShift_smul_reflection p 0]
    exact P.reflection_seamLine_preserves_closure_leftHalfPlane p 0 0 (Or.inl ⟨rfl, Or.inl rfl⟩) z
  · change (((P.cuffBase p 1 true)⁻¹ : Γ) : PSL(2, ℝ)) • geodesicReflection (P.seam p) z ∈
        closure (leftHalfPlane (P.axis p 1)) ↔ z ∈ closure (leftHalfPlane (P.axis p 1))
    have h1 : (((P.cuffBase p 1 true)⁻¹ : Γ) : PSL(2, ℝ)) = (P.seamShift p 0 : PSL(2, ℝ)) := by
      simp [cuffBase_def, seamShift_def]
    rw [h1, P.seamShift_smul_reflection p 0]
    exact P.reflection_seamLine_preserves_closure_leftHalfPlane p 1 0
      (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)) z
  · change (((P.cuffBase p 2 true)⁻¹ : Γ) : PSL(2, ℝ)) • geodesicReflection (P.seam p) z ∈
        closure (leftHalfPlane (P.axis p 2)) ↔ z ∈ closure (leftHalfPlane (P.axis p 2))
    have h1 : (((P.cuffBase p 2 true)⁻¹ : Γ) : PSL(2, ℝ)) = (P.seamShift p 2 : PSL(2, ℝ)) := by
      simp [cuffBase_def, seamShift_def]
    rw [h1, P.seamShift_smul_reflection p 2]
    exact P.reflection_seamLine_preserves_closure_leftHalfPlane p 2 2
      (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)) z

/-! ### 2. Transparent cuff-axis star characterization -/

/-- The transparent set of tile indices on the `(g_ref, q, sq)` side of a cuff axis meeting
parameter `w₀ : ℝ`. -/
def cuffAxisStar (g_ref : Γ) (q : ι) (sq : Fin 3) (w₀ : ℝ) : Set (Γ × ι × Bool) :=
  {idx | ∃ (n : ℤ) (b' : Bool),
    (∃ y : (P.hex q).carrier, (y : ℍ) ∈ (P.hex q).side (cuffSide sq) ∧
      P.sourceMap ⟨g_ref * P.gen q sq ^ n * (P.cuffBase q sq b')⁻¹, q, b', y⟩ =
        (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀) ∧
    idx = (g_ref * P.gen q sq ^ n * (P.cuffBase q sq b')⁻¹, q, b')}

/-- Unfolding lemma for `PantsDecomposition.cuffAxisStar`. -/
theorem mem_cuffAxisStar_iff (g_ref : Γ) (q : ι) (sq : Fin 3) (w₀ : ℝ) (idx : Γ × ι × Bool) :
    idx ∈ P.cuffAxisStar g_ref q sq w₀ ↔
      ∃ (n : ℤ) (b' : Bool),
        (∃ y : (P.hex q).carrier, (y : ℍ) ∈ (P.hex q).side (cuffSide sq) ∧
          P.sourceMap ⟨g_ref * P.gen q sq ^ n * (P.cuffBase q sq b')⁻¹, q, b', y⟩ =
            (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀) ∧
        idx = (g_ref * P.gen q sq ^ n * (P.cuffBase q sq b')⁻¹, q, b') := Iff.rfl

/-- Explicit closed interval along `P.axis q sq` covered by tile `(n, b')`. -/
def localCuffIcc (q : ι) (sq : Fin 3) (b' : Bool) (n : ℤ) : Set ℝ :=
  let t₀ := P.cuffOrigin q sq
  let τ := translationLength (P.isHyperbolic q sq)
  match b' with
  | false => Icc (t₀ + (n : ℝ) * τ) (t₀ + τ / 2 + (n : ℝ) * τ)
  | true =>
    if sq = 1 then Icc (t₀ - τ / 2 + (n : ℝ) * τ) (t₀ + (n : ℝ) * τ)
    else Icc (t₀ + τ / 2 + (n : ℝ) * τ) (t₀ + τ + (n : ℝ) * τ)

/-- Unfolding lemma for `PantsDecomposition.localCuffIcc`. -/
theorem localCuffIcc_def (q : ι) (sq : Fin 3) (b' : Bool) (n : ℤ) :
    P.localCuffIcc q sq b' n =
      let t₀ := P.cuffOrigin q sq
      let τ := translationLength (P.isHyperbolic q sq)
      match b' with
      | false => Icc (t₀ + (n : ℝ) * τ) (t₀ + τ / 2 + (n : ℝ) * τ)
      | true =>
        if sq = 1 then Icc (t₀ - τ / 2 + (n : ℝ) * τ) (t₀ + (n : ℝ) * τ)
        else Icc (t₀ + τ / 2 + (n : ℝ) * τ) (t₀ + τ + (n : ℝ) * τ) := by rfl

/-- Evaluation of `PantsDecomposition.localCuffIcc` on `false`. -/
@[simp]
theorem localCuffIcc_false (q : ι) (sq : Fin 3) (n : ℤ) :
    P.localCuffIcc q sq false n =
      Icc (P.cuffOrigin q sq + (n : ℝ) * translationLength (P.isHyperbolic q sq))
        (P.cuffOrigin q sq + translationLength (P.isHyperbolic q sq) / 2 +
          (n : ℝ) * translationLength (P.isHyperbolic q sq)) := by rfl

/-- Exact equivalence between tile `(n, b')` hitting parameter `w₀` on `cuffSide sq` and
`w₀ ∈ P.localCuffIcc q sq b' n`. -/
theorem exists_mem_cuffSide_iff_localCuffIcc (g_ref : Γ) (q : ι) (sq : Fin 3)
    (b' : Bool) (n : ℤ) (w₀ : ℝ) :
    (∃ y : (P.hex q).carrier, (y : ℍ) ∈ (P.hex q).side (cuffSide sq) ∧
      P.sourceMap ⟨g_ref * P.gen q sq ^ n * (P.cuffBase q sq b')⁻¹, q, b', y⟩ =
        (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀) ↔
    w₀ ∈ P.localCuffIcc q sq b' n := by
  set t₀ := P.cuffOrigin q sq
  set τ := translationLength (P.isHyperbolic q sq)
  constructor
  · rintro ⟨y, hy, hmap⟩
    rw [P.side_cuffSide_eq_image q sq] at hy
    obtain ⟨u, ⟨hu0, hu1⟩, huy⟩ := hy
    cases b'
    · simp only [sourceMap_false, cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte,
        inv_one, mul_one, Subgroup.coe_mul, mul_smul, ← huy, P.gen_zpow_smul_geodesicLine_axis]
        at hmap
      have h1 := geodesicLine_injective _ ((smul_left_cancel_iff _).1 hmap)
      rw [P.localCuffIcc_def]
      exact ⟨by linarith, by linarith⟩
    · simp only [sourceMap_true, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, ← huy,
        P.sourceMap_cuffSide_true q sq u, P.gen_zpow_smul_geodesicLine_axis] at hmap
      have h1 := geodesicLine_injective _ ((smul_left_cancel_iff _).1 hmap)
      rw [P.localCuffIcc_def]
      dsimp only
      split_ifs at h1 ⊢ with hs1
      · subst hs1; exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
  · intro hw
    rw [P.localCuffIcc_def] at hw
    cases b'
    · rcases hw with ⟨h1, h2⟩
      set u := w₀ - (n : ℝ) * τ
      have hy_s : geodesicLine (P.axis q sq) u ∈ (P.hex q).side (cuffSide sq) := by
        rw [P.side_cuffSide_eq_image q sq]; exact ⟨u, ⟨by linarith, by linarith⟩, rfl⟩
      refine ⟨⟨_, (P.hex q).side_subset_carrier _ hy_s⟩, hy_s, ?_⟩
      simp only [sourceMap_false, cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte,
        inv_one, mul_one, Subgroup.coe_mul, mul_smul, P.gen_zpow_smul_geodesicLine_axis]
      congr 2; linarith
    · dsimp only at hw
      set u := if sq = 1 then 2 * t₀ + (n : ℝ) * τ - w₀ else 2 * t₀ + τ + (n : ℝ) * τ - w₀
      have hu_mem : u ∈ Icc t₀ (t₀ + τ / 2) := by
        dsimp only [u]
        split_ifs at hw ⊢ <;> rcases hw with ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have hy_s : geodesicLine (P.axis q sq) u ∈ (P.hex q).side (cuffSide sq) := by
        rw [P.side_cuffSide_eq_image q sq]; exact ⟨u, hu_mem, rfl⟩
      refine ⟨⟨_, (P.hex q).side_subset_carrier _ hy_s⟩, hy_s, ?_⟩
      simp only [sourceMap_true, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul,
        P.sourceMap_cuffSide_true q sq u, P.gen_zpow_smul_geodesicLine_axis]
      congr 2; dsimp only [u]; split_ifs with hs1
      · subst hs1; dsimp only [t₀, τ]; ring
      · dsimp only [t₀, τ]; ring

/-- Passing a power of the partner cuff generator across `P.glueElt p s` negates the exponent. -/
theorem glueElt_mul_gen_zpow (p : ι) (s : Fin 3) (n : ℤ) :
    P.glueElt p s * P.gen (P.partner p s) (P.partnerSlot p s) ^ n =
      P.gen p s ^ (-n) * P.glueElt p s := by
  have h1 := congrArg (fun x : Γ ↦ x ^ n) (P.glueElt_conj_gen p s)
  rw [conj_zpow, inv_zpow, ← zpow_neg] at h1
  exact eq_mul_of_mul_inv_eq h1

private theorem seamShift_eq_gen_zpow_mul_cuffBase_inv (q : ι) (sq k : Fin 3) {y : ℍ}
    (hc : y ∈ (P.hex q).side (cuffSide sq)) (hs : y ∈ (P.hex q).side (seamSide k)) :
    ∃ e : ℤ, P.seamShift q k = P.gen q sq ^ e * (P.cuffBase q sq true)⁻¹ := by
  have hbad : ∀ (i j : Fin 6), i ≠ j → i ≠ j + 1 → i + 1 ≠ j →
      y ∈ (P.hex q).side i → y ∈ (P.hex q).side j → False := fun i j h1 h2 h3 hi hj ↦
    Set.disjoint_left.1 (disjoint_nonadjacent_side (P.hex q) h1 h2 h3) hi hj
  fin_cases sq <;> fin_cases k <;> dsimp only at hc hs ⊢
  · exact ⟨0, by simp [seamShift_def, cuffBase_def]⟩
  · exact False.elim (hbad 0 3 (by decide) (by decide) (by decide)
      (by simpa [cuffSide_def] using hc) (by simpa [seamSide_def] using hs))
  · exact ⟨-1, by simp [seamShift_def, cuffBase_def]⟩
  · exact ⟨0, by simp [seamShift_def, cuffBase_def]⟩
  · exact ⟨1, by simp [seamShift_def, cuffBase_def]⟩
  · exact False.elim (hbad 2 5 (by decide) (by decide) (by decide)
      (by simpa [cuffSide_def] using hc) (by simpa [seamSide_def] using hs))
  · exact False.elim (hbad 4 1 (by decide) (by decide) (by decide)
      (by simpa [cuffSide_def] using hc) (by simpa [seamSide_def] using hs))
  · refine ⟨-1, ?_⟩
    simp only [seamShift_def, cuffBase_def, zpow_neg_one]
    have h1 := congrArg (fun x ↦ (P.gen q 2)⁻¹ * x * (P.gen q 0)⁻¹) (P.mul_eq_one q)
    simpa [mul_assoc] using h1
  · exact ⟨0, by simp [seamShift_def, cuffBase_def]⟩

/-- Transparent decomposition of `P.starTiles ⟨γ, p, b, x⟩` at a cuff-side point into the union of
`P.cuffAxisStar` on the `(p, s)` and partner `(p', s')` sides. -/
theorem starTiles_cuff_eq (γ : Γ) (p : ι) (b : Bool) (x : (P.hex p).carrier)
    (s : Fin 3) (hcs : (x : ℍ) ∈ (P.hex p).side (cuffSide s)) :
    ∃ u₀ u₀' : ℝ,
      let g₀ := γ * P.cuffBase p s b
      P.sourceMap ⟨γ, p, b, x⟩ = (g₀ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u₀ ∧
      P.sourceMap ⟨γ, p, b, x⟩ = ((g₀ * P.glueElt p s : Γ) : PSL(2, ℝ)) •
        geodesicLine (P.axis (P.partner p s) (P.partnerSlot p s)) u₀' ∧
      P.starTiles ⟨γ, p, b, x⟩ =
        P.cuffAxisStar g₀ p s u₀ ∪
          P.cuffAxisStar (g₀ * P.glueElt p s) (P.partner p s) (P.partnerSlot p s) u₀' := by
  obtain ⟨u₀, u₀', hz1, hz2, _, _⟩ := P.starTiles_cuff γ p b x s hcs
  set g₀ := γ * P.cuffBase p s b
  set p' := P.partner p s
  set s' := P.partnerSlot p s
  set z := P.sourceMap ⟨γ, p, b, x⟩
  set S : Set (Γ × ι × Bool) :=
    P.cuffAxisStar g₀ p s u₀ ∪ P.cuffAxisStar (g₀ * P.glueElt p s) p' s' u₀'
  have hstep_seam_fwd : ∀ (g_ref : Γ) (q : ι) (sq : Fin 3) (w₀ : ℝ),
      (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀ = z →
      ∀ (g : Γ) (r : ι) (k : Fin 3) (y : (P.hex r).carrier),
        (y : ℍ) ∈ (P.hex r).side (seamSide k) →
        P.sourceMap ⟨g, r, false, y⟩ = z →
        (g, r, false) ∈ P.cuffAxisStar g_ref q sq w₀ →
        (g * P.seamShift r k, r, true) ∈ P.cuffAxisStar g_ref q sq w₀ := by
    rintro g_ref q sq w₀ hw₀ g r k y hy hsm ⟨n, b', ⟨y', hy'c, hy'm⟩, hidx⟩
    simp only [Prod.mk.injEq] at hidx
    obtain ⟨rfl, rfl, rfl⟩ := hidx
    have hy_eq : y = y' := P.sourceMap_injective_on_tile
      (g_ref * P.gen r sq ^ n * (P.cuffBase r sq false)⁻¹) r false
      (by dsimp only; rw [hsm, ← hw₀, ← hy'm])
    subst hy_eq
    obtain ⟨e, he⟩ := P.seamShift_eq_gen_zpow_mul_cuffBase_inv r sq k hy'c hy
    have hg_eq : g_ref * P.gen r sq ^ n * (P.cuffBase r sq false)⁻¹ * P.seamShift r k =
        g_ref * P.gen r sq ^ (n + e) * (P.cuffBase r sq true)⁻¹ := by
      simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one, mul_one, he,
        zpow_add, mul_assoc]
    refine ⟨n + e, true, ⟨y, hy'c, ?_⟩, by rw [hg_eq]⟩
    rw [← hg_eq, ← P.sourceMap_eq_of_tileStep (P.tileStep_seam _ r k y hy), hsm, hw₀]
  have hstep_seam_bwd : ∀ (g_ref : Γ) (q : ι) (sq : Fin 3) (w₀ : ℝ),
      (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀ = z →
      ∀ (g : Γ) (r : ι) (k : Fin 3) (y : (P.hex r).carrier),
        (y : ℍ) ∈ (P.hex r).side (seamSide k) →
        P.sourceMap ⟨g * P.seamShift r k, r, true, y⟩ = z →
        (g * P.seamShift r k, r, true) ∈ P.cuffAxisStar g_ref q sq w₀ →
        (g, r, false) ∈ P.cuffAxisStar g_ref q sq w₀ := by
    rintro g_ref q sq w₀ hw₀ g r k y hy hsm ⟨n, b', ⟨y', hy'c, hy'm⟩, hidx⟩
    simp only [Prod.mk.injEq] at hidx
    obtain ⟨hge, rfl, rfl⟩ := hidx
    have hy_eq : y = y' := P.sourceMap_injective_on_tile
      (g_ref * P.gen r sq ^ n * (P.cuffBase r sq true)⁻¹) r true
      (by dsimp only; rw [← hge, hsm, ← hw₀, ← hy'm, hge])
    subst hy_eq
    obtain ⟨e, he⟩ := P.seamShift_eq_gen_zpow_mul_cuffBase_inv r sq k hy'c hy
    have hg_eq : g = g_ref * P.gen r sq ^ (n - e) * (P.cuffBase r sq false)⁻¹ := by
      simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one, mul_one]
      have h1 : g * P.gen r sq ^ e = g_ref * P.gen r sq ^ n := by
        apply mul_right_cancel (b := (P.cuffBase r sq true)⁻¹)
        simpa only [he, mul_assoc] using hge
      calc g = (g * P.gen r sq ^ e) * P.gen r sq ^ (-e) := by
            rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
        _ = g_ref * P.gen r sq ^ (n - e) := by
            rw [h1, mul_assoc, ← zpow_add, sub_eq_add_neg]
    refine ⟨n - e, false, ⟨y, hy'c, ?_⟩, by rw [hg_eq]⟩
    rw [← hg_eq, P.sourceMap_eq_of_tileStep (P.tileStep_seam _ r k y hy), hsm, hw₀]
  have hstep_cuff_fwd : ∀ (g_ref g_ref' : Γ) (q : ι) (sq : Fin 3) (w₀ w₀' : ℝ),
      g_ref' = g_ref * P.glueElt q sq →
      (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀ = z →
      (g_ref' : PSL(2, ℝ)) • geodesicLine (P.axis (P.partner q sq) (P.partnerSlot q sq)) w₀' = z →
      ∀ (γ₁ γ₂ : Γ) (r : ι) (sr : Fin 3) (b₁ b₂ : Bool)
        (y₁ : (P.hex r).carrier) (y₂ : (P.hex (P.partner r sr)).carrier),
        (y₁ : ℍ) ∈ (P.hex r).side (cuffSide sr) →
        (y₂ : ℍ) ∈ (P.hex (P.partner r sr)).side (cuffSide (P.partnerSlot r sr)) →
        ∀ (k : ℤ),
          γ₂ * P.cuffBase (P.partner r sr) (P.partnerSlot r sr) b₂ =
            γ₁ * P.cuffBase r sr b₁ * P.gen r sr ^ k * P.glueElt r sr →
          P.sourceMap ⟨γ₁, r, b₁, y₁⟩ = z →
          P.sourceMap ⟨γ₂, P.partner r sr, b₂, y₂⟩ = z →
          (γ₁, r, b₁) ∈ P.cuffAxisStar g_ref q sq w₀ →
          (γ₂, P.partner r sr, b₂) ∈
            P.cuffAxisStar g_ref' (P.partner q sq) (P.partnerSlot q sq) w₀' := by
    rintro g_ref g_ref' q sq w₀ w₀' rfl hw₀ hw₀' γ₁ γ₂ r sr b₁ b₂ y₁ y₂ hy₁ hy₂ k hγ hsm₁ hsm₂
      ⟨n, b₁', ⟨y₁', hy₁'c, hy₁'m⟩, hidx⟩
    simp only [Prod.mk.injEq] at hidx
    obtain ⟨rfl, rfl, rfl⟩ := hidx
    have hy_eq : y₁ = y₁' := P.sourceMap_injective_on_tile
      (g_ref * P.gen r sq ^ n * (P.cuffBase r sq b₁)⁻¹) r b₁
      (by dsimp only; rw [hsm₁, ← hw₀, ← hy₁'m])
    subst hy_eq
    have hsr : sr = sq := by
      by_contra hne
      exact Set.disjoint_left.1 (disjoint_cuffSide (P.hex r) hne) hy₁ hy₁'c
    subst hsr
    have hγ₂ : γ₂ = g_ref * P.glueElt r sr *
        P.gen (P.partner r sr) (P.partnerSlot r sr) ^ (-(n + k)) *
        (P.cuffBase (P.partner r sr) (P.partnerSlot r sr) b₂)⁻¹ := by
      apply mul_right_cancel (b := P.cuffBase (P.partner r sr) (P.partnerSlot r sr) b₂)
      rw [inv_mul_cancel_right, hγ, mul_assoc (g_ref * P.gen r sr ^ n), inv_mul_cancel, mul_one,
        mul_assoc g_ref, ← zpow_add, mul_assoc g_ref (P.glueElt r sr),
        P.glueElt_mul_gen_zpow r sr (-(n + k)), neg_neg, mul_assoc]
    refine ⟨-(n + k), b₂, ⟨y₂, hy₂, ?_⟩, by rw [hγ₂]⟩
    rw [← hγ₂, hsm₂, hw₀']
  have hstep_cuff_bwd : ∀ (g_ref g_ref' : Γ) (q : ι) (sq : Fin 3) (w₀ w₀' : ℝ),
      g_ref' = g_ref * P.glueElt q sq →
      (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀ = z →
      (g_ref' : PSL(2, ℝ)) • geodesicLine (P.axis (P.partner q sq) (P.partnerSlot q sq)) w₀' = z →
      ∀ (γ₁ γ₂ : Γ) (r : ι) (sr : Fin 3) (b₁ b₂ : Bool)
        (y₁ : (P.hex r).carrier) (y₂ : (P.hex (P.partner r sr)).carrier),
        (y₁ : ℍ) ∈ (P.hex r).side (cuffSide sr) →
        (y₂ : ℍ) ∈ (P.hex (P.partner r sr)).side (cuffSide (P.partnerSlot r sr)) →
        ∀ (k : ℤ),
          γ₂ * P.cuffBase (P.partner r sr) (P.partnerSlot r sr) b₂ =
            γ₁ * P.cuffBase r sr b₁ * P.gen r sr ^ k * P.glueElt r sr →
          P.sourceMap ⟨γ₁, r, b₁, y₁⟩ = z →
          P.sourceMap ⟨γ₂, P.partner r sr, b₂, y₂⟩ = z →
          (γ₂, P.partner r sr, b₂) ∈ P.cuffAxisStar g_ref q sq w₀ →
          (γ₁, r, b₁) ∈ P.cuffAxisStar g_ref' (P.partner q sq) (P.partnerSlot q sq) w₀' := by
    rintro g_ref g_ref' q sq w₀ w₀' rfl hw₀ hw₀' γ₁ γ₂ r sr b₁ b₂ y₁ y₂ hy₁ hy₂ k hγ hsm₁ hsm₂
      ⟨n, b₂', ⟨y₂', hy₂'c, hy₂'m⟩, hidx⟩
    simp only [Prod.mk.injEq] at hidx
    obtain ⟨hγ₂, hq, rfl⟩ := hidx
    have hy₂_c : (y₂ : ℍ) ∈ (P.hex (P.partner r sr)).side (cuffSide sq) := by
      have hy_eq : P.sourceMap ⟨γ₂, P.partner r sr, b₂, y₂⟩ =
          P.sourceMap ⟨g_ref * P.gen q sq ^ n * (P.cuffBase q sq b₂)⁻¹, q, b₂, y₂'⟩ := by
        rw [hsm₂, ← hw₀, ← hy₂'m]
      subst hq
      have hy_eq' : y₂ = y₂' := P.sourceMap_injective_on_tile γ₂ (P.partner r sr) b₂
        (by dsimp only; rw [hγ₂] at hy_eq ⊢; exact hy_eq)
      rwa [hy_eq']
    have hsq : P.partnerSlot r sr = sq := by
      by_contra hne
      exact Set.disjoint_left.1 (disjoint_cuffSide (P.hex (P.partner r sr)) hne) hy₂ hy₂_c
    have hr_eq : r = P.partner q sq := by rw [← hq, ← hsq, P.partner_partner]
    have hsr_eq : sr = P.partnerSlot q sq := by rw [← hq, ← hsq, P.partnerSlot_partner]
    have hγ₁ : γ₁ = g_ref * P.glueElt q sq * P.gen r sr ^ (-(n + k)) * (P.cuffBase r sr b₁)⁻¹ := by
      have hback : γ₁ * P.cuffBase r sr b₁ =
          γ₂ * P.cuffBase (P.partner r sr) (P.partnerSlot r sr) b₂ *
            P.gen (P.partner r sr) (P.partnerSlot r sr) ^ k *
            P.glueElt (P.partner r sr) (P.partnerSlot r sr) := by
        rw [hγ, P.glueElt_partner r sr, mul_assoc (γ₁ * P.cuffBase r sr b₁ * P.gen r sr ^ k),
          P.glueElt_mul_gen_zpow r sr k, mul_assoc (γ₁ * P.cuffBase r sr b₁),
          mul_assoc (γ₁ * P.cuffBase r sr b₁), ← mul_assoc (P.gen r sr ^ k),
          ← zpow_add, add_neg_cancel, zpow_zero, one_mul, mul_inv_cancel, mul_one]
      have hback' : γ₁ * P.cuffBase r sr b₁ =
          g_ref * P.gen q sq ^ (n + k) * P.glueElt q sq := by
        rw [hback, hγ₂, hq, hsq, mul_assoc (g_ref * P.gen q sq ^ n), inv_mul_cancel, mul_one,
          mul_assoc g_ref, ← zpow_add]
      apply mul_right_cancel (b := P.cuffBase r sr b₁)
      rw [inv_mul_cancel_right, hback', mul_assoc g_ref (P.glueElt q sq), hr_eq, hsr_eq,
        P.glueElt_mul_gen_zpow q sq (-(n + k)), neg_neg, mul_assoc]
    subst hr_eq; subst hsr_eq
    refine ⟨-(n + k), b₁, ⟨y₁, hy₁, ?_⟩, by rw [hγ₁]⟩
    rw [← hγ₁, hsm₁, hw₀']
  have hstep : ∀ {u₁ u₂ : P.Tile}, P.TileStep u₁ u₂ →
      (P.sourceMap u₁ = z ∧ P.tileIdx u₁ ∈ S ↔ P.sourceMap u₂ = z ∧ P.tileIdx u₂ ∈ S) := by
    intro u₁ u₂ h
    have hsm_eq := P.sourceMap_eq_of_tileStep h
    have hseam : ∀ (g : Γ) (r : ι) (k : Fin 3) (y : (P.hex r).carrier),
        (y : ℍ) ∈ (P.hex r).side (seamSide k) →
        P.sourceMap ⟨g, r, false, y⟩ = P.sourceMap ⟨g * P.seamShift r k, r, true, y⟩ →
        (P.sourceMap ⟨g, r, false, y⟩ = z ∧ (g, r, false) ∈ S ↔
          P.sourceMap ⟨g * P.seamShift r k, r, true, y⟩ = z ∧
            (g * P.seamShift r k, r, true) ∈ S) := by
      intro g r k y hy hsm
      constructor
      · rintro ⟨hz, hL | hR⟩
        · exact ⟨hsm.symm.trans hz, Or.inl (hstep_seam_fwd g₀ p s u₀ hz1.symm g r k y hy hz hL)⟩
        · exact ⟨hsm.symm.trans hz, Or.inr (hstep_seam_fwd _ p' s' u₀' hz2.symm g r k y hy hz hR)⟩
      · rintro ⟨hz, hL | hR⟩
        · exact ⟨hsm.trans hz, Or.inl (hstep_seam_bwd g₀ p s u₀ hz1.symm g r k y hy hz hL)⟩
        · exact ⟨hsm.trans hz, Or.inr (hstep_seam_bwd _ p' s' u₀' hz2.symm g r k y hy hz hR)⟩
    cases h with
    | seam1 g r y hy =>
      simpa [tileIdx_mk, seamShift_def] using
        hseam g r 0 y (by simpa [seamSide_def] using hy) (by simpa [seamShift_def] using hsm_eq)
    | seam3 g r y hy =>
      simpa [tileIdx_mk, seamShift_def] using
        hseam g r 1 y (by simpa [seamSide_def] using hy) (by simpa [seamShift_def] using hsm_eq)
    | seam5 g r y hy =>
      simpa [tileIdx_mk, seamShift_def] using
        hseam g r 2 y (by simpa [seamSide_def] using hy) (by simpa [seamShift_def] using hsm_eq)
    | cuff γ₁ γ₂ r sr b₁ b₂ y₁ y₂ hy₁ hy₂ k hγ hmap =>
      simp only [tileIdx_mk]
      have hpp_g₀ : g₀ = (g₀ * P.glueElt p s) * P.glueElt p' s' := by
        simp [p', s', P.glueElt_partner p s, mul_assoc]
      have hpp_eq : P.cuffAxisStar ((g₀ * P.glueElt p s) * P.glueElt p' s')
          (P.partner p' s') (P.partnerSlot p' s') u₀ = P.cuffAxisStar g₀ p s u₀ := by
        simp only [← hpp_g₀, p', s', P.partner_partner p s, P.partnerSlot_partner p s]
      constructor
      · rintro ⟨hz, hL | hR⟩
        · exact ⟨hmap.symm.trans hz, Or.inr (hstep_cuff_fwd g₀ (g₀ * P.glueElt p s) p s u₀ u₀' rfl
            hz1.symm hz2.symm γ₁ γ₂ r sr b₁ b₂ y₁ y₂ hy₁ hy₂ k hγ hz (hmap.symm.trans hz) hL)⟩
        · have hres := hstep_cuff_fwd (g₀ * P.glueElt p s) ((g₀ * P.glueElt p s) * P.glueElt p' s')
            p' s' u₀' u₀ rfl hz2.symm (by
              simp only [← hpp_g₀, p', s', P.partner_partner p s, P.partnerSlot_partner p s]
              exact hz1.symm)
            γ₁ γ₂ r sr b₁ b₂ y₁ y₂ hy₁ hy₂ k hγ hz (hmap.symm.trans hz) hR
          rw [hpp_eq] at hres
          exact ⟨hmap.symm.trans hz, Or.inl hres⟩
      · rintro ⟨hz, hL | hR⟩
        · exact ⟨hmap.trans hz, Or.inr (hstep_cuff_bwd g₀ (g₀ * P.glueElt p s) p s u₀ u₀' rfl
            hz1.symm hz2.symm γ₁ γ₂ r sr b₁ b₂ y₁ y₂ hy₁ hy₂ k hγ (hmap.trans hz) hz hL)⟩
        · have hres := hstep_cuff_bwd (g₀ * P.glueElt p s)
            ((g₀ * P.glueElt p s) * P.glueElt p' s') p' s' u₀' u₀ rfl hz2.symm (by
              simp only [← hpp_g₀, p', s', P.partner_partner p s, P.partnerSlot_partner p s]
              exact hz1.symm)
            γ₁ γ₂ r sr b₁ b₂ y₁ y₂ hy₁ hy₂ k hγ (hmap.trans hz) hz hR
          rw [hpp_eq] at hres
          exact ⟨hmap.trans hz, Or.inl hres⟩
  refine ⟨u₀, u₀', hz1, hz2, Set.Subset.antisymm ?_ ?_⟩
  · intro idx hidx
    obtain ⟨x', hx'⟩ := (P.mem_starTiles_iff _ idx).1 hidx
    have hrel : Relation.EqvGen P.TileStep ⟨γ, p, b, x⟩ ⟨idx.1, idx.2.1, idx.2.2, x'⟩ :=
      (P.mkGlued_eq_iff).1 hx'.symm
    have hstart : P.sourceMap ⟨γ, p, b, x⟩ = z ∧ P.tileIdx ⟨γ, p, b, x⟩ ∈ S := by
      refine ⟨rfl, Or.inl ⟨0, b, ⟨x, hcs, ?_⟩, ?_⟩⟩
      · simp only [zpow_zero, mul_one, g₀, mul_assoc, mul_inv_cancel]; exact hz1
      · simp only [tileIdx_mk, zpow_zero, mul_one, g₀, mul_assoc, mul_inv_cancel]
    have hiff : ∀ {a b : P.Tile}, Relation.EqvGen P.TileStep a b →
        (P.sourceMap a = z ∧ P.tileIdx a ∈ S ↔ P.sourceMap b = z ∧ P.tileIdx b ∈ S) := by
      intro a b h
      induction h with
      | rel _ _ hstep' => exact hstep hstep'
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hres := ((hiff hrel).1 hstart).2
    rw [tileIdx_mk] at hres
    exact hres
  · rintro idx (⟨n, b', ⟨y, hyc, hym⟩, rfl⟩ | ⟨n, b', ⟨y, hyc, hym⟩, rfl⟩)
    · rw [P.mem_starTiles_iff]
      refine ⟨y, ?_⟩
      have h0 : γ = g₀ * P.gen p s ^ (0 : ℤ) * (P.cuffBase p s b)⁻¹ := by
        simp only [zpow_zero, mul_one, g₀, mul_inv_cancel_right]
      have hz0 : P.sourceMap ⟨g₀ * P.gen p s ^ (0 : ℤ) * (P.cuffBase p s b)⁻¹, p, b, x⟩ =
          (g₀ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u₀ := by
        rw [← h0]; exact hz1
      simpa only [← h0] using P.mkGlued_eq_of_cuffInterval_overlap g₀ p s hyc hcs hym hz0
    · rw [P.mem_starTiles_iff]
      refine ⟨y, ?_⟩
      symm
      refine P.mkGlued_sound (TileStep.cuff γ _ p s b b' x y hcs hyc (-n) ?_ (by rw [hym, ← hz2]))
      rw [inv_mul_cancel_right, mul_assoc g₀ (P.glueElt p s), P.glueElt_mul_gen_zpow p s n]
      simp [g₀, mul_assoc]

/-- Every tile in `P.cuffAxisStar g_ref q sq w₀` maps into the closed left half-plane of
`g_ref * P.axis q sq`. -/
theorem cuffAxisStar_subset_closure_leftHalfPlane (g_ref : Γ) (q : ι) (sq : Fin 3)
    (w₀ : ℝ) {u : P.Tile} (hu : P.tileIdx u ∈ P.cuffAxisStar g_ref q sq w₀) :
    P.sourceMap u ∈ closure (leftHalfPlane ((g_ref : PSL(2, ℝ)) * P.axis q sq)) := by
  rcases u with ⟨γu, pu, bu, xu⟩
  obtain ⟨n, b', _, hidx⟩ := hu
  simp only [tileIdx_mk, Prod.mk.injEq] at hidx
  obtain ⟨rfl, rfl, rfl⟩ := hidx
  have hsub : (xu : ℍ) ∈ closure (leftHalfPlane (P.axis pu sq)) := by
    obtain ⟨h0, h1, h2⟩ := rightAngledHexagon_subset_closure_leftHalfPlane (P.isCCW pu)
    fin_cases sq <;> dsimp only
    · simpa [hex_def, axis_def] using h0 (by simpa [hex_def] using xu.property)
    · simpa [hex_def, axis_def] using h1 (by simpa [hex_def] using xu.property)
    · simpa [hex_def, axis_def] using h2 (by simpa [hex_def] using xu.property)
  cases bu
  · simp only [sourceMap_false, cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte,
      inv_one, mul_one, Subgroup.coe_mul, mul_smul]
    rw [mem_closure_leftHalfPlane_smul_iff, inv_smul_smul, ← P.gen_zpow_smul_closure_leftHalfPlane]
    exact Set.smul_mem_smul_set hsub
  · simp only [sourceMap_true, Subgroup.coe_mul, mul_smul]
    rw [mem_closure_leftHalfPlane_smul_iff, inv_smul_smul, ← P.gen_zpow_smul_closure_leftHalfPlane]
    refine Set.smul_mem_smul_set ?_
    exact (P.cuffBase_inv_smul_reflection_preserves pu sq xu).2 hsub

/-- If a tile in `P.cuffAxisStar g_ref q sq w₀` maps onto the axis `g_ref * P.axis q sq`, then its
hexagon point lies on `cuffSide sq`. -/
theorem mem_cuffSide_of_cuffAxisStar_mem_axis (g_ref : Γ) (q : ι) (sq : Fin 3) (w₀ : ℝ)
    {v : P.Tile} (hv : P.tileIdx v ∈ P.cuffAxisStar g_ref q sq w₀)
    (haxis : P.sourceMap v ∈ Set.range (geodesicLine ((g_ref : PSL(2, ℝ)) * P.axis q sq))) :
    (v.2.2.2 : ℍ) ∈ (P.hex v.2.1).side (cuffSide sq) := by
  rcases v with ⟨gv, pv, bv, xv⟩
  obtain ⟨n₁, b₁', _, hidx⟩ := hv
  simp only [tileIdx_mk, Prod.mk.injEq] at hidx
  obtain ⟨rfl, rfl, rfl⟩ := hidx
  obtain ⟨t_axis, ht_axis⟩ := haxis
  have hv_eq : P.sourceMap ⟨g_ref * P.gen pv sq ^ n₁ * (P.cuffBase pv sq bv)⁻¹, pv, bv, xv⟩ =
      (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis pv sq) t_axis := by
    simpa [smul_geodesicLine] using ht_axis.symm
  have hrange_c : Set.range (geodesicLine (P.sideLine pv (cuffSide sq))) =
      Set.range (geodesicLine (P.axis pv sq)) := by
    rw [← frontier_leftHalfPlane, ← frontier_leftHalfPlane, P.leftHalfPlane_sideLine_cuffSide pv sq]
  refine mem_side_of_mem_carrier_and_range (P.hex pv) (cuffSide sq) xv.property ?_
  rw [← P.sideLine_def, hrange_c]
  cases bv
  · simp only [sourceMap_false, cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte,
      inv_one, mul_one, Subgroup.coe_mul, mul_smul] at hv_eq
    have h1 := (smul_left_cancel_iff (g_ref : PSL(2, ℝ))).1 hv_eq
    have h2 : (xv : ℍ) = ((P.gen pv sq ^ (-n₁) : Γ) : PSL(2, ℝ)) •
        geodesicLine (P.axis pv sq) t_axis := by
      rw [Subgroup.coe_zpow, zpow_neg, ← Subgroup.coe_zpow, ← h1, inv_smul_smul]
    rw [h2, P.gen_zpow_smul_geodesicLine_axis]; exact Set.mem_range_self _
  · simp only [sourceMap_true, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul] at hv_eq
    have h1 := (smul_left_cancel_iff (g_ref : PSL(2, ℝ))).1 hv_eq
    have h2 : ((P.cuffBase pv sq true)⁻¹ : PSL(2, ℝ)) •
        geodesicReflection (P.seam pv) (xv : ℍ) =
        ((P.gen pv sq ^ (-n₁) : Γ) : PSL(2, ℝ)) • geodesicLine (P.axis pv sq) t_axis := by
      rw [Subgroup.coe_zpow, zpow_neg, ← Subgroup.coe_zpow, ← h1, inv_smul_smul]
    rw [P.gen_zpow_smul_geodesicLine_axis] at h2
    set w : ℝ := t_axis + (-n₁ : ℤ) * translationLength (P.isHyperbolic pv sq)
    set u_ref : ℝ := if sq = 1 then 2 * P.cuffOrigin pv 1 - w
      else 2 * P.cuffOrigin pv sq + translationLength (P.isHyperbolic pv sq) - w
    have hsub_u := P.sourceMap_cuffSide_true pv sq u_ref
    have heq_arg : (if sq = 1 then 2 * P.cuffOrigin pv 1 - u_ref
        else 2 * P.cuffOrigin pv sq + translationLength (P.isHyperbolic pv sq) - u_ref) = w := by
      dsimp only [u_ref]; split_ifs <;> ring
    rw [heq_arg] at hsub_u
    have h3 : (xv : ℍ) = geodesicLine (P.axis pv sq) u_ref := by
      have hact := congrArg (fun z ↦ geodesicReflection (P.seam pv)
        ((P.cuffBase pv sq true : PSL(2, ℝ)) • z)) (h2.trans hsub_u.symm)
      simpa only [smul_inv_smul, geodesicReflection_geodesicReflection] using hact
    exact ⟨u_ref, h3.symm⟩

end
end
end PantsDecomposition
end TauCeti.UpperHalfPlane
