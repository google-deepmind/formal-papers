module

public import PaperLib.Geometry.Convex.Parallelohedron.Belts

import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Facet Translation Vectors, Outward Normals, and Belt Relations of Parallelohedra

Local supporting-hyperplane representation, facet-gluing symmetries, and 4-belt / 6-belt
algebraic and normal-cone relations around a codimension-two face (subfacet) of a centered
parallelohedron in a finite-dimensional real inner product space:

1. **Facet translation vectors, outward unit normals, and heights**: `facetVec`, `facetNormal`,
   `facetHeight`, and H-representation characterizations of `P`, its facets, and `interior P`.
2. **Centered parallelohedron facet-gluing properties**: `0 ∈ interior P`, negation symmetry,
   `P ∩ (facetVec F +ᵥ P) = F`, injectivity of `facetVec`, and face translation lemmas.
3. **Local 4-belt and 6-belt structure**: exact subfacet step relations, positive normal-cone
   combination in 6-belts, `facetVec F₁ = facetVec F₂ + facetVec F₃`, and dual cone covers.

## Main declarations

- **Vectors, normals & heights**: `facetVec`, `facetNormal`, `facetHeight`,
  `facetVec_singleton`, `facetHeight_empty`, `eq_facetNormal_of_unit_mem_normalCone`,
  `facetNormal_spec`, `mem_polytope_iff_forall_facetNormal`, `mem_facet_iff_inner_eq`,
  `mem_interior_iff_forall_facetNormal_lt`, `facet_eq_of_facetNormal_eq`.
- **Facet-gluing & translations**: `zero_mem_interior_of_neg_eq`, `isFacet_neg`,
  `facetNormal_neg`, `facetHeight_pos`, `facetHeight_neg`, `facetVec_neg`, `facetVec_ne_zero`,
  `vadd_neg_facet_eq`, `inter_vadd_facetVec_eq`, `facetVec_inj`, `facetVec_add_ne_zero`,
  `stepFace_isFace`, `minimalFace_sub_facetVec`, `subset_facet_iff_mem_of_mem_intrinsicInterior`.
- **Belt structure & dual cones**: `fourBelt_structure`, `sixBelt_structure`,
  `fourBelt_cone_cover`, `sixBelt_cone_cover`.

## References

- B. A. Venkov, *On a class of Euclidean polyhedra*, Vestnik Leningrad. Univ. Ser. Mat. Fiz. Him.
  **9** (1954), 11--31.
- P. McMullen, *Convex bodies which tile space by translation*, Mathematika **27** (1980),
  113--121.
* Nir Lev, Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*,
  arXiv:1904.12262 (2022) (source licensed under CC BY 4.0).

## Tags

parallelohedron, belt relations, facet vector, outward unit normal, convex polytope
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace PaperLib.Geometry.Convex.Parallelohedron

open _root_.Convex

/-! ### 1. Facet Translation Vectors, Outward Unit Normals, and Heights -/

section FacetNormalsAndHeights

/-- The **facet translation vector** `2 • symmetryCenter F` associated to a subset `F`. -/
@[expose] noncomputable def facetVec {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : Set E) : E := (2 : ℝ) • Convex.symmetryCenter F

/-- The **unique outward unit normal** of a facet `F` of a set `P`, or `0` if none exists. -/
noncomputable def facetNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P F : Set E) : E := by
  classical
  exact if h : ∃ u : E, ‖u‖ = 1 ∧ u ∈ Convex.normalCone P F then h.choose else 0

/-- The **supporting height** `⟪x, facetNormal P F⟫` (`x ∈ F`) of a facet `F` of `P`, or `0` if
`F` is empty. -/
noncomputable def facetHeight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P F : Set E) : ℝ := by
  classical
  exact if h : F.Nonempty then ⟪h.some, facetNormal P F⟫ else 0

/-- The facet translation vector of a singleton `{x}` is `(2 : ℝ) • x`. -/
@[simp] theorem facetVec_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : facetVec ({x} : Set E) = (2 : ℝ) • x := by
  have hc : Convex.symmetryCenter ({x} : Set E) = x :=
    (Convex.eq_symmetryCenter_of_reflect_eq (Set.singleton_nonempty x)
      Bornology.isBounded_singleton (by ext y; simp [two_smul])).symm
  rw [facetVec, hc]

/-- The supporting height of the empty face is `0`. -/
@[simp] theorem facetHeight_empty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Set E) : facetHeight P (∅ : Set E) = 0 := by
  classical
  simp [facetHeight]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Any unit vector in `Convex.normalCone P F` for a facet `F` of a full-dimensional polytope `P`
equals `facetNormal P F`. -/
theorem eq_facetNormal_of_unit_mem_normalCone {P F : Set E}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hF : Convex.IsFacet P F)
    {u : E} (hu_norm : ‖u‖ = 1) (hu_mem : u ∈ Convex.normalCone P F) :
    u = facetNormal P F := by
  classical
  have hex : ∃ v : E, ‖v‖ = 1 ∧ v ∈ Convex.normalCone P F := ⟨u, hu_norm, hu_mem⟩
  rw [facetNormal, dite_eq_left_of_eq_true (eq_true hex)]
  exact (hP.existsUnique_unit_normal_of_isFacet hPint hF).unique ⟨hu_norm, hu_mem⟩ hex.choose_spec

/-- Specification of `facetNormal P F` and `facetHeight P F` for any facet `F` of a
full-dimensional convex polytope `P`. -/
theorem facetNormal_spec {P F : Set E}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hF : Convex.IsFacet P F) :
    ‖facetNormal P F‖ = 1 ∧
      facetNormal P F ∈ Convex.normalCone P F ∧
      F = Convex.supportFaceSet P (facetNormal P F) ∧
      ∀ x ∈ F, ⟪x, facetNormal P F⟫ = facetHeight P F := by
  classical
  obtain ⟨u, hu, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF
  have hex : ∃ v : E, ‖v‖ = 1 ∧ v ∈ Convex.normalCone P F := ⟨u, hu⟩
  have hu_spec : ‖facetNormal P F‖ = 1 ∧ facetNormal P F ∈ Convex.normalCone P F := by
    rw [facetNormal, dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec
  have hsupp := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF
    hu_spec.1 hu_spec.2).1
  refine ⟨hu_spec.1, hu_spec.2, hsupp, fun x hx ↦ ?_⟩
  rw [facetHeight, dite_eq_left_of_eq_true (eq_true hF.nonempty)]
  have hcone := (Convex.mem_normalCone_iff_forall hF.isFace.subset).mp hu_spec.2
  exact le_antisymm (hcone _ hF.nonempty.some_mem _ (hF.isFace.subset hx))
    (hcone _ hx _ (hF.isFace.subset hF.nonempty.some_mem))

/-- **H-representation of a full-dimensional polytope**: `x ∈ P` iff `⟪x, facetNormal P F⟫ ≤
facetHeight P F` for every facet `F` of `P`. -/
theorem mem_polytope_iff_forall_facetNormal {P : Set E}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) {x : E} :
    x ∈ P ↔ ∀ F : Set E, Convex.IsFacet P F → ⟪x, facetNormal P F⟫ ≤ facetHeight P F := by
  constructor
  · intro hx F hF
    obtain ⟨_, hu_mem, _, hht⟩ := facetNormal_spec hP hPint hF
    obtain ⟨y, hy⟩ := hF.nonempty
    rw [← hht y hy]
    exact ((Convex.mem_normalCone_iff_forall hF.isFace.subset).mp hu_mem) y hy x hx
  · intro hx
    rw [hP.eq_iInter_facet_normalCone_halfspace hPint, mem_iInter]
    rintro ⟨F, hF⟩ u hu y hy
    obtain ⟨hu_norm, hu_mem, _, hht⟩ := facetNormal_spec hP hPint hF
    have hray := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hu_norm hu_mem).2
    obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ u = r • facetNormal P F := by rwa [hray] at hu
    rw [real_inner_smul_right, real_inner_smul_right, hht y hy]
    exact mul_le_mul_of_nonneg_left (hx F hF) hr

/-- For `x ∈ P`, `x ∈ F` iff `⟪x, facetNormal P F⟫ = facetHeight P F`. -/
theorem mem_facet_iff_inner_eq {P F : Set E}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) (hF : Convex.IsFacet P F)
    {x : E} (hx : x ∈ P) :
    x ∈ F ↔ ⟪x, facetNormal P F⟫ = facetHeight P F := by
  obtain ⟨_, hu_mem, hsupp, hht⟩ := facetNormal_spec hP hPint hF
  constructor
  · exact fun hxF ↦ hht x hxF
  · intro heq
    rw [hsupp, Convex.mem_supportFaceSet_iff]
    refine ⟨hx, fun y hyP ↦ ?_⟩
    obtain ⟨z, hz⟩ := hF.nonempty
    rw [heq, ← hht z hz]
    exact ((Convex.mem_normalCone_iff_forall hF.isFace.subset).mp hu_mem) z hz y hyP

/-- **Strict H-representation of the interior**: `x ∈ interior P` iff `⟪x, facetNormal P F⟫ <
facetHeight P F` for every facet `F` of `P`. -/
theorem mem_interior_iff_forall_facetNormal_lt {P : Set E}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty) {x : E} :
    x ∈ interior P ↔ ∀ F : Set E, Convex.IsFacet P F → ⟪x, facetNormal P F⟫ < facetHeight P F := by
  constructor
  · intro hx F hF
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨hu_norm, hu_mem, _, hht⟩ := facetNormal_spec hP hPint hF
    have hpt : x + (r / 2) • facetNormal P F ∈ P := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, hu_norm, mul_one]
      exact half_lt_self hr
    obtain ⟨y, hy⟩ := hF.nonempty
    have hle := ((Convex.mem_normalCone_iff_forall hF.isFace.subset).mp hu_mem) y hy _ hpt
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow,
      mul_one, hht y hy] at hle
    linarith [half_pos hr]
  · intro hlt
    classical
    let S : Finset (Set E) := hP.finite_facets.toFinset
    by_cases hSne : S.Nonempty
    · let f : Set E → ℝ := fun F ↦ facetHeight P F - ⟪x, facetNormal P F⟫
      obtain ⟨F₀, hF₀S, hF₀min⟩ := S.exists_min_image f hSne
      let δ : ℝ := f F₀
      have hδ : 0 < δ := sub_pos.mpr (hlt F₀ ((hP.finite_facets.mem_toFinset).mp hF₀S))
      refine mem_interior.mpr ⟨Metric.ball x δ, fun y hy ↦ ?_, Metric.isOpen_ball,
        Metric.mem_ball_self hδ⟩
      rw [mem_polytope_iff_forall_facetNormal hP hPint]
      intro F hF
      have hFS : F ∈ S := (hP.finite_facets.mem_toFinset).mpr hF
      have hδle : δ ≤ facetHeight P F - ⟪x, facetNormal P F⟫ := hF₀min F hFS
      obtain ⟨hu_norm, -⟩ := facetNormal_spec hP hPint hF
      have hy_dist : ‖y - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hcs : ⟪y - x, facetNormal P F⟫ ≤ ‖y - x‖ * ‖facetNormal P F‖ :=
        real_inner_le_norm _ _
      rw [hu_norm, mul_one, inner_sub_left] at hcs
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      have hno : ∀ F : Set E, ¬ Convex.IsFacet P F := fun F hF ↦ by
        have hmem : F ∈ S := (hP.finite_facets.mem_toFinset).mpr hF
        rw [hSne] at hmem; simp at hmem
      have hPuniv : P = Set.univ := Set.eq_univ_of_forall fun y ↦
        (mem_polytope_iff_forall_facetNormal hP hPint).mpr fun F hF ↦ (hno F hF).elim
      rw [hPuniv, interior_univ]; trivial

/-- Two facets of a full-dimensional polytope with the same outward unit normal are equal. -/
theorem facet_eq_of_facetNormal_eq {P F₁ F₂ : Set E}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (heq : facetNormal P F₁ = facetNormal P F₂) : F₁ = F₂ := by
  obtain ⟨_, _, hsupp₁, _⟩ := facetNormal_spec hP hPint hF₁
  obtain ⟨_, _, hsupp₂, _⟩ := facetNormal_spec hP hPint hF₂
  rw [hsupp₁, hsupp₂, heq]

end FacetNormalsAndHeights

/-! ### 2. Centered Parallelohedron Facet-Gluing Properties -/

section CenteredParallelohedron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- If `P` is a centered parallelohedron (`-P = P`), then `0 ∈ interior P`. -/
theorem zero_mem_interior_of_neg_eq {P : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) : (0 : E) ∈ interior P := by
  have hc0 : Convex.symmetryCenter P = 0 :=
    Convex.symmetryCenter_eq_zero_of_neg_eq
      (hP.nonempty_interior.mono interior_subset) hP.isPolytope.isCompact.isBounded hneg
  rw [← hc0]
  exact Convex.symmetryCenter_mem_interior_of_convex
    hP.isPolytope.convex hP.nonempty_interior hP.isCentrallySymmetric

omit [FiniteDimensional ℝ E] in
/-- Negation maps facets of a centered set (`-P = P`) to facets. -/
theorem isFacet_neg {P F : Set E} (hneg : -P = P) (hF : Convex.IsFacet P F) :
    Convex.IsFacet P (-F) := by
  have h := (Convex.isFacet_image_linearIsometryEquiv
    (LinearIsometryEquiv.neg (R := ℝ) (E := E)) P F).mpr hF
  simpa [Set.image_neg_eq_neg, hneg] using h

/-- For `-P = P`, the outward unit normal of `-F` is `-facetNormal P F`. -/
theorem facetNormal_neg {P F : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) (hF : Convex.IsFacet P F) :
    facetNormal P (-F) = -facetNormal P F := by
  obtain ⟨hu_norm, hu_mem, _, _⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hF
  refine (eq_facetNormal_of_unit_mem_normalCone hP.isPolytope hP.nonempty_interior
    (isFacet_neg hneg hF) (by simpa using hu_norm) ?_).symm
  have hnc : -facetNormal P F ∈ -Convex.normalCone P F := by simpa using hu_mem
  rwa [← Convex.normalCone_neg, hneg] at hnc

/-- For a centered parallelohedron (`-P = P`), every facet has strictly positive height. -/
theorem facetHeight_pos {P F : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) (hF : Convex.IsFacet P F) :
    0 < facetHeight P F := by
  have h0 : (0 : E) ∈ interior P := zero_mem_interior_of_neg_eq hP hneg
  have hlt := (mem_interior_iff_forall_facetNormal_lt
    hP.isPolytope hP.nonempty_interior).mp h0 F hF
  simpa using hlt

/-- For `-P = P`, opposite facets have equal supporting height. -/
theorem facetHeight_neg {P F : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) (hF : Convex.IsFacet P F) :
    facetHeight P (-F) = facetHeight P F := by
  obtain ⟨x, hx⟩ := hF.nonempty
  obtain ⟨_, _, _, hht⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hF
  obtain ⟨_, _, _, hht_neg⟩ :=
    facetNormal_spec hP.isPolytope hP.nonempty_interior (isFacet_neg hneg hF)
  rw [← hht_neg (-x) (Set.neg_mem_neg.mpr hx), facetNormal_neg hP hneg hF,
    inner_neg_left, inner_neg_right, neg_neg, hht x hx]

omit [FiniteDimensional ℝ E] in
/-- Negating a centrally symmetric facet negates its facet translation vector. -/
theorem facetVec_neg {P F : Set E}
    (hP : Convex.IsParallelohedron P) (hF : Convex.IsFacet P F) :
    facetVec (-F) = -facetVec F := by
  rw [facetVec, facetVec, Convex.symmetryCenter_neg hF.nonempty
    (hP.isPolytope.isCompact.isBounded.subset hF.isFace.subset)
    (hP.facet_isCentrallySymmetric hF), smul_neg]

private lemma inner_facetVec_facetNormal {P F : Set E}
    (hP : Convex.IsParallelohedron P) (hF : Convex.IsFacet P F) :
    ⟪facetVec F, facetNormal P F⟫ = 2 * facetHeight P F := by
  obtain ⟨x, hx⟩ := hF.nonempty
  have hsym := hP.facet_isCentrallySymmetric hF
  have hx' : 2 • Convex.symmetryCenter F - x ∈ F :=
    Convex.two_smul_symmetryCenter_sub_mem hsym hx
  obtain ⟨_, _, _, hht⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hF
  have hsum : facetVec F = x + (2 • Convex.symmetryCenter F - x) := by
    rw [facetVec, two_smul ℝ, two_smul]; abel
  rw [hsum, inner_add_left, hht x hx, hht _ hx', two_mul]

/-- Every facet translation vector of a centered parallelohedron is nonzero. -/
theorem facetVec_ne_zero {P F : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) (hF : Convex.IsFacet P F) :
    facetVec F ≠ 0 := by
  intro h0
  have hpos := facetHeight_pos hP hneg hF
  have hinner := inner_facetVec_facetNormal hP hF
  rw [h0, inner_zero_left] at hinner
  linarith

omit [FiniteDimensional ℝ E] in
/-- Facet reflection identities: `facetVec F +ᵥ (-F) = F` and `(-facetVec F) +ᵥ F = -F`. -/
theorem vadd_neg_facet_eq {P F : Set E}
    (hP : Convex.IsParallelohedron P) (hF : Convex.IsFacet P F) :
    facetVec F +ᵥ (-F) = F ∧ (-facetVec F) +ᵥ F = -F := by
  have h1 : facetVec F +ᵥ (-F) = F := by
    have heq := Convex.eq_two_smul_symmetryCenter_vadd_neg (hP.facet_isCentrallySymmetric hF)
    rw [facetVec, show (2 : ℝ) • Convex.symmetryCenter F = 2 • Convex.symmetryCenter F by
      rw [two_smul ℝ, two_smul]]
    exact heq.symm
  refine ⟨h1, ?_⟩
  calc (-facetVec F) +ᵥ F = (-facetVec F) +ᵥ (facetVec F +ᵥ (-F)) := by rw [h1]
    _ = -F := neg_vadd_vadd _ _

/-- **Facet-gluing intersection**: `P ∩ (facetVec F +ᵥ P) = F` for every facet `F` of a centered
parallelohedron `P`. -/
theorem inter_vadd_facetVec_eq {P F : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) (hF : Convex.IsFacet P F) :
    P ∩ (facetVec F +ᵥ P) = F := by
  refine Subset.antisymm ?_ (fun x hxF ↦ ⟨hF.isFace.subset hxF, ?_⟩)
  · rintro x ⟨hxP, y, hyP, rfl⟩
    have hxP' : facetVec F +ᵥ y ∈ P := hxP
    have hyneg_mem : -y ∈ P := by
      rw [← hneg]; exact Set.neg_mem_neg.mpr hyP
    obtain ⟨_, hu_mem, _, hht⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hF
    obtain ⟨z, hz⟩ := hF.nonempty
    have h1 : ⟪facetVec F + y, facetNormal P F⟫ ≤ facetHeight P F := by
      rw [← hht z hz]
      exact ((Convex.mem_normalCone_iff_forall hF.isFace.subset).mp hu_mem) z hz _ hxP'
    have h2 : ⟪-y, facetNormal P F⟫ ≤ facetHeight P F := by
      rw [← hht z hz]
      exact ((Convex.mem_normalCone_iff_forall hF.isFace.subset).mp hu_mem) z hz _ hyneg_mem
    have hinner := inner_facetVec_facetNormal hP hF
    rw [inner_add_left] at h1
    rw [inner_neg_left] at h2
    have heq : ⟪facetVec F + y, facetNormal P F⟫ = facetHeight P F := by
      rw [inner_add_left]; linarith
    exact (mem_facet_iff_inner_eq hP.isPolytope hP.nonempty_interior hF hxP').mpr heq
  · have hmem : (-facetVec F) +ᵥ x ∈ (-facetVec F) +ᵥ F := Set.vadd_mem_vadd_set hxF
    rw [(vadd_neg_facet_eq hP hF).2] at hmem
    have hmemP : (-facetVec F) +ᵥ x ∈ P := (isFacet_neg hneg hF).isFace.subset hmem
    exact ⟨(-facetVec F) +ᵥ x, hmemP, vadd_neg_vadd _ _⟩

/-- The facet translation vector `facetVec` is injective on facets of a centered parallelohedron. -/
theorem facetVec_inj {P F₁ F₂ : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (heq : facetVec F₁ = facetVec F₂) : F₁ = F₂ := by
  rw [← inter_vadd_facetVec_eq hP hneg hF₁, ← inter_vadd_facetVec_eq hP hneg hF₂, heq]

/-- If `F₁ ≠ -F₂`, then `facetVec F₁ + facetVec F₂ ≠ 0`. -/
theorem facetVec_add_ne_zero {P F₁ F₂ : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (hne : F₁ ≠ -F₂) :
    facetVec F₁ + facetVec F₂ ≠ 0 := by
  intro h0
  apply hne
  apply facetVec_inj hP hneg hF₁ (isFacet_neg hneg hF₂)
  rw [facetVec_neg hP hF₂]
  exact eq_neg_of_add_eq_zero_left h0

/-- Stepping a face `K ⊆ F` by `-facetVec F` produces a face of `P` contained in `-F`. -/
theorem stepFace_isFace {P K F : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P)
    (hK : Convex.IsFace P K) (hF : Convex.IsFacet P F) (hKF : K ⊆ F) :
    Convex.IsFace P ((-facetVec F) +ᵥ K) ∧ (-facetVec F) +ᵥ K ⊆ -F := by
  have hKF_face : Convex.IsFace F K := IsExposed.mono hK hF.isFace.subset hKF
  have htrans_face : Convex.IsFace ((-facetVec F) +ᵥ F) ((-facetVec F) +ᵥ K) :=
    hKF_face.image_continuousAffineEquiv (ContinuousAffineEquiv.constVAdd ℝ E (-facetVec F))
  rw [(vadd_neg_facet_eq hP hF).2] at htrans_face
  refine ⟨Convex.IsFace.trans hP.isPolytope (isFacet_neg hneg hF).isFace htrans_face, ?_⟩
  rw [← (vadd_neg_facet_eq hP hF).2]
  exact Set.vadd_set_mono hKF

omit [FiniteDimensional ℝ E] in
private lemma vadd_mem_intrinsicInterior {K : Set E} {v x : E}
    (hx : x ∈ intrinsicInterior ℝ K) :
    v +ᵥ x ∈ intrinsicInterior ℝ (v +ᵥ K) := by
  rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hx ⊢
  have haff_eq : affineSpan ℝ (v +ᵥ K) =
      (affineSpan ℝ K).map (AffineEquiv.constVAdd ℝ E v).toAffineMap := by
    rw [AffineSubspace.map_span]
    rfl
  refine ⟨?_, ?_⟩
  · rw [haff_eq]
    exact ⟨x, hx.1, rfl⟩
  · obtain ⟨U, hU_mem, hUK⟩ := Filter.eventually_iff_exists_mem.mp hx.2
    obtain ⟨V, hVU, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp hU_mem
    have hV' := (Homeomorph.vadd v).isOpen_image.mpr hV_open
    refine Filter.eventually_of_mem (hV'.mem_nhds ⟨x, hxV, rfl⟩) ?_
    rintro y ⟨z, hzV, rfl⟩ hyaff
    rw [haff_eq] at hyaff
    obtain ⟨w, hwaff, hwz⟩ := hyaff
    have hwz' : w = z := by
      have := congrArg ((-v) +ᵥ ·) hwz
      simpa using this
    rw [← hwz'] at hzV
    exact ⟨w, hUK w (hVU hzV) hwaff, hwz' ▸ rfl⟩

/-- Shifting a point `x ∈ F` by `-facetVec F` lands in `-F` and shifts `minimalFace P x` by
`-facetVec F`. -/
theorem minimalFace_sub_facetVec {P F : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P)
    (hF : Convex.IsFacet P F) {x : E} (hx : x ∈ F) :
    x - facetVec F ∈ -F ∧
      Convex.minimalFace P (x - facetVec F) = (-facetVec F) +ᵥ Convex.minimalFace P x := by
  have hxP : x ∈ P := hF.isFace.subset hx
  have hx_sub_mem : x - facetVec F ∈ -F := by
    rw [sub_eq_neg_add, ← vadd_eq_add, ← (vadd_neg_facet_eq hP hF).2]
    exact Set.vadd_mem_vadd_set hx
  have hx_sub_P : x - facetVec F ∈ P := (isFacet_neg hneg hF).isFace.subset hx_sub_mem
  have hK_face : Convex.IsFace P (Convex.minimalFace P x) :=
    Convex.isFace_minimalFace hP.isPolytope hxP
  have hK_sub : Convex.minimalFace P x ⊆ F :=
    Convex.minimalFace_subset hF.isFace hx
  have hstep_face := (stepFace_isFace hP hneg hK_face hF hK_sub).1
  have hx_int : x ∈ intrinsicInterior ℝ (Convex.minimalFace P x) :=
    Convex.mem_intrinsicInterior_minimalFace hP.isPolytope hxP
  have hx_sub_int : x - facetVec F ∈
      intrinsicInterior ℝ ((-facetVec F) +ᵥ Convex.minimalFace P x) := by
    simpa [sub_eq_neg_add] using vadd_mem_intrinsicInterior (v := -facetVec F) hx_int
  refine ⟨hx_sub_mem, ?_⟩
  exact ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hP.isPolytope hstep_face hx_sub_P).mpr
    hx_sub_int).symm

/-- For a face `K` of a polytope `P`, a point `x ∈ intrinsicInterior ℝ K`, and a facet `F` of `P`,
`x ∈ F` iff `K ⊆ F`. -/
theorem subset_facet_iff_mem_of_mem_intrinsicInterior {P K F : Set E}
    (hP : Convex.IsPolytope P) (hK : Convex.IsFace P K) {x : E}
    (hx : x ∈ intrinsicInterior ℝ K) (hF : Convex.IsFacet P F) :
    x ∈ F ↔ K ⊆ F := by
  constructor
  · intro hxF
    have hxP : x ∈ P := hF.isFace.subset hxF
    have hKeq := (Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hK hxP).mpr hx
    rw [hKeq]
    exact Convex.minimalFace_subset hF.isFace hxF
  · intro hKF
    exact hKF (intrinsicInterior_subset hx)

end CenteredParallelohedron

/-! ### 3. Local 4-Belt and 6-Belt Structure Around a Subfacet -/

section BeltStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma neg_vadd_neg_set (v : E) (S : Set E) : -(v +ᵥ (-S)) = (-v) +ᵥ S := by
  ext x; simp only [Set.mem_neg, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨y, hy, hyx⟩
    refine ⟨-y, by simpa using hy, ?_⟩
    rw [← neg_neg x, ← hyx]; abel
  · rintro ⟨y, hy, rfl⟩
    exact ⟨-y, by simpa using hy, by abel⟩

omit [FiniteDimensional ℝ E] in
private lemma vectorSpan_neg_eq (S : Set E) : vectorSpan ℝ (-S) = vectorSpan ℝ S := by
  rw [vectorSpan_def, vectorSpan_def]
  congr 1; ext w
  simp only [Set.mem_vsub, Set.mem_neg, vsub_eq_sub]
  exact ⟨fun ⟨a, ha, b, hb, hw⟩ ↦ ⟨-b, hb, -a, ha, by rw [← hw]; abel⟩,
    fun ⟨a, ha, b, hb, hw⟩ ↦ ⟨-b, by simpa using hb, -a, by simpa using ha, by rw [← hw]; abel⟩⟩

omit [FiniteDimensional ℝ E] in
private lemma vectorSpan_vadd_eq (v : E) (S : Set E) : vectorSpan ℝ (v +ᵥ S) = vectorSpan ℝ S := by
  rw [vectorSpan_def, vectorSpan_def]
  congr 1; ext w
  simp only [Set.mem_vsub, Set.mem_vadd_set, vsub_eq_sub, vadd_eq_add]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hw⟩ ↦ ⟨a, ha, b, hb, by rw [← hw]; abel⟩,
    fun ⟨a, ha, b, hb, hw⟩ ↦ ⟨v + a, ⟨a, ha, rfl⟩, v + b, ⟨b, hb, rfl⟩, by rw [← hw]; abel⟩⟩

private lemma facet_ne_neg_self {P F : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) (hF : Convex.IsFacet P F) : F ≠ -F := by
  intro heq
  obtain ⟨x, hx⟩ := hF.nonempty
  have hnegx : -x ∈ F := by rw [heq]; exact Set.neg_mem_neg.mpr hx
  obtain ⟨_, _, _, hht⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hF
  have hpos := facetHeight_pos hP hneg hF
  have h1 := hht x hx
  have h2 := hht (-x) hnegx
  rw [inner_neg_left] at h2
  linarith

private lemma facet_ne_neg_of_inter_nonempty {P F₁ F₂ : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P)
    (hF₂ : Convex.IsFacet P F₂) (hne : (F₁ ∩ F₂).Nonempty) : F₁ ≠ -F₂ := by
  rintro rfl
  obtain ⟨x, hx1, hx2⟩ := hne
  obtain ⟨_, _, _, hht⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hF₂
  have hpos := facetHeight_pos hP hneg hF₂
  have h1 := hht (-x) (Set.mem_neg.mp hx1)
  have h2 := hht x hx2
  rw [inner_neg_left] at h1
  linarith

private lemma facet_eq_of_subset {P F₁ F₂ : Set E}
    (hP : Convex.IsParallelohedron P) (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    (hsub : F₁ ⊆ F₂) : F₁ = F₂ := by
  refine Subset.antisymm hsub ?_
  have hface : Convex.IsFace F₂ F₁ := IsExposed.mono hF₁.isFace hF₂.isFace.subset hsub
  by_contra hne
  obtain ⟨H, hH, hFH⟩ := Convex.exists_isFacet_superset
    (hP.isPolytope.of_isFace hF₂.isFace) hface hF₁.nonempty
    (fun h ↦ hne (h ▸ Subset.rfl))
  have hdim1 := Convex.affineDim_mono hFH
  have hdimH := hH.finrank_vectorSpan
  have hdimF1 := hF₁.finrank_vectorSpan
  have hdimF2 := hF₂.finrank_vectorSpan
  rw [Convex.affineDim_def, Convex.affineDim_def] at hdim1
  omega

private lemma step_subfacet_props {P G F₁ F₂ : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) (hG : Convex.IsSubfacet P G)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (hF₁₂ : F₁ ≠ F₂)
    (hG_eq : G = F₁ ∩ F₂) :
    let G₁ := facetVec F₁ +ᵥ (-G)
    Convex.BeltSubfacet P G G₁ ∧ Convex.IsSubfacet P G₁ ∧
      G₁ ⊆ F₁ ∧ ¬ G₁ ⊆ F₂ ∧
      ∃ F₃ : Set E, Convex.IsFacet P F₃ ∧ F₃ ≠ F₁ ∧ F₃ ≠ -F₁ ∧ F₃ ≠ F₂ ∧
        F₃ ∈ Convex.belt P G ∧ G₁ = F₁ ∩ F₃ ∧
        (∀ F : Set E, Convex.IsFacet P F → G₁ ⊆ F → F = F₁ ∨ F = F₃) := by
  intro G₁
  have hGF₁ : G ⊆ F₁ := hG_eq ▸ Set.inter_subset_left
  have hG₁_b : Convex.BeltSubfacet P G G₁ := by
    have hb := Convex.BeltSubfacet.step .base hF₁ (hP.facet_isCentrallySymmetric hF₁) hGF₁
    rwa [show (2 • Convex.symmetryCenter F₁) = facetVec F₁ by
      rw [facetVec, two_smul ℝ, two_smul]] at hb
  have hG₁_sf : Convex.IsSubfacet P G₁ := hG₁_b.isSubfacet hP.isPolytope hG
  have hG₁_F₁ : G₁ ⊆ F₁ := by
    rintro _ ⟨x, hx, rfl⟩
    have hmem : facetVec F₁ +ᵥ x ∈ facetVec F₁ +ᵥ (-F₁) :=
      ⟨x, Set.mem_neg.mpr (hGF₁ (Set.mem_neg.mp hx)), rfl⟩
    rwa [(vadd_neg_facet_eq hP hF₁).1] at hmem
  have hG₁_not_F₂ : ¬ G₁ ⊆ F₂ := by
    intro hsub
    have hG₁_G : G₁ ⊆ G := hG_eq.symm ▸ Set.subset_inter hG₁_F₁ hsub
    obtain ⟨x, hxG⟩ := hG.nonempty
    have href : 2 • Convex.symmetryCenter F₁ - x ∈ G := by
      apply hG₁_G
      refine ⟨-x, Set.neg_mem_neg.mpr hxG, ?_⟩
      change facetVec F₁ + -x = 2 • Convex.symmetryCenter F₁ - x
      rw [facetVec, two_smul ℝ, two_smul, sub_eq_add_neg]
    have hc_mem : Convex.symmetryCenter F₁ ∈ G := by
      have hconvG : Convex ℝ G := hG.isFace.convex hP.isPolytope.convex
      have hmid := hconvG.midpoint_mem hxG href
      convert hmid using 1
      rw [midpoint_eq_smul_add, two_smul, add_sub_cancel, ← two_smul ℝ, smul_smul]
      norm_num
    have hc_F₂ : Convex.symmetryCenter F₁ ∈ F₂ := (hG_eq ▸ hc_mem).2
    obtain ⟨_, hu₂_mem, _, hht₂⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hF₂
    have hc_ht : ⟪Convex.symmetryCenter F₁, facetNormal P F₂⟫ = facetHeight P F₂ := hht₂ _ hc_F₂
    have hF₁_F₂ : F₁ ⊆ F₂ := fun y hy ↦ by
      have hy' : 2 • Convex.symmetryCenter F₁ - y ∈ F₁ :=
        Convex.two_smul_symmetryCenter_sub_mem (hP.facet_isCentrallySymmetric hF₁) hy
      have hy_le : ⟪y, facetNormal P F₂⟫ ≤ facetHeight P F₂ := by
        rw [← hc_ht]
        exact ((Convex.mem_normalCone_iff_forall hF₂.isFace.subset).mp hu₂_mem) _ hc_F₂ y
          (hF₁.isFace.subset hy)
      have hy'_le : ⟪2 • Convex.symmetryCenter F₁ - y, facetNormal P F₂⟫ ≤ facetHeight P F₂ := by
        rw [← hc_ht]
        exact ((Convex.mem_normalCone_iff_forall hF₂.isFace.subset).mp hu₂_mem) _ hc_F₂ _
          (hF₁.isFace.subset hy')
      rw [inner_sub_left, two_smul, inner_add_left, hc_ht] at hy'_le
      exact (mem_facet_iff_inner_eq hP.isPolytope hP.nonempty_interior hF₂
        (hF₁.isFace.subset hy)).mpr (by linarith)
    exact hF₁₂ (facet_eq_of_subset hP hF₁ hF₂ hF₁_F₂)
  obtain ⟨Fa, Fb, hFa, hFb, hFab, hG₁_inter, _, _, huniq⟩ :=
    hG₁_sf.diamond_property hP.isPolytope hP.nonempty_interior
  obtain ⟨F₃, hF₃, hF₃_ne, hG₁_eq', huniq'⟩ :
      ∃ F₃ : Set E, Convex.IsFacet P F₃ ∧ F₃ ≠ F₁ ∧ G₁ = F₁ ∩ F₃ ∧
        ∀ F : Set E, Convex.IsFacet P F → G₁ ⊆ F → F = F₁ ∨ F = F₃ := by
    rcases huniq F₁ hF₁ hG₁_F₁ with rfl | rfl
    · exact ⟨Fb, hFb, hFab.symm, hG₁_inter, huniq⟩
    · exact ⟨Fa, hFa, hFab, hG₁_inter.trans (Set.inter_comm Fa F₁),
        fun F hF hGF ↦ (huniq F hF hGF).symm⟩
  have hF₃_belt : F₃ ∈ Convex.belt P G :=
    ⟨hF₃, G₁, hG₁_b, hG₁_eq' ▸ Set.inter_subset_right⟩
  have hF₃_ne_neg1 : F₃ ≠ -F₁ := by
    have hne : (F₃ ∩ F₁).Nonempty := by
      rw [Set.inter_comm, ← hG₁_eq']; exact hG₁_sf.nonempty
    exact facet_ne_neg_of_inter_nonempty hP hneg hF₁ hne
  have hF₃_ne_2 : F₃ ≠ F₂ := fun h ↦ hG₁_not_F₂ (h ▸ hG₁_eq' ▸ Set.inter_subset_right)
  exact ⟨hG₁_b, hG₁_sf, hG₁_F₁, hG₁_not_F₂,
    F₃, hF₃, hF₃_ne, hF₃_ne_neg1, hF₃_ne_2, hF₃_belt, hG₁_eq', huniq'⟩

private lemma neg_step_subfacet_props {P G F₁ F₂ : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) (hG : Convex.IsSubfacet P G)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (hF₁₂ : F₁ ≠ F₂)
    (hG_eq : G = F₁ ∩ F₂) :
    ∃ F₃ : Set E, Convex.IsFacet P F₃ ∧ F₃ ≠ F₁ ∧ F₃ ≠ -F₁ ∧ F₃ ≠ F₂ ∧
      F₃ ∈ Convex.belt P G ∧
      (-facetVec F₁) +ᵥ G = (-F₁) ∩ (-F₃) ∧
      (∀ F : Set E, Convex.IsFacet P F → (-facetVec F₁) +ᵥ G ⊆ F → F = -F₁ ∨ F = -F₃) := by
  obtain ⟨_, _, _, _, F₃, hF₃, hF₃_1, hF₃_neg1, hF₃_2, hF₃_belt, hG₁_eq, huniq⟩ :=
    step_subfacet_props hP hneg hG hF₁ hF₂ hF₁₂ hG_eq
  refine ⟨F₃, hF₃, hF₃_1, hF₃_neg1, hF₃_2, hF₃_belt, ?_, ?_⟩
  · rw [← neg_vadd_neg_set, hG₁_eq]; ext x; simp
  · intro F hF hsub
    have hsub' : facetVec F₁ +ᵥ (-G) ⊆ -F := by
      intro x hx
      rw [Set.mem_neg]
      apply hsub
      rw [← neg_vadd_neg_set]
      exact Set.mem_neg.mpr (by simpa using hx)
    rcases huniq (-F) (isFacet_neg hneg hF) hsub' with h | h
    · left; rw [← neg_neg F, h]
    · right; rw [← neg_neg F, h]

private lemma belt_eq_of_vectorSpan_eq {P G G' : Set E}
    (hP : Convex.IsParallelohedron P) (hG : Convex.IsSubfacet P G) (hG' : Convex.IsSubfacet P G')
    (hspan : vectorSpan ℝ G' = vectorSpan ℝ G) :
    Convex.belt P G' = Convex.belt P G := by
  rw [Convex.belt_eq_setOf_isFacet_vectorSpan_le hP.isPolytope hP.nonempty_interior
      (fun _ hF ↦ hP.facet_isCentrallySymmetric hF) hG',
    Convex.belt_eq_setOf_isFacet_vectorSpan_le hP.isPolytope hP.nonempty_interior
      (fun _ hF ↦ hP.facet_isCentrallySymmetric hF) hG,
    hspan]

/-- **4-belt structure theorem**: when `(Convex.belt P G).ncard = 4` around `G = F₁ ∩ F₂`, stepping
by `-facetVec F₁`, `-facetVec F₂`, and `-(facetVec F₁ + facetVec F₂)` visits the remaining three
subfacets `(-F₁) ∩ F₂`, `F₁ ∩ (-F₂)`, and `(-F₁) ∩ (-F₂)` of the 4-belt, with all four
translations `0, facetVec F₁, facetVec F₁ + facetVec F₂, facetVec F₂` pairwise distinct. -/
theorem fourBelt_structure {P G F₁ F₂ : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) (hG : Convex.IsSubfacet P G)
    (hbelt4 : (Convex.belt P G).ncard = 4)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (hF₁₂ : F₁ ≠ F₂)
    (hG_eq : G = F₁ ∩ F₂) :
    ((-facetVec F₁) +ᵥ G = (-F₁) ∩ F₂ ∧
      ∀ F : Set E, Convex.IsFacet P F → (-facetVec F₁) +ᵥ G ⊆ F → F = -F₁ ∨ F = F₂) ∧
    ((-facetVec F₂) +ᵥ G = F₁ ∩ (-F₂) ∧
      ∀ F : Set E, Convex.IsFacet P F → (-facetVec F₂) +ᵥ G ⊆ F → F = F₁ ∨ F = -F₂) ∧
    ((-(facetVec F₁ + facetVec F₂)) +ᵥ G = (-F₁) ∩ (-F₂) ∧
      ∀ F : Set E, Convex.IsFacet P F →
        (-(facetVec F₁ + facetVec F₂)) +ᵥ G ⊆ F → F = -F₁ ∨ F = -F₂) ∧
    List.Nodup [0, facetVec F₁, facetVec F₁ + facetVec F₂, facetVec F₂] ∧
    F₁ ≠ -F₂ := by
  have h1_neg2 : F₁ ≠ -F₂ := facet_ne_neg_of_inter_nonempty hP hneg hF₂ (hG_eq ▸ hG.nonempty)
  have hbelt_eq : Convex.belt P G = {F₁, F₂, -F₁, -F₂} := by
    have hsub : {F₁, F₂, -F₁, -F₂} ⊆ Convex.belt P G := by
      have hbw := Convex.belt_eq_setOf_isFacet_vectorSpan_le hP.isPolytope hP.nonempty_interior
        (fun _ hF ↦ hP.facet_isCentrallySymmetric hF) hG
      rw [hbw]
      have hsp₁ : vectorSpan ℝ G ≤ vectorSpan ℝ F₁ :=
        vectorSpan_mono ℝ (hG_eq ▸ Set.inter_subset_left)
      have hsp₂ : vectorSpan ℝ G ≤ vectorSpan ℝ F₂ :=
        vectorSpan_mono ℝ (hG_eq ▸ Set.inter_subset_right)
      rintro F (rfl | rfl | rfl | rfl)
      · exact ⟨hF₁, hsp₁⟩
      · exact ⟨hF₂, hsp₂⟩
      · exact ⟨isFacet_neg hneg hF₁, by rwa [vectorSpan_neg_eq]⟩
      · exact ⟨isFacet_neg hneg hF₂, by rwa [vectorSpan_neg_eq]⟩
    have h1_neg1 : F₁ ≠ -F₁ := facet_ne_neg_self hP hneg hF₁
    have h2_neg2 : F₂ ≠ -F₂ := facet_ne_neg_self hP hneg hF₂
    have hneg1_2 : -F₁ ≠ F₂ := fun h ↦ h1_neg2 (by rw [← h, neg_neg])
    have hneg1_neg2 : -F₁ ≠ -F₂ := fun h ↦ hF₁₂ (neg_inj.mp h)
    have hcard4 : ({F₁, F₂, -F₁, -F₂} : Set (Set E)).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [hF₁₂, h1_neg1, h1_neg2]),
        Set.ncard_insert_of_notMem (by simp [hneg1_2.symm, h2_neg2]),
        Set.ncard_pair hneg1_neg2]
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hbelt4, hcard4])
      (Convex.belt_finite hP.isPolytope)).symm
  have hstep1 : (-facetVec F₁) +ᵥ G = (-F₁) ∩ F₂ ∧
      ∀ F : Set E, Convex.IsFacet P F → (-facetVec F₁) +ᵥ G ⊆ F → F = -F₁ ∨ F = F₂ := by
    obtain ⟨F₃, _, hF₃_1, hF₃_neg1, hF₃_2, hF₃_belt, hG_step, huniq⟩ :=
      neg_step_subfacet_props hP hneg hG hF₁ hF₂ hF₁₂ hG_eq
    rw [hbelt_eq] at hF₃_belt
    have hF₃_eq : F₃ = -F₂ := by
      rcases hF₃_belt with rfl | rfl | rfl | rfl
      · exact (hF₃_1 rfl).elim
      · exact (hF₃_2 rfl).elim
      · exact (hF₃_neg1 rfl).elim
      · rfl
    rw [hF₃_eq, neg_neg] at hG_step huniq; exact ⟨hG_step, huniq⟩
  have hstep2 : (-facetVec F₂) +ᵥ G = F₁ ∩ (-F₂) ∧
      ∀ F : Set E, Convex.IsFacet P F → (-facetVec F₂) +ᵥ G ⊆ F → F = F₁ ∨ F = -F₂ := by
    obtain ⟨F₃, _, hF₃_2, hF₃_neg2, hF₃_1, hF₃_belt, hG_step, huniq⟩ :=
      neg_step_subfacet_props hP hneg hG hF₂ hF₁ hF₁₂.symm (hG_eq.trans (Set.inter_comm F₁ F₂))
    rw [hbelt_eq] at hF₃_belt
    have hF₃_eq : F₃ = -F₁ := by
      rcases hF₃_belt with rfl | rfl | rfl | rfl
      · exact (hF₃_1 rfl).elim
      · exact (hF₃_2 rfl).elim
      · rfl
      · exact (hF₃_neg2 rfl).elim
    rw [hF₃_eq, neg_neg, Set.inter_comm] at hG_step
    rw [hF₃_eq, neg_neg] at huniq
    exact ⟨hG_step, fun F hF hsub ↦ (huniq F hF hsub).symm⟩
  have hstep3 : (-(facetVec F₁ + facetVec F₂)) +ᵥ G = (-F₁) ∩ (-F₂) ∧
      ∀ F : Set E, Convex.IsFacet P F →
        (-(facetVec F₁ + facetVec F₂)) +ᵥ G ⊆ F → F = -F₁ ∨ F = -F₂ := by
    let G' := (-facetVec F₁) +ᵥ G
    have hG'_sf : Convex.IsSubfacet P G' := by
      have hG₁_sf := (step_subfacet_props hP hneg hG hF₁ hF₂ hF₁₂ hG_eq).2.1
      have hneg_G₁ : -(facetVec F₁ +ᵥ (-G)) = G' := neg_vadd_neg_set (facetVec F₁) G
      rw [← hneg_G₁]; simpa [hneg] using (Convex.isSubfacet_neg P _).mpr hG₁_sf
    have hG'_span : vectorSpan ℝ G' = vectorSpan ℝ G := vectorSpan_vadd_eq (-facetVec F₁) G
    have hneg1_2 : -F₁ ≠ F₂ := fun h ↦ h1_neg2 (by rw [← h, neg_neg])
    have hbelt'_eq : Convex.belt P G' = {F₁, F₂, -F₁, -F₂} := by
      rw [belt_eq_of_vectorSpan_eq hP hG hG'_sf hG'_span, hbelt_eq]
    obtain ⟨F₄, _, hF₄_2, hF₄_neg2, hF₄_neg1, hF₄_belt, hG'_step, huniq'⟩ :=
      neg_step_subfacet_props hP hneg hG'_sf hF₂ (isFacet_neg hneg hF₁) hneg1_2.symm
        (hstep1.1.trans (Set.inter_comm (-F₁) F₂))
    rw [hbelt'_eq] at hF₄_belt
    have hF₄_eq : F₄ = F₁ := by
      rcases hF₄_belt with rfl | rfl | rfl | rfl
      · rfl
      · exact (hF₄_2 rfl).elim
      · exact (hF₄_neg1 rfl).elim
      · exact (hF₄_neg2 rfl).elim
    rw [hF₄_eq] at hG'_step huniq'
    have hvec_eq : (-facetVec F₂) +ᵥ G' = (-(facetVec F₁ + facetVec F₂)) +ᵥ G := by
      rw [vadd_vadd]; congr 1; abel
    rw [hvec_eq, Set.inter_comm] at hG'_step
    exact ⟨hG'_step, fun F hF hsub ↦ (huniq' F hF (hvec_eq.symm ▸ hsub)).symm⟩
  have hnodup : List.Nodup [0, facetVec F₁, facetVec F₁ + facetVec F₂, facetVec F₂] := by
    have hv1 := facetVec_ne_zero hP hneg hF₁
    have hv2 := facetVec_ne_zero hP hneg hF₂
    have hv12 := facetVec_add_ne_zero hP hneg hF₁ hF₂ h1_neg2
    have hv1_2 : facetVec F₁ ≠ facetVec F₂ := fun h ↦ hF₁₂ (facetVec_inj hP hneg hF₁ hF₂ h)
    have hadd1 : facetVec F₁ ≠ facetVec F₁ + facetVec F₂ := fun h ↦ hv2 (by
      have := congrArg (· - facetVec F₁) h; simpa using this.symm)
    have hadd2 : facetVec F₁ + facetVec F₂ ≠ facetVec F₂ := fun h ↦ hv1 (by
      have := congrArg (· - facetVec F₂) h; simpa using this)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hv1.symm, hv12.symm, hv2.symm⟩, ⟨hadd1, hv1_2⟩, hadd2⟩
  exact ⟨hstep1, hstep2, hstep3, hnodup, h1_neg2⟩

private lemma facet_preimage_subfacetProj_of_mem_belt {P G F : Set E}
    (hP : Convex.IsParallelohedron P) (hG : Convex.IsSubfacet P G)
    (hF : F ∈ Convex.belt P G) :
    F = P ∩ Convex.subfacetProj G ⁻¹' (Convex.subfacetProj G '' F) := by
  have _ := hG
  have hF_fac : Convex.IsFacet P F := hF.1
  have hspan : vectorSpan ℝ G ≤ vectorSpan ℝ F :=
    (Convex.belt_subset_setOf_isFacet_vectorSpan_le hF).2
  obtain ⟨_, hu_mem, hsupp, _⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hF_fac
  have hu_orth : facetNormal P F ∈ (vectorSpan ℝ G)ᗮ :=
    (Submodule.orthogonal_le hspan) (Convex.normalCone_subset_orthogonal_vectorSpan P F hu_mem)
  let u : (vectorSpan ℝ G)ᗮ := ⟨facetNormal P F, hu_orth⟩
  refine Subset.antisymm (fun x hxF ↦ ⟨hF_fac.isFace.subset hxF, ⟨x, hxF, rfl⟩⟩) ?_
  rintro x ⟨hxP, y, hyF, hyx⟩
  rw [hsupp, Convex.mem_supportFaceSet_iff]
  refine ⟨hxP, fun z hzP ↦ ?_⟩
  change ⟪z, (u : E)⟫ ≤ ⟪x, (u : E)⟫
  rw [← Convex.inner_subfacetProj_left G z u, ← Convex.inner_subfacetProj_left G x u, ← hyx,
    Convex.inner_subfacetProj_left, Convex.inner_subfacetProj_left]
  exact ((Convex.mem_supportFaceSet_iff.mp (hsupp ▸ hyF)).2 z hzP)

private lemma mem_orthogonal_of_mem_belt {P G F : Set E}
    (hP : Convex.IsParallelohedron P) (hF : F ∈ Convex.belt P G) :
    facetNormal P F ∈ (vectorSpan ℝ G)ᗮ := by
  have hspan : vectorSpan ℝ G ≤ vectorSpan ℝ F :=
    (Convex.belt_subset_setOf_isFacet_vectorSpan_le hF).2
  obtain ⟨_, hu_mem, _, _⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hF.1
  exact (Submodule.orthogonal_le hspan) (Convex.normalCone_subset_orthogonal_vectorSpan P F hu_mem)

private lemma subfacet_eq_preimage_singleton {P G S : Set E}
    (hP : Convex.IsParallelohedron P) (hG : Convex.IsSubfacet P G) (hS : Convex.IsSubfacet P S)
    (hspan : vectorSpan ℝ S = vectorSpan ℝ G) {w : (vectorSpan ℝ G)ᗮ}
    (himg : Convex.subfacetProj G '' S = {w}) :
    S = P ∩ Convex.subfacetProj G ⁻¹' {w} := by
  obtain ⟨Fa, Fb, hFa, hFb, _, hS_inter, _, _, _⟩ :=
    hS.diamond_property hP.isPolytope hP.nonempty_interior
  have hbw := Convex.belt_eq_setOf_isFacet_vectorSpan_le hP.isPolytope hP.nonempty_interior
    (fun _ hF ↦ hP.facet_isCentrallySymmetric hF) hG
  have hFa_belt : Fa ∈ Convex.belt P G := by
    rw [hbw]; exact ⟨hFa, hspan ▸ vectorSpan_mono ℝ (hS_inter ▸ Set.inter_subset_left)⟩
  have hFb_belt : Fb ∈ Convex.belt P G := by
    rw [hbw]; exact ⟨hFb, hspan ▸ vectorSpan_mono ℝ (hS_inter ▸ Set.inter_subset_right)⟩
  refine Subset.antisymm (fun x hxS ↦ ⟨hS.isFace.subset hxS,
    by rw [Set.mem_preimage, Set.mem_singleton_iff, ← Set.mem_singleton_iff, ← himg]
       exact ⟨x, hxS, rfl⟩⟩) ?_
  rintro x ⟨hxP, hxw⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hxw
  obtain ⟨s₀, hs₀S⟩ := hS.nonempty
  have hs₀_img : Convex.subfacetProj G s₀ = w :=
    Set.mem_singleton_iff.mp (himg ▸ ⟨s₀, hs₀S, rfl⟩)
  have hx_Fa : x ∈ Fa := by
    rw [facet_preimage_subfacetProj_of_mem_belt hP hG hFa_belt]
    exact ⟨hxP, s₀, (hS_inter ▸ hs₀S).1, hs₀_img.trans hxw.symm⟩
  have hx_Fb : x ∈ Fb := by
    rw [facet_preimage_subfacetProj_of_mem_belt hP hG hFb_belt]
    exact ⟨hxP, s₀, (hS_inter ▸ hs₀S).2, hs₀_img.trans hxw.symm⟩
  exact hS_inter ▸ ⟨hx_Fa, hx_Fb⟩

private lemma disjoint_of_subfacet_not_subset {P G S F : Set E}
    (hP : Convex.IsParallelohedron P) (hG : Convex.IsSubfacet P G)
    (hS : Convex.IsSubfacet P S) (hspan : vectorSpan ℝ S = vectorSpan ℝ G)
    (hF : F ∈ Convex.belt P G) (hnot : ¬ S ⊆ F) : ∀ x ∈ S, x ∉ F := by
  intro x hxS hxF
  apply hnot
  intro y hyS
  have himg := Convex.image_subfacetProj_eq_singleton_of_vectorSpan_le G hspan.le hxS
  have hyimg : Convex.subfacetProj G y = Convex.subfacetProj G x := by
    have : Convex.subfacetProj G y ∈ Convex.subfacetProj G '' S := ⟨y, hyS, rfl⟩
    rwa [himg, Set.mem_singleton_iff] at this
  rw [facet_preimage_subfacetProj_of_mem_belt hP hG hF]
  exact ⟨hS.isFace.subset hyS, x, hxF, hyimg.symm⟩

private lemma subset_facet_of_conic_combination {P S Fa Fb Fc : Set E}
    (hP : Convex.IsParallelohedron P)
    (hFa : Convex.IsFacet P Fa) (hFb : Convex.IsFacet P Fb) (hFc : Convex.IsFacet P Fc)
    (hSFa : S ⊆ Fa) (hSFb : S ⊆ Fb)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hcomb : facetNormal P Fc = s₁ • facetNormal P Fa + s₂ • facetNormal P Fb) :
    S ⊆ Fc := by
  intro y hyS
  have hyP : y ∈ P := hFa.isFace.subset (hSFa hyS)
  obtain ⟨_, huFa_mem, _, _⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hFa
  obtain ⟨_, huFb_mem, _, _⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hFb
  obtain ⟨_, huFc_mem, _, hhtFc⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hFc
  obtain ⟨z, hzFc⟩ := hFc.nonempty
  have hzP : z ∈ P := hFc.isFace.subset hzFc
  have hz_le_a : ⟪z, facetNormal P Fa⟫ ≤ ⟪y, facetNormal P Fa⟫ :=
    ((Convex.mem_normalCone_iff_forall hFa.isFace.subset).mp huFa_mem) y (hSFa hyS) z hzP
  have hz_le_b : ⟪z, facetNormal P Fb⟫ ≤ ⟪y, facetNormal P Fb⟫ :=
    ((Convex.mem_normalCone_iff_forall hFb.isFace.subset).mp huFb_mem) y (hSFb hyS) z hzP
  have hy_le_c : ⟪y, facetNormal P Fc⟫ ≤ facetHeight P Fc := by
    rw [← hhtFc z hzFc]
    exact ((Convex.mem_normalCone_iff_forall hFc.isFace.subset).mp huFc_mem) z hzFc y hyP
  have hz_le_y : facetHeight P Fc ≤ ⟪y, facetNormal P Fc⟫ := by
    rw [← hhtFc z hzFc, hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_le_add (mul_le_mul_of_nonneg_left hz_le_a hs₁)
      (mul_le_mul_of_nonneg_left hz_le_b hs₂)
  exact (mem_facet_iff_inner_eq hP.isPolytope hP.nonempty_interior hFc hyP).mpr
    (le_antisymm hy_le_c hz_le_y)

omit [FiniteDimensional ℝ E] in
private lemma vadd_set_injective_of_nonempty_isBounded {S : Set E}
    (hSne : S.Nonempty) (hSb : Bornology.IsBounded S) {v₁ v₂ : E}
    (heq : v₁ +ᵥ S = v₂ +ᵥ S) : v₁ = v₂ := by
  have hv : (v₁ - v₂) +ᵥ S = S := by
    calc (v₁ - v₂) +ᵥ S = (-v₂ + v₁) +ᵥ S := by rw [sub_eq_neg_add]
      _ = (-v₂) +ᵥ (v₁ +ᵥ S) := add_vadd _ _ _
      _ = (-v₂) +ᵥ (v₂ +ᵥ S) := by rw [heq]
      _ = S := neg_vadd_vadd _ _
  obtain ⟨x₀, hx₀⟩ := hSne
  obtain ⟨R, hR⟩ := hSb.exists_norm_le
  have hstep : ∀ n : ℕ, x₀ + (n : ℝ) • (v₁ - v₂) ∈ S := by
    intro n; induction n with
    | zero => simpa using hx₀
    | succ n ih =>
      have : (v₁ - v₂) +ᵥ (x₀ + (n : ℝ) • (v₁ - v₂)) ∈ (v₁ - v₂) +ᵥ S :=
        Set.vadd_mem_vadd_set ih
      rw [hv] at this
      convert this using 1
      rw [vadd_eq_add, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
  by_contra hne
  have hnorm_pos : 0 < ‖v₁ - v₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt ((R + ‖x₀‖) / ‖v₁ - v₂‖)
  have hmem := hstep n
  have hle := hR _ hmem
  have hge : (n : ℝ) * ‖v₁ - v₂‖ - ‖x₀‖ ≤ ‖x₀ + (n : ℝ) • (v₁ - v₂)‖ := by
    have := norm_sub_le (x₀ + (n : ℝ) • (v₁ - v₂)) x₀
    rw [add_sub_cancel_left, norm_smul, Real.norm_natCast] at this
    linarith
  have hlt : R < (n : ℝ) * ‖v₁ - v₂‖ - ‖x₀‖ := by
    have := (div_lt_iff₀ hnorm_pos).mp hn
    linarith
  linarith

/-- **6-belt structure theorem**: when `(Convex.belt P G).ncard = 6` around `G = F₁ ∩ F₂`, there
exists a third facet `F₃` such that `F₁, F₂, F₃, -F₁, -F₂, -F₃` are pairwise distinct,
`(-facetVec F₁) +ᵥ G = (-F₁) ∩ (-F₃)`, `(-facetVec F₂) +ᵥ G = (-F₂) ∩ F₃`,
`facetVec F₁ = facetVec F₂ + facetVec F₃`, `facetNormal P F₁ = α • facetNormal P F₂ +
β • facetNormal P F₃` for some `α, β > 0`, and `0, facetVec F₁, facetVec F₂` are distinct. -/
theorem sixBelt_structure {P G F₁ F₂ : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) (hG : Convex.IsSubfacet P G)
    (hbelt6 : (Convex.belt P G).ncard = 6)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂) (hF₁₂ : F₁ ≠ F₂)
    (hG_eq : G = F₁ ∩ F₂) :
    ∃ F₃ : Set E, Convex.IsFacet P F₃ ∧
      List.Nodup [F₁, F₂, F₃, -F₁, -F₂, -F₃] ∧
      ((-facetVec F₁) +ᵥ G = (-F₁) ∩ (-F₃) ∧
        ∀ F : Set E, Convex.IsFacet P F → (-facetVec F₁) +ᵥ G ⊆ F → F = -F₁ ∨ F = -F₃) ∧
      ((-facetVec F₂) +ᵥ G = (-F₂) ∩ F₃ ∧
        ∀ F : Set E, Convex.IsFacet P F → (-facetVec F₂) +ᵥ G ⊆ F → F = -F₂ ∨ F = F₃) ∧
      facetVec F₁ = facetVec F₂ + facetVec F₃ ∧
      (∃ α β : ℝ, 0 < α ∧ 0 < β ∧
        facetNormal P F₁ = α • facetNormal P F₂ + β • facetNormal P F₃) ∧
      List.Nodup [0, facetVec F₁, facetVec F₂] := by
  have h1_neg2 : F₁ ≠ -F₂ := facet_ne_neg_of_inter_nonempty hP hneg hF₂ (hG_eq ▸ hG.nonempty)
  have h1_neg1 : F₁ ≠ -F₁ := facet_ne_neg_self hP hneg hF₁
  have h2_neg2 : F₂ ≠ -F₂ := facet_ne_neg_self hP hneg hF₂
  obtain ⟨hG₁_b, hG₁_sf, hG₁_F₁, hG₁_not_F₂,
      F₃, hF₃, hF₃_1, hF₃_neg1, hF₃_2, hF₃_belt, hG₁_eq, hG₁_uniq⟩ :=
    step_subfacet_props hP hneg hG hF₁ hF₂ hF₁₂ hG_eq
  let G₁ := facetVec F₁ +ᵥ (-G)
  change Convex.BeltSubfacet P G G₁ at hG₁_b
  change Convex.IsSubfacet P G₁ at hG₁_sf
  change G₁ ⊆ F₁ at hG₁_F₁
  change ¬ G₁ ⊆ F₂ at hG₁_not_F₂
  change G₁ = F₁ ∩ F₃ at hG₁_eq
  change ∀ F : Set E, Convex.IsFacet P F → G₁ ⊆ F → F = F₁ ∨ F = F₃ at hG₁_uniq
  have hV2 : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2 :=
    hG.finrank_orthogonal_vectorSpan hP.nonempty_interior
  have hbw := Convex.belt_eq_setOf_isFacet_vectorSpan_le hP.isPolytope hP.nonempty_interior
    (fun _ hF ↦ hP.facet_isCentrallySymmetric hF) hG
  have hF₁_belt : F₁ ∈ Convex.belt P G := by
    rw [hbw]; exact ⟨hF₁, vectorSpan_mono ℝ (hG_eq ▸ Set.inter_subset_left)⟩
  have hF₂_belt : F₂ ∈ Convex.belt P G := by
    rw [hbw]; exact ⟨hF₂, vectorSpan_mono ℝ (hG_eq ▸ Set.inter_subset_right)⟩
  let u₁ : (vectorSpan ℝ G)ᗮ := ⟨facetNormal P F₁, mem_orthogonal_of_mem_belt hP hF₁_belt⟩
  let u₂ : (vectorSpan ℝ G)ᗮ := ⟨facetNormal P F₂, mem_orthogonal_of_mem_belt hP hF₂_belt⟩
  let u₃ : (vectorSpan ℝ G)ᗮ := ⟨facetNormal P F₃, mem_orthogonal_of_mem_belt hP hF₃_belt⟩
  have hu₁_norm : ‖u₁‖ = 1 :=
    (facetNormal_spec hP.isPolytope hP.nonempty_interior hF₁).1
  have hu₂_norm : ‖u₂‖ = 1 :=
    (facetNormal_spec hP.isPolytope hP.nonempty_interior hF₂).1
  have hu₁_ne : u₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₁_norm]; norm_num)
  have hu₂_ne : u₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₂_norm]; norm_num)
  have hG_uniq : ∀ H : Set E, Convex.IsFacet P H → G ⊆ H → H = F₁ ∨ H = F₂ := by
    intro H hH hGH
    obtain ⟨Fa, Fb, _, _, _, _, _, _, huniq⟩ :=
      hG.diamond_property hP.isPolytope hP.nonempty_interior
    have h1 := huniq F₁ hF₁ (hG_eq ▸ Set.inter_subset_left)
    have h2 := huniq F₂ hF₂ (hG_eq ▸ Set.inter_subset_right)
    rcases huniq H hH hGH with rfl | rfl
    · rcases h1 with h1a | h1b
      · exact Or.inl h1a.symm
      · rcases h2 with h2a | h2b
        · exact Or.inr h2a.symm
        · exact (hF₁₂ (h1b.trans h2b.symm)).elim
    · rcases h2 with h2a | h2b
      · rcases h1 with h1a | h1b
        · exact (hF₁₂ (h1a.trans h2a.symm)).elim
        · exact Or.inl h1b.symm
      · exact Or.inr h2b.symm
  have hli : LinearIndependent ℝ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : c 0 • facetNormal P F₁ + c 1 • facetNormal P F₂ = 0 := by
      have := congrArg Subtype.val hc; simpa [Fin.sum_univ_two] using this
    by_cases hc1 : c 1 = 0
    · have h0 : c 0 • facetNormal P F₁ = 0 := by simpa [hc1] using hsum
      have hc0 : c 0 = 0 := (smul_eq_zero.mp h0).resolve_right (fun h ↦ hu₁_ne (Subtype.ext h))
      intro i; fin_cases i <;> assumption
    · exfalso
      have hc0 : c 0 ≠ 0 := fun hc0_eq ↦ by
        rw [hc0_eq, zero_smul, zero_add] at hsum
        exact hc1 ((smul_eq_zero.mp hsum).resolve_right (fun h ↦ hu₂_ne (Subtype.ext h)))
      have heq_dir : facetNormal P F₁ = (-(c 1 / c 0)) • facetNormal P F₂ := by
        have h1 : c 0 • facetNormal P F₁ = (-c 1) • facetNormal P F₂ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hsum
        have h2 := congrArg ((c 0)⁻¹ • ·) h1
        simp only [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h2
        rw [h2]; congr 1; ring
      have hnorm : 1 = |-(c 1 / c 0)| * 1 := by
        have := congrArg norm heq_dir
        rw [norm_smul, Real.norm_eq_abs, show ‖facetNormal P F₁‖ = 1 from hu₁_norm,
          show ‖facetNormal P F₂‖ = 1 from hu₂_norm] at this; exact this
      rw [mul_one, abs_neg] at hnorm
      rcases (abs_eq zero_le_one).mp hnorm.symm with hdiv | hdiv
      · have heq : facetNormal P F₁ = facetNormal P (-F₂) := by
          rw [facetNormal_neg hP hneg hF₂, heq_dir, hdiv, neg_one_smul]
        exact h1_neg2 (facet_eq_of_facetNormal_eq hP.isPolytope hP.nonempty_interior
          hF₁ (isFacet_neg hneg hF₂) heq)
      · have heq : facetNormal P F₁ = facetNormal P F₂ := by
          rw [heq_dir, hdiv, neg_neg, one_smul]
        exact hF₁₂ (facet_eq_of_facetNormal_eq hP.isPolytope hP.nonempty_interior hF₁ hF₂ heq)
  have hspan_top : Submodule.span ℝ (Set.range ![u₁, u₂]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hV2])
  have hF₃_ne_neg2 : F₃ ≠ -F₂ := by
    intro hF₃_eq
    have hbelt_sub : Convex.belt P G ⊆ {F₁, F₂, -F₁, -F₂} := by
      intro F hF
      let uF : (vectorSpan ℝ G)ᗮ := ⟨facetNormal P F, mem_orthogonal_of_mem_belt hP hF⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
        (hspan_top ▸ Submodule.mem_top : uF ∈ _)
      have hcomb : facetNormal P F = c 0 • facetNormal P F₁ + c 1 • facetNormal P F₂ := by
        have := congrArg Subtype.val hc.symm; simpa [Fin.sum_univ_two] using this
      by_cases hc0 : 0 ≤ c 0 <;> by_cases hc1 : 0 ≤ c 1
      · have hGF := subset_facet_of_conic_combination hP hF₁ hF₂ hF.1
          (hG_eq ▸ Set.inter_subset_left) (hG_eq ▸ Set.inter_subset_right) hc0 hc1 hcomb
        rcases hG_uniq F hF.1 hGF with rfl | rfl <;> simp
      · have hcomb' : facetNormal P F =
            c 0 • facetNormal P F₁ + (-c 1) • facetNormal P (-F₂) := by
          rw [facetNormal_neg hP hneg hF₂, smul_neg, neg_smul, neg_neg, hcomb]
        have hG₁_F := subset_facet_of_conic_combination hP hF₁ (isFacet_neg hneg hF₂) hF.1
          hG₁_F₁ (hF₃_eq ▸ hG₁_eq ▸ Set.inter_subset_right) hc0 (by linarith) hcomb'
        rcases hG₁_uniq F hF.1 hG₁_F with rfl | rfl <;> simp [hF₃_eq]
      · have hcomb'' : facetNormal P F =
            (-c 0) • facetNormal P (-F₁) + c 1 • facetNormal P F₂ := by
          rw [facetNormal_neg hP hneg hF₁, smul_neg, neg_smul, neg_neg, hcomb]
        have hG₁_neg2 : G₁ ⊆ -F₂ := hF₃_eq ▸ hG₁_eq ▸ Set.inter_subset_right
        have hnegG₁_sub : -G₁ ⊆ F := subset_facet_of_conic_combination hP
          (isFacet_neg hneg hF₁) hF₂ hF.1 (Set.neg_subset_neg.mpr hG₁_F₁)
          (by simpa using Set.neg_subset_neg.mpr hG₁_neg2) (by linarith) hc1 hcomb''
        rcases hG₁_uniq (-F) (isFacet_neg hneg hF.1)
            (Set.neg_subset_neg.mp (by simpa using hnegG₁_sub)) with h | h
        · have h' : F = -F₁ := by rw [← neg_neg F, h]
          simp [h']
        · have h' : F = F₂ := by rw [← neg_neg F, h, hF₃_eq, neg_neg]
          simp [h']
      · have hcomb' : facetNormal P (-F) =
            (-c 0) • facetNormal P F₁ + (-c 1) • facetNormal P F₂ := by
          rw [facetNormal_neg hP hneg hF.1, hcomb]; simp only [neg_smul, neg_add_rev]; abel
        have hG_negF := subset_facet_of_conic_combination hP hF₁ hF₂ (isFacet_neg hneg hF.1)
          (hG_eq ▸ Set.inter_subset_left) (hG_eq ▸ Set.inter_subset_right)
          (by linarith) (by linarith) hcomb'
        rcases hG_uniq (-F) (isFacet_neg hneg hF.1) hG_negF with h | h
        · have h' : F = -F₁ := by rw [← neg_neg F, h]
          simp [h']
        · have h' : F = -F₂ := by rw [← neg_neg F, h]
          simp [h']
    have hcard_le :=
      Set.ncard_le_ncard hbelt_sub (by simp : ({F₁, F₂, -F₁, -F₂} : Set (Set E)).Finite)
    have h1 := Set.ncard_insert_le F₁ {F₂, -F₁, -F₂}
    have h2 := Set.ncard_insert_le F₂ {-F₁, -F₂}
    have h3 := Set.ncard_insert_le (-F₁) {-F₂}
    have h4 : ({-F₂} : Set (Set E)).ncard = 1 := by simp
    omega
  have hF₃_ne_neg3 : F₃ ≠ -F₃ := facet_ne_neg_self hP hneg hF₃
  have h1_neg3 : F₁ ≠ -F₃ := fun h ↦ hF₃_neg1 (by rw [← neg_neg F₃, ← h])
  have hF₂_ne_neg3 : F₂ ≠ -F₃ := fun h ↦ hF₃_ne_neg2 (by rw [← neg_neg F₃, ← h])
  have hneg1_2 : -F₁ ≠ F₂ := fun h ↦ h1_neg2 (by rw [← h, neg_neg])
  have hneg1_3 : -F₁ ≠ F₃ := fun h ↦ hF₃_neg1 (by rw [h])
  have hneg2_3 : -F₂ ≠ F₃ := fun h ↦ hF₃_ne_neg2 (by rw [h])
  have hneg1_neg2 : -F₁ ≠ -F₂ := fun h ↦ hF₁₂ (neg_inj.mp h)
  have hneg1_neg3 : -F₁ ≠ -F₃ := fun h ↦ hF₃_1 (neg_inj.mp h).symm
  have hneg2_neg3 : -F₂ ≠ -F₃ := fun h ↦ hF₃_2 (neg_inj.mp h).symm
  have hnodup_facets : List.Nodup [F₁, F₂, F₃, -F₁, -F₂, -F₃] := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hF₁₂, hF₃_1.symm, h1_neg1, h1_neg2, h1_neg3⟩,
      ⟨hF₃_2.symm, hneg1_2.symm, h2_neg2, hF₂_ne_neg3⟩,
      ⟨hneg1_3.symm, hneg2_3.symm, hF₃_ne_neg3⟩, ⟨hneg1_neg2, hneg1_neg3⟩, hneg2_neg3⟩
  have hbelt_eq : Convex.belt P G = {F₁, F₂, F₃, -F₁, -F₂, -F₃} := by
    have hsub : {F₁, F₂, F₃, -F₁, -F₂, -F₃} ⊆ Convex.belt P G := by
      have hsp₃ : vectorSpan ℝ G ≤ vectorSpan ℝ F₃ :=
        hG₁_b.vectorSpan_eq ▸ vectorSpan_mono ℝ (hG₁_eq ▸ Set.inter_subset_right)
      rintro F (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hF₁_belt
      · exact hF₂_belt
      · exact hF₃_belt
      · rw [hbw]; exact ⟨isFacet_neg hneg hF₁, by
          rw [vectorSpan_neg_eq]; exact vectorSpan_mono ℝ (hG_eq ▸ Set.inter_subset_left)⟩
      · rw [hbw]; exact ⟨isFacet_neg hneg hF₂, by
          rw [vectorSpan_neg_eq]; exact vectorSpan_mono ℝ (hG_eq ▸ Set.inter_subset_right)⟩
      · rw [hbw]; exact ⟨isFacet_neg hneg hF₃, by rwa [vectorSpan_neg_eq]⟩
    have hcard6 : ({F₁, F₂, F₃, -F₁, -F₂, -F₃} : Set (Set E)).ncard = 6 := by
      rw [Set.ncard_insert_of_notMem (by simp [hF₁₂, hF₃_1.symm, h1_neg1, h1_neg2, h1_neg3]),
        Set.ncard_insert_of_notMem (by simp [hF₃_2.symm, hneg1_2.symm, h2_neg2, hF₂_ne_neg3]),
        Set.ncard_insert_of_notMem (by simp [hneg1_3.symm, hneg2_3.symm, hF₃_ne_neg3]),
        Set.ncard_insert_of_notMem (by simp [hneg1_neg2, hneg1_neg3]),
        Set.ncard_pair hneg2_neg3]
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hbelt6, hcard6])
      (Convex.belt_finite hP.isPolytope)).symm
  have hlt_of_not : ∀ {F : Set E} {x : E}, Convex.IsFacet P F → x ∈ P → x ∉ F →
      ⟪x, facetNormal P F⟫ < facetHeight P F := fun {F} {x} hF hxP hnot ↦
    lt_of_le_of_ne ((mem_polytope_iff_forall_facetNormal hP.isPolytope
      hP.nonempty_interior).mp hxP F hF) fun heq ↦ hnot
      ((mem_facet_iff_inner_eq hP.isPolytope hP.nonempty_interior hF hxP).mpr heq)
  have hneg_step : ∀ {Fa Fb : Set E},
      facetVec Fa +ᵥ (-G) = Fa ∩ Fb →
      (∀ F : Set E, Convex.IsFacet P F → facetVec Fa +ᵥ (-G) ⊆ F → F = Fa ∨ F = Fb) →
      (-facetVec Fa) +ᵥ G = (-Fa) ∩ (-Fb) ∧
      ∀ F : Set E, Convex.IsFacet P F → (-facetVec Fa) +ᵥ G ⊆ F → F = -Fa ∨ F = -Fb := by
    intro Fa Fb hEq hUniq
    refine ⟨by rw [← neg_vadd_neg_set, hEq]; ext x; simp, fun F hF hsub ↦ ?_⟩
    have hsub' : facetVec Fa +ᵥ (-G) ⊆ -F := fun x hx ↦ Set.mem_neg.mpr <| hsub <| by
      rw [← neg_vadd_neg_set, Set.mem_neg, neg_neg]; exact hx
    rcases hUniq (-F) (isFacet_neg hneg hF) hsub' with h | h
    · left; rw [← neg_neg F, h]
    · right; rw [← neg_neg F, h]
  have hstep1 := hneg_step hG₁_eq hG₁_uniq
  have hconic : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      facetNormal P F₁ = α • facetNormal P F₂ + β • facetNormal P F₃ := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (hspan_top ▸ Submodule.mem_top : u₃ ∈ _)
    have hcomb3 : facetNormal P F₃ = c 0 • facetNormal P F₁ + c 1 • facetNormal P F₂ := by
      have := congrArg Subtype.val hc.symm; simpa [Fin.sum_univ_two] using this
    obtain ⟨x₀, hx₀G⟩ := hG.nonempty; obtain ⟨x₁, hx₁G₁⟩ := hG₁_sf.nonempty
    have hx₀_not_F₃ : x₀ ∉ F₃ := disjoint_of_subfacet_not_subset hP hG hG rfl hF₃_belt
      (fun hsub ↦ (hG_uniq F₃ hF₃ hsub).elim (fun h ↦ hF₃_1 h) (fun h ↦ hF₃_2 h)) x₀ hx₀G
    have hx₁_not_F₂ : x₁ ∉ F₂ :=
      disjoint_of_subfacet_not_subset hP hG hG₁_sf hG₁_b.vectorSpan_eq hF₂_belt hG₁_not_F₂ x₁ hx₁G₁
    obtain ⟨_, _, _, hht₁⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hF₁
    obtain ⟨_, _, _, hht₂⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hF₂
    obtain ⟨_, _, _, hht₃⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hF₃
    have hd1 : ⟪x₁ - x₀, facetNormal P F₁⟫ = 0 := by
      rw [inner_sub_left, hht₁ x₁ (hG₁_eq ▸ hx₁G₁).1, hht₁ x₀ (hG_eq ▸ hx₀G).1, sub_self]
    have hd2 : ⟪x₁ - x₀, facetNormal P F₂⟫ < 0 := by
      have hlt := hlt_of_not hF₂ (hG₁_sf.isFace.subset hx₁G₁) hx₁_not_F₂
      rw [inner_sub_left, hht₂ x₀ (hG_eq ▸ hx₀G).2, sub_lt_zero]; exact hlt
    have hd3 : 0 < ⟪x₁ - x₀, facetNormal P F₃⟫ := by
      have hlt := hlt_of_not hF₃ (hG.isFace.subset hx₀G) hx₀_not_F₃
      rw [inner_sub_left, hht₃ x₁ (hG₁_eq ▸ hx₁G₁).2, sub_pos]; exact hlt
    have hb_neg : c 1 < 0 := by
      have : ⟪x₁ - x₀, facetNormal P F₃⟫ = c 1 * ⟪x₁ - x₀, facetNormal P F₂⟫ := by
        rw [hcomb3, inner_add_right, real_inner_smul_right, real_inner_smul_right, hd1, mul_zero,
          zero_add]
      nlinarith
    have ha_pos : 0 < c 0 := by
      by_contra ha_le; push Not at ha_le
      have hcomb_neg : facetNormal P (-F₃) =
          (-c 0) • facetNormal P F₁ + (-c 1) • facetNormal P F₂ := by
        rw [facetNormal_neg hP hneg hF₃, hcomb3]; simp only [neg_smul, neg_add_rev]; abel
      have hG_neg3 := subset_facet_of_conic_combination hP hF₁ hF₂ (isFacet_neg hneg hF₃)
        (hG_eq ▸ Set.inter_subset_left) (hG_eq ▸ Set.inter_subset_right)
        (neg_nonneg.mpr ha_le) (neg_nonneg.mpr hb_neg.le) hcomb_neg
      rcases hG_uniq (-F₃) (isFacet_neg hneg hF₃) hG_neg3 with h | h
      · exact hF₃_neg1 (by rw [← neg_neg F₃, ← h])
      · exact hF₃_ne_neg2 (by rw [← neg_neg F₃, ← h])
    refine ⟨-c 1 / c 0, 1 / c 0, div_pos (neg_pos.mpr hb_neg) ha_pos, div_pos one_pos ha_pos, ?_⟩
    have hc0ne : c 0 ≠ 0 := ha_pos.ne'
    have h1 : c 0 • facetNormal P F₁ = (-c 1) • facetNormal P F₂ + facetNormal P F₃ := by
      rw [hcomb3]; module
    have h2 := congrArg ((c 0)⁻¹ • ·) h1
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hc0ne, one_smul] at h2
    rw [h2]; congr 1 <;> ring_nf
  obtain ⟨α, β, hα, hβ, hcomb1⟩ := hconic
  have hstep2 : (-facetVec F₂) +ᵥ G = (-F₂) ∩ F₃ ∧
      ∀ F : Set E, Convex.IsFacet P F → (-facetVec F₂) +ᵥ G ⊆ F → F = -F₂ ∨ F = F₃ := by
    obtain ⟨_, _, hG₂_F₂, hG₂_not_F₁,
        F₄, hF₄, hF₄_2, hF₄_neg2, hF₄_1, hF₄_belt, hG₂_eq, hG₂_uniq⟩ :=
      step_subfacet_props hP hneg hG hF₂ hF₁ hF₁₂.symm (hG_eq.trans (Set.inter_comm F₁ F₂))
    let G₂ := facetVec F₂ +ᵥ (-G)
    change G₂ ⊆ F₂ at hG₂_F₂; change ¬ G₂ ⊆ F₁ at hG₂_not_F₁
    change G₂ = F₂ ∩ F₄ at hG₂_eq
    change ∀ F : Set E, Convex.IsFacet P F → G₂ ⊆ F → F = F₂ ∨ F = F₄ at hG₂_uniq
    rw [hbelt_eq] at hF₄_belt
    have hF₄_ne_3 : F₄ ≠ F₃ := fun hF₄_eq ↦ hG₂_not_F₁ <|
      subset_facet_of_conic_combination hP hF₂ hF₃ hF₁ hG₂_F₂
        (hF₄_eq ▸ hG₂_eq ▸ Set.inter_subset_right) hα.le hβ.le hcomb1
    have hF₄_ne_neg1 : F₄ ≠ -F₁ := fun hF₄_eq ↦ by
      have hβne : β ≠ 0 := hβ.ne'
      have hcomb_neg3 : facetNormal P (-F₃) =
          (1 / β) • facetNormal P (-F₁) + (α / β) • facetNormal P F₂ := by
        rw [facetNormal_neg hP hneg hF₃, facetNormal_neg hP hneg hF₁, hcomb1, smul_neg, smul_add,
          smul_smul, smul_smul, show 1 / β * α = α / β by ring,
          show 1 / β * β = 1 by field_simp, one_smul]; abel
      have hG₂_neg3 := subset_facet_of_conic_combination hP
        (isFacet_neg hneg hF₁) hF₂ (isFacet_neg hneg hF₃)
        (hF₄_eq ▸ hG₂_eq ▸ Set.inter_subset_right) hG₂_F₂
        (div_pos one_pos hβ).le (div_pos hα hβ).le hcomb_neg3
      rcases hG₂_uniq (-F₃) (isFacet_neg hneg hF₃) hG₂_neg3 with h | h
      · exact hF₂_ne_neg3 h.symm
      · rw [hF₄_eq] at h; exact hneg1_neg3 h.symm
    have hF₄_eq : F₄ = -F₃ := by
      rcases hF₄_belt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hF₄_1 rfl).elim
      · exact (hF₄_2 rfl).elim
      · exact (hF₄_ne_3 rfl).elim
      · exact (hF₄_ne_neg1 rfl).elim
      · exact (hF₄_neg2 rfl).elim
      · rfl
    rw [hF₄_eq] at hG₂_eq hG₂_uniq
    simpa [neg_neg] using hneg_step hG₂_eq hG₂_uniq
  have hvec_rel : facetVec F₁ = facetVec F₂ + facetVec F₃ := by
    let π := Convex.subfacetProj G; let Q := π '' P; let e₃ := π '' F₃
    obtain ⟨hQ, hQint⟩ := Convex.isPolytope_image_subfacetProj G hP.isPolytope hP.nonempty_interior
    have hbij := (Convex.belt_eq_and_bijOn_facets_proj hP.isPolytope hP.nonempty_interior
      (fun _ hF ↦ hP.facet_isCentrallySymmetric hF) hG).2
    have he₃_fac : Convex.IsFacet Q e₃ := hbij.mapsTo hF₃_belt
    have hV_Q : vectorSpan ℝ Q = ⊤ := by
      obtain ⟨p, hp⟩ := hQint
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
      rw [eq_top_iff]; intro v _; let t : ℝ := r / (2 * (‖v‖ + 1))
      have ht : 0 < t := div_pos hr (by positivity)
      have hmem : p + t • v ∈ Q := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.le]
        have hnv : 0 ≤ ‖(v : E)‖ := norm_nonneg _
        dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [hr, hnv]
      have hsub : t • v ∈ vectorSpan ℝ Q := by
        simpa [vsub_eq_sub,
          add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem (interior_subset hp)
      simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ Q).smul_mem t⁻¹ hsub
    have hdim_e₃ : Module.finrank ℝ (vectorSpan ℝ e₃) = 1 := by
      have hdimQ : Module.finrank ℝ (vectorSpan ℝ Q) = 2 := by rw [hV_Q, finrank_top, hV2]
      have hf := he₃_fac.finrank_vectorSpan; omega
    let G₂ := (-facetVec F₂) +ᵥ G
    have hG₂'_b : Convex.BeltSubfacet P G (facetVec F₂ +ᵥ (-G)) := by
      have hb := Convex.BeltSubfacet.step .base hF₂ (hP.facet_isCentrallySymmetric hF₂)
        (hG_eq ▸ Set.inter_subset_right)
      rwa [show (2 • Convex.symmetryCenter F₂) = facetVec F₂ by
        rw [facetVec, two_smul ℝ, two_smul]] at hb
    have hG₂_sf : Convex.IsSubfacet P G₂ := by
      have h1 := (Convex.isSubfacet_neg P (facetVec F₂ +ᵥ (-G))).mpr
        (hG₂'_b.isSubfacet hP.isPolytope hG)
      rwa [hneg, neg_vadd_neg_set] at h1
    have hG₂_span : vectorSpan ℝ G₂ = vectorSpan ℝ G := vectorSpan_vadd_eq (-facetVec F₂) G
    have hG₂_eq' : G₂ = (-F₂) ∩ F₃ := hstep2.1
    have hG₂_F₃ : G₂ ⊆ F₃ := hG₂_eq' ▸ Set.inter_subset_right
    have hG₂_not_F₁ : ¬ G₂ ⊆ F₁ := fun hsub ↦
      (hstep2.2 F₁ hF₁ hsub).elim (fun h ↦ h1_neg2 h) (fun h ↦ hF₃_1 h.symm)
    have hG₁_not_negF₂ : ¬ G₁ ⊆ -F₂ := fun hsub ↦
      (hG₁_uniq (-F₂) (isFacet_neg hneg hF₂) hsub).elim (fun h ↦ h1_neg2 h.symm)
        (fun h ↦ hF₃_ne_neg2 h.symm)
    obtain ⟨x₁, hx₁G₁⟩ := hG₁_sf.nonempty; obtain ⟨x₂, hx₂G₂⟩ := hG₂_sf.nonempty
    let w₁ := π x₁; let w₂ := π x₂
    have hG₁_img : π '' G₁ = {w₁} :=
      Convex.image_subfacetProj_eq_singleton_of_vectorSpan_le G hG₁_b.vectorSpan_eq.le hx₁G₁
    have hG₂_img : π '' G₂ = {w₂} :=
      Convex.image_subfacetProj_eq_singleton_of_vectorSpan_le G hG₂_span.le hx₂G₂
    have hw₁_e₃ : w₁ ∈ e₃ := ⟨x₁, (hG₁_eq ▸ hx₁G₁).2, rfl⟩
    have hw₂_e₃ : w₂ ∈ e₃ := ⟨x₂, hG₂_F₃ hx₂G₂, rfl⟩
    have hw₁₂ : w₁ ≠ w₂ := fun heq ↦ hG₁_not_negF₂ fun y hy ↦ by
      have hG₁_eq_G₂ : G₁ = G₂ := by
        rw [subfacet_eq_preimage_singleton hP hG hG₁_sf hG₁_b.vectorSpan_eq hG₁_img, heq,
          ← subfacet_eq_preimage_singleton hP hG hG₂_sf hG₂_span hG₂_img]
      exact (hG₂_eq' ▸ (hG₁_eq_G₂ ▸ hy : y ∈ G₂)).1
    have hx₁_not_negF₂ : x₁ ∉ -F₂ :=
      disjoint_of_subfacet_not_subset hP hG hG₁_sf hG₁_b.vectorSpan_eq
        (by rw [hbw]; exact ⟨isFacet_neg hneg hF₂, by
          rw [vectorSpan_neg_eq]; exact vectorSpan_mono ℝ (hG_eq ▸ Set.inter_subset_right)⟩)
        hG₁_not_negF₂ x₁ hx₁G₁
    have hx₂_not_F₁ : x₂ ∉ F₁ :=
      disjoint_of_subfacet_not_subset hP hG hG₂_sf hG₂_span hF₁_belt hG₂_not_F₁ x₂ hx₂G₂
    have he₃_seg : e₃ = segment ℝ w₁ w₂ := by
      refine Subset.antisymm ?_ ((he₃_fac.isFace.convex hQ.convex).segment_subset hw₁_e₃ hw₂_e₃)
      rintro w ⟨x, hxF₃, rfl⟩
      have hspan_e₃ : Submodule.span ℝ {w₂ - w₁} = vectorSpan ℝ e₃ :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
            (vsub_mem_vectorSpan ℝ hw₂_e₃ hw₁_e₃)))
          (by rw [finrank_span_singleton (sub_ne_zero.mpr hw₁₂.symm), hdim_e₃])
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
        (hspan_e₃ ▸ vsub_mem_vectorSpan ℝ (⟨x, hxF₃, rfl⟩ : π x ∈ e₃) hw₁_e₃)
      rw [vsub_eq_sub] at ht
      have hxP : x ∈ P := hF₃.isFace.subset hxF₃
      obtain ⟨_, _, _, hht₁⟩ := facetNormal_spec hP.isPolytope hP.nonempty_interior hF₁
      obtain ⟨_, _, _, hht_neg2⟩ :=
        facetNormal_spec hP.isPolytope hP.nonempty_interior (isFacet_neg hneg hF₂)
      have hx₂_neg2 : x₂ ∈ -F₂ := (hG₂_eq' ▸ hx₂G₂).1
      have hle_u₁ : ⟪π x - w₁, u₁⟫ ≤ 0 := by
        rw [inner_sub_left, Convex.inner_subfacetProj_left, Convex.inner_subfacetProj_left]
        change ⟪x, facetNormal P F₁⟫ - ⟪x₁, facetNormal P F₁⟫ ≤ 0
        rw [hht₁ x₁ (hG₁_eq ▸ hx₁G₁).1, sub_nonpos]
        exact (mem_polytope_iff_forall_facetNormal hP.isPolytope hP.nonempty_interior).mp hxP F₁ hF₁
      have hlt_u₁ : ⟪w₂ - w₁, u₁⟫ < 0 := by
        rw [inner_sub_left, Convex.inner_subfacetProj_left, Convex.inner_subfacetProj_left]
        change ⟪x₂, facetNormal P F₁⟫ - ⟪x₁, facetNormal P F₁⟫ < 0
        rw [hht₁ x₁ (hG₁_eq ▸ hx₁G₁).1, sub_lt_zero]
        exact hlt_of_not hF₁ (hG₂_sf.isFace.subset hx₂G₂) hx₂_not_F₁
      have ht0 : 0 ≤ t := by
        have : t * ⟪w₂ - w₁, u₁⟫ ≤ 0 := by
          have := congrArg (⟪·, u₁⟫) ht; rw [real_inner_smul_left] at this; linarith
        nlinarith
      have hle_u₂ : ⟪π x - w₂, -u₂⟫ ≤ 0 := by
        rw [inner_sub_left, inner_neg_right, inner_neg_right,
          Convex.inner_subfacetProj_left, Convex.inner_subfacetProj_left]
        change -(⟪x, facetNormal P F₂⟫) - -(⟪x₂, facetNormal P F₂⟫) ≤ 0
        have h1 := (mem_polytope_iff_forall_facetNormal hP.isPolytope hP.nonempty_interior).mp
          hxP (-F₂) (isFacet_neg hneg hF₂)
        have h2 := hht_neg2 x₂ hx₂_neg2
        rw [facetNormal_neg hP hneg hF₂, inner_neg_right] at h1 h2; linarith
      have hlt_u₂ : 0 < ⟪w₂ - w₁, -u₂⟫ := by
        rw [inner_sub_left, inner_neg_right, inner_neg_right,
          Convex.inner_subfacetProj_left, Convex.inner_subfacetProj_left]
        change 0 < -(⟪x₂, facetNormal P F₂⟫) - -(⟪x₁, facetNormal P F₂⟫)
        have h1 := hlt_of_not (isFacet_neg hneg hF₂) (hG₁_sf.isFace.subset hx₁G₁) hx₁_not_negF₂
        have h2 := hht_neg2 x₂ hx₂_neg2
        rw [facetNormal_neg hP hneg hF₂, inner_neg_right] at h1 h2; linarith
      have ht1 : t ≤ 1 := by
        have hw_sub : π x - w₂ = (t - 1) • (w₂ - w₁) := by
          rw [← sub_add_cancel (π x) w₁, ← ht]; module
        have : (t - 1) * ⟪w₂ - w₁, -u₂⟫ ≤ 0 := by
          have := congrArg (⟪·, -u₂⟫) hw_sub; rw [real_inner_smul_left] at this; linarith
        nlinarith
      refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, ?_⟩
      calc (1 - t) • w₁ + t • w₂ = w₁ + t • (w₂ - w₁) := by module
        _ = π x := by rw [ht]; abel
    let c₃ := π (Convex.symmetryCenter F₃)
    have href_e₃ : ∀ w ∈ e₃, 2 • c₃ - w ∈ e₃ := fun w ⟨x, hxF₃, hxw⟩ ↦
      ⟨2 • Convex.symmetryCenter F₃ - x,
        Convex.two_smul_symmetryCenter_sub_mem (hP.facet_isCentrallySymmetric hF₃) hxF₃,
        by rw [← hxw, map_sub, map_nsmul]⟩
    have hc₃_mem : c₃ ∈ segment ℝ w₁ w₂ := by
      have hmid := (he₃_fac.isFace.convex hQ.convex).midpoint_mem hw₁_e₃ (href_e₃ w₁ hw₁_e₃)
      rw [← he₃_seg]; convert hmid using 1
      rw [midpoint_eq_smul_add, two_smul, add_sub_cancel, ← two_smul ℝ, smul_smul]; norm_num
    obtain ⟨a₃, b₃, _, _, hab₃, hc₃_eq⟩ := hc₃_mem
    have ha₃' : a₃ = 1 - b₃ := by linarith
    have href_w₁ : 2 • c₃ - w₁ = (1 - 2 * b₃) • w₁ + (2 * b₃) • w₂ := by
      rw [← hc₃_eq, ha₃', two_smul]; module
    have href_w₂ : 2 • c₃ - w₂ = (1 - (2 * b₃ - 1)) • w₁ + (2 * b₃ - 1) • w₂ := by
      rw [← hc₃_eq, ha₃', two_smul]; module
    have hseg_coeff : ∀ {s : ℝ}, (1 - s) • w₁ + s • w₂ ∈ segment ℝ w₁ w₂ → 0 ≤ s ∧ s ≤ 1 := by
      rintro s ⟨p, q, _, hq, hpq, hcomb⟩
      rw [show p = 1 - q by linarith] at hcomb
      have hdiff : (s - q) • (w₂ - w₁) = 0 := by
        have : (1 - s) • w₁ + s • w₂ - ((1 - q) • w₁ + q • w₂) = (s - q) • (w₂ - w₁) := by module
        rw [hcomb, sub_self] at this; exact this.symm
      rcases smul_eq_zero.mp hdiff with hsq | hw0
      · rw [sub_eq_zero.mp hsq]; exact ⟨hq, by linarith⟩
      · exact (hw₁₂ (sub_eq_zero.mp hw0).symm).elim
    have h2b_le := (hseg_coeff (href_w₁ ▸ he₃_seg ▸ href_e₃ w₁ hw₁_e₃)).2
    have h2b_ge := (hseg_coeff (href_w₂ ▸ he₃_seg ▸ href_e₃ w₂ hw₂_e₃)).1
    have hw_refl : 2 • c₃ - w₁ = w₂ := by rw [href_w₁, show b₃ = 1 / 2 by linarith]; simp
    let G₃ := facetVec F₃ +ᵥ (-G₁)
    have hG₃_b : Convex.BeltSubfacet P G G₃ := by
      have hb := Convex.BeltSubfacet.step hG₁_b hF₃ (hP.facet_isCentrallySymmetric hF₃)
        (hG₁_eq ▸ Set.inter_subset_right)
      rwa [show (2 • Convex.symmetryCenter F₃) = facetVec F₃ by
        rw [facetVec, two_smul ℝ, two_smul]] at hb
    have hG₃_sf : Convex.IsSubfacet P G₃ := hG₃_b.isSubfacet hP.isPolytope hG
    have hG₃_img : π '' G₃ = {w₂} := by
      have hx_mem : facetVec F₃ - x₁ ∈ G₃ := ⟨-x₁, Set.neg_mem_neg.mpr hx₁G₁, by
        dsimp only; rw [vadd_eq_add, sub_eq_add_neg]⟩
      have himg := Convex.image_subfacetProj_eq_singleton_of_vectorSpan_le G
        hG₃_b.vectorSpan_eq.le hx_mem
      have hpt : π (facetVec F₃ - x₁) = w₂ := by
        rw [map_sub, show facetVec F₃ = 2 • Convex.symmetryCenter F₃ by
          rw [facetVec, two_smul ℝ, two_smul], map_nsmul]; exact hw_refl
      rwa [hpt] at himg
    have hG₃_eq_G₂ : G₃ = G₂ := by
      rw [subfacet_eq_preimage_singleton hP hG hG₃_sf hG₃_b.vectorSpan_eq hG₃_img,
        ← subfacet_eq_preimage_singleton hP hG hG₂_sf hG₂_span hG₂_img]
    have hG₃_vadd : G₃ = (facetVec F₃ - facetVec F₁) +ᵥ G := by
      change facetVec F₃ +ᵥ (-(facetVec F₁ +ᵥ (-G))) = (facetVec F₃ - facetVec F₁) +ᵥ G
      rw [neg_vadd_neg_set, vadd_vadd, sub_eq_add_neg]
    have hvec_sub : facetVec F₃ - facetVec F₁ = -facetVec F₂ :=
      vadd_set_injective_of_nonempty_isBounded hG.nonempty
        (hP.isPolytope.isCompact.isBounded.subset hG.isFace.subset) (hG₃_vadd ▸ hG₃_eq_G₂)
    calc facetVec F₁ = facetVec F₃ - (facetVec F₃ - facetVec F₁) := by abel
      _ = facetVec F₃ - (-facetVec F₂) := by rw [hvec_sub]
      _ = facetVec F₂ + facetVec F₃ := by abel
  have hnodup_vecs : List.Nodup [0, facetVec F₁, facetVec F₂] := by
    have hv1 := facetVec_ne_zero hP hneg hF₁
    have hv2 := facetVec_ne_zero hP hneg hF₂
    have hv12 : facetVec F₁ ≠ facetVec F₂ := fun h ↦ hF₁₂ (facetVec_inj hP hneg hF₁ hF₂ h)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hv1.symm, hv2.symm⟩, hv12⟩
  exact ⟨F₃, hF₃, hnodup_facets, hstep1, hstep2, hvec_rel, ⟨α, β, hα, hβ, hcomb1⟩, hnodup_vecs⟩

end BeltStructure

section ConeCovers

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **4-belt cone cover**: for any vectors `u₁, u₂, w`, at least one of the four cones
`{⟪w, ±u₁⟫ ≤ 0 ∧ ⟪w, ±u₂⟫ ≤ 0}` contains `w`. -/
theorem fourBelt_cone_cover (u₁ u₂ w : E) :
    (⟪w, u₁⟫ ≤ 0 ∧ ⟪w, u₂⟫ ≤ 0) ∨
      (⟪w, -u₁⟫ ≤ 0 ∧ ⟪w, u₂⟫ ≤ 0) ∨
      (⟪w, -u₁⟫ ≤ 0 ∧ ⟪w, -u₂⟫ ≤ 0) ∨
      (⟪w, u₁⟫ ≤ 0 ∧ ⟪w, -u₂⟫ ≤ 0) := by
  rw [inner_neg_right, inner_neg_right]
  by_cases h1 : ⟪w, u₁⟫ ≤ 0 <;> by_cases h2 : ⟪w, u₂⟫ ≤ 0
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h1, by linarith⟩))
  · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))

/-- **6-belt cone cover**: if `0 < α`, `0 < β`, and `u₁ = α • u₂ + β • u₃`, then for every
`w : E`, at least one of the three dual cones `{⟪w, u₁⟫ ≤ 0 ∧ ⟪w, u₂⟫ ≤ 0}`,
`{⟪w, -u₁⟫ ≤ 0 ∧ ⟪w, -u₃⟫ ≤ 0}`, or `{⟪w, -u₂⟫ ≤ 0 ∧ ⟪w, u₃⟫ ≤ 0}` contains `w`. -/
theorem sixBelt_cone_cover {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {u₁ u₂ u₃ : E}
    (hu : u₁ = α • u₂ + β • u₃) (w : E) :
    (⟪w, u₁⟫ ≤ 0 ∧ ⟪w, u₂⟫ ≤ 0) ∨
      (⟪w, -u₁⟫ ≤ 0 ∧ ⟪w, -u₃⟫ ≤ 0) ∨
      (⟪w, -u₂⟫ ≤ 0 ∧ ⟪w, u₃⟫ ≤ 0) := by
  have hinner : ⟪w, u₁⟫ = α * ⟪w, u₂⟫ + β * ⟪w, u₃⟫ := by
    rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [inner_neg_right, inner_neg_right, inner_neg_right]
  by_cases h2 : ⟪w, u₂⟫ ≤ 0
  · by_cases h1 : ⟪w, u₁⟫ ≤ 0
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨by linarith, by nlinarith⟩)
  · by_cases h3 : ⟪w, u₃⟫ ≤ 0
    · exact Or.inr (Or.inr ⟨by linarith, h3⟩)
    · exact Or.inr (Or.inl ⟨by nlinarith, by linarith⟩)

end ConeCovers

/-! ### 4. Sanity Witnesses -/

example : ∀ (u₁ u₂ w : EuclideanSpace ℝ (Fin 2)),
    (⟪w, u₁⟫ ≤ 0 ∧ ⟪w, u₂⟫ ≤ 0) ∨
      (⟪w, -u₁⟫ ≤ 0 ∧ ⟪w, u₂⟫ ≤ 0) ∨
      (⟪w, -u₁⟫ ≤ 0 ∧ ⟪w, -u₂⟫ ≤ 0) ∨
      (⟪w, u₁⟫ ≤ 0 ∧ ⟪w, -u₂⟫ ≤ 0) :=
  fourBelt_cone_cover

example :
    (⟪(0 : EuclideanSpace ℝ (Fin 2)),
        EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1⟫ ≤ 0 ∧
      ⟪(0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 0 1⟫ ≤ 0) ∨
      (⟪(0 : EuclideanSpace ℝ (Fin 2)),
          -(EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)⟫ ≤ 0 ∧
        ⟪(0 : EuclideanSpace ℝ (Fin 2)), -EuclideanSpace.single 1 1⟫ ≤ 0) ∨
      (⟪(0 : EuclideanSpace ℝ (Fin 2)), -EuclideanSpace.single 0 1⟫ ≤ 0 ∧
        ⟪(0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 1 1⟫ ≤ 0) :=
  sixBelt_cone_cover (α := 1) (β := 1) zero_lt_one zero_lt_one (by simp) 0

end PaperLib.Geometry.Convex.Parallelohedron
