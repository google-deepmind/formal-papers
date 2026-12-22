module

public import PaperLib.Combinatorics.SimplePolytope.NormalFan
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Basic

import PaperLib.Combinatorics.SimplePolytope.DelzantChop
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Boundary Simplicial Complexes of Polytopes, Polytopal Spheres, and the Ewald–Shephard Theorem

This module develops the boundary abstract simplicial complex of a full-dimensional convex polytope,
characterizes its faces, facets, and purity when the polytope is simplicial, defines polytopal
$k$-spheres (`AbstractSimplicialComplex.IsPolytopalSphere`), establishes their polar-duality bridge
to compact simple facet $H$-polytopes (`GeomHPolytope.IsCompactSimpleHPolytope`), and proves the
Ewald–Shephard theorem (1974) that stellar subdivision at any face of cardinality at least $2$
preserves polytopal spheres.

## Main declarations

- `Convex.boundaryComplex`, `Convex.boundaryComplex_def`, `Convex.mem_boundaryComplex_iff`,
  `Convex.mem_boundaryComplex_iff_exists_isFacet`, `Convex.maximal_mem_boundaryComplex_iff`:
  boundary abstract simplicial complex of a full-dimensional convex polytope with indexed extreme
  points, together with its facet and maximal-face characterizations.
- `Convex.IsSimplicialPolytope.exists_affineSimplex_of_isFacet`,
  `Convex.IsSimplicialPolytope.isFace_convexHull_of_subset_extremePoints_of_isFacet`,
  `Convex.IsSimplicialPolytope.mem_boundaryComplex_iff_isFace_convexHull`,
  `Convex.IsSimplicialPolytope.isPure_boundaryComplex`,
  `Convex.IsSimplicialPolytope.card_eq_finrank_of_maximal_mem_boundaryComplex`:
  simplex structure of facets, convex-hull face bijection, purity of degree `finrank ℝ E - 1`, and
  top-face cardinality for simplicial polytopes.
- `AbstractSimplicialComplex.mapEquiv`, `AbstractSimplicialComplex.mem_mapEquiv_iff`,
  `AbstractSimplicialComplex.IsPolytopalSphere`,
  `AbstractSimplicialComplex.IsPolytopalSphere.isPure`,
  `AbstractSimplicialComplex.IsPolytopalSphere.dimension_eq`,
  `AbstractSimplicialComplex.IsPolytopalSphere.finite`,
  `AbstractSimplicialComplex.isPolytopalSphere_mapEquiv_iff`:
  relabeling equivalences and basic invariants of polytopal $k$-spheres.
- `GeomHPolytope.IsCompactSimpleHPolytope.isSimplePolytope_euclideanCarrier`,
  `GeomHPolytope.IsCompactSimpleHPolytope.zero_mem_interior_euclideanCarrier`,
  `AbstractSimplicialComplex.isPolytopalSphere_iff_exists_isCompactSimpleHPolytope`:
  polar bridge between polytopal $k$-spheres and compact simple $H$-polytopes in $\mathbb{R}^{k+1}$
  containing the origin in their strict interior.
- `AbstractSimplicialComplex.stellarSubdivisionOption`,
  `AbstractSimplicialComplex.IsPolytopalSphere.stellarSubdivisionOption`:
  fresh-vertex stellar subdivision on `Option ι` and the Ewald–Shephard theorem.
- `Convex.fullSimplexBoundaryComplex`, `Convex.isPolytopalSphere_fullSimplexBoundaryComplex`,
  `AbstractSimplicialComplex.not_isPolytopalSphere_bot`:
  benchmark witness realizing the boundary of `TauCeti.fullSimplex (k + 1)` as a polytopal
  $k$-sphere and a non-polytopal sharpness witness.

## References

* Suyoung Choi, Hyeontae Jang, *A Finite-Geometric Obstruction and a Polytopal Separation of
  Buchstaber Invariants*, arXiv:2610.07631 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

open _root_.PaperLib.Convex

/-! ### 1. Boundary abstract simplicial complex of a full-dimensional polytope -/

section BoundaryComplex

section Normed

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma finrank_vectorSpan_eq_finrank_of_interior_nonempty {K : Set E}
    (hK : (interior K).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ E := by
  rw [← direction_affineSpan, eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top hK).symm.le.trans
    (affineSpan_mono ℝ interior_subset)), AffineSubspace.direction_top, finrank_top]

private lemma exists_finset_image_eq_extremePoints_of_isFace {P F : Set E} {p : ι → E}
    (hP : IsPolytope P) (hF : IsFace P F) (hFne : F.Nonempty) (hp_inj : Function.Injective p)
    (hp_range : Set.range p = P.extremePoints ℝ) :
    ∃ σ : Finset ι, σ.Nonempty ∧ p '' (σ : Set ι) = F.extremePoints ℝ := by
  classical
  have hF_poly : IsPolytope F := hP.of_isFace hF
  have hF_fin : (F.extremePoints ℝ).Finite := hF_poly.extremePoints_finite
  have hF_ext_ne : (F.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hFne.ne_empty (by rw [hF_poly.convexHull_extremePoints, hemp, convexHull_empty])
  have hpre_fin : (p ⁻¹' F.extremePoints ℝ).Finite := hF_fin.preimage hp_inj.injOn
  refine ⟨hpre_fin.toFinset, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hF_ext_ne
    have hxP : x ∈ Set.range p := by
      rw [hp_range]; exact (hF.extremePoints_eq ▸ hx).1
    obtain ⟨i, rfl⟩ := hxP
    exact ⟨i, hpre_fin.mem_toFinset.mpr hx⟩
  · rw [hpre_fin.coe_toFinset]
    refine Set.image_preimage_eq_iff.mpr ?_
    rw [hp_range, hF.extremePoints_eq]
    exact Set.inter_subset_left

private lemma ncard_extremePoints_ge_finrank_add_one {P : Set E} (hP : IsPolytope P)
    (hint : (interior P).Nonempty) :
    Module.finrank ℝ E + 1 ≤ (P.extremePoints ℝ).ncard := by
  classical
  have hfin := hP.extremePoints_finite
  have hPne : P.Nonempty := hint.mono interior_subset
  have hne : (P.extremePoints ℝ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hPne.ne_empty (by rw [hP.convexHull_extremePoints, h, convexHull_empty])
  have hfin_ne : hfin.toFinset.Nonempty := by rwa [← Finset.coe_nonempty, hfin.coe_toFinset]
  have hspan_ext : vectorSpan ℝ (P.extremePoints ℝ) = vectorSpan ℝ P := by
    nth_rw 2 [hP.convexHull_extremePoints]
    rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]
  have hle := finrank_vectorSpan_image_finset_le ℝ (id : E → E) hfin.toFinset
    (Nat.sub_add_cancel hfin_ne.card_pos).symm
  rw [Finset.coe_image, Set.image_id, hfin.coe_toFinset, hspan_ext,
    finrank_vectorSpan_eq_finrank_of_interior_nonempty hint] at hle
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact Nat.le_of_pred_lt (Nat.lt_of_le_of_lt hle (Nat.pred_lt hfin_ne.card_pos.ne'))

/-- Every facet `G` of a full-dimensional simplicial polytope `P` is the closed simplex of an
`Affine.Simplex` of dimension `Module.finrank ℝ E - 1`. -/
theorem IsSimplicialPolytope.exists_affineSimplex_of_isFacet {P G : Set E}
    (hPs : IsSimplicialPolytope P) (hint : (interior P).Nonempty) (hG : IsFacet P G) :
    ∃ s : Affine.Simplex ℝ E (Module.finrank ℝ E - 1), G = s.closedSimplex := by
  obtain ⟨s, hs⟩ := (isSimplicialPolytope_iff.mp hPs).2 G hG
  have hdimP := finrank_vectorSpan_eq_finrank_of_interior_nonempty hint
  have hdimG : Module.finrank ℝ (vectorSpan ℝ G) = Module.finrank ℝ E - 1 := by
    have h := hG.finrank_vectorSpan; omega
  rw [← hdimG]
  exact ⟨s, hs⟩

variable [FiniteDimensional ℝ E]

private lemma eq_of_isFacet_subset_isFacet {P F₁ F₂ : Set E} (hP : IsPolytope P)
    (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂) (hsub : F₁ ⊆ F₂) : F₁ = F₂ := by
  by_contra hne
  have hdisj : Disjoint (intrinsicInterior ℝ F₁) (intrinsicInterior ℝ F₂) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    have hexp : IsExposed ℝ F₂ F₁ := by
      simpa [Set.inter_eq_left.mpr hsub] using hF₁.isFace.inter_of_subset hF₂.isFace.subset
    exact hne (hexp.eq_of_mem_intrinsicInterior (intrinsicInterior_subset hx1) hx2)
  have hlt := TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior
    (hF₁.isFace.convex hP.convex) hF₁.nonempty hsub hdisj
  have h1 := hF₁.finrank_vectorSpan
  have h2 := hF₂.finrank_vectorSpan
  omega

variable [Nontrivial E]

/-- The **boundary abstract simplicial complex** of a full-dimensional convex polytope `P` in a
nontrivial finite-dimensional real normed space, indexed along an injective parameterization
`p : ι → E` of `P.extremePoints ℝ`. Its faces are the nonempty finite vertex index sets `σ` whose
images `p '' σ` lie in some proper face `F ≠ P` of `P`. -/
def boundaryComplex (P : Set E) (p : ι → E) (hP : IsPolytope P) (hint : (interior P).Nonempty)
    (hp_inj : Function.Injective p) (hp_range : Set.range p = P.extremePoints ℝ) :
    AbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ ∃ F : Set E, IsFace P F ∧ F ≠ P ∧ p '' (σ : Set ι) ⊆ F}
  isRelLowerSet_faces := by
    rintro σ ⟨hσne, F, hF, hFP, hsub⟩
    exact ⟨hσne, fun {τ} hτσ hτne ↦
      ⟨hτne, F, hF, hFP, (Set.image_mono (Finset.coe_subset.mpr hτσ)).trans hsub⟩⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, {p v}, ?_, ?_, by simp⟩
    · have hpv : p v ∈ P.extremePoints ℝ := hp_range ▸ Set.mem_range_self v
      exact (hP.isFace_iff_isExtreme (convex_singleton (p v))).mpr (isExtreme_singleton.mpr hpv)
    · have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
      have hcard := ncard_extremePoints_ge_finrank_add_one hP hint
      have hgt : 1 < (Set.range p).ncard := by rw [hp_range]; omega
      obtain ⟨x, hx, hxv⟩ := Set.exists_ne_of_one_lt_ncard hgt (p v)
      obtain ⟨w, rfl⟩ := hx
      have hwv : w ≠ v := fun h ↦ hxv (congrArg p h)
      have hpw_ne : p w ≠ p v := fun h ↦ hwv (hp_inj h)
      have hpw_P : p w ∈ P := extremePoints_subset (hp_range ▸ Set.mem_range_self w)
      intro heq
      exact hpw_ne (Set.mem_singleton_iff.mp (heq ▸ hpw_P))

/-- Unfolding identity for the face set of `Convex.boundaryComplex`. -/
theorem boundaryComplex_def (P : Set E) (p : ι → E) (hP : IsPolytope P)
    (hint : (interior P).Nonempty) (hp_inj : Function.Injective p)
    (hp_range : Set.range p = P.extremePoints ℝ) :
    (boundaryComplex P p hP hint hp_inj hp_range).faces =
      {σ : Finset ι | σ.Nonempty ∧ ∃ F : Set E, IsFace P F ∧ F ≠ P ∧ p '' (σ : Set ι) ⊆ F} :=
  rfl

@[simp, grind =]
theorem mem_boundaryComplex_iff {P : Set E} {p : ι → E} {hP : IsPolytope P}
    {hint : (interior P).Nonempty} {hp_inj : Function.Injective p}
    {hp_range : Set.range p = P.extremePoints ℝ} {σ : Finset ι} :
    σ ∈ boundaryComplex P p hP hint hp_inj hp_range ↔
      σ.Nonempty ∧ ∃ F : Set E, IsFace P F ∧ F ≠ P ∧ p '' (σ : Set ι) ⊆ F :=
  Iff.rfl

/-- Every face of `boundaryComplex` is equivalently a nonempty vertex subset contained in some
facet of `P`. -/
theorem mem_boundaryComplex_iff_exists_isFacet {P : Set E} {p : ι → E} {hP : IsPolytope P}
    {hint : (interior P).Nonempty} {hp_inj : Function.Injective p}
    {hp_range : Set.range p = P.extremePoints ℝ} {σ : Finset ι} :
    σ ∈ boundaryComplex P p hP hint hp_inj hp_range ↔
      σ.Nonempty ∧ ∃ G : Set E, IsFacet P G ∧ p '' (σ : Set ι) ⊆ G := by
  rw [mem_boundaryComplex_iff]
  refine and_congr_right fun hσ ↦ ⟨?_, fun ⟨G, hG, hsub⟩ ↦ ⟨G, hG.isFace, hG.ne, hsub⟩⟩
  rintro ⟨F, hF, hFP, hsub⟩
  have hFne : F.Nonempty := ((Finset.coe_nonempty.mpr hσ).image p).mono hsub
  obtain ⟨G, hG, hFG⟩ := exists_isFacet_superset hP hF hFne hFP
  exact ⟨G, hG, hsub.trans hFG⟩

/-- The maximal faces (facets) of `boundaryComplex` correspond to the extreme-point sets of facets
of `P`. -/
theorem maximal_mem_boundaryComplex_iff {P : Set E} {p : ι → E} {hP : IsPolytope P}
    {hint : (interior P).Nonempty} {hp_inj : Function.Injective p}
    {hp_range : Set.range p = P.extremePoints ℝ} {σ : Finset ι} :
    Maximal (· ∈ boundaryComplex P p hP hint hp_inj hp_range) σ ↔
      ∃ G : Set E, IsFacet P G ∧ p '' (σ : Set ι) = G.extremePoints ℝ := by
  constructor
  · intro hmax
    obtain ⟨hσne, G, hG, hsub⟩ := mem_boundaryComplex_iff_exists_isFacet.mp hmax.prop
    obtain ⟨τ, hτne, hτ_eq⟩ := exists_finset_image_eq_extremePoints_of_isFace hP hG.isFace
      hG.nonempty hp_inj hp_range
    have hτ_mem : τ ∈ boundaryComplex P p hP hint hp_inj hp_range :=
      mem_boundaryComplex_iff_exists_isFacet.mpr ⟨hτne, G, hG, hτ_eq ▸ extremePoints_subset⟩
    have hστ : σ ⊆ τ := by
      intro i hi
      have hpi : p i ∈ G.extremePoints ℝ := by
        rw [hG.isFace.extremePoints_eq]
        exact ⟨hp_range ▸ Set.mem_range_self i, hsub ⟨i, hi, rfl⟩⟩
      rw [← hτ_eq] at hpi
      obtain ⟨j, hj, hpij⟩ := hpi
      exact hp_inj hpij ▸ hj
    have heq : τ = σ := le_antisymm (hmax.le_of_ge hτ_mem hστ) hστ
    exact ⟨G, hG, heq ▸ hτ_eq⟩
  · rintro ⟨G, hG, hσ_eq⟩
    have hG_poly : IsPolytope G := hP.of_isFace hG.isFace
    have hσne : σ.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hGemp : G.extremePoints ℝ = ∅ := by simpa [hemp] using hσ_eq.symm
      exact hG.nonempty.ne_empty
        (by rw [hG_poly.convexHull_extremePoints, hGemp, convexHull_empty])
    refine ⟨mem_boundaryComplex_iff_exists_isFacet.mpr
      ⟨hσne, G, hG, hσ_eq ▸ extremePoints_subset⟩, fun τ hτ hστ ↦ ?_⟩
    obtain ⟨_, H, hH, hτH⟩ := mem_boundaryComplex_iff_exists_isFacet.mp hτ
    have hGH : G ⊆ H := by
      rw [hG_poly.convexHull_extremePoints]
      exact convexHull_min
        (hσ_eq ▸ (Set.image_mono (Finset.coe_subset.mpr hστ)).trans hτH)
        (hH.isFace.convex hP.convex)
    have hG_eq_H : G = H := eq_of_isFacet_subset_isFacet hP hG hH hGH
    subst hG_eq_H
    intro i hi
    have hpi : p i ∈ p '' (σ : Set ι) := by
      rw [hσ_eq, hG.isFace.extremePoints_eq]
      exact ⟨hp_range ▸ Set.mem_range_self i, hτH ⟨i, hi, rfl⟩⟩
    obtain ⟨j, hj, hpij⟩ := hpi
    exact hp_inj hpij ▸ hj

omit [Nontrivial E] in
/-- For any facet `G` of a full-dimensional simplicial polytope `P`, every subset
`S ⊆ G.extremePoints ℝ` spans a face `convexHull ℝ S` of `G` and hence a proper face of `P`. -/
theorem IsSimplicialPolytope.isFace_convexHull_of_subset_extremePoints_of_isFacet {P G S : Set E}
    (hPs : IsSimplicialPolytope P) (hint : (interior P).Nonempty) (hG : IsFacet P G)
    (hS : S ⊆ G.extremePoints ℝ) :
    IsFace G (convexHull ℝ S) ∧ IsFace P (convexHull ℝ S) ∧ convexHull ℝ S ≠ P := by
  obtain ⟨s, hGs⟩ := hPs.exists_affineSimplex_of_isFacet hint hG
  have hext : G.extremePoints ℝ = Set.range s.points := by
    nth_rw 1 [hGs]; exact extremePoints_closedSimplex s
  have hS_img : S = s.points '' (s.points ⁻¹' S) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi, hix⟩ ↦ hix ▸ hi⟩
    obtain ⟨i, rfl⟩ := hext ▸ hS hx
    exact ⟨i, hx, rfl⟩
  have hFG : IsFace G (convexHull ℝ S) := by
    rw [hGs, hS_img]
    exact (isFace_closedSimplex_iff s).mpr ⟨s.points ⁻¹' S, rfl⟩
  have hFP : IsFace P (convexHull ℝ S) := hG.isFace.trans hPs.isPolytope hFG
  have hne : convexHull ℝ S ≠ P := fun heq ↦ hG.ne <| Subset.antisymm hG.isFace.subset <| by
    rw [← heq]; exact hFG.subset
  exact ⟨hFG, hFP, hne⟩

/-- When `P` is a full-dimensional simplicial polytope, `σ` belongs to `boundaryComplex` if and
only if `σ` is nonempty and `convexHull ℝ (p '' σ)` is a proper face of `P`. -/
theorem IsSimplicialPolytope.mem_boundaryComplex_iff_isFace_convexHull {P : Set E} {p : ι → E}
    {hP : IsPolytope P} {hint : (interior P).Nonempty} {hp_inj : Function.Injective p}
    {hp_range : Set.range p = P.extremePoints ℝ} (hPs : IsSimplicialPolytope P) {σ : Finset ι} :
    σ ∈ boundaryComplex P p hP hint hp_inj hp_range ↔
      σ.Nonempty ∧ IsFace P (convexHull ℝ (p '' (σ : Set ι))) ∧
        convexHull ℝ (p '' (σ : Set ι)) ≠ P := by
  rw [mem_boundaryComplex_iff_exists_isFacet]
  refine and_congr_right fun hσne ↦ ⟨?_, fun ⟨hF, hne⟩ ↦ ?_⟩
  · rintro ⟨G, hG, hsub⟩
    have hsub_ext : p '' (σ : Set ι) ⊆ G.extremePoints ℝ := by
      rw [hG.isFace.extremePoints_eq]
      exact Set.subset_inter
        ((Set.image_subset_range p (σ : Set ι)).trans_eq hp_range) hsub
    obtain ⟨_, hFP, hne⟩ :=
      hPs.isFace_convexHull_of_subset_extremePoints_of_isFacet hint hG hsub_ext
    exact ⟨hFP, hne⟩
  · have hconv_ne : (convexHull ℝ (p '' (σ : Set ι))).Nonempty :=
      ((Finset.coe_nonempty.mpr hσne).image p).mono (subset_convexHull ℝ _)
    obtain ⟨G, hG, hFG⟩ := exists_isFacet_superset hP hF hconv_ne hne
    exact ⟨G, hG, (subset_convexHull ℝ _).trans hFG⟩

/-- The boundary complex of a full-dimensional simplicial polytope in `E` is pure of dimension
`Module.finrank ℝ E - 1`. -/
theorem IsSimplicialPolytope.isPure_boundaryComplex {P : Set E} {p : ι → E} {hP : IsPolytope P}
    {hint : (interior P).Nonempty} {hp_inj : Function.Injective p}
    {hp_range : Set.range p = P.extremePoints ℝ} (hPs : IsSimplicialPolytope P) :
    (boundaryComplex P p hP hint hp_inj hp_range).toPreAbstractSimplicialComplex.IsPure
      (Module.finrank ℝ E - 1) := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_boundaryComplex_iff_exists_isFacet] at hσ
  obtain ⟨_, G, hG, hsub⟩ := hσ
  obtain ⟨τ, hτne, hτ_eq⟩ :=
    exists_finset_image_eq_extremePoints_of_isFace hP hG.isFace hG.nonempty hp_inj hp_range
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hdimP := finrank_vectorSpan_eq_finrank_of_interior_nonempty hint
  have hGcard : (G.extremePoints ℝ).ncard = Module.finrank ℝ E := by
    have h1 := hPs.ncard_extremePoints_of_isFacet hG
    have h2 := hG.finrank_vectorSpan
    omega
  have hτ_mem : τ ∈ (boundaryComplex P p hP hint hp_inj hp_range).toPreAbstractSimplicialComplex :=
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr <|
      mem_boundaryComplex_iff_exists_isFacet.mpr ⟨hτne, G, hG, hτ_eq ▸ extremePoints_subset⟩
  have hστ : σ ⊆ τ := by
    intro i hi
    have hpi : p i ∈ p '' (τ : Set ι) := by
      rw [hτ_eq, hG.isFace.extremePoints_eq]
      exact ⟨hp_range ▸ Set.mem_range_self i, hsub ⟨i, hi, rfl⟩⟩
    obtain ⟨j, hj, hpij⟩ := hpi
    exact hp_inj hpij ▸ hj
  have hτ_card : τ.card = Module.finrank ℝ E - 1 + 1 := by
    have h1 : (p '' (τ : Set ι)).ncard = τ.card := by
      rw [Set.ncard_image_of_injective _ hp_inj, Set.ncard_coe_finset]
    rw [hτ_eq, hGcard] at h1
    omega
  exact ⟨τ, hτ_mem, hστ, hτ_card⟩

/-- Every maximal face (facet) `σ` of the boundary complex of a full-dimensional simplicial
polytope in `E` has cardinality `Module.finrank ℝ E`. -/
theorem IsSimplicialPolytope.card_eq_finrank_of_maximal_mem_boundaryComplex {P : Set E}
    {p : ι → E} {hP : IsPolytope P} {hint : (interior P).Nonempty}
    {hp_inj : Function.Injective p} {hp_range : Set.range p = P.extremePoints ℝ}
    (hPs : IsSimplicialPolytope P)
    {σ : Finset ι} (hmax : Maximal (· ∈ boundaryComplex P p hP hint hp_inj hp_range) σ) :
    σ.card = Module.finrank ℝ E := by
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hpure := hPs.isPure_boundaryComplex (p := p) (hP := hP) (hint := hint)
    (hp_inj := hp_inj) (hp_range := hp_range)
  have hcard := hpure.card_eq_of_maximal hmax
  omega

end Normed

section PolarFacetExtension

private lemma vadd_zero_mem_interior {F : Type*} [NormedAddCommGroup F] {P : Set F} {x₀ : F}
    (hx₀ : x₀ ∈ interior P) : (0 : F) ∈ interior ((-x₀) +ᵥ P) := by
  have h : (-x₀) +ᵥ x₀ ∈ (-x₀) +ᵥ interior P := vadd_mem_vadd_set hx₀
  rw [vadd_eq_add, neg_add_cancel] at h
  rwa [interior_vadd]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- Polar-duality construction of a containing facet: for a full-dimensional polytope `P` in a
nontrivial finite-dimensional real inner product space, translating `0` into `interior P` and
picking an extreme point of `dualFace P° F` produces a facet `G` of `P` containing any proper face
`F`. -/
theorem exists_isFacet_superset_via_oneSidedPolar {P F : Set E} (hP : IsPolytope P)
    (hint : (interior P).Nonempty) (hF : IsFace P F) (hFP : F ≠ P) :
    ∃ G : Set E, IsFacet P G ∧ F ⊆ G := by
  obtain ⟨x₀, hx₀⟩ := hint
  let P' : Set E := (-x₀) +ᵥ P
  let F' : Set E := (-x₀) +ᵥ F
  let e_tr : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-x₀)
  have hP'_poly : IsPolytope P' := by
    classical
    obtain ⟨S, rfl⟩ := hP
    exact ⟨S.image (-x₀ + ·), by
      rw [Finset.coe_image, show (fun x : E ↦ -x₀ + x) '' (S : Set E) = (-x₀) +ᵥ (S : Set E) by
        ext x; simp only [mem_image, mem_vadd_set, vadd_eq_add], convexHull_vadd]⟩
  have h0P' : (0 : E) ∈ interior P' := vadd_zero_mem_interior hx₀
  have hF'_face : IsFace P' F' := by
    have himg (T : Set E) : e_tr '' T = (-x₀) +ᵥ T := by ext; rfl
    change IsFace ((-x₀) +ᵥ P) ((-x₀) +ᵥ F)
    rw [← himg P, ← himg F]
    exact hF.image_continuousAffineEquiv e_tr
  have hF'_ne_P' : F' ≠ P' := fun heq ↦ hFP <| by
    simpa [P', F', vadd_vadd] using congrArg (x₀ +ᵥ ·) heq
  obtain ⟨hQ_poly, h0Q, hbidual⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP'_poly h0P'
  let Q := InnerProductSpace.oneSidedPolar P'
  have hDF_face : IsFace Q (dualFace Q F') := isFace_dualFace_of_isPolytope hP'_poly hF'_face
  have hDF_ne : (dualFace Q F').Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hinv := dualFace_dualFace_of_zero_mem_interior hP'_poly h0P' hF'_face
    rw [hemp, dualFace_empty] at hinv
    exact hF'_ne_P' hinv.symm
  have hDF_poly : IsPolytope (dualFace Q F') := hQ_poly.of_isFace hDF_face
  have hDF_ext_ne : ((dualFace Q F').extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hDF_ne.ne_empty (by rw [hDF_poly.convexHull_extremePoints, hemp, convexHull_empty])
  obtain ⟨v, hv⟩ := hDF_ext_ne
  have hvQ : v ∈ Q.extremePoints ℝ := (hDF_face.extremePoints_eq ▸ hv).1
  have hvDF : v ∈ dualFace Q F' := extremePoints_subset hv
  have hG'_fac : IsFacet P' (dualFace P' {v}) := by
    have h := isFacet_dualFace_singleton_of_mem_extremePoints hQ_poly h0Q hvQ
    rwa [hbidual] at h
  have hF'_sub_G' : F' ⊆ dualFace P' {v} := by
    have hrev := dualFace_antitone P' (singleton_subset_iff.mpr hvDF)
    rwa [dualFace_dualFace_of_zero_mem_interior hP'_poly h0P' hF'_face] at hrev
  refine ⟨x₀ +ᵥ dualFace P' {v}, ?_, ?_⟩
  · have h := (isFacet_vadd x₀ P' (dualFace P' {v})).mpr hG'_fac
    simpa [P', vadd_vadd] using h
  · intro x hxF
    have hxF' : -x₀ + x ∈ F' := ⟨x, hxF, rfl⟩
    exact ⟨-x₀ + x, hF'_sub_G' hxF', by simp [vadd_eq_add]⟩

end PolarFacetExtension

end BoundaryComplex

end Convex

/-! ### 2. Relabeling equivalences, polytopal $k$-spheres, and the polar bridge -/

namespace GeomHPolytope.IsCompactSimpleHPolytope

section EuclideanBridge

variable {ι : Type*} [Fintype ι] {k : ℕ} {H : GeomHPolytope ι (k + 1)}

private lemma nonempty_index_of_isCompactSimple (hH : H.IsCompactSimpleHPolytope) : Nonempty ι := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have huniv : H.carrier = Set.univ := by
    ext x; simp [GeomHPolytope.mem_carrier_iff, IsEmpty.forall_iff]
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin (k + 1) → ℝ)).mp hH.isBounded
  let z : Fin (k + 1) → ℝ := fun _ ↦ max R 0 + 1
  have hz : ‖z‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (huniv ▸ Set.mem_univ z)
  have hge : max R 0 + 1 ≤ ‖z‖ := by
    have h1 := norm_le_pi_norm z 0
    have h2 : ‖z 0‖ = max R 0 + 1 := by
      simp [z, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ max R 0 + 1)]
    rwa [h2] at h1
  linarith [le_max_left R 0]

private lemma inner_symm_withLp_eq_dotProduct {n : ℕ} (x y : Fin n → ℝ) :
    ⟪(WithLp.equiv 2 (Fin n → ℝ)).symm x, (WithLp.equiv 2 (Fin n → ℝ)).symm y⟫ = x ⬝ᵥ y := by
  simp only [PiLp.inner_apply, WithLp.equiv_symm_apply, RCLike.inner_apply, conj_trivial,
    dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (x i)

/-- If `(0 : Fin (k + 1) → ℝ) ∈ H.strictInterior` for a compact simple $H$-polytope `H`, then `0`
lies in the interior of `(WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm '' H.carrier`. -/
theorem zero_mem_interior_euclideanCarrier (hH : H.IsCompactSimpleHPolytope)
    (h0 : (0 : Fin (k + 1) → ℝ) ∈ H.strictInterior) :
    (0 : EuclideanSpace ℝ (Fin (k + 1))) ∈
      interior ((WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm '' H.carrier) := by
  let e := (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.toHomeomorph
  have himg : (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm '' H.carrier = e '' H.carrier := rfl
  rw [himg, ← e.image_interior, ← hH.strictInterior_eq_interior]
  exact ⟨0, h0, rfl⟩

omit [Fintype ι] in
private lemma zero_mem_of_isBounded_oneSidedPolar
    {P : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hP_poly : Convex.IsPolytope P)
    (hP_ne : P.Nonempty)
    (hbdd : Bornology.IsBounded (InnerProductSpace.oneSidedPolar P)) :
    (0 : EuclideanSpace ℝ (Fin (k + 1))) ∈ P := by
  by_contra h0notP
  obtain ⟨f, u, hfu_lt, hu0⟩ :=
    geometric_hahn_banach_closed_point hP_poly.convex hP_poly.isCompact.isClosed h0notP
  rw [map_zero] at hu0
  let v : EuclideanSpace ℝ (Fin (k + 1)) := (InnerProductSpace.toDual ℝ _).symm f
  have hfv (z : EuclideanSpace ℝ (Fin (k + 1))) : ⟪z, v⟫ = f z := by
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
  obtain ⟨z₀, hz₀P⟩ := hP_ne
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h1 := hfu_lt z₀ hz₀P
    rw [← hfv, hv0, inner_zero_right] at h1
    linarith
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall
    (0 : EuclideanSpace ℝ (Fin (k + 1)))).mp hbdd
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let t : ℝ := (max R 0 + 1) / ‖v‖
  have ht_pos : 0 < t := div_pos (by positivity) hv_pos
  have htv_Q : t • v ∈ InnerProductSpace.oneSidedPolar P := by
    rw [InnerProductSpace.mem_oneSidedPolar]
    intro z hzP
    rw [real_inner_smul_right, hfv z]
    have hfz : f z < 0 := (hfu_lt z hzP).trans hu0
    linarith [mul_neg_of_pos_of_neg ht_pos hfz]
  have hbd : ‖t • v‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR htv_Q
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hv_pos.ne'] at hbd
  linarith [le_max_left R 0]

omit [Fintype ι] in
private lemma unit_faceSet_nonempty_iff_mem_boundaryComplex
    {H₁ : GeomHPolytope ι (k + 1)} {P : Set (EuclideanSpace ℝ (Fin (k + 1)))}
    {p : ι → EuclideanSpace ℝ (Fin (k + 1))} (hP_poly : Convex.IsPolytope P)
    (h0P : (0 : EuclideanSpace ℝ (Fin (k + 1))) ∈ interior P)
    {hintP : (interior P).Nonempty} (hp_inj : Function.Injective p)
    (hp_range : Set.range p = P.extremePoints ℝ)
    (hbound : ∀ i : ι, H₁.bound i = 1)
    (hnorm : ∀ i : ι, ∀ y : EuclideanSpace ℝ (Fin (k + 1)),
      H₁.normal i ⬝ᵥ (WithLp.equiv 2 (Fin (k + 1) → ℝ)) y = ⟪p i, y⟫)
    (hcarrier : H₁.carrier =
      (WithLp.equiv 2 (Fin (k + 1) → ℝ)) '' InnerProductSpace.oneSidedPolar P)
    {σ : Finset ι} (hσne : σ.Nonempty) :
    (H₁.faceSet σ).Nonempty ↔
      σ ∈ Convex.boundaryComplex P p hP_poly hintP hp_inj hp_range := by
  rw [Convex.mem_boundaryComplex_iff, and_iff_right hσne]
  constructor
  · rintro ⟨x, hxface⟩
    obtain ⟨hxC, hxσ⟩ := GeomHPolytope.mem_faceSet_iff.mp hxface
    rw [hcarrier] at hxC
    obtain ⟨y, hyQ, rfl⟩ := hxC
    let F : Set (EuclideanSpace ℝ (Fin (k + 1))) := {z ∈ P | ⟪z, y⟫ = 1}
    have hF_supp : F = Convex.supportFaceSet P y := by
      obtain ⟨i₀, hi₀⟩ := hσne
      have hi₀_eq : ⟪p i₀, y⟫ = 1 := by
        rw [← hnorm i₀ y, hxσ i₀ hi₀, hbound i₀]
      ext z
      simp only [F, Set.mem_ofPred_eq, Convex.mem_supportFaceSet_iff]
      refine and_congr_right fun hzP ↦ ⟨fun hzy w hwP ↦ ?_, fun hmax ↦ ?_⟩
      · rw [hzy]
        exact InnerProductSpace.mem_oneSidedPolar.mp hyQ w hwP
      · exact le_antisymm (InnerProductSpace.mem_oneSidedPolar.mp hyQ z hzP)
          (hi₀_eq ▸ hmax (p i₀) (extremePoints_subset (hp_range ▸ Set.mem_range_self i₀)))
    refine ⟨F, hF_supp ▸ Convex.isFace_supportFaceSet P y, fun hFP ↦ ?_, ?_⟩
    · have h0F : (0 : EuclideanSpace ℝ (Fin (k + 1))) ∈ F := hFP ▸ interior_subset h0P
      simpa [F] using h0F.2
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨extremePoints_subset (hp_range ▸ Set.mem_range_self i), ?_⟩
      rw [← hnorm i y, hxσ i hi, hbound i]
  · rintro ⟨F, hF_face, hFP, hsub⟩
    have hDF_ne : (Convex.dualFace (InnerProductSpace.oneSidedPolar P) F).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hinv := Convex.dualFace_dualFace_of_zero_mem_interior hP_poly h0P hF_face
      rw [hemp, Convex.dualFace_empty] at hinv
      exact hFP hinv.symm
    obtain ⟨y, hyQ, hyF⟩ := hDF_ne
    refine ⟨(WithLp.equiv 2 (Fin (k + 1) → ℝ)) y,
      GeomHPolytope.mem_faceSet_iff.mpr ⟨hcarrier ▸ ⟨y, hyQ, rfl⟩, fun i hi ↦ ?_⟩⟩
    rw [hnorm i y, hbound i]
    exact hyF (p i) (hsub ⟨i, hi, rfl⟩)

private lemma irredundant_gives_inj_and_extremePoints
    {H₁ : GeomHPolytope ι (k + 1)} (hH₁ : H₁.IsCompactSimpleHPolytope)
    (hH₁_bound : ∀ i : ι, H₁.bound i = 1) :
    let p : ι → EuclideanSpace ℝ (Fin (k + 1)) := fun i ↦
      (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm (H₁.normal i)
    let P : Set (EuclideanSpace ℝ (Fin (k + 1))) := convexHull ℝ (Set.range p)
    Function.Injective p ∧ Set.range p = P.extremePoints ℝ := by
  classical
  intro p P
  have hP_poly : Convex.IsPolytope P :=
    ⟨Finset.univ.image p, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  have hp_inj_and_ext : ∀ i : ι, p i ∈ P.extremePoints ℝ ∧ ∀ j : ι, p j = p i → j = i := by
    intro i
    obtain ⟨x, hxC, hxact⟩ := hH₁.irredundant i
    let y : EuclideanSpace ℝ (Fin (k + 1)) := (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm x
    have hdot_eq (j : ι) : ⟪p j, y⟫ = H₁.normal j ⬝ᵥ x := inner_symm_withLp_eq_dotProduct _ _
    have hpi_one : ⟪p i, y⟫ = 1 := by
      rw [hdot_eq i, ← hH₁_bound i]
      exact GeomHPolytope.mem_activeFacets_iff.mp (hxact ▸ Finset.mem_singleton_self i)
    have hinj_i : ∀ j : ι, p j = p i → j = i := fun j hpji ↦ by
      have hj1 : H₁.normal j ⬝ᵥ x = H₁.bound j := by
        rw [hH₁_bound j, ← hdot_eq j, hpji, hpi_one]
      have hjact : j ∈ H₁.activeFacets x := GeomHPolytope.mem_activeFacets_iff.mpr hj1
      rwa [hxact, Finset.mem_singleton] at hjact
    have hy_polar : y ∈ InnerProductSpace.oneSidedPolar P := by
      rw [InnerProductSpace.oneSidedPolar_convexHull, InnerProductSpace.mem_oneSidedPolar]
      rintro _ ⟨j, rfl⟩
      rw [hdot_eq j, ← hH₁_bound j]
      exact GeomHPolytope.mem_carrier_iff.mp hxC j
    have hsupp_eq : Convex.supportFaceSet P y = {p i} := by
      have hpi_supp : p i ∈ Convex.supportFaceSet P y := by
        rw [Convex.mem_supportFaceSet_iff]
        refine ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, fun z hzP ↦ ?_⟩
        rw [hpi_one]
        exact InnerProductSpace.mem_oneSidedPolar.mp hy_polar z hzP
      have hface := Convex.isFace_supportFaceSet P y
      refine Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hpi_supp)
      rw [Convex.IsFace.eq_convexHull_extremePoints hP_poly hface]
      refine convexHull_min ?_ (convex_singleton (p i))
      rintro z ⟨hz_ext, hz_supp⟩
      obtain ⟨j, rfl⟩ := extremePoints_convexHull_subset hz_ext
      have hj_ge : 1 ≤ ⟪p j, y⟫ := by
        rw [← hpi_one]
        exact (Convex.mem_supportFaceSet_iff.mp hz_supp).2 (p i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
      have hj_le : ⟪p j, y⟫ ≤ 1 := by
        rw [hdot_eq j, ← hH₁_bound j]
        exact GeomHPolytope.mem_carrier_iff.mp hxC j
      have hj_act : j ∈ H₁.activeFacets x := by
        rw [GeomHPolytope.mem_activeFacets_iff, hH₁_bound j, ← hdot_eq j]
        exact le_antisymm hj_le hj_ge
      rw [hxact, Finset.mem_singleton] at hj_act
      exact Set.mem_singleton_iff.mpr (congrArg p hj_act)
    have hface_sing : Convex.IsFace P {p i} := hsupp_eq ▸ Convex.isFace_supportFaceSet P y
    exact ⟨(hP_poly.isFace_iff_isExtreme (convex_singleton (p i))).mp hface_sing |>
      isExtreme_singleton.mp, hinj_i⟩
  exact ⟨fun i j hij ↦ (hp_inj_and_ext j).2 i hij,
    Subset.antisymm (by rintro _ ⟨i, rfl⟩; exact (hp_inj_and_ext i).1)
      extremePoints_convexHull_subset⟩

/-- Key polar-duality engine from a compact simple $H$-polytope `H` with `0 ∈ H.strictInterior`:
rescaling `H` to unit bounds exhibits `(WithLp.equiv 2 _).symm '' H.carrier` as the one-sided polar
of a simplicial polytope `P` with `0 ∈ interior P`, injective extreme-point parameterization, and
exact nerve-to-boundary-complex agreement on nonempty finsets. -/
private lemma exists_dual_simplicialPolytope
    (hH : H.IsCompactSimpleHPolytope) (h0 : (0 : Fin (k + 1) → ℝ) ∈ H.strictInterior) :
    let Q : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
      (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm '' H.carrier
    Convex.IsSimplePolytope Q ∧ (0 : EuclideanSpace ℝ (Fin (k + 1))) ∈ interior Q ∧
      ∃ (P : Set (EuclideanSpace ℝ (Fin (k + 1)))) (hPs : Convex.IsSimplicialPolytope P)
        (hintP : (interior P).Nonempty)
        (p : ι → EuclideanSpace ℝ (Fin (k + 1))) (hp_inj : Function.Injective p)
        (hp_range : Set.range p = P.extremePoints ℝ),
        (0 : EuclideanSpace ℝ (Fin (k + 1))) ∈ interior P ∧
        InnerProductSpace.oneSidedPolar P = Q ∧
        ∀ σ : Finset ι, σ.Nonempty →
          (σ ∈ H.geomNerve ↔
            σ ∈ Convex.boundaryComplex P p hPs.isPolytope hintP hp_inj hp_range) := by
  classical
  intro Q
  have hne_idx : Nonempty ι := hH.nonempty_index_of_isCompactSimple
  have hbound_pos : ∀ i : ι, 0 < H.bound i := fun i ↦ by
    simpa using GeomHPolytope.mem_strictInterior_iff.mp h0 i
  let lam : ι → ℝ := fun i ↦ (H.bound i)⁻¹
  have hlam : ∀ i : ι, 0 < lam i := fun i ↦ inv_pos.mpr (hbound_pos i)
  let H₁ : GeomHPolytope ι (k + 1) := H.rescale lam
  have hH₁ : H₁.IsCompactSimpleHPolytope := hH.rescale hlam
  have hH₁_bound : ∀ i : ι, H₁.bound i = 1 := fun i ↦ by
    rw [GeomHPolytope.rescale_bound]
    exact inv_mul_cancel₀ (hbound_pos i).ne'
  have hH₁_carrier : H₁.carrier = H.carrier := H.rescale_carrier_eq hlam
  let eL := (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm
  have hQ_poly : Convex.IsPolytope Q := by
    have hVfin : H.vertices.Finite := hH.finite_vertices
    refine ⟨hVfin.toFinset.image eL, ?_⟩
    rw [Finset.coe_image, hVfin.coe_toFinset,
      show (eL : _ → _) '' H.vertices = eL.toLinearMap '' H.vertices from rfl,
      ← eL.toLinearMap.image_convexHull, ← hH.carrier_eq_convexHull_vertices]
    rfl
  have h0Q : (0 : EuclideanSpace ℝ (Fin (k + 1))) ∈ interior Q :=
    hH.zero_mem_interior_euclideanCarrier h0
  let p : ι → EuclideanSpace ℝ (Fin (k + 1)) := fun i ↦
    (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm (H₁.normal i)
  let P : Set (EuclideanSpace ℝ (Fin (k + 1))) := convexHull ℝ (Set.range p)
  have hP_poly : Convex.IsPolytope P :=
    ⟨Finset.univ.image p, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  have hpolar_P : InnerProductSpace.oneSidedPolar P = Q := by
    rw [InnerProductSpace.oneSidedPolar_convexHull]
    ext y
    rw [InnerProductSpace.mem_oneSidedPolar]
    constructor
    · intro hy
      refine ⟨(WithLp.equiv 2 (Fin (k + 1) → ℝ)) y, ?_, by simp⟩
      rw [← hH₁_carrier, GeomHPolytope.mem_carrier_iff]
      intro i
      rw [hH₁_bound i, ← inner_symm_withLp_eq_dotProduct, WithLp.equiv_symm_apply]
      exact hy (p i) ⟨i, rfl⟩
    · rintro ⟨x, hx, rfl⟩ _ ⟨i, rfl⟩
      rw [← hH₁_carrier, GeomHPolytope.mem_carrier_iff] at hx
      rw [inner_symm_withLp_eq_dotProduct, ← hH₁_bound i]
      exact hx i
  obtain ⟨i₀_idx⟩ := hne_idx
  have h0P_mem : (0 : EuclideanSpace ℝ (Fin (k + 1))) ∈ P :=
    zero_mem_of_isBounded_oneSidedPolar hP_poly ⟨p i₀_idx, subset_convexHull ℝ _ ⟨i₀_idx, rfl⟩⟩
      (hpolar_P ▸ hQ_poly.isCompact.isBounded)
  have hbidual_P : InnerProductSpace.oneSidedPolar Q = P := by
    rw [← hpolar_P]
    exact InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
      hP_poly.isCompact.isClosed hP_poly.convex h0P_mem
  obtain ⟨_, h0P, _⟩ := Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hQ_poly h0Q
  rw [hbidual_P] at h0P
  obtain ⟨hp_inj, hp_range⟩ := irredundant_gives_inj_and_extremePoints hH₁ hH₁_bound
  have hPs : Convex.IsSimplicialPolytope P := by
    rw [Convex.isSimplicialPolytope_iff_ncard_extremePoints]
    refine ⟨hP_poly, fun G hG ↦ ?_⟩
    have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = k + 1 := by
      rw [Convex.finrank_vectorSpan_eq_finrank_of_interior_nonempty ⟨0, h0P⟩,
        finrank_euclideanSpace_fin]
    have hdimG : Module.finrank ℝ (vectorSpan ℝ G) = k := by
      have h := hG.finrank_vectorSpan; omega
    have hge : k + 1 ≤ (G.extremePoints ℝ).ncard := by
      have hG_poly : Convex.IsPolytope G := hP_poly.of_isFace hG.isFace
      obtain ⟨σG, _, hσG_eq⟩ := Convex.exists_finset_image_eq_extremePoints_of_isFace hP_poly
        hG.isFace hG.nonempty hp_inj hp_range
      have hcard_eq : (G.extremePoints ℝ).ncard = σG.card := by
        rw [← hσG_eq, Set.ncard_image_of_injective _ hp_inj, Set.ncard_coe_finset]
      have hspan_ext : vectorSpan ℝ (G.extremePoints ℝ) = vectorSpan ℝ G := by
        nth_rw 2 [hG_poly.convexHull_extremePoints]
        rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]
      have hσG_pos : 0 < σG.card := by
        by_contra h0c
        have hemp : σG = ∅ := Finset.card_eq_zero.mp (by omega)
        have hGemp : G.extremePoints ℝ = ∅ := by simpa [hemp] using hσG_eq.symm
        exact hG.nonempty.ne_empty
          (by rw [hG_poly.convexHull_extremePoints, hGemp, convexHull_empty])
      have hle_span := finrank_vectorSpan_image_finset_le ℝ p σG
        (Nat.sub_add_cancel hσG_pos).symm
      rw [Finset.coe_image, hσG_eq, hspan_ext, hdimG] at hle_span
      rw [hcard_eq]
      omega
    obtain ⟨w, _, hw_eq⟩ :=
      Convex.exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP_poly h0P hG
    rw [hpolar_P] at hw_eq
    have hw_df : w ∈ Convex.dualFace Q G := hw_eq ▸ Set.mem_singleton w
    obtain ⟨σG, _, hσG_eq⟩ := Convex.exists_finset_image_eq_extremePoints_of_isFace hP_poly
      hG.isFace hG.nonempty hp_inj hp_range
    have hw_faceSet : (WithLp.equiv 2 (Fin (k + 1) → ℝ)) w ∈ H₁.faceSet σG := by
      obtain ⟨x, hxC, rfl⟩ := hw_df.1
      rw [Equiv.apply_symm_apply, GeomHPolytope.mem_faceSet_iff]
      refine ⟨hH₁_carrier.symm ▸ hxC, fun i hi ↦ ?_⟩
      have hpi_ext_G : p i ∈ G.extremePoints ℝ := hσG_eq ▸ ⟨i, hi, rfl⟩
      have hpiG : p i ∈ G := extremePoints_subset hpi_ext_G
      have h1 := hw_df.2 (p i) hpiG
      rw [hH₁_bound i, ← h1]
      exact (inner_symm_withLp_eq_dotProduct (H₁.normal i) x).symm
    have hle : (G.extremePoints ℝ).ncard ≤ k + 1 := by
      have hcard_eq : (G.extremePoints ℝ).ncard = σG.card := by
        rw [← hσG_eq, Set.ncard_image_of_injective _ hp_inj, Set.ncard_coe_finset]
      rw [hcard_eq]
      exact hH₁.card_le_of_nonempty_faceSet ⟨_, hw_faceSet⟩
    rw [hdimG]
    omega
  have hQ_simple : Convex.IsSimplePolytope Q := by
    rw [← hpolar_P, Convex.isSimplePolytope_oneSidedPolar_iff_isSimplicialPolytope hP_poly h0P]
    exact hPs
  have hintP : (interior P).Nonempty := ⟨0, h0P⟩
  have hH₁_carrier_polar : H₁.carrier =
      (WithLp.equiv 2 (Fin (k + 1) → ℝ)) '' InnerProductSpace.oneSidedPolar P := by
    rw [hH₁_carrier, hpolar_P]
    ext x
    simp only [Set.mem_image]
    exact ⟨fun hx ↦ ⟨(WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm x, ⟨x, hx, rfl⟩,
        Equiv.apply_symm_apply _ _⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, hzx⟩ ↦ by simpa [← hzx] using hz⟩
  refine ⟨hQ_simple, h0Q, P, hPs, hintP, p, hp_inj, hp_range, h0P, hpolar_P, fun σ hσne ↦ ?_⟩
  rw [GeomHPolytope.mem_geomNerve_iff, ← H.rescale_faceSet_eq hlam σ]
  exact unit_faceSet_nonempty_iff_mem_boundaryComplex hP_poly h0P hp_inj hp_range hH₁_bound
    (fun i y ↦ by
      have h1 := inner_symm_withLp_eq_dotProduct (H₁.normal i)
        ((WithLp.equiv 2 (Fin (k + 1) → ℝ)) y)
      rw [Equiv.symm_apply_apply] at h1
      exact h1.symm)
    hH₁_carrier_polar hσne

/-- For any compact simple facet $H$-polytope `H : GeomHPolytope ι (k + 1)`, the Euclidean image
`(WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm '' H.carrier` satisfies `Convex.IsSimplePolytope`. -/
theorem isSimplePolytope_euclideanCarrier (hH : H.IsCompactSimpleHPolytope) :
    Convex.IsSimplePolytope
      ((WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm '' H.carrier :
        Set (EuclideanSpace ℝ (Fin (k + 1)))) := by
  obtain ⟨x₀, hx₀⟩ := hH.interior_nonempty
  let H' : GeomHPolytope ι (k + 1) :=
    { normal := H.normal
      bound := fun f ↦ H.bound f - H.normal f ⬝ᵥ x₀ }
  have hshift_carrier : H'.carrier = (-x₀) +ᵥ H.carrier := by
    ext z
    simp only [GeomHPolytope.mem_carrier_iff, H', Set.mem_vadd_set, vadd_eq_add]
    constructor
    · intro hz
      refine ⟨x₀ + z, fun f ↦ ?_, by abel⟩
      rw [dotProduct_add]
      linarith [hz f]
    · rintro ⟨w, hw, rfl⟩ f
      rw [dotProduct_add, dotProduct_neg]
      linarith [hw f]
  have hshift_act : ∀ z : Fin (k + 1) → ℝ, H'.activeFacets z = H.activeFacets (x₀ + z) := by
    intro z; ext f
    simp only [GeomHPolytope.mem_activeFacets_iff, H', dotProduct_add]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hshift_face : ∀ σ : Finset ι, H'.faceSet σ = (-x₀) +ᵥ H.faceSet σ := by
    intro σ; ext z
    simp only [GeomHPolytope.mem_faceSet_iff, hshift_carrier, H', Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hσ⟩
      refine ⟨w, ⟨hw, fun f hf ↦ ?_⟩, rfl⟩
      have h1 := hσ f hf
      rw [dotProduct_add, dotProduct_neg] at h1
      linarith
    · rintro ⟨w, ⟨hw, hσ⟩, rfl⟩
      refine ⟨⟨w, hw, rfl⟩, fun f hf ↦ ?_⟩
      rw [dotProduct_add, dotProduct_neg, hσ f hf]
      ring
  have h0H' : (0 : Fin (k + 1) → ℝ) ∈ H'.strictInterior := by
    rw [GeomHPolytope.mem_strictInterior_iff]
    intro f
    have hlt := GeomHPolytope.mem_strictInterior_iff.mp hx₀ f
    simp only [H', dotProduct_zero]
    linarith
  have hH' : H'.IsCompactSimpleHPolytope := by
    refine ⟨?_, ⟨0, h0H'⟩, fun f ↦ ?_, fun σ hσ ↦ ?_⟩
    · rw [hshift_carrier]
      exact hH.isBounded.vadd (-x₀)
    · obtain ⟨w, hwC, hwact⟩ := hH.irredundant f
      exact ⟨-x₀ + w, hshift_carrier ▸ ⟨w, hwC, rfl⟩,
        by rw [hshift_act, add_neg_cancel_left, hwact]⟩
    · rw [hshift_face] at hσ
      obtain ⟨_, w, hw, rfl⟩ := hσ
      exact hH.geomSimple σ ⟨w, hw⟩
  have hsimple' := (exists_dual_simplicialPolytope hH' h0H').1
  let eL := (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm
  let v₀ : EuclideanSpace ℝ (Fin (k + 1)) := eL x₀
  have hvadd : (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm '' H.carrier =
      v₀ +ᵥ ((WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm '' H'.carrier) := by
    change eL '' H.carrier = v₀ +ᵥ (eL '' H'.carrier)
    rw [hshift_carrier]
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨eL (-x₀ + z), ⟨-x₀ + z, ⟨z, hz, rfl⟩, rfl⟩,
        by rw [map_add, map_neg, add_neg_cancel_left]⟩
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨z, hz, by rw [map_add, map_neg, add_neg_cancel_left]⟩
  rw [hvadd, Convex.isSimplePolytope_vadd]
  exact hsimple'

end EuclideanBridge

end GeomHPolytope.IsCompactSimpleHPolytope

namespace AbstractSimplicialComplex

/-! ### 3. Relabeling equivalences and `IsPolytopalSphere` -/

section MapEquiv

variable {ι κ μ : Type*}

/-- Transport an `AbstractSimplicialComplex` along an equivalence `e : ι ≃ κ` of vertex types. -/
def mapEquiv (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) : AbstractSimplicialComplex κ where
  faces := {τ : Finset κ | τ.map e.symm.toEmbedding ∈ K}
  isRelLowerSet_faces := by
    rintro τ hτ
    have hmem : τ.map e.symm.toEmbedding ∈ K := hτ
    refine ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces hmem).1, fun {ρ} hρτ hρne ↦ ?_⟩
    exact (K.isRelLowerSet_faces hmem).2 (Finset.map_subset_map.mpr hρτ)
      (Finset.map_nonempty.mpr hρne)
  singleton_mem v := by
    change ({v} : Finset κ).map e.symm.toEmbedding ∈ K
    rw [Finset.map_singleton]
    exact K.singleton_mem (e.symm v)

/-- Unfolding identity for the face set of `AbstractSimplicialComplex.mapEquiv`. -/
theorem mapEquiv_def (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) :
    (K.mapEquiv e).faces = {τ : Finset κ | τ.map e.symm.toEmbedding ∈ K} :=
  rfl

@[simp, grind =]
theorem mem_mapEquiv_iff {K : AbstractSimplicialComplex ι} {e : ι ≃ κ} {τ : Finset κ} :
    τ ∈ K.mapEquiv e ↔ τ.map e.symm.toEmbedding ∈ K :=
  Iff.rfl

@[simp]
theorem mapEquiv_refl (K : AbstractSimplicialComplex ι) : K.mapEquiv (Equiv.refl ι) = K := by
  ext σ
  change σ ∈ K.mapEquiv (Equiv.refl ι) ↔ σ ∈ K
  simp

theorem mapEquiv_trans (K : AbstractSimplicialComplex ι) (e₁ : ι ≃ κ) (e₂ : κ ≃ μ) :
    (K.mapEquiv e₁).mapEquiv e₂ = K.mapEquiv (e₁.trans e₂) := by
  ext ω
  change ω ∈ (K.mapEquiv e₁).mapEquiv e₂ ↔ ω ∈ K.mapEquiv (e₁.trans e₂)
  simp [Finset.map_map]

@[simp]
theorem mapEquiv_symm_mapEquiv (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) :
    (K.mapEquiv e).mapEquiv e.symm = K := by
  rw [mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_refl]

/-- Compatibility of `AbstractSimplicialComplex.mapEquiv` with
`PreAbstractSimplicialComplex.map`. -/
theorem toPreAbstractSimplicialComplex_mapEquiv [DecidableEq κ] (K : AbstractSimplicialComplex ι)
    (e : ι ≃ κ) :
    (K.mapEquiv e).toPreAbstractSimplicialComplex =
      K.toPreAbstractSimplicialComplex.map e := by
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_toPreAbstractSimplicialComplex, mem_mapEquiv_iff,
    PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · intro hτ
    refine ⟨τ.map e.symm.toEmbedding, hτ, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_map_equiv, Equiv.symm_symm]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha,
      fun hx ↦ ⟨e.symm x, by simpa using hx, e.apply_symm_apply x⟩⟩
  · rintro ⟨σ, hσ, rfl⟩
    rw [mem_toPreAbstractSimplicialComplex] at hσ
    have heq : (σ.image e).map e.symm.toEmbedding = σ := by
      ext x
      simp
    rwa [heq]

end MapEquiv

section PolytopalSphere

/-- An abstract simplicial complex `K` on `ι` is a **polytopal $k$-sphere** if `K` is the boundary
simplicial complex of a full-dimensional simplicial polytope `P` in `EuclideanSpace ℝ (Fin (k + 1))`
along an injective parameterization `p : ι → EuclideanSpace ℝ (Fin (k + 1))` of its extreme
points. -/
def IsPolytopalSphere {ι : Type*} (K : AbstractSimplicialComplex ι) (k : ℕ) : Prop :=
  ∃ (P : Set (EuclideanSpace ℝ (Fin (k + 1)))) (hPs : Convex.IsSimplicialPolytope P)
    (hint : (interior P).Nonempty) (p : ι → EuclideanSpace ℝ (Fin (k + 1)))
    (hp_inj : Function.Injective p) (hp_range : Set.range p = P.extremePoints ℝ),
    K = Convex.boundaryComplex P p hPs.isPolytope hint hp_inj hp_range

/-- Unfolding identity for `AbstractSimplicialComplex.IsPolytopalSphere`. -/
theorem isPolytopalSphere_def {ι : Type*} (K : AbstractSimplicialComplex ι) (k : ℕ) :
    K.IsPolytopalSphere k =
      ∃ (P : Set (EuclideanSpace ℝ (Fin (k + 1)))) (hPs : Convex.IsSimplicialPolytope P)
        (hint : (interior P).Nonempty) (p : ι → EuclideanSpace ℝ (Fin (k + 1)))
        (hp_inj : Function.Injective p) (hp_range : Set.range p = P.extremePoints ℝ),
        K = Convex.boundaryComplex P p hPs.isPolytope hint hp_inj hp_range :=
  rfl

@[simp, grind =]
theorem isPolytopalSphere_iff {ι : Type*} {K : AbstractSimplicialComplex ι} {k : ℕ} :
    K.IsPolytopalSphere k ↔
      ∃ (P : Set (EuclideanSpace ℝ (Fin (k + 1)))) (hPs : Convex.IsSimplicialPolytope P)
        (hint : (interior P).Nonempty) (p : ι → EuclideanSpace ℝ (Fin (k + 1)))
        (hp_inj : Function.Injective p) (hp_range : Set.range p = P.extremePoints ℝ),
        K = Convex.boundaryComplex P p hPs.isPolytope hint hp_inj hp_range :=
  Iff.rfl

/-- Every polytopal $k$-sphere is pure of dimension `k`. -/
theorem IsPolytopalSphere.isPure {ι : Type*} {K : AbstractSimplicialComplex ι} {k : ℕ}
    (hK : K.IsPolytopalSphere k) :
    K.toPreAbstractSimplicialComplex.IsPure k := by
  obtain ⟨P, hPs, hint, p, hp_inj, hp_range, rfl⟩ := hK
  have hpure := hPs.isPure_boundaryComplex (p := p) (hP := hPs.isPolytope) (hint := hint)
    (hp_inj := hp_inj) (hp_range := hp_range)
  rwa [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at hpure

/-- Every polytopal $k$-sphere has vertex type `Finite ι`. -/
theorem IsPolytopalSphere.finite {ι : Type*} {K : AbstractSimplicialComplex ι} {k : ℕ}
    (hK : K.IsPolytopalSphere k) : Finite ι := by
  obtain ⟨P, hPs, _, p, hp_inj, hp_range, _⟩ := hK
  have hfin : (Set.range p).Finite := hp_range.symm ▸ hPs.isPolytope.extremePoints_finite
  have : Finite (Set.range p) := hfin.to_subtype
  exact Finite.of_injective (Set.rangeFactorization p) (hp_inj.codRestrict _)

/-- Every polytopal $k$-sphere has simplicial dimension `k`. -/
theorem IsPolytopalSphere.dimension_eq {ι : Type*} {K : AbstractSimplicialComplex ι} {k : ℕ}
    (hK : K.IsPolytopalSphere k) : K.dimension = (k : WithBot ℕ∞) := by
  obtain ⟨P, hPs, hint, p, hp_inj, hp_range, hKeq⟩ := hK
  have hne : (Set.range p).Nonempty := by
    rw [hp_range]
    have hcard := Convex.ncard_extremePoints_ge_finrank_add_one hPs.isPolytope hint
    rw [finrank_euclideanSpace_fin] at hcard
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨_, i₀, rfl⟩ := hne
  have hne_bot : K.toPreAbstractSimplicialComplex ≠ ⊥ := fun hbot ↦ by
    have hmem : ({i₀} : Finset ι) ∈ K.toPreAbstractSimplicialComplex :=
      mem_toPreAbstractSimplicialComplex.mpr (K.singleton_mem i₀)
    rw [hbot] at hmem
    exact hmem
  rw [← dimension_toPreAbstractSimplicialComplex]
  exact (IsPolytopalSphere.isPure ⟨P, hPs, hint, p, hp_inj, hp_range, hKeq⟩).dimension_eq hne_bot

/-- Transporting along a vertex equivalence preserves `IsPolytopalSphere`. -/
theorem IsPolytopalSphere.mapEquiv {ι κ : Type*} {K : AbstractSimplicialComplex ι} {k : ℕ}
    (hK : K.IsPolytopalSphere k) (e : ι ≃ κ) : (K.mapEquiv e).IsPolytopalSphere k := by
  obtain ⟨P, hPs, hint, p, hp_inj, hp_range, rfl⟩ := hK
  have hp'_inj : Function.Injective (p ∘ e.symm) := hp_inj.comp e.symm.injective
  have hp'_range : Set.range (p ∘ e.symm) = P.extremePoints ℝ := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hp_range]
  refine ⟨P, hPs, hint, p ∘ e.symm, hp'_inj, hp'_range, ?_⟩
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_mapEquiv_iff, Convex.mem_boundaryComplex_iff, Convex.mem_boundaryComplex_iff]
  have himg : (p ∘ e.symm) '' (τ : Set κ) =
      p '' ((τ.map e.symm.toEmbedding : Finset ι) : Set ι) := by
    ext x
    simp only [Set.mem_image, Function.comp_apply, Finset.mem_coe, Finset.mem_map_equiv,
      Equiv.symm_symm]
    exact ⟨fun ⟨a, ha, hpa⟩ ↦ ⟨e.symm a, by simpa using ha, hpa⟩,
      fun ⟨b, hb, hpb⟩ ↦ ⟨e b, hb, by simpa using hpb⟩⟩
  rw [Finset.map_nonempty, himg]

/-- `IsPolytopalSphere` is invariant under vertex equivalences `e : ι ≃ κ`. -/
theorem isPolytopalSphere_mapEquiv_iff {ι κ : Type*} (e : ι ≃ κ)
    {K : AbstractSimplicialComplex ι} {k : ℕ} :
    (K.mapEquiv e).IsPolytopalSphere k ↔ K.IsPolytopalSphere k :=
  ⟨fun h ↦ K.mapEquiv_symm_mapEquiv e ▸ h.mapEquiv e.symm, fun h ↦ h.mapEquiv e⟩

/-! ### 4. Polar bridge to `GeomHPolytope.IsCompactSimpleHPolytope` -/

private lemma dotProduct_withLp_eq_inner {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    (WithLp.equiv 2 (Fin n → ℝ)) x ⬝ᵥ (WithLp.equiv 2 (Fin n → ℝ)) y = ⟪x, y⟫ := by
  simp only [PiLp.inner_apply, WithLp.equiv_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x.ofLp i) (y.ofLp i)

private lemma affineEquiv_image_extremePoints_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (ea : E ≃ᵃ[ℝ] F) (S : Set E) :
    ea '' S.extremePoints ℝ = (ea '' S).extremePoints ℝ := by
  ext y
  obtain ⟨x, rfl⟩ := ea.surjective y
  have hseg (a b : E) : ea '' openSegment ℝ a b = openSegment ℝ (ea a) (ea b) :=
    image_openSegment ℝ ea.toAffineMap a b
  simp only [mem_extremePoints, ea.surjective.forall, ea.injective.mem_set_image,
    ea.injective.eq_iff, ← hseg]

private lemma extremePoints_vadd_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) (S : Set E) : (v +ᵥ S).extremePoints ℝ = v +ᵥ S.extremePoints ℝ := by
  let ea : E ≃ᵃ[ℝ] E := AffineEquiv.vaddConst ℝ v
  have himg (T : Set E) : (ea : E → E) '' T = v +ᵥ T := by
    ext x
    simp only [Set.mem_image, ea, AffineEquiv.vaddConst_apply, vadd_eq_add, Set.mem_vadd_set]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (add_comm v y).trans hyx⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (add_comm y v).trans hyx⟩⟩
  rw [← himg S, ← himg (S.extremePoints ℝ), affineEquiv_image_extremePoints_eq]

private lemma exists_compactSimpleHPolytope_of_zero_mem_interior {ι : Type*} [Fintype ι]
    {k : ℕ} {P' : Set (EuclideanSpace ℝ (Fin (k + 1)))}
    (hP's : Convex.IsSimplicialPolytope P')
    (h0P' : (0 : EuclideanSpace ℝ (Fin (k + 1))) ∈ interior P')
    {p' : ι → EuclideanSpace ℝ (Fin (k + 1))} (hp'_inj : Function.Injective p')
    (hp'_range : Set.range p' = P'.extremePoints ℝ) :
    let hintP' : (interior P').Nonempty := ⟨0, h0P'⟩
    ∃ H : GeomHPolytope ι (k + 1),
      H.IsCompactSimpleHPolytope ∧
      (0 : Fin (k + 1) → ℝ) ∈ H.strictInterior ∧
      ∀ σ : Finset ι, σ.Nonempty →
        (σ ∈ H.geomNerve ↔
          σ ∈ Convex.boundaryComplex P' p' hP's.isPolytope hintP' hp'_inj hp'_range) := by
  classical
  intro hintP'
  let Q := InnerProductSpace.oneSidedPolar P'
  obtain ⟨hQ_poly, h0Q, _⟩ :=
    Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP's.isPolytope h0P'
  have hP'_hull : P' = convexHull ℝ (Set.range p') := by
    rw [hp'_range]; exact hP's.isPolytope.convexHull_extremePoints
  let H : GeomHPolytope ι (k + 1) :=
    { normal := fun i ↦ (WithLp.equiv 2 (Fin (k + 1) → ℝ)) (p' i)
      bound := fun _ ↦ 1 }
  have hcarrier : H.carrier = (WithLp.equiv 2 (Fin (k + 1) → ℝ)) '' Q := by
    ext x
    rw [GeomHPolytope.mem_carrier_iff]
    let y : EuclideanSpace ℝ (Fin (k + 1)) := (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm x
    have hy_iff : y ∈ Q ↔ ∀ i : ι, H.normal i ⬝ᵥ x ≤ 1 := by
      dsimp [Q]
      rw [hP'_hull, InnerProductSpace.oneSidedPolar_convexHull,
        InnerProductSpace.mem_oneSidedPolar]
      constructor
      · intro hy i
        have h1 := hy (p' i) ⟨i, rfl⟩
        have hdot := dotProduct_withLp_eq_inner (p' i) y
        rw [Equiv.apply_symm_apply] at hdot
        dsimp [H]; rwa [hdot]
      · rintro hx _ ⟨i, rfl⟩
        have h1 := hx i
        have hdot := dotProduct_withLp_eq_inner (p' i) y
        rw [Equiv.apply_symm_apply] at hdot
        dsimp [H] at h1; rwa [← hdot]
    rw [← hy_iff]
    exact ⟨fun hy ↦ ⟨y, hy, Equiv.apply_symm_apply _ _⟩,
      fun ⟨z, hz, hzx⟩ ↦ by simpa [y, ← hzx] using hz⟩
  have h0H : (0 : Fin (k + 1) → ℝ) ∈ H.strictInterior := by
    rw [GeomHPolytope.mem_strictInterior_iff]
    intro i; simp [H]
  have hnerve : ∀ σ : Finset ι, σ.Nonempty →
      (σ ∈ H.geomNerve ↔
        σ ∈ Convex.boundaryComplex P' p' hP's.isPolytope hintP' hp'_inj hp'_range) := by
    intro σ hσne
    rw [GeomHPolytope.mem_geomNerve_iff]
    exact GeomHPolytope.IsCompactSimpleHPolytope.unit_faceSet_nonempty_iff_mem_boundaryComplex
      hP's.isPolytope h0P' hp'_inj hp'_range (fun _ ↦ rfl)
      (fun i y ↦ dotProduct_withLp_eq_inner (p' i) y) hcarrier hσne
  refine ⟨H, ⟨?_, ⟨0, h0H⟩, ?_, ?_⟩, h0H, hnerve⟩
  · rw [hcarrier]
    exact (hQ_poly.isCompact.image (EuclideanSpace.equiv (Fin (k + 1)) ℝ).continuous).isBounded
  · intro i
    have hpi_ext : p' i ∈ P'.extremePoints ℝ := hp'_range ▸ ⟨i, rfl⟩
    have hFi_fac : Convex.IsFacet Q (Convex.dualFace Q {p' i}) :=
      Convex.isFacet_dualFace_singleton_of_mem_extremePoints hP's.isPolytope h0P' hpi_ext
    obtain ⟨y, hy_ri⟩ :=
      hFi_fac.nonempty.intrinsicInterior (hFi_fac.isFace.convex hQ_poly.convex)
    have hy_Fi : y ∈ Convex.dualFace Q {p' i} := intrinsicInterior_subset hy_ri
    refine ⟨(WithLp.equiv 2 (Fin (k + 1) → ℝ)) y, hcarrier ▸ ⟨y, hy_Fi.1, rfl⟩, ?_⟩
    ext j
    rw [GeomHPolytope.mem_activeFacets_iff, Finset.mem_singleton]
    simp only [H, dotProduct_withLp_eq_inner]
    refine ⟨fun hj1 ↦ ?_, fun hji ↦ hji ▸ hy_Fi.2 (p' i) (Set.mem_singleton _)⟩
    have hpj_ext : p' j ∈ P'.extremePoints ℝ := hp'_range ▸ ⟨j, rfl⟩
    have hFj_fac : Convex.IsFacet Q (Convex.dualFace Q {p' j}) :=
      Convex.isFacet_dualFace_singleton_of_mem_extremePoints hP's.isPolytope h0P' hpj_ext
    have hy_Fj : y ∈ Convex.dualFace Q {p' j} :=
      ⟨hy_Fi.1, fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hj1⟩
    have hsub_ij : Convex.dualFace Q {p' i} ⊆ Convex.dualFace Q {p' j} := by
      rw [(Convex.eq_minimalFace_iff_mem_intrinsicInterior hQ_poly hFi_fac.isFace hy_Fi.1).mpr
        hy_ri]
      exact Convex.minimalFace_subset hFj_fac.isFace hy_Fj
    have heq_fac : Convex.dualFace Q {p' i} = Convex.dualFace Q {p' j} :=
      Convex.eq_of_isFacet_subset_isFacet hQ_poly hFi_fac hFj_fac hsub_ij
    have heq_sing : ({p' i} : Set _) = {p' j} := by
      have h1 := Convex.dualFace_dualFace_of_zero_mem_interior hP's.isPolytope h0P'
        ((hP's.isPolytope.isFace_iff_isExtreme (convex_singleton (p' i))).mpr
          (isExtreme_singleton.mpr hpi_ext))
      have h2 := Convex.dualFace_dualFace_of_zero_mem_interior hP's.isPolytope h0P'
        ((hP's.isPolytope.isFace_iff_isExtreme (convex_singleton (p' j))).mpr
          (isExtreme_singleton.mpr hpj_ext))
      rw [← h1, ← h2, heq_fac]
    exact hp'_inj (Set.singleton_eq_singleton_iff.mp heq_sing).symm
  · intro σ hσ_ne_face
    rcases σ.eq_empty_or_nonempty with rfl | hσne
    · exact linearIndependent_empty_type
    · have hσ_mem :
          σ ∈ Convex.boundaryComplex P' p' hP's.isPolytope hintP' hp'_inj hp'_range :=
        (hnerve σ hσne).mp (GeomHPolytope.mem_geomNerve_iff.mpr hσ_ne_face)
      obtain ⟨_, G, hG, hsubG⟩ := Convex.mem_boundaryComplex_iff_exists_isFacet.mp hσ_mem
      obtain ⟨sG, hGs⟩ := hP's.exists_affineSimplex_of_isFacet hintP' hG
      have hextG : G.extremePoints ℝ = Set.range sG.points := by
        nth_rw 1 [hGs]; exact PaperLib.Convex.extremePoints_closedSimplex sG
      have hmap_in : ∀ f : σ, p' f.val ∈ Set.range sG.points := fun f ↦ by
        rw [← hextG, hG.isFace.extremePoints_eq]
        exact ⟨hp'_range ▸ ⟨f.val, rfl⟩, hsubG ⟨f.val, f.property, rfl⟩⟩
      choose idx hidx using hmap_in
      have hidx_inj : Function.Injective idx := fun f₁ f₂ heq ↦
        Subtype.ext <| hp'_inj <| by rw [← hidx f₁, ← hidx f₂, heq]
      have haff : AffineIndependent ℝ (fun f : σ ↦ p' f.val) := by
        have hcomp : (fun f : σ ↦ p' f.val) = sG.points ∘ idx := funext fun f ↦ (hidx f).symm
        rw [hcomp]
        exact sG.independent.comp_embedding ⟨idx, hidx_inj⟩
      obtain ⟨w, _, hw_eq⟩ :=
        Convex.exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP's.isPolytope h0P' hG
      have hw_df : w ∈ Convex.dualFace Q G := hw_eq ▸ Set.mem_singleton w
      have hli_p' : LinearIndependent ℝ (fun f : σ ↦ p' f.val) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum_zero : ∑ f : σ, c f = 0 := by
          have h0 : ⟪∑ f : σ, c f • p' f.val, w⟫ = 0 := by rw [hc, inner_zero_left]
          rw [sum_inner] at h0
          have h1 : ∀ f : σ, ⟪c f • p' f.val, w⟫ = c f := fun f ↦ by
            rw [real_inner_smul_left, hw_df.2 (p' f.val) (hsubG ⟨f.val, f.property, rfl⟩), mul_one]
          simpa [h1] using h0
        have hcomb : Finset.univ.weightedVSub (fun f : σ ↦ p' f.val) c = 0 := by
          rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum_zero 0]
          simpa [Finset.weightedVSubOfPoint_apply] using hc
        exact fun f ↦ affineIndependent_iff_of_fintype ℝ (fun f : σ ↦ p' f.val) |>.mp haff c
          hsum_zero hcomb f
      exact hli_p'.map' (EuclideanSpace.equiv (Fin (k + 1)) ℝ).toLinearMap
        (LinearEquiv.ker _)

/-- **Polar bridge between polytopal $k$-spheres and compact simple $H$-polytopes**: for a finite
vertex type `ι`, `K` is a polytopal $k$-sphere if and only if there exists a compact simple facet
$H$-polytope `H : GeomHPolytope ι (k + 1)` with `0 ∈ H.strictInterior` whose geometric facet nerve
agrees with `K` on all nonempty finite subsets of `ι`. -/
theorem isPolytopalSphere_iff_exists_isCompactSimpleHPolytope {ι : Type*} [Fintype ι]
    {K : AbstractSimplicialComplex ι} {k : ℕ} :
    K.IsPolytopalSphere k ↔
      ∃ H : GeomHPolytope ι (k + 1),
        H.IsCompactSimpleHPolytope ∧
        (0 : Fin (k + 1) → ℝ) ∈ H.strictInterior ∧
        ∀ σ : Finset ι, σ.Nonempty → (σ ∈ H.geomNerve ↔ σ ∈ K) := by
  classical
  constructor
  · rintro ⟨P, hPs, hint, p, hp_inj, hp_range, rfl⟩
    have ⟨x₀, hx₀⟩ := hint
    let P' : Set (EuclideanSpace ℝ (Fin (k + 1))) := (-x₀) +ᵥ P
    let p' : ι → EuclideanSpace ℝ (Fin (k + 1)) := fun i ↦ -x₀ + p i
    have hP's : Convex.IsSimplicialPolytope P' :=
      (Convex.isSimplicialPolytope_vadd (-x₀) P).mpr hPs
    have h0P' : (0 : EuclideanSpace ℝ (Fin (k + 1))) ∈ interior P' :=
      Convex.vadd_zero_mem_interior hx₀
    have hintP' : (interior P').Nonempty := ⟨0, h0P'⟩
    have hp'_inj : Function.Injective p' := (add_right_injective (-x₀)).comp hp_inj
    have hp'_range : Set.range p' = P'.extremePoints ℝ := by
      rw [extremePoints_vadd_eq (-x₀) P, ← hp_range]
      ext y
      simp only [Set.mem_range, p', Set.mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨p i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩
    have hbc_eq : Convex.boundaryComplex P' p' hP's.isPolytope hintP' hp'_inj hp'_range =
        Convex.boundaryComplex P p hPs.isPolytope hint hp_inj hp_range := by
      refine SetLike.ext fun σ ↦ ?_
      rw [Convex.mem_boundaryComplex_iff_exists_isFacet,
        Convex.mem_boundaryComplex_iff_exists_isFacet]
      refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨G', hG', hsub'⟩
        refine ⟨x₀ +ᵥ G', ?_, ?_⟩
        · have h := (Convex.isFacet_vadd x₀ P' G').mpr hG'
          simpa [P', vadd_vadd] using h
        · rintro _ ⟨i, hi, rfl⟩
          exact ⟨p' i, hsub' ⟨i, hi, rfl⟩, by simp [p', vadd_eq_add]⟩
      · rintro ⟨G, hG, hsub⟩
        refine ⟨(-x₀) +ᵥ G, (Convex.isFacet_vadd (-x₀) P G).mpr hG, ?_⟩
        rintro _ ⟨i, hi, rfl⟩
        exact ⟨p i, hsub ⟨i, hi, rfl⟩, rfl⟩
    rw [← hbc_eq]
    exact exists_compactSimpleHPolytope_of_zero_mem_interior hP's h0P' hp'_inj hp'_range
  · rintro ⟨H, hH, h0, hnerve⟩
    obtain ⟨_, _, P, hPs, hintP, p, hp_inj, hp_range, _, _, hnerve_B⟩ :=
      GeomHPolytope.IsCompactSimpleHPolytope.exists_dual_simplicialPolytope hH h0
    refine ⟨P, hPs, hintP, p, hp_inj, hp_range, SetLike.ext fun σ ↦ ?_⟩
    rcases σ.eq_empty_or_nonempty with rfl | hσne
    · constructor
      · intro h; exact ((K.isRelLowerSet_faces h).1.ne_empty rfl).elim
      · intro h; exact (((Convex.boundaryComplex P p hPs.isPolytope hintP hp_inj
          hp_range).isRelLowerSet_faces h).1.ne_empty rfl).elim
    · exact (hnerve σ hσne).symm.trans (hnerve_B σ hσne)

end PolytopalSphere

/-! ### 5. Fresh-vertex stellar subdivision and the Ewald–Shephard theorem -/

section StellarSubdivisionOption

private lemma finset_image_eq_map {α β : Type*} [DecidableEq β] (f : α ↪ β) (s : Finset α) :
    s.image f = s.map f := by
  ext x; simp

variable {ι : Type*} [DecidableEq ι]

/-- **Fresh-vertex stellar subdivision** of an `AbstractSimplicialComplex` `K` on `ι` at a face
`τ ∈ K` with `2 ≤ τ.card`, adjoining `none : Option ι` as the new apex vertex and embedding `ι` via
`Option.some`. -/
def stellarSubdivisionOption (K : AbstractSimplicialComplex ι) (τ : Finset ι)
    (hτ : τ ∈ K) (hcard : 2 ≤ τ.card) : AbstractSimplicialComplex (Option ι) where
  toPreAbstractSimplicialComplex :=
    PreAbstractSimplicialComplex.stellarSubdivision
      (K.toPreAbstractSimplicialComplex.map Option.some)
      (τ.map ⟨Option.some, Option.some_injective ι⟩) none
  singleton_mem := by
    rintro (_ | i)
    · change ({none} : Finset (Option ι)) ∈ PreAbstractSimplicialComplex.stellarSubdivision _ _ _
      rw [PreAbstractSimplicialComplex.singleton_mem_stellarSubdivision_iff,
        PreAbstractSimplicialComplex.mem_map_iff]
      exact ⟨τ, hτ, finset_image_eq_map ⟨Option.some, Option.some_injective ι⟩ τ⟩
    · change ({some i} : Finset (Option ι)) ∈ PreAbstractSimplicialComplex.stellarSubdivision _ _ _
      rw [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem (by simp)]
      refine ⟨PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨{i}, K.singleton_mem i, by simp⟩,
        fun hsub ↦ ?_⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_singleton] at hle
      omega

/-- Unfolding identity for the underlying precomplex of
`AbstractSimplicialComplex.stellarSubdivisionOption`. -/
theorem stellarSubdivisionOption_def (K : AbstractSimplicialComplex ι) (τ : Finset ι)
    (hτ : τ ∈ K) (hcard : 2 ≤ τ.card) :
    (K.stellarSubdivisionOption τ hτ hcard).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.stellarSubdivision
        (K.toPreAbstractSimplicialComplex.map Option.some)
        (τ.map ⟨Option.some, Option.some_injective ι⟩) none :=
  rfl

@[simp, grind =]
theorem map_some_mem_stellarSubdivisionOption_iff {K : AbstractSimplicialComplex ι}
    {τ : Finset ι} {hτ : τ ∈ K} {hcard : 2 ≤ τ.card} {S : Finset ι} :
    S.map ⟨Option.some, Option.some_injective ι⟩ ∈ K.stellarSubdivisionOption τ hτ hcard ↔
      S ∈ K ∧ ¬ τ ⊆ S := by
  rw [← mem_toPreAbstractSimplicialComplex, stellarSubdivisionOption_def,
    PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem (by simp),
    Finset.map_subset_map, PreAbstractSimplicialComplex.mem_map_iff]
  refine and_congr_left fun _ ↦
    ⟨?_, fun hS ↦ ⟨S, hS, finset_image_eq_map ⟨Option.some, Option.some_injective ι⟩ S⟩⟩
  rintro ⟨S', hS', heq⟩
  rw [← finset_image_eq_map] at heq
  exact ((Finset.image_inj (Option.some_injective ι)).mp heq) ▸ hS'

@[simp, grind =]
theorem insert_none_map_some_mem_stellarSubdivisionOption_iff {K : AbstractSimplicialComplex ι}
    {τ : Finset ι} {hτ : τ ∈ K} {hcard : 2 ≤ τ.card} {S : Finset ι} :
    insert none (S.map ⟨Option.some, Option.some_injective ι⟩) ∈
        K.stellarSubdivisionOption τ hτ hcard ↔
      ¬ τ ⊆ S ∧ S ∪ τ ∈ K := by
  rw [← mem_toPreAbstractSimplicialComplex, stellarSubdivisionOption_def,
    PreAbstractSimplicialComplex.insert_mem_stellarSubdivision_iff (by simp),
    Finset.map_subset_map, ← Finset.map_union, PreAbstractSimplicialComplex.mem_map_iff]
  refine and_congr_right fun _ ↦
    ⟨?_, fun hSτ ↦ ⟨S ∪ τ, hSτ, finset_image_eq_map ⟨Option.some, Option.some_injective ι⟩ _⟩⟩
  rintro ⟨S', hS', heq⟩
  rw [← finset_image_eq_map] at heq
  exact ((Finset.image_inj (Option.some_injective ι)).mp heq) ▸ hS'

@[simp, grind =]
theorem image_some_mem_stellarSubdivisionOption_iff {K : AbstractSimplicialComplex ι}
    {τ : Finset ι} {hτ : τ ∈ K} {hcard : 2 ≤ τ.card} {S : Finset ι} :
    S.image Option.some ∈ K.stellarSubdivisionOption τ hτ hcard ↔ S ∈ K ∧ ¬ τ ⊆ S := by
  have heq : S.image Option.some = S.map ⟨Option.some, Option.some_injective ι⟩ :=
    finset_image_eq_map ⟨Option.some, Option.some_injective ι⟩ S
  rw [heq, map_some_mem_stellarSubdivisionOption_iff]

@[simp, grind =]
theorem insert_none_image_some_mem_stellarSubdivisionOption_iff {K : AbstractSimplicialComplex ι}
    {τ : Finset ι} {hτ : τ ∈ K} {hcard : 2 ≤ τ.card} {S : Finset ι} :
    insert none (S.image Option.some) ∈ K.stellarSubdivisionOption τ hτ hcard ↔
      ¬ τ ⊆ S ∧ S ∪ τ ∈ K := by
  have heq : S.image Option.some = S.map ⟨Option.some, Option.some_injective ι⟩ :=
    finset_image_eq_map ⟨Option.some, Option.some_injective ι⟩ S
  rw [heq, insert_none_map_some_mem_stellarSubdivisionOption_iff]

/-- **Ewald–Shephard Theorem (1974)**: if `K` is a polytopal $k$-sphere and `τ ∈ K` has
`2 ≤ τ.card`, then the stellar subdivision `K.stellarSubdivisionOption τ hτ hcard` is again a
polytopal $k$-sphere. -/
theorem IsPolytopalSphere.stellarSubdivisionOption
    {K : AbstractSimplicialComplex ι} {k : ℕ} (hK : K.IsPolytopalSphere k)
    {τ : Finset ι} (hτ : τ ∈ K) (hcard : 2 ≤ τ.card) :
    (K.stellarSubdivisionOption τ hτ hcard).IsPolytopalSphere k := by
  have : Finite ι := hK.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨H, hH, h0H, hnerve⟩ :=
    isPolytopalSphere_iff_exists_isCompactSimpleHPolytope.mp hK
  have hτ_ne : τ.Nonempty := Finset.card_pos.mp (by omega)
  have hτ_face : (H.faceSet τ).Nonempty :=
    GeomHPolytope.mem_geomNerve_iff.mp ((hnerve τ hτ_ne).mpr hτ)
  obtain ⟨ε₀, hε₀_pos, hchop⟩ := hH.exists_chop_good hcard hτ_face
  have hsum_pos : 0 < ∑ f ∈ τ, H.bound f :=
    Finset.sum_pos (fun f _ ↦ by simpa using GeomHPolytope.mem_strictInterior_iff.mp h0H f) hτ_ne
  let ε : ℝ := min ε₀ (∑ f ∈ τ, H.bound f) / 2
  have hε_pos : 0 < ε := half_pos (lt_min hε₀_pos hsum_pos)
  have hε_lt₀ : ε < ε₀ := (half_lt_self (lt_min hε₀_pos hsum_pos)).trans_le (min_le_left _ _)
  have hε_lt_sum : ε < ∑ f ∈ τ, H.bound f :=
    (half_lt_self (lt_min hε₀_pos hsum_pos)).trans_le (min_le_right _ _)
  obtain ⟨hHchop, hsome, hnone⟩ := hchop ε ⟨hε_pos, hε_lt₀⟩
  have h0_chop : (0 : Fin (k + 1) → ℝ) ∈ (H.chop τ ε).strictInterior := by
    rw [GeomHPolytope.mem_strictInterior_iff]
    rintro (_ | f)
    · simp only [GeomHPolytope.chop_normal_none, GeomHPolytope.chop_bound_none, dotProduct_zero]
      linarith
    · simpa [GeomHPolytope.chop_normal_some, GeomHPolytope.chop_bound_some] using
        GeomHPolytope.mem_strictInterior_iff.mp h0H f
  refine isPolytopalSphere_iff_exists_isCompactSimpleHPolytope.mpr
    ⟨H.chop τ ε, hHchop, h0_chop, fun ω hωne ↦ ?_⟩
  let S : Finset ι := Finset.univ.filter fun i : ι ↦ some i ∈ ω
  by_cases hnone_mem : none ∈ ω
  · have hω_eq : ω = insert none (S.map ⟨Option.some, Option.some_injective ι⟩) := by
      ext x
      rcases x with _ | i <;> simp [S, hnone_mem]
    rw [hω_eq, hnone S, insert_none_map_some_mem_stellarSubdivisionOption_iff]
    have hSτ_ne : (S ∪ τ).Nonempty := hτ_ne.mono Finset.subset_union_right
    rw [hnerve (S ∪ τ) hSτ_ne]
    rcases S.eq_empty_or_nonempty with hS0 | hSne
    · rw [hS0]
      have h0nerve : (∅ : Finset ι) ∈ H.geomNerve := by
        rw [GeomHPolytope.mem_geomNerve_iff, GeomHPolytope.faceSet_empty]
        exact hH.nonempty
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h0nerve, h1, h2⟩⟩
    · rw [hnerve S hSne]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(K.isRelLowerSet_faces h2).2 Finset.subset_union_left hSne, h1, h2⟩⟩
  · have hω_eq : ω = S.map ⟨Option.some, Option.some_injective ι⟩ := by
      ext x
      rcases x with _ | i <;> simp [S, hnone_mem]
    have hSne : S.Nonempty := by
      rw [← Finset.map_nonempty (f := ⟨Option.some, Option.some_injective ι⟩), ← hω_eq]
      exact hωne
    rw [hω_eq, hsome S, map_some_mem_stellarSubdivisionOption_iff, hnerve S hSne]

end StellarSubdivisionOption

end AbstractSimplicialComplex

/-! ### 6. Benchmark and sharpness witnesses -/

namespace Convex

open _root_.PaperLib.Convex

/-- The boundary simplicial complex of `TauCeti.fullSimplex (k + 1)` indexed by the canonical
`(k + 2)`-vertex simplex `Affine.Simplex.stdEuclideanSimplex (k + 1)`. -/
noncomputable def fullSimplexBoundaryComplex (k : ℕ) : AbstractSimplicialComplex (Fin (k + 2)) :=
  boundaryComplex (TauCeti.fullSimplex (k + 1))
    (Affine.Simplex.stdEuclideanSimplex (k + 1)).points
    (IsSimplex.isPolytope (by simpa using isSimplex_stdEuclideanSimplex (k + 1)))
    (TauCeti.nonempty_interior_fullSimplex (k + 1))
    (Affine.Simplex.stdEuclideanSimplex (k + 1)).independent.injective
    (by
      rw [← Affine.Simplex.stdEuclideanSimplex_closedSimplex (k + 1),
        extremePoints_closedSimplex])

@[simp, grind =]
theorem mem_fullSimplexBoundaryComplex_iff {k : ℕ} {σ : Finset (Fin (k + 2))} :
    σ ∈ fullSimplexBoundaryComplex k ↔ σ.Nonempty ∧ σ ≠ Finset.univ := by
  let s := Affine.Simplex.stdEuclideanSimplex (k + 1)
  have hs_eq : TauCeti.fullSimplex (k + 1) = s.closedSimplex :=
    (Affine.Simplex.stdEuclideanSimplex_closedSimplex (k + 1)).symm
  have hS : IsSimplex (TauCeti.fullSimplex (k + 1)) := by
    simpa using isSimplex_stdEuclideanSimplex (k + 1)
  rw [fullSimplexBoundaryComplex,
    (IsSimplex.isSimplicialPolytope hS).mem_boundaryComplex_iff_isFace_convexHull]
  refine and_congr_right fun _ ↦ ?_
  have hface : IsFace (TauCeti.fullSimplex (k + 1)) (convexHull ℝ (s.points '' (σ : Set _))) := by
    rw [hs_eq]
    exact (isFace_closedSimplex_iff s).mpr ⟨(σ : Set _), rfl⟩
  rw [and_iff_right hface]
  refine not_congr ⟨fun heq ↦ ?_, fun hσ ↦ ?_⟩
  · ext i
    simp only [Finset.mem_univ, iff_true]
    have hpi : s.points i ∈ (convexHull ℝ (s.points '' (σ : Set _))).extremePoints ℝ := by
      rw [heq, hs_eq, extremePoints_closedSimplex]
      exact ⟨i, rfl⟩
    obtain ⟨j, hj, hpji⟩ := extremePoints_convexHull_subset hpi
    exact s.independent.injective hpji ▸ hj
  · rw [hσ, Finset.coe_univ, Set.image_univ, hs_eq, Affine.Simplex.closedSimplex_def]

/-- The underlying precomplex of `Convex.fullSimplexBoundaryComplex k` is the standard simplex
boundary `PreAbstractSimplicialComplex.simplexBoundary Finset.univ` on `Fin (k + 2)`. -/
theorem toPreAbstractSimplicialComplex_fullSimplexBoundaryComplex (k : ℕ) :
    (fullSimplexBoundaryComplex k).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin (k + 2))) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_fullSimplexBoundaryComplex_iff, PreAbstractSimplicialComplex.mem_simplexBoundary,
    Finset.ssubset_iff_subset_ne, and_iff_right (Finset.subset_univ σ)]

/-- Benchmark witness: `TauCeti.fullSimplex (k + 1)` realizes a polytopal $k$-sphere for every
`k : ℕ`. -/
theorem isPolytopalSphere_fullSimplexBoundaryComplex (k : ℕ) :
    (fullSimplexBoundaryComplex k).IsPolytopalSphere k :=
  ⟨TauCeti.fullSimplex (k + 1),
    IsSimplex.isSimplicialPolytope (by simpa using isSimplex_stdEuclideanSimplex (k + 1)),
    TauCeti.nonempty_interior_fullSimplex (k + 1),
    (Affine.Simplex.stdEuclideanSimplex (k + 1)).points,
    (Affine.Simplex.stdEuclideanSimplex (k + 1)).independent.injective,
    by
      rw [← Affine.Simplex.stdEuclideanSimplex_closedSimplex (k + 1),
        extremePoints_closedSimplex],
    rfl⟩

end Convex

namespace AbstractSimplicialComplex

/-- Negative benchmark witness: for `1 ≤ k`, the discrete complex `⊥` on `Fin (k + 2)` is not a
polytopal $k$-sphere (its dimension is `0`, whereas every polytopal $k$-sphere has dimension `k`).
-/
theorem not_isPolytopalSphere_bot {k : ℕ} (hk : 1 ≤ k) :
    ¬ (⊥ : AbstractSimplicialComplex (Fin (k + 2))).IsPolytopalSphere k := by
  intro h
  have hdim := h.dimension_eq
  have hle : (⊥ : AbstractSimplicialComplex (Fin (k + 2))).dimension ≤ 0 := by
    rw [dimension_le_iff]
    intro σ hσ
    obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    simp
  rw [hdim] at hle
  have hnat : k ≤ 0 := by exact_mod_cast hle
  omega

end AbstractSimplicialComplex
