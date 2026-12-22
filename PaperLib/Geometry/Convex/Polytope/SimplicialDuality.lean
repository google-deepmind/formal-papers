module

public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Convex.RegularPolytope

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Simplicial and Simple Polytopes and Polar Face Duality

Reusable Layer 3 theory of simplicial polytopes, simple polytopes, and polar face-lattice duality
for origin-interior polytopes in finite-dimensional real inner product spaces, built directly on
`Convex.IsPolytope`, `Convex.IsFace`, `Convex.IsFacet`, `Convex.IsSimplex`,
`InnerProductSpace.oneSidedPolar`, and `Convex.dualFace`:

- **Simplicial and simple polytopes** (`Convex.IsSimplicialPolytope`, `Convex.IsSimplePolytope`):
  every facet is a simplex of dimension `Module.finrank ℝ (vectorSpan ℝ F)` (equivalently has
  `Module.finrank ℝ (vectorSpan ℝ F) + 1` vertices), respectively every vertex belongs to
  `Module.finrank ℝ (vectorSpan ℝ P)` facets, together with `IsSimplex.isSimplicialPolytope`,
  `IsSimplex.isSimplePolytope`, and invariance under translations, affine equivalences, and linear
  isometry equivalences.
- **Polar duality without centroid assumption**: for any polytope $P$ with $0 \in \mathrm{int}(P)$,
  $P^\circ$ is a polytope with $0 \in \mathrm{int}(P^\circ)$ and $(P^\circ)^\circ = P$
  (`Convex.isPolytope_oneSidedPolar_of_zero_mem_interior`), `Convex.dualFace` yields an
  order anti-isomorphism between face lattices (`Convex.dualFaceOrderIsoOfZeroMemInterior`)
  sending vertices to facets and facets to vertices, and $P^\circ$ is simplicial if and only if
  $P$ is simple (`Convex.isSimplicialPolytope_oneSidedPolar_iff_isSimplePolytope`).

Combinatorial simplex criteria and concrete witnesses (`TauCeti.fullSimplex`, `Convex.symmUnitCube`)
are developed in `PaperLib.Geometry.Convex.Polytope.SimplexCriteria`.

## Main declarations

- `Convex.IsSimplicialPolytope`, `Convex.isSimplicialPolytope_def`,
  `Convex.isSimplicialPolytope_iff`, `Convex.IsSimplicialPolytope.isPolytope`,
  `Convex.isSimplicialPolytope_iff_ncard_extremePoints`,
  `Convex.IsSimplicialPolytope.ncard_extremePoints_of_isFacet`
- `Convex.IsSimplePolytope`, `Convex.isSimplePolytope_def`, `Convex.isSimplePolytope_iff`,
  `Convex.IsSimplePolytope.isPolytope`
- `Convex.IsSimplex.isSimplicialPolytope`, `Convex.IsSimplex.isSimplePolytope`,
  `Convex.isSimplicialPolytope_image_affineEquiv`, `Convex.isSimplicialPolytope_vadd`,
  `Convex.isSimplicialPolytope_image_linearIsometryEquiv`,
  `Convex.isSimplePolytope_image_affineEquiv`, `Convex.isSimplePolytope_vadd`,
  `Convex.isSimplePolytope_image_linearIsometryEquiv`
- `Convex.isPolytope_oneSidedPolar_of_zero_mem_interior`, `Convex.isFace_dualFace_of_isPolytope`,
  `Convex.dualFace_dualFace_of_zero_mem_interior`, `Convex.dualFaceOrderIsoOfZeroMemInterior`,
  `Convex.isFacet_dualFace_singleton_of_mem_extremePoints`,
  `Convex.exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet`,
  `Convex.isSimplicialPolytope_oneSidedPolar_iff_isSimplePolytope`,
  `Convex.isSimplePolytope_oneSidedPolar_iff_isSimplicialPolytope`

## References

* Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
  signed supports*, arXiv:2512.07373 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. General polytope vertex and affine helpers -/

section Helpers

private lemma affineEquiv_image_extremePoints' {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) (s : Set E) :
    e '' s.extremePoints ℝ = (e '' s).extremePoints ℝ := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hseg : ∀ a b : E, e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
    fun a b ↦ image_openSegment ℝ e.toAffineMap a b
  simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
    e.injective.eq_iff, ← hseg]

private lemma affineEquiv_symm_image_image {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) (s : Set E) : e.symm '' (e '' s) = s := by
  ext x; simp

private lemma affineEquiv_image_symm_image {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) (s : Set F) : e '' (e.symm '' s) = s := by
  ext y
  exact ⟨fun ⟨x, ⟨z, hz, hzx⟩, hxy⟩ ↦ by simpa [← hxy, ← hzx] using hz,
    fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩

private lemma isPolytope_image_affineEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) {P : Set E} (hP : IsPolytope P) :
    IsPolytope (e '' P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  exact ⟨S.image e, by
    rw [Finset.coe_image]; exact (e.toAffineMap.image_convexHull (S : Set E)).symm⟩

private lemma isPolytope_image_affineEquiv_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) (P : Set E) :
    IsPolytope (e '' P) ↔ IsPolytope P :=
  ⟨fun h ↦ affineEquiv_symm_image_image e P ▸ isPolytope_image_affineEquiv e.symm h,
   isPolytope_image_affineEquiv e⟩

private lemma finrank_vectorSpan_image_affineEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) (S : Set E) :
    Module.finrank ℝ (vectorSpan ℝ (e '' S)) = Module.finrank ℝ (vectorSpan ℝ S) := by
  have hmap : vectorSpan ℝ (e '' S) = (vectorSpan ℝ S).map e.linear.toLinearMap := by
    rw [← direction_affineSpan, ← direction_affineSpan,
      show e '' S = e.toAffineMap '' S from rfl, ← AffineSubspace.map_span,
      AffineSubspace.map_direction]
    rfl
  rw [hmap]
  exact LinearEquiv.finrank_map_eq e.linear (vectorSpan ℝ S)

private lemma vaddConst_image {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) (S : Set E) :
    (AffineEquiv.vaddConst ℝ v '' S) = v +ᵥ S := by
  ext x
  simp only [Set.mem_image, AffineEquiv.vaddConst_apply, vadd_eq_add, mem_vadd_set]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (add_comm v y).trans hyx⟩,
    fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (add_comm y v).trans hyx⟩⟩

private lemma isPolytope_vadd_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) (P : Set E) : IsPolytope (v +ᵥ P) ↔ IsPolytope P := by
  rw [← vaddConst_image v P]
  exact isPolytope_image_affineEquiv_iff (AffineEquiv.vaddConst ℝ v) P

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma vectorSpan_extremePoints_eq {P : Set E} (hP : IsPolytope P) :
    vectorSpan ℝ (P.extremePoints ℝ) = vectorSpan ℝ P := by
  have hconv : P = convexHull ℝ (P.extremePoints ℝ) := hP.convexHull_extremePoints
  nth_rw 2 [hconv]
  rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]

private lemma vectorSpan_eq_top_of_interior_nonempty {K : Set E} (hK : (interior K).Nonempty) :
    vectorSpan ℝ K = ⊤ := by
  obtain ⟨p, hp⟩ := hK
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  rw [eq_top_iff]
  intro v _
  let t : ℝ := r / (2 * (‖v‖ + 1))
  have ht : 0 < t := div_pos hr (by positivity)
  have hmem : p + t • v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
    nlinarith [norm_nonneg v]
  have hsub : t • v ∈ vectorSpan ℝ K := by
    simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem (interior_subset hp)
  simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ K).smul_mem t⁻¹ hsub

private lemma isSimplex_iff_exists_affineSimplex_vectorSpan {P : Set E}
    (hPint : (interior P).Nonempty) :
    IsSimplex P ↔
      ∃ s : Affine.Simplex ℝ E (Module.finrank ℝ (vectorSpan ℝ P)), P = s.closedSimplex := by
  have hdim : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
    rw [vectorSpan_eq_top_of_interior_nonempty hPint, finrank_top]
  rw [hdim, isSimplex_iff]
  refine ⟨fun ⟨_, s, hs⟩ ↦ ⟨s, hs⟩, fun ⟨s, hs⟩ ↦ ⟨?_, s, hs⟩⟩
  have htop : vectorSpan ℝ (Set.range s.points) = ⊤ := by
    rw [← direction_affineSpan, ← affineSpan_convexHull, ← Affine.Simplex.closedSimplex_def,
      ← hs, direction_affineSpan, vectorSpan_eq_top_of_interior_nonempty hPint]
  have hfg : (⊤ : Submodule ℝ E).FG := by
    rw [← htop, vectorSpan_def]
    exact Submodule.fg_span ((Set.finite_range s.points).vsub (Set.finite_range s.points))
  exact Module.finite_def.mpr hfg

private lemma finrank_vectorSpan_add_one_le_ncard_extremePoints {P : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ P) + 1 ≤ (P.extremePoints ℝ).ncard := by
  classical
  have hfin : (P.extremePoints ℝ).Finite := hP.extremePoints_finite
  have hne : (P.extremePoints ℝ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hPeq := hP.convexHull_extremePoints
    rw [h, convexHull_empty] at hPeq
    rw [hPeq] at hPne
    simp at hPne
  have hfin_ne : hfin.toFinset.Nonempty := by
    rwa [← Finset.coe_nonempty, hfin.coe_toFinset]
  have hcard_pos : 0 < hfin.toFinset.card := hfin_ne.card_pos
  have hspan_le := finrank_vectorSpan_image_finset_le ℝ (id : E → E) hfin.toFinset
    (Nat.sub_add_cancel hcard_pos).symm
  rw [Finset.coe_image, Set.image_id, hfin.coe_toFinset, vectorSpan_extremePoints_eq hP] at hspan_le
  rw [Set.ncard_eq_toFinset_card _ hfin]
  omega

private lemma isPolytope_subset_eq_affineSimplex_iff_ncard_extremePoints {Q : Set E}
    (hQ : IsPolytope Q) :
    (∃ s : Affine.Simplex ℝ E (Module.finrank ℝ (vectorSpan ℝ Q)), Q = s.closedSimplex) ↔
      (Q.extremePoints ℝ).ncard = Module.finrank ℝ (vectorSpan ℝ Q) + 1 := by
  classical
  have hfin : (Q.extremePoints ℝ).Finite := hQ.extremePoints_finite
  constructor
  · rintro ⟨s, hs⟩
    have hcard : (Q.extremePoints ℝ).ncard = Module.finrank ℝ (vectorSpan ℝ Q) + 1 := by
      nth_rw 1 [hs]
      rw [extremePoints_closedSimplex s, Set.ncard_range_of_injective s.independent.injective,
        Nat.card_fin]
    exact hcard
  · intro hcard
    let V : Finset E := hfin.toFinset
    have hVcoe : (V : Set E) = Q.extremePoints ℝ := hfin.coe_toFinset
    have hVcard : V.card = Module.finrank ℝ (vectorSpan ℝ Q) + 1 := by
      rwa [Set.ncard_eq_toFinset_card _ hfin] at hcard
    let e : Fin (Module.finrank ℝ (vectorSpan ℝ Q) + 1) ≃ V :=
      (finCongr hVcard.symm).trans V.equivFin.symm
    let p : Fin (Module.finrank ℝ (vectorSpan ℝ Q) + 1) → E := fun i ↦ (e i).val
    have hrange : Set.range p = Q.extremePoints ℝ := by
      rw [← hVcoe]
      ext x
      simp only [Set.mem_range, Finset.mem_coe, p]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    have hind : AffineIndependent ℝ p := by
      rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ p (Fintype.card_fin _),
        hrange, vectorSpan_extremePoints_eq hQ]
    refine ⟨⟨p, hind⟩, ?_⟩
    rw [Affine.Simplex.closedSimplex_def, hrange]
    exact hQ.convexHull_extremePoints

private lemma isPolytope_eq_convexHull_extremePoints_and_ncard_eq_iff {P : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) :
    IsSimplex P ↔ (P.extremePoints ℝ).ncard = Module.finrank ℝ E + 1 := by
  have hdim : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
    rw [vectorSpan_eq_top_of_interior_nonempty hPint, finrank_top]
  rw [isSimplex_iff_exists_affineSimplex_vectorSpan hPint,
    isPolytope_subset_eq_affineSimplex_iff_ncard_extremePoints hP, hdim]

end Helpers

/-! ### 2. Simplicial and simple polytopes -/

section SimplicialAndSimple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex polytope `P` is **simplicial** if every facet `F` of `P` is the closed simplex of
an `Affine.Simplex` of dimension `Module.finrank ℝ (vectorSpan ℝ F)`. -/
def IsSimplicialPolytope (P : Set E) : Prop :=
  IsPolytope P ∧ ∀ F : Set E, IsFacet P F →
    ∃ s : Affine.Simplex ℝ E (Module.finrank ℝ (vectorSpan ℝ F)), F = s.closedSimplex

/-- Definitional unfolding of `Convex.IsSimplicialPolytope`. -/
theorem isSimplicialPolytope_def (P : Set E) :
    IsSimplicialPolytope P = (IsPolytope P ∧ ∀ F : Set E, IsFacet P F →
      ∃ s : Affine.Simplex ℝ E (Module.finrank ℝ (vectorSpan ℝ F)), F = s.closedSimplex) := rfl

/-- Characterization of `Convex.IsSimplicialPolytope`. -/
@[simp, grind =]
theorem isSimplicialPolytope_iff {P : Set E} :
    IsSimplicialPolytope P ↔ IsPolytope P ∧ ∀ F : Set E, IsFacet P F →
      ∃ s : Affine.Simplex ℝ E (Module.finrank ℝ (vectorSpan ℝ F)), F = s.closedSimplex := Iff.rfl

/-- A convex polytope `P` is **simple** if every vertex `v ∈ P.extremePoints ℝ` lies in exactly
`Module.finrank ℝ (vectorSpan ℝ P)` facets of `P`. -/
def IsSimplePolytope (P : Set E) : Prop :=
  IsPolytope P ∧ ∀ v ∈ P.extremePoints ℝ,
    {F : Set E | IsFacet P F ∧ v ∈ F}.ncard = Module.finrank ℝ (vectorSpan ℝ P)

/-- Definitional unfolding of `Convex.IsSimplePolytope`. -/
theorem isSimplePolytope_def (P : Set E) :
    IsSimplePolytope P = (IsPolytope P ∧ ∀ v ∈ P.extremePoints ℝ,
      {F : Set E | IsFacet P F ∧ v ∈ F}.ncard = Module.finrank ℝ (vectorSpan ℝ P)) := rfl

/-- Characterization of `Convex.IsSimplePolytope`. -/
@[simp, grind =]
theorem isSimplePolytope_iff {P : Set E} :
    IsSimplePolytope P ↔ IsPolytope P ∧ ∀ v ∈ P.extremePoints ℝ,
      {F : Set E | IsFacet P F ∧ v ∈ F}.ncard = Module.finrank ℝ (vectorSpan ℝ P) := Iff.rfl

/-- Every simplicial polytope is a convex polytope. -/
theorem IsSimplicialPolytope.isPolytope {P : Set E} (hP : IsSimplicialPolytope P) : IsPolytope P :=
  hP.1

/-- Every simple polytope is a convex polytope. -/
theorem IsSimplePolytope.isPolytope {P : Set E} (hP : IsSimplePolytope P) : IsPolytope P :=
  hP.1

/-- Vertex-count characterization of simplicial polytopes: a convex polytope `P` is simplicial iff
every facet `F` of `P` has `Module.finrank ℝ (vectorSpan ℝ F) + 1` extreme points. -/
theorem isSimplicialPolytope_iff_ncard_extremePoints {P : Set E} :
    IsSimplicialPolytope P ↔ IsPolytope P ∧ ∀ F : Set E, IsFacet P F →
      (F.extremePoints ℝ).ncard = Module.finrank ℝ (vectorSpan ℝ F) + 1 :=
  and_congr_right fun hP ↦ forall₂_congr fun F hF ↦
    isPolytope_subset_eq_affineSimplex_iff_ncard_extremePoints (Q := F) (hP.of_isFace hF.isFace)

/-- Every facet of a simplicial polytope has `affineDim F + 1` extreme points. -/
theorem IsSimplicialPolytope.ncard_extremePoints_of_isFacet {P F : Set E}
    (hP : IsSimplicialPolytope P) (hF : IsFacet P F) :
    (F.extremePoints ℝ).ncard = Module.finrank ℝ (vectorSpan ℝ F) + 1 :=
  (isSimplicialPolytope_iff_ncard_extremePoints.mp hP).2 F hF

/-- Every simplex is a simplicial polytope. -/
theorem IsSimplex.isSimplicialPolytope [FiniteDimensional ℝ E] {K : Set E} (hK : IsSimplex K) :
    IsSimplicialPolytope K := by
  refine ⟨IsSimplex.isPolytope hK, fun F hF ↦ ?_⟩
  obtain ⟨s, hFs⟩ := IsSimplex.exists_affineSimplex_of_isFace hK hF.isFace hF.nonempty
  exact ⟨(affineDim_def F ▸ s), hFs⟩

private lemma finrank_vectorSpan_convexHull_image {n : ℕ} (s : Affine.Simplex ℝ E n)
    (I : Set (Fin (n + 1))) (hIne : I.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (s.points '' I))) + 1 = I.ncard := by
  classical
  let Ifin : Finset (Fin (n + 1)) := I.toFinite.toFinset
  have hIfin : (Ifin : Set (Fin (n + 1))) = I := Set.Finite.coe_toFinset _
  have hpos : 0 < Ifin.card := (Finset.coe_nonempty.mp (hIfin ▸ hIne)).card_pos
  let f : Ifin → E := s.points ∘ Function.Embedding.subtype _
  have hrange : Set.range f = s.points '' I := by
    ext x; simp only [Set.mem_range, Function.comp_apply, Function.Embedding.coe_subtype,
      Subtype.exists, Set.mem_image, ← hIfin, Finset.mem_coe, f]
    exact ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨k, hk, hkx⟩, fun ⟨k, hk, hkx⟩ ↦ ⟨k, hk, hkx⟩⟩
  have hfin := (s.independent.comp_embedding (Function.Embedding.subtype _)).finrank_vectorSpan
    (by rw [Fintype.card_coe]; exact (Nat.sub_add_cancel hpos).symm)
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, ← hrange]
  change Module.finrank ℝ (vectorSpan ℝ (Set.range f)) = Ifin.card - 1 at hfin
  rw [hfin, Set.ncard_eq_toFinset_card _ I.toFinite]
  have heq : I.toFinite.toFinset = Ifin := rfl
  rw [heq]; omega

/-- Every simplex is a simple polytope. -/
theorem IsSimplex.isSimplePolytope [FiniteDimensional ℝ E] {K : Set E} (hK : IsSimplex K) :
    IsSimplePolytope K := by
  classical
  refine ⟨IsSimplex.isPolytope hK, fun v hv ↦ ?_⟩
  obtain ⟨s, rfl⟩ := isSimplex_iff_of_finiteDimensional.mp hK
  have hdim : Module.finrank ℝ (vectorSpan ℝ s.closedSimplex) = Module.finrank ℝ E := by
    rw [Affine.Simplex.closedSimplex_def, ← direction_affineSpan, affineSpan_convexHull,
      s.affineSpan_eq_top rfl, AffineSubspace.direction_top, finrank_top]
  rw [hdim]
  rw [extremePoints_closedSimplex s] at hv
  obtain ⟨i₀, rfl⟩ := hv
  let f : {j : Fin (Module.finrank ℝ E + 1) // j ≠ i₀} → Set E :=
    fun j ↦ convexHull ℝ (s.points '' ({j.val}ᶜ : Set (Fin (Module.finrank ℝ E + 1))))
  have hmem_iff (j k : Fin (Module.finrank ℝ E + 1)) :
      s.points k ∈ convexHull ℝ (s.points '' ({j}ᶜ : Set (Fin (Module.finrank ℝ E + 1)))) ↔
        k ≠ j := by
    refine ⟨fun hk hkj ↦ ?_, fun hkj ↦ subset_convexHull ℝ _ ⟨k, hkj, rfl⟩⟩
    subst hkj
    have hface := (isFace_closedSimplex_iff s).mpr ⟨{k}ᶜ, rfl⟩
    have hke : s.points k ∈
        (convexHull ℝ (s.points '' ({k}ᶜ : Set _))).extremePoints ℝ := by
      rw [hface.extremePoints_eq]
      exact ⟨by rw [extremePoints_closedSimplex s]; exact ⟨k, rfl⟩, hk⟩
    obtain ⟨m, hm, hmk⟩ := extremePoints_convexHull_subset hke
    exact hm (s.independent.injective hmk)
  have hfacets_bij : {F : Set E | IsFacet s.closedSimplex F ∧ s.points i₀ ∈ F} =
      f '' Set.univ := by
    ext F
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, Subtype.exists, f]
    constructor
    · rintro ⟨hF, hi₀F⟩
      obtain ⟨I, rfl⟩ := (isFace_closedSimplex_iff s).mp hF.isFace
      have hIne : I.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        have := hF.nonempty; simp [h] at this
      have hIcard : I.ncard = Module.finrank ℝ E := by
        have h1 := finrank_vectorSpan_convexHull_image s I hIne
        have h2 := hF.finrank_vectorSpan
        rw [hdim] at h2; omega
      have hcompl : (Iᶜ : Set (Fin (Module.finrank ℝ E + 1))).ncard = 1 := by
        have hdiff := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ I)
        rw [Set.ncard_univ, Nat.card_fin, ← Set.compl_eq_univ_sdiff, hIcard] at hdiff
        omega
      obtain ⟨j, hj⟩ := Set.ncard_eq_one.mp hcompl
      have hjnot : j ∉ I := by
        have hmem : j ∈ Iᶜ := by rw [hj]; exact Set.mem_singleton j
        exact hmem
      have hIeq : I = ({j}ᶜ : Set (Fin (Module.finrank ℝ E + 1))) := by
        ext k; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        refine ⟨fun hk hkj ↦ hjnot (hkj ▸ hk), fun hne ↦ by_contra fun hkI ↦ hne ?_⟩
        have hmem : k ∈ Iᶜ := hkI
        rwa [hj, Set.mem_singleton_iff] at hmem
      have hjne : j ≠ i₀ := fun hji ↦ hjnot <| by
        subst hji
        have hke : s.points j ∈ (convexHull ℝ (s.points '' I)).extremePoints ℝ := by
          rw [hF.isFace.extremePoints_eq]
          exact ⟨by rw [extremePoints_closedSimplex s]; exact ⟨j, rfl⟩, hi₀F⟩
        obtain ⟨k, hkI, hkj⟩ := extremePoints_convexHull_subset hke
        exact s.independent.injective hkj ▸ hkI
      exact ⟨j, hjne, hIeq ▸ rfl⟩
    · rintro ⟨j, hjne, rfl⟩
      have hface := (isFace_closedSimplex_iff s).mpr ⟨{j}ᶜ, rfl⟩
      have hIne : ({j}ᶜ : Set (Fin (Module.finrank ℝ E + 1))).Nonempty := ⟨i₀, hjne.symm⟩
      have hdim_face :
          Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (s.points '' ({j}ᶜ : Set _)))) + 1 =
            Module.finrank ℝ E := by
        have h1 := finrank_vectorSpan_convexHull_image s ({j}ᶜ : Set _) hIne
        have hdiff := Set.ncard_sdiff_add_ncard_of_subset
          (Set.singleton_subset_iff.mpr (Set.mem_univ j))
        rw [Set.ncard_univ, Nat.card_fin, Set.ncard_singleton, ← Set.compl_eq_univ_sdiff] at hdiff
        omega
      rw [isFacet_iff_finrank_vectorSpan, hdim]
      exact ⟨⟨hface, ⟨s.points i₀, (hmem_iff j i₀).mpr hjne.symm⟩, hdim_face⟩,
        (hmem_iff j i₀).mpr hjne.symm⟩
  have hinj : Set.InjOn f Set.univ := by
    rintro ⟨j₁, hj₁⟩ _ ⟨j₂, hj₂⟩ _ heq
    ext1; by_contra hne12
    have heq' : convexHull ℝ (s.points '' ({j₁}ᶜ : Set _)) =
        convexHull ℝ (s.points '' ({j₂}ᶜ : Set _)) := heq
    have hmem : s.points j₁ ∈ convexHull ℝ (s.points '' ({j₁}ᶜ : Set _)) := by
      rw [heq']; exact (hmem_iff j₂ j₁).mpr fun h ↦ hne12 (by simpa using h)
    exact (hmem_iff j₁ j₁).mp hmem rfl
  rw [hfacets_bij, hinj.ncard_image, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_fin]
  simp

private lemma isSimplicialPolytope_image_affineEquiv_mp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : E ≃ᵃ[ℝ] F)
    {P : Set E} (hP : IsSimplicialPolytope P) : IsSimplicialPolytope (e '' P) := by
  rw [isSimplicialPolytope_iff_ncard_extremePoints] at hP ⊢
  refine ⟨isPolytope_image_affineEquiv e hP.1, fun Q' hQ' ↦ ?_⟩
  let Q := e.symm '' Q'
  have hQ : IsFacet P Q := by
    have h := (isFacet_image_affineEquiv e.symm (e '' P) Q').mpr hQ'
    rwa [affineEquiv_symm_image_image e P] at h
  have hQQ' : e '' Q = Q' := affineEquiv_image_symm_image e Q'
  have heq := hP.2 Q hQ
  rwa [← hQQ', ← affineEquiv_image_extremePoints' e Q, Set.ncard_image_of_injective _ e.injective,
    finrank_vectorSpan_image_affineEquiv e Q]

/-- In finite-dimensional real normed spaces, affine equivalences preserve and reflect
`Convex.IsSimplicialPolytope`. -/
theorem isSimplicialPolytope_image_affineEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : E ≃ᵃ[ℝ] F) (P : Set E) :
    IsSimplicialPolytope (e '' P) ↔ IsSimplicialPolytope P :=
  ⟨fun h ↦ affineEquiv_symm_image_image e P ▸ isSimplicialPolytope_image_affineEquiv_mp e.symm h,
   isSimplicialPolytope_image_affineEquiv_mp e⟩

/-- Translation preserves and reflects `Convex.IsSimplicialPolytope`. -/
theorem isSimplicialPolytope_vadd [FiniteDimensional ℝ E] (v : E) (P : Set E) :
    IsSimplicialPolytope (v +ᵥ P) ↔ IsSimplicialPolytope P := by
  rw [← vaddConst_image v P]
  exact isSimplicialPolytope_image_affineEquiv (AffineEquiv.vaddConst ℝ v) P

/-- Linear isometry equivalences preserve and reflect `Convex.IsSimplicialPolytope`. -/
theorem isSimplicialPolytope_image_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (P : Set E) :
    IsSimplicialPolytope (e '' P) ↔ IsSimplicialPolytope P :=
  isSimplicialPolytope_image_affineEquiv e.toLinearEquiv.toAffineEquiv P

private lemma isSimplePolytope_image_affineEquiv_mp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : E ≃ᵃ[ℝ] F)
    {P : Set E} (hP : IsSimplePolytope P) : IsSimplePolytope (e '' P) := by
  rw [isSimplePolytope_iff] at hP ⊢
  refine ⟨isPolytope_image_affineEquiv e hP.1, fun w hw ↦ ?_⟩
  obtain ⟨v, rfl⟩ := e.surjective w
  have hv : v ∈ P.extremePoints ℝ := by
    rwa [← affineEquiv_image_extremePoints' e P, e.injective.mem_set_image] at hw
  have hbij : {G : Set F | IsFacet (e '' P) G ∧ e v ∈ G} =
      (Set.image e) '' {H : Set E | IsFacet P H ∧ v ∈ H} := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun ⟨hG, hvG⟩ ↦ ⟨e.symm '' G, ⟨?_, ⟨e v, hvG, e.symm_apply_apply v⟩⟩,
        affineEquiv_image_symm_image e G⟩,
      fun ⟨H, ⟨hH, hvH⟩, hHG⟩ ↦ hHG ▸ ⟨(isFacet_image_affineEquiv e P H).mpr hH, ⟨v, hvH, rfl⟩⟩⟩
    have h := (isFacet_image_affineEquiv e.symm (e '' P) G).mpr hG
    rwa [affineEquiv_symm_image_image e P] at h
  rw [hbij, Set.ncard_image_of_injective _ (Set.image_injective.mpr e.injective),
    finrank_vectorSpan_image_affineEquiv e P]
  exact hP.2 v hv

/-- In finite-dimensional real normed spaces, affine equivalences preserve and reflect
`Convex.IsSimplePolytope`. -/
theorem isSimplePolytope_image_affineEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : E ≃ᵃ[ℝ] F) (P : Set E) :
    IsSimplePolytope (e '' P) ↔ IsSimplePolytope P :=
  ⟨fun h ↦ affineEquiv_symm_image_image e P ▸ isSimplePolytope_image_affineEquiv_mp e.symm h,
   isSimplePolytope_image_affineEquiv_mp e⟩

/-- Translation preserves and reflects `Convex.IsSimplePolytope`. -/
theorem isSimplePolytope_vadd [FiniteDimensional ℝ E] (v : E) (P : Set E) :
    IsSimplePolytope (v +ᵥ P) ↔ IsSimplePolytope P := by
  rw [← vaddConst_image v P]
  exact isSimplePolytope_image_affineEquiv (AffineEquiv.vaddConst ℝ v) P

/-- Linear isometry equivalences preserve and reflect `Convex.IsSimplePolytope`. -/
theorem isSimplePolytope_image_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (P : Set E) :
    IsSimplePolytope (e '' P) ↔ IsSimplePolytope P :=
  isSimplePolytope_image_affineEquiv e.toLinearEquiv.toAffineEquiv P

end SimplicialAndSimple

/-! ### 3. Polar duality without centroid assumption -/

section PolarDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isCompactPolyhedron_oneSidedPolar_of_zero_mem_interior {P : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    IsCompactPolyhedron (InnerProductSpace.oneSidedPolar P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  let P := convexHull ℝ (S : Set E)
  let K : ConvexBody E := ⟨P, convex_convexHull ℝ (S : Set E),
    S.finite_toSet.isCompact_convexHull ℝ, ⟨0, interior_subset h0⟩⟩
  have hcomp : IsCompact (InnerProductSpace.oneSidedPolar P) := K.isCompact_oneSidedPolar h0
  let g : S → (E →ᴬ[ℝ] ℝ) := fun s ↦
    { toFun := fun y ↦ ⟪s.val, y⟫ - 1
      linear := (innerSL ℝ s.val).toLinearMap
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          inner_add_right]
        abel
      cont := ((innerSL ℝ s.val).continuous.sub continuous_const) }
  have hpres : InnerProductSpace.oneSidedPolar P = {y : E | ∀ s : S, g s y ≤ 0} := by
    ext y
    dsimp [P]
    rw [InnerProductSpace.oneSidedPolar_convexHull, InnerProductSpace.mem_oneSidedPolar]
    simp only [Finset.mem_coe, Subtype.forall]
    exact forall₂_congr fun x _ ↦
      show ⟪x, y⟫ ≤ 1 ↔ ⟪x, y⟫ - 1 ≤ 0 by exact sub_nonpos.symm
  refine ⟨⟨0, InnerProductSpace.zero_mem_oneSidedPolar P⟩, hcomp, ?_⟩
  rw [hpres]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- For a convex polytope `P` and any face `F` of `P`, `dualFace P° F` is a face of `P°`. -/
theorem isFace_dualFace_of_isPolytope {P F : Set E} (hP : IsPolytope P) (hF : IsFace P F) :
    IsFace (InnerProductSpace.oneSidedPolar P)
      (dualFace (InnerProductSpace.oneSidedPolar P) F) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  let P := convexHull ℝ (S : Set E)
  let P' := InnerProductSpace.oneSidedPolar P
  let T : Finset E := S.filter (· ∈ F)
  have hF_eq : F = convexHull ℝ (T : Set E) := by
    refine Subset.antisymm ?_
      (convexHull_min (fun _ hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
        (hF.convex (convex_convexHull ℝ (S : Set E))))
    rw [show (T : Set E) = (S : Set E) ∩ F from by ext; simp [T]]
    exact fun _ hx ↦ hF.isExtreme.convexHull_inter_subset Subset.rfl ⟨hF.subset hx, hx⟩
  have hT_sub : (T : Set E) ⊆ P :=
    (Finset.coe_subset.mpr (Finset.filter_subset _ S)).trans (subset_convexHull ℝ (S : Set E))
  have hP'_sub : P' ⊆ InnerProductSpace.oneSidedPolar (convexHull ℝ (T : Set E)) :=
    InnerProductSpace.oneSidedPolar_antitone
      (convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ S)))
  have h_df_eq : dualFace P' F = dualFace P' (T : Set E) := by
    nth_rw 1 [hF_eq]
    exact dualFace_convexHull P' (T : Set E) hP'_sub
  intro h_ne
  obtain ⟨y₀, hy₀⟩ := h_ne
  rw [h_df_eq] at hy₀ ⊢
  let b : E := ∑ x ∈ T, x
  refine ⟨innerSL ℝ b, ?_⟩
  ext y
  simp only [mem_dualFace_iff, Finset.mem_coe, Set.mem_ofPred_eq, innerSL_apply_apply]
  rw [and_congr_right_iff]
  intro hyP'
  refine ⟨fun hy z hzP' ↦ ?_, fun hy x hxT ↦ ?_⟩
  · dsimp [b]; rw [sum_inner, sum_inner]
    refine Finset.sum_le_sum fun x hxT ↦ ?_
    rw [hy x hxT]
    exact InnerProductSpace.mem_oneSidedPolar.mp hzP' x (hT_sub hxT)
  · have h_le : ∀ w ∈ T, ⟪w, y⟫ ≤ 1 := fun w hw ↦
      InnerProductSpace.mem_oneSidedPolar.mp hyP' w (hT_sub hw)
    have h_sum_ge : ∑ _w ∈ T, (1 : ℝ) ≤ ∑ w ∈ T, ⟪w, y⟫ := by
      have h_zy : ⟪b, y₀⟫ ≤ ⟪b, y⟫ := hy y₀ hy₀.1
      dsimp [b] at h_zy; rw [sum_inner, sum_inner] at h_zy
      have hy₀_sum : ∑ w ∈ T, ⟪w, y₀⟫ = ∑ _w ∈ T, (1 : ℝ) :=
        Finset.sum_congr rfl fun w hw ↦ hy₀.2 w hw
      linarith
    exact (Finset.sum_eq_sum_iff_of_le h_le).mp
      (le_antisymm (Finset.sum_le_sum h_le) h_sum_ge) x hxT

variable [FiniteDimensional ℝ E]

/-- For any convex polytope `P` in a finite-dimensional real inner product space with
`0 ∈ interior P`, the one-sided polar `P°` is a convex polytope, `0 ∈ interior P°`, and
`(P°)° = P`. -/
theorem isPolytope_oneSidedPolar_of_zero_mem_interior {P : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    IsPolytope (InnerProductSpace.oneSidedPolar P) ∧
      (0 : E) ∈ interior (InnerProductSpace.oneSidedPolar P) ∧
      InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar P) = P := by
  let K : ConvexBody E := ⟨P, hP.convex, hP.isCompact, ⟨0, interior_subset h0⟩⟩
  have hpoly' : IsPolytope (InnerProductSpace.oneSidedPolar P) :=
    (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      (isCompactPolyhedron_oneSidedPolar_of_zero_mem_interior hP h0)).2
  have h0' : (0 : E) ∈ interior (InnerProductSpace.oneSidedPolar P) := by
    have h := K.zero_mem_interior_polarBody h0
    rwa [ConvexBody.coe_polarBody] at h
  have hbidual : InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar P) = P :=
    InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
      hP.isCompact.isClosed hP.convex (interior_subset h0)
  exact ⟨hpoly', h0', hbidual⟩

/-- Under `0 ∈ interior Q`, the double dual face `dualFace Q (dualFace Q° F)` recovers every face
`F` of `Q`. -/
theorem dualFace_dualFace_of_zero_mem_interior {Q F : Set E}
    (hQ : IsPolytope Q) (h0Q : (0 : E) ∈ interior Q) (hF : IsFace Q F) :
    dualFace Q (dualFace (InnerProductSpace.oneSidedPolar Q) F) = F := by
  let Q' := InnerProductSpace.oneSidedPolar Q
  have hQ0 : (0 : E) ∈ Q := interior_subset h0Q
  have hQ'0 : (0 : E) ∈ Q' := InnerProductSpace.zero_mem_oneSidedPolar Q
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · ext x; simp only [dualFace_empty, mem_dualFace_iff, Set.mem_empty_iff_false, iff_false,
      not_and, not_forall]; exact fun _ ↦ ⟨0, hQ'0, by simp⟩
  by_cases hFQ : F = Q
  · subst hFQ; ext x; simp only [mem_dualFace_iff, and_iff_left_iff_imp]
    intro _ y ⟨_, hy⟩; simpa using hy 0 hQ0
  obtain ⟨u, huF⟩ := (isFace_iff_exists_supportFaceSet hF_ne).mp hF
  obtain ⟨x₀, hx₀⟩ := hF_ne
  have hx₀_pair : x₀ ∈ Q ∧ ∀ z ∈ Q, ⟪z, u⟫ ≤ ⟪x₀, u⟫ := by
    rwa [huF, mem_supportFaceSet_iff] at hx₀
  let m : ℝ := ⟪x₀, u⟫
  have hm_pos : 0 < m := by
    have hu_ne : u ≠ 0 := fun h0 ↦ hFQ (by rw [huF, h0, supportFaceSet_zero])
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h0Q
    let t : ℝ := r / (2 * (‖u‖ + 1))
    have ht : 0 < t := div_pos hr (by positivity)
    have hmem : t • u ∈ Q := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖u‖ + 1))]
      nlinarith [norm_nonneg u]
    have hle := hx₀_pair.2 (t • u) hmem
    rw [real_inner_smul_left] at hle
    exact lt_of_lt_of_le (mul_pos ht (real_inner_self_pos.mpr hu_ne)) hle
  let y₀ : E := m⁻¹ • u
  have hy₀_mem : y₀ ∈ dualFace Q' F := by
    refine ⟨InnerProductSpace.mem_oneSidedPolar.mpr fun z hz ↦ ?_, fun x hx ↦ ?_⟩
    · rw [real_inner_smul_right]
      exact (inv_mul_le_iff₀ hm_pos).mpr (by linarith [hx₀_pair.2 z hz])
    · have hx_pair : x ∈ Q ∧ ∀ z ∈ Q, ⟪z, u⟫ ≤ ⟪x, u⟫ := by
        rwa [huF, mem_supportFaceSet_iff] at hx
      have h_lx : ⟪x, u⟫ = m := le_antisymm (hx₀_pair.2 x hx_pair.1) (hx_pair.2 x₀ hx₀_pair.1)
      rw [real_inner_smul_right, h_lx, inv_mul_cancel₀ hm_pos.ne']
  ext x
  refine ⟨fun ⟨hxQ, hx_df⟩ ↦ ?_, fun hxF ↦ ?_⟩
  · have h_eq1 := hx_df y₀ hy₀_mem
    rw [real_inner_smul_left, real_inner_comm] at h_eq1
    have h_lx : ⟪x, u⟫ = m := by
      have := congrArg (m * ·) h_eq1
      rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul, mul_one] at this
    rw [huF, mem_supportFaceSet_iff]
    exact ⟨hxQ, fun z hz ↦ h_lx ▸ hx₀_pair.2 z hz⟩
  · have hx_pair : x ∈ Q ∧ ∀ z ∈ Q, ⟪z, u⟫ ≤ ⟪x, u⟫ := by
      rwa [huF, mem_supportFaceSet_iff] at hxF
    exact ⟨hx_pair.1, fun y hy ↦ by rw [real_inner_comm]; exact hy.2 x hxF⟩

/-- **Polar face-lattice anti-isomorphism** for any polytope `P` with `0 ∈ interior P`: the
dual-face map `F ↦ dualFace P° F` is an order isomorphism from faces of `P` to the order dual
of faces of `P°`. -/
noncomputable def dualFaceOrderIsoOfZeroMemInterior {P : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    {F : Set E // IsFace P F} ≃o
      {F' : Set E // IsFace (InnerProductSpace.oneSidedPolar P) F'}ᵒᵈ where
  toFun F := OrderDual.toDual ⟨dualFace (InnerProductSpace.oneSidedPolar P) F.val,
    isFace_dualFace_of_isPolytope hP F.property⟩
  invFun F' := ⟨dualFace P (OrderDual.ofDual F').val, by
    obtain ⟨hP'_poly, -, hP''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
    have hF' := isFace_dualFace_of_isPolytope hP'_poly (OrderDual.ofDual F').property
    rwa [hP''] at hF'⟩
  left_inv F := Subtype.ext <| dualFace_dualFace_of_zero_mem_interior hP h0 F.property
  right_inv F' := by
    apply OrderDual.ofDual.injective
    refine Subtype.ext ?_
    obtain ⟨hP'_poly, h0', hP''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
    have h := dualFace_dualFace_of_zero_mem_interior hP'_poly h0' (OrderDual.ofDual F').property
    rwa [hP''] at h
  map_rel_iff' {F₁ F₂} := by
    change dualFace (InnerProductSpace.oneSidedPolar P) F₂.val ⊆
        dualFace (InnerProductSpace.oneSidedPolar P) F₁.val ↔ F₁.val ⊆ F₂.val
    refine ⟨fun hsub ↦ ?_, fun hle ↦ dualFace_antitone (InnerProductSpace.oneSidedPolar P) hle⟩
    have hrev := dualFace_antitone P hsub
    rwa [dualFace_dualFace_of_zero_mem_interior hP h0 F₁.property,
      dualFace_dualFace_of_zero_mem_interior hP h0 F₂.property] at hrev

@[simp] theorem dualFaceOrderIsoOfZeroMemInterior_apply {P : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) (F : {F : Set E // IsFace P F}) :
    (OrderDual.ofDual (dualFaceOrderIsoOfZeroMemInterior hP h0 F)).val =
      dualFace (InnerProductSpace.oneSidedPolar P) F.val := rfl

@[simp] theorem dualFaceOrderIsoOfZeroMemInterior_symm_apply {P : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (F' : {F' : Set E // IsFace (InnerProductSpace.oneSidedPolar P) F'}ᵒᵈ) :
    ((dualFaceOrderIsoOfZeroMemInterior hP h0).symm F').val =
      dualFace P (OrderDual.ofDual F').val := rfl

private lemma mem_extremePoints_iff_isFace_singleton {P : Set E} (hP : IsPolytope P) {v : E} :
    v ∈ P.extremePoints ℝ ↔ IsFace P {v} := by
  rw [hP.isFace_iff_isExtreme (convex_singleton v), isExtreme_singleton]

private lemma isFace_eq_singleton_iff_minimal {P F : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) (hFne : F.Nonempty) :
    (∃ v ∈ P.extremePoints ℝ, F = {v}) ↔
      ∀ G : Set E, IsFace P G → G.Nonempty → G ⊆ F → G = F := by
  constructor
  · rintro ⟨v, -, hFv⟩ G _ hGne hGF
    subst hFv
    obtain ⟨w, hwG⟩ := hGne
    exact Subset.antisymm hGF (singleton_subset_iff.mpr ((hGF hwG) ▸ hwG))
  · intro hmin
    have hFext_ne : (F.extremePoints ℝ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hFeq := (hP.of_isFace hF).convexHull_extremePoints
      rw [h, convexHull_empty] at hFeq
      exact hFne.ne_empty hFeq
    obtain ⟨v, hvF⟩ := hFext_ne
    have hvP : v ∈ P.extremePoints ℝ := (hF.extremePoints_eq ▸ hvF).1
    exact ⟨v, hvP, (hmin {v} ((mem_extremePoints_iff_isFace_singleton hP).mp hvP)
      (singleton_nonempty v) (singleton_subset_iff.mpr (hF.extremePoints_eq ▸ hvF).2)).symm⟩

private lemma isFacet_iff_maximal_proper_face {P F : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) (hFne : F.Nonempty) (hFP : F ≠ P) :
    IsFacet P F ↔ ∀ G : Set E, IsFace P G → G ≠ P → F ⊆ G → G = F := by
  refine ⟨fun hFac G hG hGP hFG ↦ by_contra fun hGF ↦ ?_, fun hmax ↦ ?_⟩
  · have hFdisj : Disjoint (intrinsicInterior ℝ F) (intrinsicInterior ℝ G) := by
      rw [Set.disjoint_left]
      intro x hxF hxG
      have hFGexp : IsExposed ℝ G F := by
        simpa [Set.inter_eq_left.mpr hFG] using hF.inter_of_subset hG.subset
      exact hGF (hFGexp.eq_of_mem_intrinsicInterior (intrinsicInterior_subset hxF) hxG).symm
    have hGdisj : Disjoint (intrinsicInterior ℝ G) (intrinsicInterior ℝ P) := by
      rw [Set.disjoint_left]
      intro x hxG hxP
      exact hGP (hG.eq_of_mem_intrinsicInterior (intrinsicInterior_subset hxG) hxP)
    have hdim_lt := TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior
      (hF.convex hP.convex) hFne hFG hFdisj
    have hG_lt := TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior
      (hG.convex hP.convex) (hFne.mono hFG) hG.subset hGdisj
    have hfac := hFac.finrank_vectorSpan
    omega
  · obtain ⟨H, hH, hFH⟩ := exists_isFacet_superset hP hF hFne hFP
    exact (hmax H hH.isFace hH.ne hFH) ▸ hH

/-- Under polar duality for `0 ∈ interior P` in a nontrivial space, the dual face of a vertex
`{v}` is a facet of `P°`. -/
theorem isFacet_dualFace_singleton_of_mem_extremePoints [Nontrivial E] {P : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) {v : E} (hv : v ∈ P.extremePoints ℝ) :
    IsFacet (InnerProductSpace.oneSidedPolar P)
      (dualFace (InnerProductSpace.oneSidedPolar P) {v}) := by
  let P' := InnerProductSpace.oneSidedPolar P
  obtain ⟨hP'_poly, h0', hP''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  have hv_face : IsFace P {v} := (mem_extremePoints_iff_isFace_singleton hP).mp hv
  have hv'_face : IsFace P' (dualFace P' {v}) := isFace_dualFace_of_isPolytope hP hv_face
  have hv'_ne_self : dualFace P' {v} ≠ P' := fun heq ↦ by
    have hinv := congrArg (dualFace P) heq
    rw [dualFace_dualFace_of_zero_mem_interior hP h0 hv_face] at hinv
    have h0P' : (0 : E) ∈ P' := InnerProductSpace.zero_mem_oneSidedPolar P
    have hdp : dualFace P P' = ∅ := by
      ext x; simp only [mem_dualFace_iff, Set.mem_empty_iff_false, iff_false, not_and, not_forall]
      exact fun _ ↦ ⟨0, h0P', by simp⟩
    exact (Set.singleton_nonempty v).ne_empty (hinv.trans hdp)
  have hv'_ne_empty : (dualFace P' {v}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hinv := dualFace_dualFace_of_zero_mem_interior hP h0 hv_face
    rw [hemp, dualFace_empty] at hinv
    have h0P : (0 : E) ∈ P := interior_subset h0
    rw [hinv] at h0P
    have h0_ext : (0 : E) ∈ P.extremePoints ℝ := (mem_singleton_iff.mp h0P).symm ▸ hv
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h0
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    let t : ℝ := r / (2 * (‖w‖ + 1))
    have ht : 0 < t := div_pos hr (by positivity)
    have hw1 : t • w ∈ P := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖w‖ + 1))]
      nlinarith [norm_nonneg w]
    have hw2 : -(t • w) ∈ P := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖w‖ + 1))]
      nlinarith [norm_nonneg w]
    have heq0 := h0_ext.2 hw1 hw2 ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have htw0 : t • w = 0 := by
      have h2 : (2 : ℝ) • (t • w) = 0 := by
        rw [two_smul]
        simp [← heq0]
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    exact hw ((smul_eq_zero.mp htw0).resolve_left ht.ne')
  rw [isFacet_iff_maximal_proper_face hP'_poly hv'_face hv'_ne_empty hv'_ne_self]
  intro G' hG' hG'P hsub
  let G := dualFace P G'
  have hG_sub : G ⊆ {v} := by
    have h := dualFace_antitone P hsub
    rwa [dualFace_dualFace_of_zero_mem_interior hP h0 hv_face] at h
  have hG_ne : G.Nonempty := by
    by_contra hGemp
    rw [Set.not_nonempty_iff_eq_empty] at hGemp
    have hinv := dualFace_dualFace_of_zero_mem_interior hP'_poly h0' hG'
    rw [hP''] at hinv
    change dualFace P' (dualFace P G') = G' at hinv
    rw [show dualFace P G' = G from rfl, hGemp, dualFace_empty] at hinv
    exact hG'P hinv.symm
  obtain ⟨w, hwG⟩ := hG_ne
  have hGeq : G = {v} := Subset.antisymm hG_sub (singleton_subset_iff.mpr ((hG_sub hwG) ▸ hwG))
  have hG'eq := dualFace_dualFace_of_zero_mem_interior hP'_poly h0' hG'
  rw [hP''] at hG'eq
  rw [← hG'eq, show dualFace P G' = G from rfl, hGeq]

/-- Under polar duality for `0 ∈ interior P`, the dual face of a facet `F` of `P` is a singleton
`{v}` for a unique vertex `v ∈ P°.extremePoints ℝ`. -/
theorem exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet {P F : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) (hF : IsFacet P F) :
    ∃ v ∈ (InnerProductSpace.oneSidedPolar P).extremePoints ℝ,
      dualFace (InnerProductSpace.oneSidedPolar P) F = {v} := by
  let P' := InnerProductSpace.oneSidedPolar P
  obtain ⟨hP'_poly, h0', hP''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  have hF'_face : IsFace P' (dualFace P' F) := isFace_dualFace_of_isPolytope hP hF.isFace
  have hF'_ne : (dualFace P' F).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hinv := dualFace_dualFace_of_zero_mem_interior hP h0 hF.isFace
    rw [hemp, dualFace_empty] at hinv
    exact hF.ne hinv.symm
  rw [isFace_eq_singleton_iff_minimal hP'_poly hF'_face hF'_ne]
  intro G' hG' hG'ne hG'F'
  let G := dualFace P G'
  have hG_face : IsFace P G := by
    have h := isFace_dualFace_of_isPolytope hP'_poly hG'
    rwa [hP''] at h
  have hFG : F ⊆ G := by
    have h := dualFace_antitone P hG'F'
    rwa [dualFace_dualFace_of_zero_mem_interior hP h0 hF.isFace] at h
  have hGP : G ≠ P := fun hGP' ↦ by
    have hG'eq := dualFace_dualFace_of_zero_mem_interior hP'_poly h0' hG'
    rw [hP''] at hG'eq
    change dualFace P' G = G' at hG'eq
    have hdp : dualFace P' P = ∅ := by
      ext y; simp only [mem_dualFace_iff, Set.mem_empty_iff_false, iff_false, not_and, not_forall]
      exact fun _ ↦ ⟨0, interior_subset h0, by simp⟩
    rw [hGP', hdp] at hG'eq
    exact hG'ne.ne_empty hG'eq.symm
  have hGF : G = F :=
    (isFacet_iff_maximal_proper_face hP hF.isFace hF.nonempty hF.ne).mp hF G hG_face hGP hFG
  have hG'eq := dualFace_dualFace_of_zero_mem_interior hP'_poly h0' hG'
  rw [hP''] at hG'eq
  change dualFace P' G = G' at hG'eq
  rw [← hG'eq, hGF]

/-- **Polar duality between simple and simplicial polytopes**: for a convex polytope `P` with
`0 ∈ interior P`, `P°` is simplicial if and only if `P` is simple. -/
theorem isSimplicialPolytope_oneSidedPolar_iff_isSimplePolytope {P : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    IsSimplicialPolytope (InnerProductSpace.oneSidedPolar P) ↔ IsSimplePolytope P := by
  classical
  let P' := InnerProductSpace.oneSidedPolar P
  obtain ⟨hP'_poly, h0', hP''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  by_cases hN : Nontrivial E
  · have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
      rw [vectorSpan_eq_top_of_interior_nonempty ⟨0, h0⟩, finrank_top]
    have hdimP' : Module.finrank ℝ (vectorSpan ℝ P') = Module.finrank ℝ E := by
      rw [vectorSpan_eq_top_of_interior_nonempty ⟨0, h0'⟩, finrank_top]
    have hinc (v : E) (hv : v ∈ P.extremePoints ℝ) (G : Set E) (hG : IsFace P G) :
        v ∈ G ↔ dualFace P' G ⊆ dualFace P' {v} := by
      refine ⟨fun hvG ↦ dualFace_antitone P' (singleton_subset_iff.mpr hvG), fun hsub ↦ ?_⟩
      have hrev := dualFace_antitone P hsub
      rw [dualFace_dualFace_of_zero_mem_interior hP h0 hG,
        dualFace_dualFace_of_zero_mem_interior hP h0
          ((mem_extremePoints_iff_isFace_singleton hP).mp hv)] at hrev
      exact hrev (mem_singleton v)
    have hcard_dual (v : E) (hv : v ∈ P.extremePoints ℝ) :
        ((dualFace P' {v}).extremePoints ℝ).ncard =
          {F : Set E | IsFacet P F ∧ v ∈ F}.ncard := by
      have hv'_face : IsFace P' (dualFace P' {v}) :=
        isFace_dualFace_of_isPolytope hP ((mem_extremePoints_iff_isFace_singleton hP).mp hv)
      have hbij : {F : Set E | IsFacet P F ∧ v ∈ F} =
          (fun w : E ↦ dualFace P {w}) '' (dualFace P' {v}).extremePoints ℝ := by
        ext F
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨hF, hvF⟩
          obtain ⟨w, hw_ext, hw_eq⟩ :=
            exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP h0 hF
          have hw_in_v' : w ∈ dualFace P' {v} :=
            (hinc v hv F hF.isFace).mp hvF (by rw [hw_eq]; exact mem_singleton w)
          have hinv := dualFace_dualFace_of_zero_mem_interior hP h0 hF.isFace
          exact ⟨w, hv'_face.extremePoints_eq ▸ ⟨hw_ext, hw_in_v'⟩, by rw [← hinv, hw_eq]⟩
        · rintro ⟨w, hw_ext_v', rfl⟩
          have hw_ext : w ∈ P'.extremePoints ℝ := (hv'_face.extremePoints_eq ▸ hw_ext_v').1
          have hw_in_v' : w ∈ dualFace P' {v} := (hv'_face.extremePoints_eq ▸ hw_ext_v').2
          have hF_fac : IsFacet P (dualFace P {w}) := by
            have h := isFacet_dualFace_singleton_of_mem_extremePoints hP'_poly h0' hw_ext
            rwa [hP''] at h
          refine ⟨hF_fac, ?_⟩
          have hrev := dualFace_antitone P (singleton_subset_iff.mpr hw_in_v')
          rw [dualFace_dualFace_of_zero_mem_interior hP h0
            ((mem_extremePoints_iff_isFace_singleton hP).mp hv)] at hrev
          exact hrev (mem_singleton v)
      have hinj : Set.InjOn (fun w : E ↦ dualFace P {w}) ((dualFace P' {v}).extremePoints ℝ) := by
        intro w₁ hw₁ w₂ hw₂ heq
        have hw₁_ext : w₁ ∈ P'.extremePoints ℝ := (hv'_face.extremePoints_eq ▸ hw₁).1
        have hw₂_ext : w₂ ∈ P'.extremePoints ℝ := (hv'_face.extremePoints_eq ▸ hw₂).1
        have h1 := dualFace_dualFace_of_zero_mem_interior hP'_poly h0'
          ((mem_extremePoints_iff_isFace_singleton hP'_poly).mp hw₁_ext)
        have h2 := dualFace_dualFace_of_zero_mem_interior hP'_poly h0'
          ((mem_extremePoints_iff_isFace_singleton hP'_poly).mp hw₂_ext)
        rw [hP''] at h1 h2
        have heq' := congrArg (dualFace P') heq
        rw [h1, h2] at heq'
        exact singleton_eq_singleton_iff.mp heq'
      rw [hbij, hinj.ncard_image]
    rw [isSimplicialPolytope_iff_ncard_extremePoints, isSimplePolytope_iff]
    refine ⟨fun ⟨_, hsimp⟩ ↦ ⟨hP, fun v hv ↦ ?_⟩, fun ⟨_, hsimp⟩ ↦ ⟨hP'_poly, fun F' hF' ↦ ?_⟩⟩
    · have hfac := isFacet_dualFace_singleton_of_mem_extremePoints hP h0 hv
      have heq := hsimp (dualFace P' {v}) hfac
      have hdim_fac := hfac.finrank_vectorSpan
      change Module.finrank ℝ (vectorSpan ℝ (dualFace P' {v})) + 1 =
        Module.finrank ℝ (vectorSpan ℝ P') at hdim_fac
      rw [hdimP'] at hdim_fac
      rw [hcard_dual v hv] at heq
      omega
    · obtain ⟨v, hv_ext, hv_eq⟩ := by
        have h := exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP'_poly h0' hF'
        rwa [hP''] at h
      have hF'_eq : F' = dualFace P' {v} := by
        have hinv := dualFace_dualFace_of_zero_mem_interior hP'_poly h0' hF'.isFace
        rw [hP''] at hinv
        change dualFace P' (dualFace P F') = F' at hinv
        rw [← hinv, hv_eq]
      have hdim_fac := hF'.finrank_vectorSpan
      change Module.finrank ℝ (vectorSpan ℝ F') + 1 =
        Module.finrank ℝ (vectorSpan ℝ P') at hdim_fac
      rw [hdimP'] at hdim_fac
      have hv_deg := hsimp v hv_ext
      rw [hdimP] at hv_deg
      rw [hF'_eq] at hdim_fac ⊢
      rw [hcard_dual v hv_ext, hv_deg]
      omega
  · rw [not_nontrivial_iff_subsingleton] at hN
    have hnofac (Q F : Set E) (hF : IsFacet Q F) : False := by
      have hdim := hF.finrank_vectorSpan
      have h0Q : Module.finrank ℝ (vectorSpan ℝ Q) = 0 := Submodule.finrank_eq_zero.mpr (by
        rw [eq_bot_iff]; intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
      omega
    have hsim1 : IsSimplicialPolytope P' :=
      ⟨hP'_poly, fun F hF ↦ False.elim (hnofac P' F hF)⟩
    have hsim2 : IsSimplePolytope P := ⟨hP, fun v _ ↦ by
      have hset : {F : Set E | IsFacet P F ∧ v ∈ F} = ∅ := by
        ext F; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hnofac P F h.1
      have h0P : Module.finrank ℝ (vectorSpan ℝ P) = 0 := Submodule.finrank_eq_zero.mpr (by
        rw [eq_bot_iff]; intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
      rw [hset, h0P, Set.ncard_empty]⟩
    exact iff_of_true hsim1 hsim2

/-- **Dual equivalence**: for a convex polytope `P` with `0 ∈ interior P`, `P°` is simple if and
only if `P` is simplicial. -/
theorem isSimplePolytope_oneSidedPolar_iff_isSimplicialPolytope {P : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    IsSimplePolytope (InnerProductSpace.oneSidedPolar P) ↔ IsSimplicialPolytope P := by
  obtain ⟨hP'_poly, h0', hP''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  have h := isSimplicialPolytope_oneSidedPolar_iff_isSimplePolytope hP'_poly h0'
  rw [hP''] at h
  exact h.symm

end PolarDuality

end Convex
