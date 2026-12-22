module

public import PaperLib.Analysis.LipschitzExtension.Polytope
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.Polyhedron.Simplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Topology.Connected.Basic

/-!
# Simplicial Triangulations and Facet-Chain Connectivity

Foundational simplicial triangulation API and codimension-one facet-chain connectivity in
finite-dimensional real inner product spaces, built on
`PaperLib.Analysis.LipschitzExtension.Polytope`:

1. **Simplicial triangulations**:
   `IsTriangulation`, `IsFiniteTriangulation`, projection API (`isClosedSimplex`, `biUnion_eq`,
   `face_mem`, `inter_isSimplexFace`, `locallyFinite`), and `IsTriangulation.sUnion_fullDim_eq`
   showing that when `T = closure (interior T)`, the full-dimensional simplices of `𝔗` cover `T`.
2. **Codimension-one facet-chain connectivity**:
   `exists_facet_chain_of_isConnected_interior`, showing that when `2 ≤ Module.finrank ℝ E` and
   `T = closure (interior T)` has connected interior, any two full-dimensional simplices of a
   finite triangulation `𝔗` of `T` are joined by a finite chain of full-dimensional simplices
   meeting along shared `(Module.finrank ℝ E - 1)`-dimensional facets whose relative interiors lie
   in `interior T`.

## Main declarations

- `EuclideanGeometry.IsTriangulation`, `EuclideanGeometry.IsFiniteTriangulation`
- `EuclideanGeometry.IsTriangulation.sUnion_fullDim_eq`
- `EuclideanGeometry.exists_facet_chain_of_isConnected_interior`

## References

* Bernd Gärtner, Manuel Wettstein, *A Note on the Faces of the Dual Koch Arrangement*,
  arXiv:2302.14125 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Finset Filter Topology
open scoped Pointwise InnerProductSpace

namespace EuclideanGeometry

/-! ### Simplicial triangulations and full-dimensional simplex coverage -/

section Triangulations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A family `𝔗` of subsets of `E` is a **simplicial triangulation** of `T` if every member of `𝔗`
is a closed simplex, their union equals `T`, `𝔗` is closed under nonempty faces, any two simplices
with nonempty intersection meet in a common face of both, and `𝔗` is locally finite in `E`. -/
def IsTriangulation (𝔗 : Set (Set E)) (T : Set E) : Prop :=
  (∀ Δ ∈ 𝔗, IsClosedSimplex Δ) ∧
  (⋃ Δ ∈ 𝔗, Δ) = T ∧
  (∀ Δ ∈ 𝔗, ∀ F, F.Nonempty → IsSimplexFace F Δ → F ∈ 𝔗) ∧
  (∀ Δ₁ ∈ 𝔗, ∀ Δ₂ ∈ 𝔗, (Δ₁ ∩ Δ₂).Nonempty →
    IsSimplexFace (Δ₁ ∩ Δ₂) Δ₁ ∧ IsSimplexFace (Δ₁ ∩ Δ₂) Δ₂) ∧
  LocallyFinite (fun Δ : 𝔗 ↦ (Δ : Set E))

theorem isTriangulation_def (𝔗 : Set (Set E)) (T : Set E) :
    IsTriangulation 𝔗 T =
      ((∀ Δ ∈ 𝔗, IsClosedSimplex Δ) ∧
       (⋃ Δ ∈ 𝔗, Δ) = T ∧
       (∀ Δ ∈ 𝔗, ∀ F, F.Nonempty → IsSimplexFace F Δ → F ∈ 𝔗) ∧
       (∀ Δ₁ ∈ 𝔗, ∀ Δ₂ ∈ 𝔗, (Δ₁ ∩ Δ₂).Nonempty →
         IsSimplexFace (Δ₁ ∩ Δ₂) Δ₁ ∧ IsSimplexFace (Δ₁ ∩ Δ₂) Δ₂) ∧
       LocallyFinite (fun Δ : 𝔗 ↦ (Δ : Set E))) := rfl

@[simp, grind =]
theorem isTriangulation_iff {𝔗 : Set (Set E)} {T : Set E} :
    IsTriangulation 𝔗 T ↔
      (∀ Δ ∈ 𝔗, IsClosedSimplex Δ) ∧
      (⋃ Δ ∈ 𝔗, Δ) = T ∧
      (∀ Δ ∈ 𝔗, ∀ F, F.Nonempty → IsSimplexFace F Δ → F ∈ 𝔗) ∧
      (∀ Δ₁ ∈ 𝔗, ∀ Δ₂ ∈ 𝔗, (Δ₁ ∩ Δ₂).Nonempty →
        IsSimplexFace (Δ₁ ∩ Δ₂) Δ₁ ∧ IsSimplexFace (Δ₁ ∩ Δ₂) Δ₂) ∧
      LocallyFinite (fun Δ : 𝔗 ↦ (Δ : Set E)) := Iff.rfl

/-- A family `𝔗` of subsets of `E` is a **finite triangulation** of `T` if `𝔗` is finite and
triangulates `T`. -/
def IsFiniteTriangulation (𝔗 : Set (Set E)) (T : Set E) : Prop :=
  𝔗.Finite ∧ IsTriangulation 𝔗 T

theorem isFiniteTriangulation_def (𝔗 : Set (Set E)) (T : Set E) :
    IsFiniteTriangulation 𝔗 T = (𝔗.Finite ∧ IsTriangulation 𝔗 T) := rfl

@[simp, grind =]
theorem isFiniteTriangulation_iff {𝔗 : Set (Set E)} {T : Set E} :
    IsFiniteTriangulation 𝔗 T ↔ 𝔗.Finite ∧ IsTriangulation 𝔗 T := Iff.rfl

/-- Every member of a triangulation is a closed simplex. -/
theorem IsTriangulation.isClosedSimplex {𝔗 : Set (Set E)} {T Δ : Set E}
    (h𝔗 : IsTriangulation 𝔗 T) (hΔ : Δ ∈ 𝔗) : IsClosedSimplex Δ :=
  h𝔗.1 Δ hΔ

/-- The union of the simplices in a triangulation of `T` equals `T`. -/
theorem IsTriangulation.biUnion_eq {𝔗 : Set (Set E)} {T : Set E}
    (h𝔗 : IsTriangulation 𝔗 T) : (⋃ Δ ∈ 𝔗, Δ) = T :=
  h𝔗.2.1

/-- Nonempty face closure of a triangulation. -/
theorem IsTriangulation.face_mem {𝔗 : Set (Set E)} {T Δ F : Set E}
    (h𝔗 : IsTriangulation 𝔗 T) (hΔ : Δ ∈ 𝔗) (hFne : F.Nonempty) (hF : IsSimplexFace F Δ) :
    F ∈ 𝔗 :=
  h𝔗.2.2.1 Δ hΔ F hFne hF

/-- Common-face intersection property of a triangulation. -/
theorem IsTriangulation.inter_isSimplexFace {𝔗 : Set (Set E)} {T Δ₁ Δ₂ : Set E}
    (h𝔗 : IsTriangulation 𝔗 T) (h₁ : Δ₁ ∈ 𝔗) (h₂ : Δ₂ ∈ 𝔗) (hne : (Δ₁ ∩ Δ₂).Nonempty) :
    IsSimplexFace (Δ₁ ∩ Δ₂) Δ₁ ∧ IsSimplexFace (Δ₁ ∩ Δ₂) Δ₂ :=
  h𝔗.2.2.2.1 Δ₁ h₁ Δ₂ h₂ hne

/-- Local finiteness of a triangulation. -/
theorem IsTriangulation.locallyFinite {𝔗 : Set (Set E)} {T : Set E}
    (h𝔗 : IsTriangulation 𝔗 T) : LocallyFinite (fun Δ : 𝔗 ↦ (Δ : Set E)) :=
  h𝔗.2.2.2.2

/-- If `𝔗` triangulates `T` and `T = closure (interior T)`, then `T` equals the union of the
full-dimensional simplices in `𝔗`. -/
theorem IsTriangulation.sUnion_fullDim_eq {𝔗 : Set (Set E)} {T : Set E}
    (h𝔗 : IsTriangulation 𝔗 T) (hT : T = closure (interior T)) :
    (⋃ (Δ ∈ 𝔗) (_ : IsFullDimSimplex Δ), Δ) = T := by
  refine Subset.antisymm ?_ ?_
  · rw [← h𝔗.biUnion_eq]
    exact iUnion₂_mono fun Δ _ ↦ iUnion_subset fun _ ↦ Subset.rfl
  · let S : Set E := ⋃ (Δ ∈ 𝔗) (_ : IsFullDimSimplex Δ), Δ
    have hS_closed : IsClosed S := by
      let ι := {Δ : Set E // Δ ∈ 𝔗 ∧ IsFullDimSimplex Δ}
      let emb : ι → 𝔗 := fun d ↦ ⟨d.val, d.property.1⟩
      have hemb : Function.Injective emb := fun a b h ↦
        Subtype.ext (congrArg (Subtype.val : 𝔗 → Set E) h)
      have hsub : LocallyFinite fun d : ι ↦ (d.val : Set E) :=
        h𝔗.locallyFinite.comp_injective hemb
      have heq : S = ⋃ d : ι, (d.val : Set E) := by
        ext x
        simp only [S, mem_iUnion, exists_prop, Subtype.exists, ι]
        exact ⟨fun ⟨Δ, hΔ, hfull, hx⟩ ↦ ⟨Δ, ⟨hΔ, hfull⟩, hx⟩,
               fun ⟨Δ, ⟨hΔ, hfull⟩, hx⟩ ↦ ⟨Δ, hΔ, hfull, hx⟩⟩
      rw [heq]
      exact hsub.isClosed_iUnion fun d ↦ (h𝔗.isClosedSimplex d.property.1).isClosed
    suffices h_int : interior T ⊆ S by
      rw [hT]
      exact closure_minimal h_int hS_closed
    intro x hx
    by_contra hxS
    obtain ⟨U, hU_nhds, hU_fin⟩ := h𝔗.locallyFinite x
    let V : Set E := (interior T ∩ interior U) \ S
    have hV_open : IsOpen V := (isOpen_interior.inter isOpen_interior).sdiff hS_closed
    have hxV : x ∈ V := ⟨⟨hx, mem_interior_iff_mem_nhds.mpr hU_nhds⟩, hxS⟩
    let B : Set 𝔗 := {d : 𝔗 | ((d : Set E) ∩ U).Nonempty ∧ ¬ IsFullDimSimplex (d : Set E)}
    have hB_fin : B.Finite := hU_fin.subset fun d hd ↦ hd.1
    let _ : Fintype B := hB_fin.fintype
    have hV_sub : V ⊆ ⋃ d : B, (d.val : Set E) := by
      intro y ⟨⟨hyT, hyU⟩, hyS⟩
      have hyT' : y ∈ ⋃ Δ ∈ 𝔗, Δ := h𝔗.biUnion_eq.symm ▸ interior_subset hyT
      obtain ⟨Δ, hΔ, hyΔ⟩ := mem_iUnion₂.mp hyT'
      have hnot : ¬ IsFullDimSimplex Δ := fun hfull ↦
        hyS (mem_iUnion₂.mpr ⟨Δ, hΔ, mem_iUnion.mpr ⟨hfull, hyΔ⟩⟩)
      exact mem_iUnion.mpr ⟨⟨⟨Δ, hΔ⟩, ⟨⟨y, hyΔ, interior_subset hyU⟩, hnot⟩⟩, hyΔ⟩
    have hnd : IsNowhereDense (⋃ d : B, (d.val : Set E)) :=
      IsNowhereDense.iUnion fun d ↦ by
        rw [IsNowhereDense, (h𝔗.isClosedSimplex d.val.property).isClosed.closure_eq]
        exact Set.not_nonempty_iff_eq_empty.mp fun hint ↦ d.property.2 ⟨h𝔗.isClosedSimplex
            d.val.property, hint⟩
    have hV_int : V ⊆ interior (closure (⋃ d : B, (d.val : Set E))) :=
      interior_maximal (hV_sub.trans subset_closure) hV_open
    exact Set.notMem_empty x (hnd ▸ hV_int hxV)

private lemma extremePoints_convexHull_of_affineIndependent {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) :
    (convexHull ℝ (s : Set E)).extremePoints ℝ = (s : Set E) := by
  refine Subset.antisymm extremePoints_convexHull_subset fun x hx ↦ ?_
  rw [← isExtreme_singleton]
  have him : ((↑) : s → E) '' ({⟨x, hx⟩} : Set s) = {x} := by simp
  have hr : Set.range ((↑) : s → E) = (s : Set E) := Subtype.range_coe
  simpa only [hr, him, convexHull_singleton] using hs.isExtreme_convexHull ({⟨x, hx⟩} : Set s)

private lemma eq_of_convexHull_eq_of_affineIndependent {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht : AffineIndependent ℝ ((↑) : t → E))
    (heq : convexHull ℝ (s : Set E) = convexHull ℝ (t : Set E)) : s = t := by
  rw [← Finset.coe_inj, ← extremePoints_convexHull_of_affineIndependent hs,
    ← extremePoints_convexHull_of_affineIndependent ht, heq]

private lemma isSimplexFace_iff_subset_of_affineIndependent {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) {F : Set E} :
    IsSimplexFace F (convexHull ℝ (s : Set E)) ↔ ∃ t ⊆ s, F = convexHull ℝ (t : Set E) := by
  refine ⟨fun ⟨s', hs', heq, t, hts', hF⟩ ↦ ?_, fun ⟨t, hts, hF⟩ ↦ ⟨s, hs, rfl, t, hts, hF⟩⟩
  have hss' : s' = s := eq_of_convexHull_eq_of_affineIndependent hs' hs heq.symm
  exact ⟨t, hss' ▸ hts', hF⟩

private noncomputable def complexOfTriangulation {𝔗 : Set (Set E)} {T : Set E}
    (h𝔗 : IsTriangulation 𝔗 T) : Geometry.SimplicialComplex ℝ E where
  faces := {s : Finset E | s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → E) ∧
    convexHull ℝ (s : Set E) ∈ 𝔗}
  isRelLowerSet_faces := by
    rintro s ⟨hsne, hsind, hs𝔗⟩
    refine ⟨hsne, fun t hts htne ↦ ⟨htne, ?_, ?_⟩⟩
    · exact hsind.comp_embedding ⟨_, Set.inclusion_injective (Finset.coe_subset.mpr hts)⟩
    · exact h𝔗.face_mem hs𝔗 (Finset.coe_nonempty.mpr htne).convexHull ⟨s, hsind, rfl, t, hts, rfl⟩
  indep hs := hs.2.1
  inter_subset_convexHull := by
    rintro s₁ s₂ ⟨_, hs₁ind, hs₁𝔗⟩ ⟨_, hs₂ind, hs₂𝔗⟩ x ⟨hx₁, hx₂⟩
    classical
    obtain ⟨hface₁, hface₂⟩ := h𝔗.inter_isSimplexFace hs₁𝔗 hs₂𝔗 ⟨x, hx₁, hx₂⟩
    obtain ⟨t₁, ht₁s₁, heq₁⟩ := (isSimplexFace_iff_subset_of_affineIndependent hs₁ind).mp hface₁
    obtain ⟨t₂, ht₂s₂, heq₂⟩ := (isSimplexFace_iff_subset_of_affineIndependent hs₂ind).mp hface₂
    have ht₁_ind : AffineIndependent ℝ ((↑) : t₁ → E) :=
      hs₁ind.comp_embedding ⟨_, Set.inclusion_injective (Finset.coe_subset.mpr ht₁s₁)⟩
    have ht₂_ind : AffineIndependent ℝ ((↑) : t₂ → E) :=
      hs₂ind.comp_embedding ⟨_, Set.inclusion_injective (Finset.coe_subset.mpr ht₂s₂)⟩
    have ht₁₂ : t₁ = t₂ :=
      eq_of_convexHull_eq_of_affineIndependent ht₁_ind ht₂_ind (heq₁.symm.trans heq₂)
    have ht_sub : (t₁ : Set E) ⊆ (s₁ : Set E) ∩ (s₂ : Set E) := by
      rw [← Finset.coe_inter]
      exact Finset.coe_subset.mpr (Finset.subset_inter ht₁s₁ (ht₁₂ ▸ ht₂s₂))
    have hxt₁ : x ∈ convexHull ℝ (t₁ : Set E) := heq₁ ▸ ⟨hx₁, hx₂⟩
    exact convexHull_mono ht_sub hxt₁

private lemma finite_faces_complexOfTriangulation {𝔗 : Set (Set E)} {T : Set E}
    (h𝔗 : IsFiniteTriangulation 𝔗 T) :
    (complexOfTriangulation h𝔗.2).faces.Finite := by
  refine h𝔗.1.of_injOn (f := fun s : Finset E ↦ convexHull ℝ (s : Set E))
    (fun s hs ↦ hs.2.2) ?_
  intro s₁ hs₁ s₂ hs₂ heq
  exact eq_of_convexHull_eq_of_affineIndependent hs₁.2.1 hs₂.2.1 heq

end Triangulations

/-! ### Codimension-one facet-chain connectivity -/

section FacetConnectivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isNowhereDense_affineSubspace_of_finrank_lt (A : AffineSubspace ℝ E)
    (hdim : Module.finrank ℝ A.direction < Module.finrank ℝ E) :
    IsNowhereDense (A : Set E) := by
  rw [IsNowhereDense, A.isClosed_of_finiteDimensional.closure_eq, ← Set.not_nonempty_iff_eq_empty]
  intro hne
  have htop : affineSpan ℝ (A : Set E) = ⊤ :=
    top_unique (isOpen_interior.affineSpan_eq_top hne ▸ affineSpan_mono ℝ interior_subset)
  rw [AffineSubspace.affineSpan_coe] at htop
  have : A.direction = ⊤ := by rw [htop, AffineSubspace.direction_top]
  rw [this, finrank_top] at hdim
  exact lt_irrefl _ hdim

private lemma isNowhereDense_biUnion_affineSubspaces (𝒜 : Finset (AffineSubspace ℝ E))
    (hlt : ∀ A ∈ 𝒜, Module.finrank ℝ A.direction < Module.finrank ℝ E) :
    IsNowhereDense (⋃ A ∈ 𝒜, (A : Set E)) := by
  let _ : Fintype 𝒜 := 𝒜.fintypeCoeSort
  have heq : (⋃ A ∈ 𝒜, (A : Set E)) = ⋃ A : 𝒜, (A.val : Set E) := by ext x; simp
  rw [heq]
  exact IsNowhereDense.iUnion fun A ↦ isNowhereDense_affineSubspace_of_finrank_lt A.val
      (hlt A.val A.property)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma nonempty_sdiff_of_isNowhereDense {W Z : Set E} (hW : IsOpen W) (hne : W.Nonempty)
    (hZ : IsNowhereDense Z) : (W \ Z).Nonempty := by
  obtain ⟨w, hw⟩ := hne
  by_contra hemp
  have hsub : W ⊆ Z := fun x hx ↦ by
    by_contra hxZ; exact hemp ⟨x, hx, hxZ⟩
  have hint : w ∈ interior (closure Z) := interior_maximal (hsub.trans subset_closure) hW hw
  exact Set.notMem_empty w (hZ ▸ hint)

private lemma isPathConnected_ball_sdiff_codim_two (x₀ : E) {r : ℝ} (hr : 0 < r)
    (𝒜 : Finset (AffineSubspace ℝ E))
    (hcodim : ∀ A ∈ 𝒜, Module.finrank ℝ A.direction + 2 ≤ Module.finrank ℝ E) :
    IsPathConnected (Metric.ball x₀ r \ ⋃ A ∈ 𝒜, (A : Set E)) := by
  classical
  let Z : Set E := ⋃ A ∈ 𝒜, (A : Set E)
  let _ : Fintype 𝒜 := 𝒜.fintypeCoeSort
  have hZ_nd : IsNowhereDense Z :=
    isNowhereDense_biUnion_affineSubspaces 𝒜 fun A hA ↦ by have := hcodim A hA; omega
  obtain ⟨a, ha⟩ :=
    nonempty_sdiff_of_isNowhereDense Metric.isOpen_ball ⟨x₀, Metric.mem_ball_self hr⟩ hZ_nd
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  let H_a : 𝒜 → AffineSubspace ℝ E := fun A ↦ affineSpan ℝ (insert a (A.val : Set E))
  let H_b : 𝒜 → AffineSubspace ℝ E := fun A ↦ affineSpan ℝ (insert b (A.val : Set E))
  have hHa_nd : ∀ A : 𝒜, IsNowhereDense (H_a A : Set E) := fun A ↦ by
    refine isNowhereDense_affineSubspace_of_finrank_lt (H_a A) ?_
    rw [direction_affineSpan]
    have hle := finrank_vectorSpan_insert_le A.val a
    have hc := hcodim A.val A.property
    omega
  have hHb_nd : ∀ A : 𝒜, IsNowhereDense (H_b A : Set E) := fun A ↦ by
    refine isNowhereDense_affineSubspace_of_finrank_lt (H_b A) ?_
    rw [direction_affineSpan]
    have hle := finrank_vectorSpan_insert_le A.val b
    have hc := hcodim A.val A.property
    omega
  let W : Set E := (⋃ A : 𝒜, (H_a A : Set E)) ∪ (⋃ A : 𝒜, (H_b A : Set E))
  have hW_nd : IsNowhereDense W :=
    (IsNowhereDense.iUnion hHa_nd).union (IsNowhereDense.iUnion hHb_nd)
  obtain ⟨z, hz_ball, hzW⟩ :=
    nonempty_sdiff_of_isNowhereDense Metric.isOpen_ball ⟨x₀, Metric.mem_ball_self hr⟩ hW_nd
  have hseg_avoid : ∀ {p : E} (hpZ : p ∉ Z) (hp_ball : p ∈ Metric.ball x₀ r)
      (havoid : ∀ A : 𝒜, z ∉ (affineSpan ℝ (insert p (A.val : Set E)) : Set E)),
      JoinedIn (Metric.ball x₀ r \ Z) p z := by
    intro p hpZ hp_ball havoid
    refine JoinedIn.of_segment_subset fun w hw ↦
      ⟨(convex_ball x₀ r).segment_subset hp_ball hz_ball hw, fun hwZ ↦ ?_⟩
    obtain ⟨A, hA_mem, hwA⟩ := mem_iUnion₂.mp hwZ
    obtain ⟨u, v, _, _, huv, hcomb⟩ := hw
    have hv_ne : v ≠ 0 := by
      rintro rfl
      simp only [zero_smul, add_zero] at huv hcomb
      subst huv
      rw [one_smul] at hcomb
      exact hpZ (mem_biUnion hA_mem (hcomb ▸ hwA))
    have hz_eq : z = AffineMap.lineMap p w v⁻¹ := by
      rw [AffineMap.lineMap_apply_module, ← hcomb]
      have h1 : 1 - v⁻¹ = -(v⁻¹ * u) := by
        have : u = 1 - v := by linarith
        rw [this]; field_simp; ring
      have hv_z : v⁻¹ • (u • p + v • z) = (v⁻¹ * u) • p + z := by
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hv_ne, one_smul]
      rw [h1, hv_z]
      module
    have hp_sp : p ∈ affineSpan ℝ (insert p (A : Set E)) :=
      subset_affineSpan ℝ _ (Set.mem_insert p _)
    have hw_sp : w ∈ affineSpan ℝ (insert p (A : Set E)) :=
      subset_affineSpan ℝ _ (Set.mem_insert_of_mem p hwA)
    exact havoid ⟨A, hA_mem⟩ (hz_eq ▸ AffineMap.lineMap_mem v⁻¹ hp_sp hw_sp)
  have hJa : JoinedIn (Metric.ball x₀ r \ Z) a z :=
    hseg_avoid ha.2 ha.1 fun A hzA ↦ hzW (Or.inl (mem_iUnion.mpr ⟨A, hzA⟩))
  have hJb : JoinedIn (Metric.ball x₀ r \ Z) b z :=
    hseg_avoid hb.2 hb.1 fun A hzA ↦ hzW (Or.inr (mem_iUnion.mpr ⟨A, hzA⟩))
  exact hJa.trans hJb.symm

private lemma isConnected_open_sdiff_codim_two {O : Set E} (hO_open : IsOpen O)
    (hO_conn : IsConnected O) (𝒜 : Finset (AffineSubspace ℝ E))
    (hcodim : ∀ A ∈ 𝒜, Module.finrank ℝ A.direction + 2 ≤ Module.finrank ℝ E) :
    IsConnected (O \ ⋃ A ∈ 𝒜, (A : Set E)) := by
  classical
  let Z : Set E := ⋃ A ∈ 𝒜, (A : Set E)
  have hZ_nd : IsNowhereDense Z :=
    isNowhereDense_biUnion_affineSubspaces 𝒜 fun A hA ↦ by have := hcodim A hA; omega
  obtain ⟨x₀, hx₀O, hx₀Z⟩ := nonempty_sdiff_of_isNowhereDense hO_open hO_conn.1 hZ_nd
  let ℐ : Set (E × ℝ) := {p | 0 < p.2 ∧ Metric.ball p.1 p.2 ⊆ O}
  let V : E × ℝ → Set E := fun p ↦ Metric.ball p.1 p.2
  have hcov : (⋃ p ∈ ℐ, V p) = O := by
    refine Subset.antisymm (iUnion₂_subset fun p hp ↦ hp.2) fun x hx ↦ ?_
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO_open x hx
    exact mem_biUnion (x := (x, r)) ⟨hr, hsub⟩ (Metric.mem_ball_self hr)
  have hV_preconn : IsPreconnected (⋃ p ∈ ℐ, V p) := hcov.symm ▸ hO_conn.2
  obtain ⟨r₀, hr₀, hsub₀⟩ := Metric.isOpen_iff.mp hO_open x₀ hx₀O
  have hp₀ : (x₀, r₀) ∈ ℐ := ⟨hr₀, hsub₀⟩
  have hcomp_eq : connectedComponentIn (O \ Z) x₀ = O \ Z := by
    refine Subset.antisymm (connectedComponentIn_subset _ _) fun y ⟨hyO, hyZ⟩ ↦ ?_
    obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.mp hO_open y hyO
    have hp₂ : (y, r₂) ∈ ℐ := ⟨hr₂, hsub₂⟩
    have hchain := TauCeti.reflTransGen_inter_nonempty_of_isOpen_cover (V := V)
      hV_preconn (fun _ _ ↦ Metric.isOpen_ball)
      hp₀ ⟨x₀, Metric.mem_ball_self hr₀⟩ hp₂ ⟨y, Metric.mem_ball_self hr₂⟩
    have h_ind : ∀ q, Relation.ReflTransGen
        (fun a b : E × ℝ ↦ a ∈ ℐ ∧ b ∈ ℐ ∧ (V a ∩ V b).Nonempty)
        (x₀, r₀) q → q ∈ ℐ → V q \ Z ⊆ connectedComponentIn (O \ Z) x₀ := by
      intro q hrel
      induction hrel with
      | refl =>
        intro hq
        have hconn₀ :=
          (isPathConnected_ball_sdiff_codim_two x₀ hr₀ 𝒜 hcodim).isConnected.2
        exact hconn₀.subset_connectedComponentIn
          ⟨Metric.mem_ball_self hr₀, hx₀Z⟩ (Set.sdiff_subset_sdiff_left hq.2)
      | @tail p_prev p_next _ hstep ih =>
        intro hq
        obtain ⟨w, hw_inter, hwZ⟩ :=
          nonempty_sdiff_of_isNowhereDense (Metric.isOpen_ball.inter Metric.isOpen_ball)
            hstep.2.2 hZ_nd
        have hq_conn : IsPreconnected (V p_next \ Z) :=
          (isPathConnected_ball_sdiff_codim_two p_next.1 hq.1 𝒜 hcodim).isConnected.2
        have hw_comp : w ∈ connectedComponentIn (O \ Z) x₀ := ih hstep.1 ⟨hw_inter.1, hwZ⟩
        have hcomp_w : connectedComponentIn (O \ Z) x₀ = connectedComponentIn (O \ Z) w :=
          connectedComponentIn_eq hw_comp
        rw [hcomp_w]
        exact hq_conn.subset_connectedComponentIn ⟨hw_inter.2, hwZ⟩
          (Set.sdiff_subset_sdiff_left hq.2)
    exact h_ind (y, r₂) hchain hp₂ ⟨Metric.mem_ball_self hr₂, hyZ⟩
  rw [← hcomp_eq]
  exact ⟨⟨x₀, mem_connectedComponentIn ⟨hx₀O, hx₀Z⟩⟩, isPreconnected_connectedComponentIn⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma coord_eq_zero_on_affineSpan_erase [NormedSpace ℝ E] {ι : Type*}
    (b : AffineBasis ι ℝ E) (i₀ : ι) {s : Set E}
    (hs : ∀ u ∈ s, b.coord i₀ u = 0) {z : E} (hz : z ∈ affineSpan ℝ s) :
    b.coord i₀ z = 0 :=
  affineSpan_induction hz hs fun c u v w hu hv hw ↦ by
    rw [AffineMap.map_vadd, LinearMap.map_smul, AffineMap.linear_apply_vsub, hu, hv, hw]
    simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma coord_pos_of_mem_intrinsicInterior_image [NormedSpace ℝ E] {ι κ : Type*} [Finite κ]
    (b : AffineBasis ι ℝ E) {p : κ → E} (hp : AffineIndependent ℝ p)
    {q : E} (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range p)))
    (j : ι) (u₀ : κ) (hu₀ : p u₀ = b j) (hother : ∀ u : κ, u ≠ u₀ → b.coord j (p u) = 0) :
    0 < b.coord j q := by
  cases nonempty_fintype κ
  obtain ⟨w, hw_pos, hw_sum, hw_eq⟩ := hp.mem_intrinsicInterior_convexHull_iff.mp hq
  have hmap : b.coord j q = ∑ u : κ, w u * b.coord j (p u) := by
    rw [← hw_eq, Finset.map_affineCombination _ _ _ hw_sum,
      Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
    rfl
  rw [hmap, Finset.sum_eq_single u₀]
  · rw [hu₀, b.coord_apply_eq j, mul_one]; exact hw_pos u₀
  · intro u _ hu; rw [hother u hu, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

omit [FiniteDimensional ℝ E] in
private lemma opposite_side_of_shared_facet {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (b₁ : AffineBasis ι₁ ℝ E) (b₂ : AffineBasis ι₂ ℝ E)
    (i₁ : ι₁) (i₂ : ι₂) {sF : Set E}
    (hb₁_sF : ∀ j : ι₁, j ≠ i₁ → b₁ j ∈ sF)
    (hsF_sub₁ : sF ⊆ b₁ '' (Set.univ \ {i₁}))
    (hsF_sub₂ : sF ⊆ b₂ '' (Set.univ \ {i₂}))
    (hinter : convexHull ℝ (Set.range b₁) ∩ convexHull ℝ (Set.range b₂) = convexHull ℝ sF)
    {q₀ : E} (hq₀_F : q₀ ∈ convexHull ℝ sF)
    (hq₀_pos : ∀ j : ι₁, j ≠ i₁ → 0 < b₁.coord j q₀) :
    b₁.coord i₁ (b₂ i₂) < 0 ∧
      ∀ z : E, b₂.coord i₂ z = (b₁.coord i₁ (b₂ i₂))⁻¹ * b₁.coord i₁ z := by
  classical
  have : FiniteDimensional ℝ E := b₁.finiteDimensional
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  have hc₁_sF : ∀ u ∈ sF, b₁.coord i₁ u = 0 := fun u hu ↦ by
    obtain ⟨j, hj, rfl⟩ := hsF_sub₁ hu
    exact b₁.coord_apply_ne (Ne.symm hj.2)
  have hc₂_sF : ∀ u ∈ sF, b₂.coord i₂ u = 0 := fun u hu ↦ by
    obtain ⟨j, hj, rfl⟩ := hsF_sub₂ hu
    exact b₂.coord_apply_ne (Ne.symm hj.2)
  have hc₁_zero_F : ∀ z ∈ affineSpan ℝ sF, b₁.coord i₁ z = 0 :=
    fun z hz ↦ coord_eq_zero_on_affineSpan_erase b₁ i₁ hc₁_sF hz
  let v₂ := b₂ i₂
  have hc₁_v₂_ne : b₁.coord i₁ v₂ ≠ 0 := by
    intro h0
    have hv₂_eq : v₂ = ∑ j : ι₁, b₁.coord j v₂ • b₁ j :=
      (b₁.linear_combination_coord_eq_self v₂).symm
    have hsum1 : ∑ j : ι₁, b₁.coord j v₂ = 1 := b₁.sum_coord_apply_eq_one v₂
    have hsumF : ∑ j ∈ Finset.univ.erase i₁, b₁.coord j v₂ = 1 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i₁), hsum1, h0, sub_zero]
    have hcombF : ∑ j ∈ Finset.univ.erase i₁, b₁.coord j v₂ • b₁ j = v₂ := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i₁), ← hv₂_eq, h0, zero_smul, sub_zero]
    have hv₂_er : v₂ ∈ affineSpan ℝ ((b₁ : ι₁ → E) '' (Set.univ \ {i₁})) := by
      have hvan : ∀ j ∈ (Finset.univ.erase i₁ : Finset ι₁),
          j ∉ (Set.univ \ {i₁} : Set ι₁) → b₁.coord j v₂ = 0 :=
        fun j hj hnot ↦ False.elim (hnot ⟨trivial, Finset.ne_of_mem_erase hj⟩)
      have hmem := affineCombination_mem_affineSpan_image hsumF hvan (b₁ : ι₁ → E)
      rwa [Finset.affineCombination_eq_linear_combination _ _ _ hsumF, hcombF] at hmem
    have her_sub : (b₁ : ι₁ → E) '' (Set.univ \ {i₁}) ⊆ sF := by
      rintro _ ⟨j, hj, rfl⟩; exact hb₁_sF j hj.2
    have hv₂_sp : v₂ ∈ affineSpan ℝ sF := affineSpan_mono ℝ her_sub hv₂_er
    exact b₂.ind.notMem_affineSpan_sdiff i₂ Set.univ (affineSpan_mono ℝ hsF_sub₂ hv₂_sp)
  have hc₁_q₀ : b₁.coord i₁ q₀ = 0 := hc₁_zero_F q₀ (convexHull_subset_affineSpan sF hq₀_F)
  have hc₁_neg : b₁.coord i₁ v₂ < 0 := by
    refine lt_of_le_of_ne ?_ hc₁_v₂_ne
    by_contra hgt
    replace hgt : 0 < b₁.coord i₁ v₂ := not_le.mp hgt
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ∀ j : ι₁, j ≠ i₁ → 0 < b₁.coord j (AffineMap.lineMap q₀ v₂ t) := by
      refine Filter.eventually_all.mpr fun j ↦ Filter.eventually_imp_distrib_left.mpr fun hj ↦ ?_
      have hcont : Continuous (fun t : ℝ ↦ b₁.coord j (AffineMap.lineMap q₀ v₂ t)) :=
        (continuous_barycentric_coord b₁ j).comp AffineMap.lineMap_continuous
      have h0_pos : 0 < b₁.coord j (AffineMap.lineMap q₀ v₂ (0 : ℝ)) := by
        rw [AffineMap.lineMap_apply_zero]; exact hq₀_pos j hj
      exact (hcont.continuousAt.eventually (lt_mem_nhds h0_pos)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht_pos_j, ht_Ioo⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    let pt := AffineMap.lineMap q₀ v₂ t
    have hpt_s₂ : pt ∈ convexHull ℝ (Set.range b₂) := by
      have hsF_r₂ : sF ⊆ Set.range b₂ := hsF_sub₂.trans (Set.image_subset_range _ _)
      exact (convex_convexHull ℝ _).lineMap_mem (convexHull_mono hsF_r₂ hq₀_F)
        (subset_convexHull ℝ _ (Set.mem_range_self i₂)) ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
    have hline_val : b₁.coord i₁ pt = t * b₁.coord i₁ v₂ := by
      change b₁.coord i₁ (AffineMap.lineMap q₀ v₂ t) = t * b₁.coord i₁ v₂
      rw [AffineMap.apply_lineMap, hc₁_q₀, AffineMap.lineMap_apply_ring']
      ring
    have hpt_s₁ : pt ∈ convexHull ℝ (Set.range b₁) := by
      rw [b₁.convexHull_eq_nonneg_coord]
      intro j
      by_cases hj : j = i₁
      · rw [hj, hline_val]; exact mul_nonneg ht_Ioo.1.le hgt.le
      · exact (ht_pos_j j hj).le
    have hpt_F : pt ∈ convexHull ℝ sF := hinter ▸ ⟨hpt_s₁, hpt_s₂⟩
    have h0 := hc₁_zero_F pt (convexHull_subset_affineSpan sF hpt_F)
    have hpos : 0 < b₁.coord i₁ pt := hline_val ▸ mul_pos ht_Ioo.1 hgt
    linarith
  have hc₂_on_b₁ : ∀ z : E, b₂.coord i₂ z = b₁.coord i₁ z * b₂.coord i₂ (b₁ i₁) := by
    intro z
    have hz_eq : Finset.univ.affineCombination ℝ (b₁ : ι₁ → E) (fun j ↦ b₁.coord j z) = z := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (b₁.sum_coord_apply_eq_one z)]
      exact b₁.linear_combination_coord_eq_self z
    have hmap : b₂.coord i₂ z = ∑ j : ι₁, b₁.coord j z * b₂.coord i₂ (b₁ j) := by
      conv_lhs => rw [← hz_eq, Finset.map_affineCombination _ _ _ (b₁.sum_coord_apply_eq_one z),
        Finset.affineCombination_eq_linear_combination _ _ _ (b₁.sum_coord_apply_eq_one z)]
      rfl
    rw [hmap, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
    have hrest : ∑ j ∈ Finset.univ.erase i₁, b₁.coord j z * b₂.coord i₂ (b₁ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hc₂_sF (b₁ j) (hb₁_sF j (Finset.ne_of_mem_erase hj)), mul_zero]
    rw [hrest, add_zero]
  have hi₁_val : b₂.coord i₂ (b₁ i₁) = (b₁.coord i₁ v₂)⁻¹ := by
    have h1 : (1 : ℝ) = b₁.coord i₁ v₂ * b₂.coord i₂ (b₁ i₁) :=
      (b₂.coord_apply_eq i₂).symm.trans (hc₂_on_b₁ v₂)
    exact eq_inv_of_mul_eq_one_right h1.symm
  exact ⟨hc₁_neg, fun z ↦ by rw [hc₂_on_b₁ z, hi₁_val, mul_comm]⟩

omit [FiniteDimensional ℝ E] in
private lemma shared_facet_nhds_subset_union {ι₁ ι₂ κ : Type*} [Finite ι₁] [Finite ι₂]
    [Finite κ] [Nonempty κ] (b₁ : AffineBasis ι₁ ℝ E) (b₂ : AffineBasis ι₂ ℝ E)
    (i₁ : ι₁) (i₂ : ι₂) {p : κ → E} (hp : AffineIndependent ℝ p)
    (hb₁_p : ∀ j : ι₁, j ≠ i₁ → ∃ u : κ, p u = b₁ j)
    (hb₂_p : ∀ j : ι₂, j ≠ i₂ → ∃ u : κ, p u = b₂ j)
    (hp_b₁ : ∀ u : κ, ∃ j : ι₁, j ≠ i₁ ∧ p u = b₁ j)
    (hp_b₂ : ∀ u : κ, ∃ j : ι₂, j ≠ i₂ ∧ p u = b₂ j)
    (hinter : convexHull ℝ (Set.range b₁) ∩ convexHull ℝ (Set.range b₂) =
      convexHull ℝ (Set.range p)) :
    intrinsicInterior ℝ (convexHull ℝ (Set.range p)) ⊆
      interior (convexHull ℝ (Set.range b₁) ∪ convexHull ℝ (Set.range b₂)) := by
  classical
  have : FiniteDimensional ℝ E := b₁.finiteDimensional
  cases nonempty_fintype κ
  have hb₁_sF : ∀ j : ι₁, j ≠ i₁ → b₁ j ∈ Set.range p :=
    fun j hj ↦ let ⟨u, hu⟩ := hb₁_p j hj; ⟨u, hu⟩
  have hsF_sub₁ : Set.range p ⊆ b₁ '' (Set.univ \ {i₁}) := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨j, hj, hpu⟩ := hp_b₁ u
    exact ⟨j, ⟨trivial, hj⟩, hpu.symm⟩
  have hsF_sub₂ : Set.range p ⊆ b₂ '' (Set.univ \ {i₂}) := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨j, hj, hpu⟩ := hp_b₂ u
    exact ⟨j, ⟨trivial, hj⟩, hpu.symm⟩
  have hpos₁ : ∀ {q : E}, q ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range p)) →
      ∀ j : ι₁, j ≠ i₁ → 0 < b₁.coord j q := by
    intro q hq j hj
    obtain ⟨u₀, hu₀⟩ := hb₁_p j hj
    refine coord_pos_of_mem_intrinsicInterior_image b₁ hp hq j u₀ hu₀ fun u hu ↦ ?_
    obtain ⟨k, _, hpk⟩ := hp_b₁ u
    have hkj : k ≠ j := fun h ↦ hu (hp.injective (hpk.trans (h ▸ hu₀.symm)))
    rw [hpk]; exact b₁.coord_apply_ne hkj.symm
  have hpos₂ : ∀ {q : E}, q ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range p)) →
      ∀ j : ι₂, j ≠ i₂ → 0 < b₂.coord j q := by
    intro q hq j hj
    obtain ⟨u₀, hu₀⟩ := hb₂_p j hj
    refine coord_pos_of_mem_intrinsicInterior_image b₂ hp hq j u₀ hu₀ fun u hu ↦ ?_
    obtain ⟨k, _, hpk⟩ := hp_b₂ u
    have hkj : k ≠ j := fun h ↦ hu (hp.injective (hpk.trans (h ▸ hu₀.symm)))
    rw [hpk]; exact b₂.coord_apply_ne hkj.symm
  let q₀ : E := Finset.univ.centroid ℝ p
  have hq₀_int : q₀ ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range p)) :=
    hp.centroid_mem_intrinsicInterior_convexHull
  obtain ⟨hc₁_neg, hc₂_rel⟩ := opposite_side_of_shared_facet b₁ b₂ i₁ i₂ hb₁_sF
    hsF_sub₁ hsF_sub₂ hinter (intrinsicInterior_subset hq₀_int) (hpos₁ hq₀_int)
  intro q hq
  rw [mem_interior_iff_mem_nhds]
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  have hev₁ : ∀ᶠ z in 𝓝 q, ∀ j : ι₁, j ≠ i₁ → 0 < b₁.coord j z :=
    Filter.eventually_all.mpr fun j ↦ Filter.eventually_imp_distrib_left.mpr fun hj ↦
      (continuous_barycentric_coord b₁ j).continuousAt.eventually (lt_mem_nhds (hpos₁ hq j hj))
  have hev₂ : ∀ᶠ z in 𝓝 q, ∀ j : ι₂, j ≠ i₂ → 0 < b₂.coord j z :=
    Filter.eventually_all.mpr fun j ↦ Filter.eventually_imp_distrib_left.mpr fun hj ↦
      (continuous_barycentric_coord b₂ j).continuousAt.eventually (lt_mem_nhds (hpos₂ hq j hj))
  filter_upwards [hev₁, hev₂] with z hz₁ hz₂
  rcases le_or_gt 0 (b₁.coord i₁ z) with hge | hlt
  · left
    rw [b₁.convexHull_eq_nonneg_coord]
    intro j
    by_cases hj : j = i₁
    · exact hj ▸ hge
    · exact (hz₁ j hj).le
  · right
    rw [b₂.convexHull_eq_nonneg_coord]
    intro j
    by_cases hj : j = i₂
    · rw [hj, hc₂_rel z]
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hc₁_neg.le) hlt.le
    · exact (hz₂ j hj).le

private lemma shared_facet_intrinsicInterior_subset_interior_union [DecidableEq E]
    {s₁ s₂ : Finset E} (hind₁ : AffineIndependent ℝ ((↑) : s₁ → E))
    (hind₂ : AffineIndependent ℝ ((↑) : s₂ → E))
    (hcard₁ : s₁.card = Module.finrank ℝ E + 1)
    (hcard₂ : s₂.card = Module.finrank ℝ E + 1)
    (hinter : convexHull ℝ (s₁ : Set E) ∩ convexHull ℝ (s₂ : Set E) =
      convexHull ℝ ((s₁ ∩ s₂ : Finset E) : Set E))
    (hcardF : (s₁ ∩ s₂).card = Module.finrank ℝ E)
    (hm_pos : 1 ≤ Module.finrank ℝ E) :
    intrinsicInterior ℝ (convexHull ℝ ((s₁ ∩ s₂ : Finset E) : Set E)) ⊆
      interior (convexHull ℝ (s₁ : Set E) ∪ convexHull ℝ (s₂ : Set E)) := by
  have hs₁_diff : (s₁ \ (s₁ ∩ s₂)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left]; omega
  have hs₂_diff : (s₂ \ (s₁ ∩ s₂)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]; omega
  obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp hs₁_diff
  obtain ⟨v₂, hv₂_eq⟩ := Finset.card_eq_one.mp hs₂_diff
  have hv₁_mem : v₁ ∈ s₁ \ (s₁ ∩ s₂) := hv₁_eq ▸ Finset.mem_singleton_self v₁
  have hv₂_mem : v₂ ∈ s₂ \ (s₁ ∩ s₂) := hv₂_eq ▸ Finset.mem_singleton_self v₂
  have hv₁_not : v₁ ∉ s₁ ∩ s₂ := (Finset.mem_sdiff.mp hv₁_mem).2
  have hv₂_not : v₂ ∉ s₁ ∩ s₂ := (Finset.mem_sdiff.mp hv₂_mem).2
  have hs₁_ins : insert v₁ (s₁ ∩ s₂) = s₁ := by
    rw [← Finset.singleton_union, ← hv₁_eq, Finset.sdiff_union_of_subset Finset.inter_subset_left]
  have hs₂_ins : insert v₂ (s₁ ∩ s₂) = s₂ := by
    rw [← Finset.singleton_union, ← hv₂_eq, Finset.sdiff_union_of_subset Finset.inter_subset_right]
  let _ : Fintype s₁ := s₁.fintypeCoeSort
  let _ : Fintype s₂ := s₂.fintypeCoeSort
  let b₁ : AffineBasis s₁ ℝ E :=
    ⟨Subtype.val, hind₁, hind₁.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simpa [Fintype.card_coe])⟩
  let b₂ : AffineBasis s₂ ℝ E :=
    ⟨Subtype.val, hind₂, hind₂.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simpa [Fintype.card_coe])⟩
  let i₁ : s₁ := ⟨v₁, (Finset.mem_sdiff.mp hv₁_mem).1⟩
  let i₂ : s₂ := ⟨v₂, (Finset.mem_sdiff.mp hv₂_mem).1⟩
  have hsF_ne : (s₁ ∩ s₂).Nonempty := Finset.card_pos.mp (by omega)
  have _ : Nonempty (s₁ ∩ s₂ : Finset E) := hsF_ne.to_subtype
  have hindF : AffineIndependent ℝ ((↑) : (s₁ ∩ s₂ : Finset E) → E) :=
    hind₁.comp_embedding
      ⟨_, Set.inclusion_injective (Finset.coe_subset.mpr Finset.inter_subset_left)⟩
  have h1 : Set.range b₁ = (s₁ : Set E) := Subtype.range_coe
  have h2 : Set.range b₂ = (s₂ : Set E) := Subtype.range_coe
  have hF : Set.range ((↑) : (s₁ ∩ s₂ : Finset E) → E) = ((s₁ ∩ s₂ : Finset E) : Set E) :=
    Subtype.range_coe
  rw [← h1, ← h2, ← hF]
  refine shared_facet_nhds_subset_union b₁ b₂ i₁ i₂ hindF ?_ ?_ ?_ ?_
    (by rw [h1, h2, hF, hinter])
  · intro j hj
    have hj_mem : (j : E) ∈ insert v₁ (s₁ ∩ s₂) := by rw [hs₁_ins]; exact j.property
    rcases Finset.mem_insert.mp hj_mem with h | hF'
    · exact False.elim (hj (Subtype.ext h))
    · exact ⟨⟨j.val, hF'⟩, rfl⟩
  · intro j hj
    have hj_mem : (j : E) ∈ insert v₂ (s₁ ∩ s₂) := by rw [hs₂_ins]; exact j.property
    rcases Finset.mem_insert.mp hj_mem with h | hF'
    · exact False.elim (hj (Subtype.ext h))
    · exact ⟨⟨j.val, hF'⟩, rfl⟩
  · intro u
    refine ⟨⟨u.val, Finset.inter_subset_left u.property⟩, fun h ↦ ?_, rfl⟩
    have huv : u.val = v₁ := congrArg Subtype.val h
    exact hv₁_not (huv ▸ u.property)
  · intro u
    refine ⟨⟨u.val, Finset.inter_subset_right u.property⟩, fun h ↦ ?_, rfl⟩
    have huv : u.val = v₂ := congrArg Subtype.val h
    exact hv₂_not (huv ▸ u.property)

/-- Let `2 ≤ Module.finrank ℝ E` and let `𝔗` be a finite triangulation of `T` such that
`interior T` is connected (`(interior T).Nonempty` and `IsPreconnected (interior T)`) and
`T = closure (interior T)`. Then any two full-dimensional simplices `Δ, Δ' ∈ 𝔗` are joined by a
finite chain `γ : Fin (r + 1) → Set E` of full-dimensional simplices in `𝔗` from `Δ` to `Δ'` such
that each consecutive intersection `γ i.castSucc ∩ γ i.succ` is a `(Module.finrank ℝ E - 1)`-simplex
in `𝔗` whose relative interior (`intrinsicInterior ℝ`) is nonempty and contained in `interior T`. -/
theorem exists_facet_chain_of_isConnected_interior (hdim : 2 ≤ Module.finrank ℝ E)
    {𝔗 : Set (Set E)} {T : Set E} (h𝔗 : IsFiniteTriangulation 𝔗 T)
    (hconn : IsConnected (interior T)) (hT : T = closure (interior T))
    {Δ Δ' : Set E} (hΔ : Δ ∈ 𝔗) (hΔ_full : IsFullDimSimplex Δ)
    (hΔ' : Δ' ∈ 𝔗) (hΔ'_full : IsFullDimSimplex Δ') :
    ∃ (r : ℕ) (γ : Fin (r + 1) → Set E),
      γ 0 = Δ ∧ γ (Fin.last r) = Δ' ∧
      (∀ i, γ i ∈ 𝔗 ∧ IsFullDimSimplex (γ i)) ∧
      ∀ i : Fin r,
        (γ i.castSucc ∩ γ i.succ) ∈ 𝔗 ∧
        IsClosedSimplex (γ i.castSucc ∩ γ i.succ) ∧
        Module.finrank ℝ (vectorSpan ℝ (γ i.castSucc ∩ γ i.succ)) = Module.finrank ℝ E - 1 ∧
        (intrinsicInterior ℝ (γ i.castSucc ∩ γ i.succ)).Nonempty ∧
        intrinsicInterior ℝ (γ i.castSucc ∩ γ i.succ) ⊆ interior T := by
  classical
  rcases eq_or_ne Δ Δ' with rfl | hne_init
  · exact ⟨0, fun _ ↦ Δ, rfl, rfl, fun _ ↦ ⟨hΔ, hΔ_full⟩, fun i ↦ i.elim0⟩
  let K := complexOfTriangulation h𝔗.2
  have hK_fin : K.faces.Finite := finite_faces_complexOfTriangulation h𝔗
  let ℬ_faces : Finset (Finset E) :=
    hK_fin.toFinset.filter fun s ↦ s.card + 1 ≤ Module.finrank ℝ E
  let 𝒜 : Finset (AffineSubspace ℝ E) :=
    ℬ_faces.image fun s : Finset E ↦ affineSpan ℝ (s : Set E)
  have hcodim : ∀ A ∈ 𝒜, Module.finrank ℝ A.direction + 2 ≤ Module.finrank ℝ E := by
    intro A hA
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hsK, hscard⟩ := Finset.mem_filter.mp hs
    rw [hK_fin.mem_toFinset] at hsK
    rw [direction_affineSpan, ← Subtype.range_coe (s := (s : Set E))]
    let _ : Fintype s := s.fintypeCoeSort
    have _ : Nonempty s := hsK.1.to_subtype
    have hfr := hsK.2.1.finrank_vectorSpan_add_one
    rw [Fintype.card_coe] at hfr
    omega
  let Z : Set E := ⋃ A ∈ 𝒜, (A : Set E)
  let U' : Set E := interior T \ Z
  have hU'_conn : IsConnected U' := isConnected_open_sdiff_codim_two isOpen_interior hconn 𝒜 hcodim
  have hZ_nd : IsNowhereDense Z :=
    isNowhereDense_biUnion_affineSubspaces 𝒜 fun A hA ↦ by have := hcodim A hA; omega
  let ℱ := {S : Set E // S ∈ 𝔗 ∧ IsFullDimSimplex S}
  have hℱ_fin : ({S : Set E | S ∈ 𝔗 ∧ IsFullDimSimplex S}).Finite :=
    h𝔗.1.subset fun _ h ↦ h.1
  let _ : Fintype ℱ := hℱ_fin.fintype
  let piece : ℱ → Set U' := fun S ↦ Subtype.val ⁻¹' S.val
  have hpiece_closed : ∀ S : ℱ, IsClosed (piece S) :=
    fun S ↦ (h𝔗.2.isClosedSimplex S.property.1).isClosed.preimage continuous_subtypeVal
  have hpiece_ne : ∀ S : ℱ, (piece S).Nonempty := fun S ↦ by
    obtain ⟨q, hqS, hqZ⟩ := nonempty_sdiff_of_isNowhereDense isOpen_interior S.property.2.2 hZ_nd
    have hqT : q ∈ interior T :=
      interior_mono ((subset_biUnion_of_mem (u := id) S.property.1).trans h𝔗.2.biUnion_eq.le) hqS
    exact ⟨⟨q, hqT, hqZ⟩, interior_subset (s := S.val) hqS⟩
  have hcov_U' : (⋃ S : ℱ, piece S) = Set.univ := by
    refine Set.eq_univ_of_forall fun ⟨x, hxO, _⟩ ↦ ?_
    have hxT : x ∈ ⋃ (S ∈ 𝔗) (_ : IsFullDimSimplex S), S :=
      (h𝔗.2.sUnion_fullDim_eq hT).symm ▸ interior_subset hxO
    obtain ⟨S, hS𝔗, h⟩ := mem_iUnion₂.mp hxT
    obtain ⟨hSfull, hxS⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨S, hS𝔗, hSfull⟩, hxS⟩
  have : PreconnectedSpace U' := isPreconnected_iff_preconnectedSpace.mp hU'_conn.2
  have htrans := IsPreconnected.transGen_of_iUnion_of_isClosed (locallyFinite_of_finite piece)
    (hcov_U' ▸ isPreconnected_univ) hpiece_closed ⟨Δ, hΔ, hΔ_full⟩ ⟨Δ', hΔ', hΔ'_full⟩
    (hpiece_ne _) (hpiece_ne _)
  let Adj : ℱ → ℱ → Prop := fun S₁ S₂ ↦
    (S₁.val ∩ S₂.val) ∈ 𝔗 ∧
    IsClosedSimplex (S₁.val ∩ S₂.val) ∧
    Module.finrank ℝ (vectorSpan ℝ (S₁.val ∩ S₂.val)) = Module.finrank ℝ E - 1 ∧
    (intrinsicInterior ℝ (S₁.val ∩ S₂.val)).Nonempty ∧
    intrinsicInterior ℝ (S₁.val ∩ S₂.val) ⊆ interior T
  have hadj_of_meet : ∀ S₁ S₂ : ℱ, S₁ ≠ S₂ → (piece S₁ ∩ piece S₂).Nonempty → Adj S₁ S₂ := by
    intro S₁ S₂ hne ⟨⟨x, _, hxZ⟩, hx₁, hx₂⟩
    obtain ⟨s₁, hind₁, hcard₁, hs₁_eq⟩ := isFullDimSimplex_iff_card.mp S₁.property.2
    obtain ⟨s₂, hind₂, hcard₂, hs₂_eq⟩ := isFullDimSimplex_iff_card.mp S₂.property.2
    have hs₁K : s₁ ∈ K.faces := ⟨Finset.card_pos.mp (by omega), hind₁, hs₁_eq ▸ S₁.property.1⟩
    have hs₂K : s₂ ∈ K.faces := ⟨Finset.card_pos.mp (by omega), hind₂, hs₂_eq ▸ S₂.property.1⟩
    have hinter_eq : S₁.val ∩ S₂.val = convexHull ℝ ((s₁ ∩ s₂ : Finset E) : Set E) := by
      rw [hs₁_eq, hs₂_eq, K.convexHull_inter_convexHull hs₁K hs₂K, Finset.coe_inter]
    let sF := s₁ ∩ s₂
    have hx_F : x ∈ convexHull ℝ (sF : Set E) := hinter_eq ▸ ⟨hx₁, hx₂⟩
    have hsF_ne : sF.Nonempty := by
      rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
      exact ⟨x, hx_F⟩
    have hsF_K : sF ∈ K.faces := K.down_closed hs₁K Finset.inter_subset_left hsF_ne
    obtain ⟨t, htK, htsF, hxt⟩ :=
      Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hsF_K hx_F
    have ht_not_ℬ : t ∉ ℬ_faces := by
      intro htB
      have hA_mem : affineSpan ℝ (t : Set E) ∈ 𝒜 := Finset.mem_image_of_mem _ htB
      have hx_sp : x ∈ affineSpan ℝ (t : Set E) :=
        convexHull_subset_affineSpan (t : Set E) (intrinsicInterior_subset hxt)
      exact hxZ (mem_biUnion hA_mem hx_sp)
    have ht_card_ge : Module.finrank ℝ E ≤ t.card := by
      by_contra hlt
      exact ht_not_ℬ (Finset.mem_filter.mpr ⟨hK_fin.mem_toFinset.mpr htK, by omega⟩)
    have hsF_lt : sF.card < Module.finrank ℝ E + 1 := by
      by_contra hge
      have heq₁ : sF = s₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have heq₂ : sF = s₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (Subtype.ext (by rw [hs₁_eq, hs₂_eq, ← heq₁, ← heq₂]))
    have htsF_card : t.card ≤ sF.card := Finset.card_le_card htsF
    have hcardF : sF.card = Module.finrank ℝ E := by omega
    have hF_mem : S₁.val ∩ S₂.val ∈ 𝔗 := hinter_eq ▸ hsF_K.2.2
    have hF_simp : IsClosedSimplex (S₁.val ∩ S₂.val) := ⟨sF, hsF_ne, hsF_K.2.1, hinter_eq⟩
    have hF_dim : Module.finrank ℝ (vectorSpan ℝ (S₁.val ∩ S₂.val)) = Module.finrank ℝ E - 1 := by
      rw [hinter_eq, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
        ← Subtype.range_coe (s := (sF : Set E))]
      let _ : Fintype sF := sF.fintypeCoeSort
      have _ : Nonempty sF := hsF_ne.to_subtype
      have hfr := hsF_K.2.1.finrank_vectorSpan_add_one
      rw [Fintype.card_coe, hcardF] at hfr
      omega
    have hF_int_ne : (intrinsicInterior ℝ (S₁.val ∩ S₂.val)).Nonempty :=
      hF_simp.nonempty.intrinsicInterior hF_simp.convex
    have hF_int_sub : intrinsicInterior ℝ (S₁.val ∩ S₂.val) ⊆ interior T := by
      rw [hinter_eq]
      have hsub_union : S₁.val ∪ S₂.val ⊆ T := by
        rw [← h𝔗.2.biUnion_eq]
        exact union_subset (subset_biUnion_of_mem (u := id) S₁.property.1)
          (subset_biUnion_of_mem (u := id) S₂.property.1)
      have h1 := shared_facet_intrinsicInterior_subset_interior_union hind₁ hind₂ hcard₁ hcard₂
        (hs₁_eq ▸ hs₂_eq ▸ hinter_eq) hcardF (by omega)
      exact h1.trans (interior_mono (hs₁_eq ▸ hs₂_eq ▸ hsub_union))
    exact ⟨hF_mem, hF_simp, hF_dim, hF_int_ne, hF_int_sub⟩
  have hchain_ex : ∀ a b : ℱ,
      Relation.TransGen (fun u v : ℱ ↦ (piece u ∩ piece v).Nonempty) a b →
      a = b ∨ ∃ (r : ℕ) (γ : Fin (r + 1) → ℱ),
        γ 0 = a ∧ γ (Fin.last r) = b ∧ ∀ i : Fin r, Adj (γ i.castSucc) (γ i.succ) := by
    intro a b hrel
    induction hrel with
    | single hstep =>
      rename_i b'
      by_cases hab : a = b'
      · exact Or.inl hab
      · refine Or.inr ⟨1, ![a, b'], rfl, rfl, fun i ↦ ?_⟩
        fin_cases i
        simpa using hadj_of_meet a b' hab hstep
    | @tail c d _ hstep ih =>
      by_cases hcd : c = d
      · subst hcd; exact ih
      · have hadj_cd : Adj c d := hadj_of_meet c d hcd hstep
        rcases ih with rfl | ⟨r, γ, hγ0, hγr, hγ_adj⟩
        · refine Or.inr ⟨1, ![a, d], rfl, rfl, fun i ↦ ?_⟩
          fin_cases i
          simpa using hadj_cd
        · refine Or.inr ⟨r + 1, @Fin.snoc (r + 1) (fun _ ↦ ℱ) γ d, ?_,
            @Fin.snoc_last (r + 1) (fun _ ↦ ℱ) d γ, fun i ↦ ?_⟩
          · rw [← Fin.castSucc_zero, @Fin.snoc_castSucc (r + 1) (fun _ ↦ ℱ), hγ0]
          · cases i using Fin.lastCases with
            | last =>
              rw [@Fin.snoc_castSucc (r + 1) (fun _ ↦ ℱ), Fin.succ_last,
                @Fin.snoc_last (r + 1) (fun _ ↦ ℱ), hγr]
              exact hadj_cd
            | cast j =>
              have hsucc : j.castSucc.succ = j.succ.castSucc := Fin.ext (by simp)
              rw [@Fin.snoc_castSucc (r + 1) (fun _ ↦ ℱ) d γ j.castSucc, hsucc,
                @Fin.snoc_castSucc (r + 1) (fun _ ↦ ℱ) d γ j.succ]
              exact hγ_adj j
  rcases hchain_ex ⟨Δ, hΔ, hΔ_full⟩ ⟨Δ', hΔ', hΔ'_full⟩ htrans with heq | ⟨r, γ, h0, hlast, hadj⟩
  · exact False.elim (hne_init (congrArg Subtype.val heq))
  · exact ⟨r, fun i ↦ (γ i).val, congrArg Subtype.val h0, congrArg Subtype.val hlast,
      fun i ↦ (γ i).property, fun i ↦ hadj i⟩

end FacetConnectivity

/-! ### Negative triangulation witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Negative witness: the empty family of simplices does not triangulate the unit square in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isTriangulation_empty_unitSquare :
    ¬ IsTriangulation (∅ : Set (Set (EuclideanSpace ℝ (Fin 2))))
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
  intro h
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ x i ∧ x i ≤ 1} :=
    fun _ ↦ ⟨le_rfl, zero_le_one⟩
  rw [← h.biUnion_eq] at h0
  simp at h0

end Witnesses

end EuclideanGeometry
