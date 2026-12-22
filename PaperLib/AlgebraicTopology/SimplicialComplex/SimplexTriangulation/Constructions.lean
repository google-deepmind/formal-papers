module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplexTriangulation.General
public import Mathlib.LinearAlgebra.AffineSpace.Centroid

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Constructions on Finite Triangulations of $\Delta^d$

Explicit geometric simplicial complex constructions on $\Delta^d$:
- `Geometry.topSimplexTriangulation`: single-simplex triangulation and unique panchromaticity;
- `Geometry.coneComplex`: coning and unique-panchromaticity transfer;
- `Geometry.stellarSubdivideComplex`: stellar subdivision and non-uniqueness persistence.

## Main declarations

- `Geometry.topSimplexTriangulation`, `Geometry.instInhabitedSimplexTriangulation`,
  `Geometry.hasUniquePanchromatic_topSimplexTriangulation`
- `Geometry.coneComplex`, `Geometry.finite_faces_coneComplex`, `Geometry.space_coneComplex`,
  `Geometry.vertices_coneComplex`, `Geometry.mem_faces_and_card_coneComplex_iff`,
  `Geometry.SimplexTriangulation.hasUniquePanchromatic_of_coneComplex_iff`
- `Geometry.centroid_notMem_vertices_of_two_le_card`, `Geometry.stellarSubdivideComplex`,
  `Geometry.finite_faces_stellarSubdivideComplex`, `Geometry.space_stellarSubdivideComplex`,
  `Geometry.vertices_stellarSubdivideComplex`,
  `Geometry.mem_faces_and_card_stellarSubdivideComplex_iff`,
  `Geometry.SimplexTriangulation.not_hasUniquePanchromatic_of_stellarSubdivideComplex`

## References

* Luis Ángel Calvo Pascual, Susana Merchán Rubira, Diego de Pereda Sebastián, Javier Rodrigo
  Hitos, *Continuous Envy-Free Allocation via Reciprocal Preference Matrices: An Alternative to
  Sperner-Based Discretization*, arXiv:2610.38880 (2026) (source licensed under CC BY 4.0).
-/

namespace Geometry

section Helpers

private lemma extend_sub_weights_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : Finset E) (t : Finset ↥U) (w : ↥U → ℝ) (hw1 : t.sum w = 0)
    (hw2 : ∑ e ∈ t, w e • (e : E) = 0) :
    ∃ w₀ : E → ℝ, (∑ v ∈ U, w₀ v = 0) ∧ (∑ v ∈ U, w₀ v • v = 0) ∧ (∀ i ∈ t, w i = w₀ i.val) := by
  classical
  let w₀ : E → ℝ := fun v ↦ if hv : v ∈ U then if (⟨v, hv⟩ : ↥U) ∈ t then w ⟨v, hv⟩ else 0 else 0
  have heq : ∀ i ∈ t, w₀ i.val = w i := fun i hi ↦ by simp [w₀, i.property, hi]
  refine ⟨w₀, ?_, ?_, fun i hi ↦ (heq i hi).symm⟩
  · rw [← Finset.sum_coe_sort U, ← Finset.sum_subset (Finset.subset_univ t)
      fun x _ hx ↦ by simp [w₀, x.property, hx]]; exact (Finset.sum_congr rfl heq).trans hw1
  · rw [← Finset.sum_coe_sort U (fun v ↦ w₀ v • v), ← Finset.sum_subset (Finset.subset_univ t)
      fun x _ hx ↦ by simp [w₀, x.property, hx]]
    exact (Finset.sum_congr rfl fun i hi ↦ by rw [heq i hi]).trans hw2

private lemma exists_weights_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ w : E → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ v, w v ≠ 0 → v ∈ s) ∧
      (∑ v ∈ s, w v = 1) ∧ (∑ v ∈ s, w v • v = x) := by
  classical
  rw [Finset.mem_convexHull] at hx; obtain ⟨w₀, hw0, hwsum, rfl⟩ := hx
  refine ⟨fun v ↦ if v ∈ s then w₀ v else 0,
    fun v ↦ by dsimp only; split_ifs with hv; exacts [hw0 v hv, le_refl 0],
    fun v hv ↦ by by_contra h; simp [h] at hv,
    (Finset.sum_congr rfl fun v hv ↦ by simp [hv]).trans hwsum, ?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum]
  exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]

private lemma mem_convexHull_of_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset E} {w : E → ℝ} {x : E} (hw0 : ∀ v ∈ s, 0 ≤ w v)
    (hw1 : ∑ v ∈ s, w v = 1) (hwc : ∑ v ∈ s, w v • v = x) : x ∈ convexHull ℝ (s : Set E) :=
  Finset.mem_convexHull.mpr
    ⟨w, hw0, hw1, by rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]; simp only [id_eq, hwc]⟩

private lemma sum_superset_of_support {E M : Type*} [AddCommMonoid M] {s σ : Finset E}
    (hsσ : s ⊆ σ) {f : E → M} (hf : ∀ v, v ∉ s → f v = 0) :
    ∑ v ∈ σ, f v = ∑ v ∈ s, f v := (Finset.sum_subset hsσ fun v _ hvs ↦ hf v hvs).symm

private lemma linearIndependent_of_affineIndependent_sum_eq_one {d : ℕ}
    {F : Finset (Fin (d + 1) → ℝ)} (hind : AffineIndependent ℝ ((↑) : F → Fin (d + 1) → ℝ))
    (hsum : ∀ v ∈ F, ∑ c : Fin (d + 1), v c = 1) :
    LinearIndependent ℝ ((↑) : F → Fin (d + 1) → ℝ) := by
  rw [Fintype.linearIndependent_iff]; intro w hw
  have hw_sum : ∑ v : F, w v = 0 := by
    have hs := congrArg (fun x : Fin (d + 1) → ℝ ↦ ∑ c, x c) hw
    simp only [Finset.sum_apply, Pi.zero_apply, Finset.sum_const_zero, Pi.smul_apply,
      smul_eq_mul] at hs; rw [Finset.sum_comm] at hs
    simpa [← Finset.mul_sum, hsum _ (Subtype.coe_prop _)] using hs
  exact fun i ↦ hind.eq_zero_of_sum_eq_zero hw_sum hw i (Finset.mem_univ i)

private lemma centroid_eq_sum_inv_card {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : Finset E} (hτne : τ.Nonempty) : τ.centroid ℝ id = ∑ v ∈ τ, (τ.card : ℝ)⁻¹ • v := by
  rw [τ.centroid_eq_centerMass hτne id, Finset.centerMass_eq_of_sum_1 _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ τ hτne)]
  simp [Finset.centroidWeights_apply]

private lemma filter_pos_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset E} {w : E → ℝ} {x : E} (hw0 : ∀ v, 0 ≤ w v) (hsup : ∀ v, w v ≠ 0 → v ∈ s)
    (hsum : ∑ v ∈ s, w v = 1) (hcomb : ∑ v ∈ s, w v • v = x) :
    ∃ ω ⊆ s, (∀ v ∈ ω, 0 < w v) ∧ (∀ v, v ∉ ω → w v = 0) ∧
      (∑ v ∈ ω, w v = 1) ∧ (∑ v ∈ ω, w v • v = x) := by
  classical
  let ω := s.filter fun v ↦ 0 < w v
  have hout : ∀ v, v ∉ ω → w v = 0 := fun v hv ↦ by
    by_cases hvs : v ∈ s
    · exact le_antisymm (not_lt.mp fun h ↦ hv (Finset.mem_filter.mpr ⟨hvs, h⟩)) (hw0 v)
    · by_contra hne; exact hvs (hsup v hne)
  exact ⟨ω, Finset.filter_subset _ _, fun v hv ↦ (Finset.mem_filter.mp hv).2, hout,
    (sum_superset_of_support (Finset.filter_subset _ _) hout).symm.trans hsum,
    (sum_superset_of_support (Finset.filter_subset _ _)
      fun v hv ↦ by rw [hout v hv, zero_smul]).symm.trans hcomb⟩

private lemma eq_weights_of_affineIndep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {σ s₁ s₂ : Finset E} {w₁ w₂ : E → ℝ} {x : E}
    (hind : AffineIndependent ℝ ((↑) : σ → E)) (h1 : s₁ ⊆ σ) (h2 : s₂ ⊆ σ)
    (ho1 : ∀ v, v ∉ s₁ → w₁ v = 0) (ho2 : ∀ v, v ∉ s₂ → w₂ v = 0)
    (hs1 : ∑ v ∈ s₁, w₁ v = 1) (hs2 : ∑ v ∈ s₂, w₂ v = 1)
    (hc1 : ∑ v ∈ s₁, w₁ v • v = x) (hc2 : ∑ v ∈ s₂, w₂ v • v = x) :
    ∀ v ∈ σ, w₁ v = w₂ v :=
  hind.eq_of_sum_eq_sum_subtype
    ((sum_superset_of_support h1 ho1).trans (hs1.trans (hs2.symm.trans
      (sum_superset_of_support h2 ho2).symm)))
    ((sum_superset_of_support h1 fun v hv ↦ by rw [ho1 v hv, zero_smul]).trans (hc1.trans
      (hc2.symm.trans (sum_superset_of_support h2 fun v hv ↦ by rw [ho2 v hv, zero_smul]).symm)))

end Helpers

end Geometry

@[expose] public section

namespace Geometry

section TopSimplex

private lemma card_finset_simplexVertex (d : ℕ) :
    (Finset.univ.image (SimplexTriangulation.simplexVertex d)).card = d + 1 := by
  rw [Finset.card_image_of_injective _ (SimplexTriangulation.simplexVertex_injective d),
    Finset.card_univ, Fintype.card_fin]

private lemma isBoundaryTriangulated_of_faces_simplex :
    ∀ (d : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)),
      K.faces = {s : Finset (Fin (d + 1) → ℝ) |
        s.Nonempty ∧ s ⊆ Finset.univ.image (SimplexTriangulation.simplexVertex d)} →
      IsBoundaryTriangulated d K
  | 0, _, _ => trivial
  | n + 1, K, hK => by
    let V := Finset.univ.image (SimplexTriangulation.simplexVertex (n + 1))
    have hV : V.card = n + 2 := card_finset_simplexVertex (n + 1)
    have hK_pre : K.toPreAbstractSimplicialComplex = PreAbstractSimplicialComplex.simplex V :=
      SetLike.ext fun s ↦ by
        change s ∈ K.faces ↔ s ∈ PreAbstractSimplicialComplex.simplex V
        rw [hK, PreAbstractSimplicialComplex.mem_simplex]; rfl
    have hbdry : ∀ ρ, K.toPreAbstractSimplicialComplex.IsBoundaryRidge (n + 1) ρ ↔
        ∃ c : Fin (n + 2), ρ = V.erase (SimplexTriangulation.simplexVertex (n + 1) c) := by
      intro ρ; rw [hK_pre]; refine ⟨fun hρ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
      · obtain ⟨hr, -⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hρ
        obtain ⟨hρm, hρc⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hr
        have hρV := (PreAbstractSimplicialComplex.mem_simplex.mp hρm).2
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp
          (by rw [Finset.card_sdiff_of_subset hρV, hV, hρc]; omega : (V \ ρ).card = 1)
        obtain ⟨hvV, hvρ⟩ := Finset.mem_sdiff.mp (hv.symm ▸ Finset.mem_singleton_self v)
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hvV
        exact ⟨c, Finset.eq_of_subset_of_card_le (fun u hu ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ hvρ (h ▸ hu), hρV hu⟩) (by rw [Finset.card_erase_of_mem hvV, hV]; omega)⟩
      · subst hc
        have hcV := Finset.mem_image_of_mem (SimplexTriangulation.simplexVertex (n + 1))
          (Finset.mem_univ c)
        have hinc : (PreAbstractSimplicialComplex.simplex V).incidentFacets (n + 1)
            (V.erase (SimplexTriangulation.simplexVertex (n + 1) c)) = {V} := by
          ext σ; rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff, Set.mem_singleton_iff]
          exact ⟨fun hσ ↦ Finset.eq_of_subset_of_card_le
            (PreAbstractSimplicialComplex.mem_simplex.mp hσ.1).2 (by omega), by
              rintro rfl; exact ⟨PreAbstractSimplicialComplex.self_mem_simplex.mpr
                (Finset.card_pos.mp (by omega)), Finset.erase_subset _ _, hV⟩⟩
        rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff,
          PreAbstractSimplicialComplex.isRidge_iff, PreAbstractSimplicialComplex.mem_simplex]
        exact ⟨⟨⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hcV, hV]; omega),
          Finset.erase_subset _ _⟩, by rw [Finset.card_erase_of_mem hcV, hV]; omega⟩,
          by rw [hinc, Set.encard_singleton]⟩
    have hfacet : ∀ c : Fin (n + 2), (facetBoundaryComplex K c).faces =
        {ω : Finset (Fin (n + 1) → ℝ) |
          ω.Nonempty ∧ ω ⊆ Finset.univ.image (SimplexTriangulation.simplexVertex n)} := by
      intro c; ext ω; rw [mem_facetBoundaryComplex_iff, Set.mem_ofPred_eq]
      let ρc := V.erase (SimplexTriangulation.simplexVertex (n + 1) c)
      have hρc0 : ∀ v ∈ ρc, v c = 0 := fun v hv ↦ by
        obtain ⟨hvc, hvV⟩ := Finset.mem_erase.mp hv; obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hvV
        simp [SimplexTriangulation.simplexVertex_apply,
          show c ≠ c' from fun h ↦ hvc (congrArg _ h.symm)]
      have hρc_img : ρc.image (coordDrop n c) =
          Finset.univ.image (SimplexTriangulation.simplexVertex n) := by
        ext x; simp only [ρc, V, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and]
        refine ⟨fun ⟨v, ⟨hvc, c', hc'⟩, hvx⟩ ↦ ?_, fun ⟨i, hi⟩ ↦
          ⟨SimplexTriangulation.simplexVertex (n + 1) (c.succAbove i), ⟨fun h ↦ Fin.succAbove_ne c i
            (SimplexTriangulation.simplexVertex_injective (n + 1) h), c.succAbove i, rfl⟩,
            (coordDrop_simplexVertex_succAbove n c i).trans hi⟩⟩
        subst hc'; obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (fun h : c' = c ↦ hvc (congrArg _ h))
        exact ⟨i, (coordDrop_simplexVertex_succAbove n c i).symm.trans hvx⟩
      refine ⟨?_, fun ⟨hωne, hωsub⟩ ↦ ?_⟩
      · rintro ⟨τ, -, hτne, ⟨ρ, hρ, h0, hτρ⟩, rfl⟩; obtain ⟨c', rfl⟩ := (hbdry ρ).mp hρ
        have hcc' : c' = c := by
          by_contra hne; have hz := h0 _ (Finset.mem_erase.mpr ⟨fun h ↦ hne
            (SimplexTriangulation.simplexVertex_injective (n + 1) h.symm),
            Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩); simp at hz
        subst hcc'; exact ⟨Finset.image_nonempty.mpr hτne, hρc_img ▸ Finset.image_subset_image hτρ⟩
      · let τ := ω.image (coordLift n c)
        have hτρc : τ ⊆ ρc := fun v hv ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hωsub hx); rw [coordLift_simplexVertex]
          exact Finset.mem_erase.mpr ⟨fun h ↦ Fin.succAbove_ne c i
            (SimplexTriangulation.simplexVertex_injective (n + 1) h),
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        exact ⟨τ, hK ▸ ⟨Finset.image_nonempty.mpr hωne, hτρc.trans (Finset.erase_subset _ _)⟩,
          Finset.image_nonempty.mpr hωne, ⟨ρc, (hbdry ρc).mpr ⟨c, rfl⟩, hρc0, hτρc⟩,
          by ext x; simp [τ, Finset.mem_image, coordDrop_coordLift]⟩
    refine ⟨fun ρ hρ ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := (hbdry ρ).mp hρ; refine ⟨c, fun v hv ↦ ?_⟩
      obtain ⟨hvc, hvV⟩ := Finset.mem_erase.mp hv; obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hvV
      simp [SimplexTriangulation.simplexVertex_apply,
        show c ≠ c' from fun h ↦ hvc (congrArg _ h.symm)]
    · have hf := hfacet c; let Vn := Finset.univ.image (SimplexTriangulation.simplexVertex n)
      have hVn : Vn.card = n + 1 := card_finset_simplexVertex n
      have hpre : (facetBoundaryComplex K c).toPreAbstractSimplicialComplex =
          PreAbstractSimplicialComplex.simplex Vn := SetLike.ext fun s ↦ by
        change s ∈ (facetBoundaryComplex K c).faces ↔ s ∈ PreAbstractSimplicialComplex.simplex Vn
        rw [hf, PreAbstractSimplicialComplex.mem_simplex]; rfl
      refine ⟨Vn.powerset.finite_toSet.subset fun s hs ↦ Finset.mem_powerset.mpr (hf ▸ hs).2,
        hpre ▸ (PreAbstractSimplicialComplex.isPseudomanifold_simplex hVn).isWeakPseudomanifold,
        Set.Subset.antisymm (Set.iUnion₂_subset fun s hs ↦ by
          rw [← SimplexTriangulation.convexHull_finset_simplexVertex n]
          exact convexHull_mono (Finset.coe_subset.mpr (hf ▸ hs).2)) ?_,
        isBoundaryTriangulated_of_faces_simplex n _ hf⟩
      rw [← SimplexTriangulation.convexHull_finset_simplexVertex n]
      exact (facetBoundaryComplex K c).convexHull_subset_space
        (hf ▸ ⟨Finset.card_pos.mp (by rw [hVn]; omega), Finset.Subset.rfl⟩)

/-- The trivial single-facet triangulation of $\Delta^d$, whose faces are all nonempty subsets of
the $(d + 1)$ standard corners `SimplexTriangulation.simplexVertex d`. -/
def topSimplexTriangulation (d : ℕ) : SimplexTriangulation d where
  faces := {s : Finset (Fin (d + 1) → ℝ) |
    s.Nonempty ∧ s ⊆ Finset.univ.image (SimplexTriangulation.simplexVertex d)}
  indep := fun {s} hs ↦ (SimplexTriangulation.affineIndependent_simplexVertex d).range.mono
    fun v hv ↦ by obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (hs.2 hv); exact ⟨c, rfl⟩
  isRelLowerSet_faces := fun {s} hs ↦ ⟨hs.1, fun _ hts ht ↦ ⟨ht, hts.trans hs.2⟩⟩
  inter_subset_convexHull := fun {s t} hs ht ↦ by
    have hind : AffineIndependent ℝ ((↑) : (s ∪ t : Finset _) → Fin (d + 1) → ℝ) :=
      (SimplexTriangulation.affineIndependent_simplexVertex d).range.mono fun v hv ↦ by
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ((Finset.union_subset hs.2 ht.2) hv)
        exact ⟨c, rfl⟩
    exact (hind.convexHull_inter (s := s ∪ t)
      Finset.subset_union_left Finset.subset_union_right).symm.subset
  finite_faces :=
    (Finset.univ.image (SimplexTriangulation.simplexVertex d)).powerset.finite_toSet.subset
      fun _ hs ↦ Finset.mem_powerset.mpr hs.2
  isWeakPseudomanifold := by
    let V := Finset.univ.image (SimplexTriangulation.simplexVertex d)
    have hpre : ({ faces := {s : Finset (Fin (d + 1) → ℝ) | s.Nonempty ∧ s ⊆ V}
                   isRelLowerSet_faces := fun {s} hs ↦ ⟨hs.1, fun _ hts ht ↦ ⟨ht, hts.trans hs.2⟩⟩
                 } : PreAbstractSimplicialComplex _) = PreAbstractSimplicialComplex.simplex V :=
      SetLike.ext fun _ ↦ PreAbstractSimplicialComplex.mem_simplex.symm
    rw [hpre]; exact (PreAbstractSimplicialComplex.isPseudomanifold_simplex
      (card_finset_simplexVertex d)).isWeakPseudomanifold
  space_eq := by
    let V := Finset.univ.image (SimplexTriangulation.simplexVertex d)
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun s hs ↦ by
      rw [← SimplexTriangulation.convexHull_finset_simplexVertex d]
      exact convexHull_mono (Finset.coe_subset.mpr hs.2)) fun x hx ↦ ?_
    rw [← SimplexTriangulation.convexHull_finset_simplexVertex d] at hx
    exact Set.mem_biUnion (x := V)
      ⟨Finset.card_pos.mp (by rw [card_finset_simplexVertex d]; omega), Finset.Subset.rfl⟩ hx
  boundary_triangulated := by exact isBoundaryTriangulated_of_faces_simplex d _ rfl

/-- Canonical inhabited instance for `SimplexTriangulation d` via `topSimplexTriangulation d`. -/
instance instInhabitedSimplexTriangulation (d : ℕ) : Inhabited (SimplexTriangulation d) :=
  ⟨topSimplexTriangulation d⟩

/-- Faces of `topSimplexTriangulation d`: all nonempty subsets of the corner vertex finset. -/
@[simp] theorem faces_topSimplexTriangulation (d : ℕ) :
    (topSimplexTriangulation d).faces =
      {s : Finset (Fin (d + 1) → ℝ) |
        s.Nonempty ∧ s ⊆ Finset.univ.image (SimplexTriangulation.simplexVertex d)} := rfl

/-- Vertices of `topSimplexTriangulation d`: the $(d + 1)$ standard corners. -/
@[simp] theorem vertices_topSimplexTriangulation (d : ℕ) :
    (topSimplexTriangulation d).vertices = Set.range (SimplexTriangulation.simplexVertex d) := by
  ext v; simp [Geometry.SimplicialComplex.mem_vertices, faces_topSimplexTriangulation]

/-- `topSimplexTriangulation d` has a unique elementary $d$-simplex, namely all $(d + 1)$
corners. -/
@[simp] theorem elementarySimplices_topSimplexTriangulation (d : ℕ) :
    (topSimplexTriangulation d).elementarySimplices =
      {Finset.univ.image (SimplexTriangulation.simplexVertex d)} := by
  ext σ; have hcard := card_finset_simplexVertex d
  simp only [SimplexTriangulation.mem_elementarySimplices_iff, faces_topSimplexTriangulation,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨_, hsub⟩, hc⟩ ↦ Finset.eq_of_subset_of_card_le hsub (by omega), ?_⟩
  rintro rfl; exact ⟨⟨Finset.card_pos.mp (by omega), Finset.Subset.rfl⟩, hcard⟩

/-- The unique elementary $d$-simplex of `topSimplexTriangulation d` has the unique panchromatic
property for every corner permutation $\pi \in \mathfrak{S}_{d + 1}$. -/
theorem hasUniquePanchromatic_topSimplexTriangulation (d : ℕ) (π : Equiv.Perm (Fin (d + 1))) :
    (topSimplexTriangulation d).HasUniquePanchromatic π
      (Finset.univ.image (SimplexTriangulation.simplexVertex d)) := by
  rw [SimplexTriangulation.hasUniquePanchromatic_iff_one,
    SimplexTriangulation.hasUniquePanchromatic_iff]
  refine ⟨by simp, canonicalSpernerLabelling d,
    isSpernerLabelling_canonicalSpernerLabelling (topSimplexTriangulation d), fun τ hτ ↦ ?_⟩
  rw [elementarySimplices_topSimplexTriangulation, Set.mem_singleton_iff] at hτ
  refine ⟨fun _ ↦ hτ, fun h ↦ ?_⟩
  obtain ⟨σ, hσ, _⟩ := (topSimplexTriangulation d).exists_isPanchromatic_of_isSpernerLabelling
    (isSpernerLabelling_canonicalSpernerLabelling (topSimplexTriangulation d))
  rw [elementarySimplices_topSimplexTriangulation, Set.mem_singleton_iff] at hσ; rwa [h, ← hσ]

end TopSimplex

section ConeConstruction

private lemma apex_ne_coordLift {d : ℕ} (v : Fin (d + 1) → ℝ) :
    coordLift d (Fin.last (d + 1)) v ≠
      SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1)) := fun h ↦ by
  have hc := congrFun h (Fin.last (d + 1))
  simp [coordLift_self, SimplexTriangulation.simplexVertex_apply] at hc

private lemma apex_notMem_image_coordLift {d : ℕ} (σ : Finset (Fin (d + 1) → ℝ)) :
    SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1)) ∉
      σ.image (coordLift d (Fin.last (d + 1))) := fun h ↦ by
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp h; exact apex_ne_coordLift v hv

private lemma mem_faces_nonempty_of_space_eq_stdSimplex {d : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)} (hspace : K.space = stdSimplex d) :
    ∃ σ, σ ∈ K.faces := by
  obtain ⟨σ, hσ, -⟩ := Geometry.SimplicialComplex.mem_space_iff.mp
    (hspace ▸ SimplexTriangulation.simplexVertex_mem_stdSimplex d 0)
  exact ⟨σ, hσ⟩

private lemma cone_mem_eq_zero {d : ℕ} {s : Finset (Fin (d + 2) → ℝ)} {σ : Finset (Fin (d + 1) → ℝ)}
    (hs : s ⊆ insert (SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1)))
      (σ.image (coordLift d (Fin.last (d + 1)))))
    {v : Fin (d + 2) → ℝ} (hv : v ∈ s)
    (hne : v ≠ SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1))) :
    v (Fin.last (d + 1)) = 0 := by
  rcases Finset.mem_insert.mp (hs hv) with rfl | hmem
  · exact absurd rfl hne
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hmem; exact coordLift_self d _ y

private lemma cone_lift_drop_combo {d : ℕ} {x : Fin (d + 2) → ℝ} (hx : x (Fin.last (d + 1)) ≠ 1) :
    (1 - x (Fin.last (d + 1))) • coordLift d (Fin.last (d + 1))
        ((1 - x (Fin.last (d + 1)))⁻¹ • coordDrop d (Fin.last (d + 1)) x) +
      x (Fin.last (d + 1)) • SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1)) = x := by
  have hne : 1 - x (Fin.last (d + 1)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  ext j; by_cases hj : j = Fin.last (d + 1)
  · subst hj; simp [coordLift_self, SimplexTriangulation.simplexVertex_apply]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordLift_succAbove, coordDrop_apply,
      SimplexTriangulation.simplexVertex_apply, Fin.succAbove_ne (Fin.last (d + 1)) i, ↓reduceIte,
      mul_zero, add_zero, mul_inv_cancel_left₀ hne]

private lemma cone_coord_last_eq {d : ℕ} {s : Finset (Fin (d + 2) → ℝ)}
    {σ : Finset (Fin (d + 1) → ℝ)} {w : (Fin (d + 2) → ℝ) → ℝ} {x : Fin (d + 2) → ℝ}
    (hs : s ⊆ insert (SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1)))
      (σ.image (coordLift d (Fin.last (d + 1)))))
    (hsup : ∀ v, w v ≠ 0 → v ∈ s) (hcomb : ∑ v ∈ s, w v • v = x) :
    x (Fin.last (d + 1)) = w (SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1))) := by
  classical
  let apex := SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1))
  rw [← hcomb, Finset.sum_apply]; by_cases ha : apex ∈ s
  · rw [← Finset.add_sum_erase s _ ha, Finset.sum_eq_zero fun v hv ↦ by
      rw [Pi.smul_apply, smul_eq_mul,
        cone_mem_eq_zero hs (Finset.mem_of_mem_erase hv) (Finset.mem_erase.mp hv).1, mul_zero],
      add_zero]; simp [apex]
  · rw [show w apex = 0 from by by_contra hne; exact ha (hsup apex hne)]
    exact Finset.sum_eq_zero fun v hv ↦ by
      rw [Pi.smul_apply, smul_eq_mul,
        cone_mem_eq_zero hs hv fun h ↦ ha (by simpa [apex] using h ▸ hv), mul_zero]

private lemma cone_drop_convexHull {d : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)}
    {s : Finset (Fin (d + 2) → ℝ)} {σ : Finset (Fin (d + 1) → ℝ)}
    {w : (Fin (d + 2) → ℝ) → ℝ} {x : Fin (d + 2) → ℝ}
    (hs : s ⊆ insert (SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1)))
      (σ.image (coordLift d (Fin.last (d + 1))))) (hσ : σ ∈ K.faces)
    (hw0 : ∀ v, 0 ≤ w v) (hsup : ∀ v, w v ≠ 0 → v ∈ s) (hw1 : ∑ v ∈ s, w v = 1)
    (hcomb : ∑ v ∈ s, w v • v = x) (hpos : 0 < 1 - x (Fin.last (d + 1))) :
    (1 - x (Fin.last (d + 1)))⁻¹ • coordDrop d (Fin.last (d + 1)) x ∈
        convexHull ℝ (((s.erase (SimplexTriangulation.simplexVertex (d + 1)
          (Fin.last (d + 1)))).image (coordDrop d (Fin.last (d + 1))) : Finset _) : Set _) ∧
      (s.erase (SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1)))).image
        (coordDrop d (Fin.last (d + 1))) ∈ K.faces := by
  classical
  let c₀ := Fin.last (d + 1); let apex := SimplexTriangulation.simplexVertex (d + 1) c₀
  have hdrop_mem : (s.erase apex).image (coordDrop d c₀) ⊆ σ := fun y hy ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_insert.mp (hs (Finset.mem_of_mem_erase hv)) with rfl | hmem
    · exact absurd rfl (Finset.mem_erase.mp hv).1
    · obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp hmem; rwa [← hzv, coordDrop_coordLift]
  have hxt := cone_coord_last_eq hs hsup hcomb
  have hsum_s' : ∑ v ∈ s.erase apex, w v = 1 - x c₀ := by
    by_cases ha : apex ∈ s
    · linarith [Finset.add_sum_erase s w ha, hw1, hxt]
    · have hwa : w apex = 0 := by by_contra hne; exact ha (hsup apex hne)
      rw [Finset.erase_eq_of_notMem ha, hw1, hxt, hwa, sub_zero]
  have hs'ne : (s.erase apex).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hsum_s'; linarith
  have hdrop_apex : coordDrop d c₀ apex = 0 := by
    ext i; simp [apex, SimplexTriangulation.simplexVertex_apply, Fin.succAbove_ne]
  have hcm : (1 - x c₀)⁻¹ • coordDrop d c₀ x = (s.erase apex).centerMass w (coordDrop d c₀) := by
    rw [Finset.centerMass, hsum_s']; congr 1
    have hlin : coordDrop d c₀ (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • coordDrop d c₀ v := by
      rw [show coordDrop d c₀ = coordDropLinearMap d c₀ from rfl, map_sum]; simp
    rw [← hcomb, hlin]
    by_cases ha : apex ∈ s
    · rw [← Finset.add_sum_erase s _ ha, hdrop_apex, smul_zero, zero_add]
    · rw [Finset.erase_eq_of_notMem ha]
  rw [hcm]
  exact ⟨Finset.centerMass_mem_convexHull _ (fun v _ ↦ hw0 v) (hsum_s'.symm ▸ hpos)
      fun v hv ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv),
    K.down_closed hσ hdrop_mem (Finset.image_nonempty.mpr hs'ne)⟩

/-- The cone over a geometric simplicial complex `K` in $\mathbb{R}^{d + 1}$, obtained by lifting
all faces of `K` along `coordLift d (Fin.last (d + 1))` and coning with the top corner
`SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1))`. Intended for complexes with
`K.faces.Nonempty` (on the empty complex `⊥`, this produces `⊥`). -/
def coneComplex {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)) :
    Geometry.SimplicialComplex ℝ (Fin (d + 2) → ℝ) where
  faces := {s : Finset (Fin (d + 2) → ℝ) | s.Nonempty ∧ ∃ σ ∈ K.faces,
    s ⊆ insert (SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1)))
      (σ.image (coordLift d (Fin.last (d + 1))))}
  indep := by
    classical
    rintro s ⟨-, σ, hσ, hs⟩
    let c₀ := Fin.last (d + 1); let apex := SimplexTriangulation.simplexVertex (d + 1) c₀
    refine (?_ : AffineIndependent ℝ
        ((↑) : (insert apex (σ.image (coordLift d c₀)) : Finset _) → Fin (d + 2) → ℝ)).mono
      fun v hv ↦ hs (Finset.mem_coe.mp hv)
    rw [affineIndependent_iff]; intro t w hw_sum hw_comb i hi
    obtain ⟨w₀, hw0_sum, hw0_comb, hw0_eq⟩ := extend_sub_weights_zero _ t w hw_sum hw_comb
    have hapex0 : w₀ apex = 0 := by
      have hcoord := congrFun hw0_comb c₀
      rw [Finset.sum_apply, Finset.sum_insert (apex_notMem_image_coordLift σ),
        Finset.sum_eq_zero fun v hv ↦ by
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv
          rw [Pi.smul_apply, smul_eq_mul, coordLift_self d c₀ x, mul_zero], add_zero] at hcoord
      simpa [apex, c₀] using hcoord
    rw [Finset.sum_insert (apex_notMem_image_coordLift σ), hapex0, zero_add] at hw0_sum
    rw [Finset.sum_insert (apex_notMem_image_coordLift σ), hapex0, zero_smul, zero_add] at hw0_comb
    have hall0 := (affineIndependent_image_coordLift (c := c₀)
      (K.indep hσ)).eq_zero_of_sum_eq_zero_subtype hw0_sum hw0_comb
    rw [hw0_eq i hi]; exact (Finset.mem_insert.mp i.property).elim (fun h ↦ by rwa [h])
        (hall0 i.val)
  isRelLowerSet_faces := fun {s} ⟨hsne, σ, hσ, hs⟩ ↦
    ⟨hsne, fun _ hts htne ↦ ⟨htne, σ, hσ, hts.trans hs⟩⟩
  inter_subset_convexHull := by
    classical
    rintro s₁ s₂ ⟨_, σ₁, hσ₁, hs₁⟩ ⟨_, σ₂, hσ₂, hs₂⟩ x ⟨hx1, hx2⟩
    let c₀ := Fin.last (d + 1); let apex := SimplexTriangulation.simplexVertex (d + 1) c₀
    obtain ⟨α, hα0, hα_sup, hα_sum, hα_comb⟩ := exists_weights_of_mem_convexHull hx1
    obtain ⟨β, hβ0, hβ_sup, hβ_sum, hβ_comb⟩ := exists_weights_of_mem_convexHull hx2
    have ht1 := cone_coord_last_eq hs₁ hα_sup hα_comb
    have ht2 := cone_coord_last_eq hs₂ hβ_sup hβ_comb
    rw [← Finset.coe_inter]; have ht_nonneg : 0 ≤ x c₀ := ht1 ▸ hα0 apex
    have ht_le : x c₀ ≤ 1 := by
      by_cases ha : apex ∈ s₁
      · exact ht1 ▸ hα_sum ▸ Finset.single_le_sum (fun v _ ↦ hα0 v) ha
      · rw [ht1, show α apex = 0 from by by_contra h; exact ha (hα_sup apex h)]; norm_num
    by_cases ht1_eq : x c₀ = 1
    · have ha1 := hα_sup apex (by linarith); have ha2 := hβ_sup apex (by linarith)
      have hx_apex : x = apex := by
        have hz : ∀ v ∈ s₁.erase apex, α v = 0 := fun v hv ↦ le_antisymm (by
          linarith [Finset.single_le_sum (fun u _ ↦ hα0 u) hv,
            Finset.add_sum_erase s₁ α ha1, hα_sum, ht1, ht1_eq]) (hα0 v)
        rw [← hα_comb, ← Finset.add_sum_erase s₁ (fun v ↦ α v • v) ha1,
          Finset.sum_eq_zero fun v hv ↦ by simp [hz v hv], add_zero, ← ht1, ht1_eq, one_smul]
      exact hx_apex ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨ha1, ha2⟩))
    · have hpos : 0 < 1 - x c₀ := by linarith [lt_of_le_of_ne ht_le ht1_eq]
      obtain ⟨hx1', hf1⟩ := cone_drop_convexHull hs₁ hσ₁ hα0 hα_sup hα_sum hα_comb hpos
      obtain ⟨hx2', hf2⟩ := cone_drop_convexHull hs₂ hσ₂ hβ0 hβ_sup hβ_sum hβ_comb hpos
      have hinter := K.inter_subset_convexHull hf1 hf2 ⟨hx1', hx2'⟩
      rw [← Finset.coe_inter] at hinter
      have hy_conv : coordLift d c₀ ((1 - x c₀)⁻¹ • coordDrop d c₀ x) ∈
          convexHull ℝ ((s₁ ∩ s₂ : Finset _) : Set _) := by
        let Tset := (s₁.erase apex).image (coordDrop d c₀) ∩
          (s₂.erase apex).image (coordDrop d c₀)
        have himg := (coordLiftLinearMap d c₀).toAffineMap.image_convexHull (Tset : Set _)
        refine convexHull_mono ?_ (by
          change (coordLiftLinearMap d c₀).toAffineMap ((1 - x c₀)⁻¹ • coordDrop d c₀ x) ∈
            convexHull ℝ ((coordLiftLinearMap d c₀).toAffineMap '' (Tset : Set _))
          rw [← himg]; exact Set.mem_image_of_mem _ hinter)
        rintro w ⟨z, hz, rfl⟩; obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hz)
        obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨v₂, hv₂, hv12⟩ := Finset.mem_image.mp hz2
        have hv1_eq := coordLift_coordDrop
          (cone_mem_eq_zero hs₁ (Finset.mem_of_mem_erase hv₁) (Finset.mem_erase.mp hv₁).1)
        have hv2_eq := coordLift_coordDrop
          (cone_mem_eq_zero hs₂ (Finset.mem_of_mem_erase hv₂) (Finset.mem_erase.mp hv₂).1)
        change coordLift d c₀ (coordDrop d c₀ v₁) ∈ ((s₁ ∩ s₂ : Finset _) : Set _)
        rw [hv1_eq]; exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hv₁,
          (by rw [← hv1_eq, ← hv12, hv2_eq] : v₁ = v₂) ▸ Finset.mem_of_mem_erase hv₂⟩)
      by_cases ht0 : x c₀ = 0
      · simpa [ht0, coordLift_coordDrop ht0] using hy_conv
      · rw [← cone_lift_drop_combo ht1_eq]
        exact (convex_convexHull ℝ _) hy_conv (subset_convexHull ℝ _ (Finset.mem_coe.mpr
          (Finset.mem_inter.mpr ⟨hα_sup apex (ht1 ▸ ht0), hβ_sup apex (ht2 ▸ ht0)⟩)))
          (le_of_lt hpos) ht_nonneg (by ring)

/-- Definitional equation for the face set of `Geometry.coneComplex`. -/
theorem coneComplex_faces_def {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)) :
    (coneComplex K).faces = {s : Finset (Fin (d + 2) → ℝ) |
      s.Nonempty ∧ ∃ σ ∈ K.faces,
        s ⊆ insert (SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1)))
          (σ.image (coordLift d (Fin.last (d + 1))))} := rfl

/-- Membership characterization for `Geometry.coneComplex`. -/
theorem mem_coneComplex_iff {d : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)}
    {s : Finset (Fin (d + 2) → ℝ)} :
    s ∈ (coneComplex K).faces ↔
      s.Nonempty ∧ ∃ σ ∈ K.faces,
        s ⊆ insert (SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1)))
          (σ.image (coordLift d (Fin.last (d + 1)))) := Iff.rfl

/-- If `K` has finitely many faces, then `coneComplex K` has finitely many faces. -/
theorem finite_faces_coneComplex {d : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)}
    (hfin : K.faces.Finite) :
    (coneComplex K).faces.Finite := by
  classical
  exact (hfin.biUnion fun σ _ ↦ (insert (SimplexTriangulation.simplexVertex (d + 1)
      (Fin.last (d + 1))) (σ.image (coordLift d (Fin.last (d + 1))))).powerset.finite_toSet).subset
    fun s hs ↦ by
      obtain ⟨-, σ, hσ, hsσ⟩ := mem_coneComplex_iff.mp hs
      exact Set.mem_biUnion hσ (Finset.mem_powerset.mpr hsσ)

/-- The geometric realization of `coneComplex K` equals `stdSimplex (d + 1)` when
`K.space = stdSimplex d`. -/
theorem space_coneComplex {d : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)}
    (hspace : K.space = stdSimplex d) : (coneComplex K).space = stdSimplex (d + 1) := by
  classical
  let c₀ := Fin.last (d + 1); let apex := SimplexTriangulation.simplexVertex (d + 1) c₀
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun s hs ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨-, σ, hσ, hsσ⟩ := mem_coneComplex_iff.mp hs
    refine convexHull_min (fun v hv ↦ ?_) (convex_stdSimplex (d + 1))
    rcases Finset.mem_insert.mp (hsσ (Finset.mem_coe.mp hv)) with rfl | hmem
    · exact SimplexTriangulation.simplexVertex_mem_stdSimplex (d + 1) c₀
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmem
      rw [coordLift_mem_stdSimplex_iff, ← hspace]; exact K.subset_space hσ hy
  · rw [Geometry.SimplicialComplex.mem_space_iff]; have hx_std := mem_stdSimplex_iff.mp hx
    by_cases hx1 : x c₀ = 1
    · have hxeq : x = apex := by
        ext j; by_cases hj : j = c₀
        · simp [hj, hx1, apex]
        · have hle := Finset.single_le_sum (fun i _ ↦ hx_std.1 i)
            (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
          have hsum_er : ∑ i ∈ Finset.univ.erase c₀, x i = 0 := by
            linarith [Finset.add_sum_erase Finset.univ x (Finset.mem_univ c₀), hx_std.2, hx1]
          simp [hj, le_antisymm (hsum_er ▸ hle) (hx_std.1 j), apex]
      obtain ⟨σ, hσ⟩ := mem_faces_nonempty_of_space_eq_stdSimplex hspace
      exact ⟨{apex}, mem_coneComplex_iff.mpr ⟨Finset.singleton_nonempty apex, σ, hσ,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩,
        hxeq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self _))⟩
    · have hle1 : x c₀ ≤ 1 := by
        simpa [hx_std.2] using Finset.single_le_sum (fun i _ ↦ hx_std.1 i) (Finset.mem_univ c₀)
      have ht_pos : 0 < 1 - x c₀ := by linarith [lt_of_le_of_ne hle1 hx1]
      let y : Fin (d + 1) → ℝ := (1 - x c₀)⁻¹ • coordDrop d c₀ x
      have hy_std : y ∈ stdSimplex d := by
        rw [mem_stdSimplex_iff]
        refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)) (hx_std.1 _), ?_⟩
        simp only [y, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, coordDrop_apply]
        have hsum_drop : ∑ i : Fin (d + 1), x (c₀.succAbove i) = 1 - x c₀ := by
          linarith [Fin.sum_univ_succAbove x c₀, hx_std.2]
        rw [hsum_drop, inv_mul_cancel₀ (ne_of_gt ht_pos)]
      obtain ⟨σ, hσ, hy_conv⟩ := Geometry.SimplicialComplex.mem_space_iff.mp (hspace ▸ hy_std)
      refine ⟨insert apex (σ.image (coordLift d c₀)),
        mem_coneComplex_iff.mpr ⟨Finset.insert_nonempty _ _, σ, hσ, Finset.Subset.rfl⟩, ?_⟩
      have himg := (coordLiftLinearMap d c₀).toAffineMap.image_convexHull (σ : Set _)
      have hlift_conv : coordLift d c₀ y ∈
          convexHull ℝ ((insert apex (σ.image (coordLift d c₀)) : Finset _) : Set _) :=
        convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) (by
          rw [Finset.coe_image]
          change (coordLiftLinearMap d c₀).toAffineMap y ∈
            convexHull ℝ ((coordLiftLinearMap d c₀).toAffineMap '' (σ : Set _))
          rw [← himg]; exact Set.mem_image_of_mem _ hy_conv)
      rw [← cone_lift_drop_combo hx1]
      exact (convex_convexHull ℝ _) hlift_conv
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
        (le_of_lt ht_pos) (hx_std.1 c₀) (by ring)

/-- The vertex set of `coneComplex K` is the disjoint union of the lifted vertices of `K`
and the cone apex `SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1))` when
`K.space = stdSimplex d`. -/
theorem vertices_coneComplex {d : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)}
    (hspace : K.space = stdSimplex d) :
    (coneComplex K).vertices =
      insert (SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1)))
        (coordLift d (Fin.last (d + 1)) '' K.vertices) := by
  classical
  ext v; simp only [Geometry.SimplicialComplex.mem_vertices, mem_coneComplex_iff,
    Set.mem_insert_iff, Set.mem_image, Finset.singleton_nonempty, true_and,
    Finset.singleton_subset_iff]
  refine ⟨fun ⟨σ, hσ, hmem⟩ ↦ ?_, ?_⟩
  · rcases Finset.mem_insert.mp hmem with rfl | hlift
    · exact Or.inl rfl
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hlift
      exact Or.inr ⟨u, K.down_closed hσ (Finset.singleton_subset_iff.mpr hu)
        (Finset.singleton_nonempty u), rfl⟩
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · obtain ⟨σ, hσ⟩ := mem_faces_nonempty_of_space_eq_stdSimplex hspace
      exact ⟨σ, hσ, Finset.mem_insert_self _ _⟩
    · exact ⟨{u}, hu, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_singleton_self u))⟩

/-- Characterization of $(d + 2)$-element faces of `coneComplex K` when `K.space = stdSimplex d`. -/
theorem mem_faces_and_card_coneComplex_iff {d : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)}
    (hspace : K.space = stdSimplex d) {s : Finset (Fin (d + 2) → ℝ)} :
    s ∈ (coneComplex K).faces ∧ s.card = d + 2 ↔
      ∃ σ ∈ K.faces, σ.card = d + 1 ∧
        s = insert (SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1)))
          (σ.image (coordLift d (Fin.last (d + 1)))) := by
  classical
  refine ⟨fun ⟨hs, hcard⟩ ↦ ?_, fun ⟨σ, hσ, hcard, heq⟩ ↦ ?_⟩
  · obtain ⟨-, σ, hσ, hsσ⟩ := mem_coneComplex_iff.mp hs
    have hli := linearIndependent_of_affineIndependent_sum_eq_one (K.indep hσ) fun v hv ↦
      (mem_stdSimplex_iff.mp (hspace ▸ K.subset_space hσ hv)).2
    have hσ_le : σ.card ≤ d + 1 := by
      have h := hli.fintype_card_le_finrank; rwa [Fintype.card_coe, Module.finrank_fin_fun] at h
    have hcard_ins : (insert (SimplexTriangulation.simplexVertex (d + 1) (Fin.last (d + 1)))
        (σ.image (coordLift d (Fin.last (d + 1))))).card = σ.card + 1 := by
      rw [Finset.card_insert_of_notMem (apex_notMem_image_coordLift σ),
        Finset.card_image_of_injective _ (coordLift_injective d (Fin.last (d + 1)))]
    have hle := Finset.card_le_card hsσ
    exact ⟨σ, hσ, by omega, Finset.eq_of_subset_of_card_le hsσ (by omega)⟩
  · subst heq
    refine ⟨mem_coneComplex_iff.mpr ⟨Finset.insert_nonempty _ _, σ, hσ, Finset.Subset.rfl⟩, ?_⟩
    rw [Finset.card_insert_of_notMem (apex_notMem_image_coordLift σ),
      Finset.card_image_of_injective _ (coordLift_injective d (Fin.last (d + 1))), hcard]

namespace SimplexTriangulation

private lemma isPanchromatic_cone_iff {d : ℕ} {τ : Finset (Fin (d + 1) → ℝ)} (hτ : τ.card = d + 1)
    {L : (Fin (d + 1) → ℝ) → Fin (d + 1)} {L' : (Fin (d + 2) → ℝ) → Fin (d + 2)}
    (hL'_apex : L' (simplexVertex (d + 1) (Fin.last (d + 1))) = Fin.last (d + 1))
    (hL'_cast : ∀ v ∈ τ, (L v).castSucc = L' (coordLift d (Fin.last (d + 1)) v)) :
    IsPanchromatic d L τ ↔
      IsPanchromatic (d + 1) L' (insert (simplexVertex (d + 1) (Fin.last (d + 1)))
        (τ.image (coordLift d (Fin.last (d + 1))))) := by
  classical
  let c₀ := Fin.last (d + 1); let apex := simplexVertex (d + 1) c₀
  have hcard1 : (insert apex (τ.image (coordLift d c₀))).card = d + 2 := by
    rw [Finset.card_insert_of_notMem (apex_notMem_image_coordLift τ),
      Finset.card_image_of_injective _ (coordLift_injective d c₀), hτ]
  rw [isPanchromatic_iff, isPanchromatic_iff]
  refine ⟨fun ⟨_, himg⟩ ↦ ⟨hcard1, Set.Subset.antisymm (Set.subset_univ _) fun y _ ↦ ?_⟩,
    fun ⟨_, himg⟩ ↦ ⟨hτ, Set.Subset.antisymm (Set.subset_univ _) fun i _ ↦ ?_⟩⟩
  · by_cases hy : y = c₀
    · exact ⟨apex, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hy ▸ hL'_apex⟩
    · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hy
      obtain ⟨v, hv, hvi⟩ := himg.symm ▸ Set.mem_univ i
      refine ⟨coordLift d c₀ v, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hv))), ?_⟩
      rw [← hL'_cast v (Finset.mem_coe.mp hv), hvi, ← Fin.succAbove_last, hi]
  · obtain ⟨w, hw, hwi⟩ := himg.symm ▸ Set.mem_univ i.castSucc
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hmem
    · rw [hL'_apex] at hwi; exact absurd hwi.symm (Fin.castSucc_ne_last i)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨v, Finset.mem_coe.mpr hv, Fin.castSucc_injective (d + 1) ((hL'_cast v hv).trans hwi)⟩

/-- Coning preserves and reflects the unique panchromatic property of elementary simplices. -/
theorem hasUniquePanchromatic_of_coneComplex_iff {d : ℕ} {T : SimplexTriangulation d}
    {T' : SimplexTriangulation (d + 1)}
    (hT' : T'.toSimplicialComplex = coneComplex T.toSimplicialComplex)
    {π : Equiv.Perm (Fin (d + 1))} {π' : Equiv.Perm (Fin (d + 2))}
    {σ : Finset (Fin (d + 1) → ℝ)} (hσ : σ ∈ T.elementarySimplices) :
    T.HasUniquePanchromatic π σ ↔ T'.HasUniquePanchromatic π'
      (insert (simplexVertex (d + 1) (Fin.last (d + 1)))
        (σ.image (coordLift d (Fin.last (d + 1))))) := by
  classical
  let c₀ := Fin.last (d + 1); let apex := simplexVertex (d + 1) c₀
  rw [hasUniquePanchromatic_iff_one, hasUniquePanchromatic_iff_one (π := π'),
    hasUniquePanchromatic_iff, hasUniquePanchromatic_iff]
  have helem'_iff : ∀ τ' : Finset (Fin (d + 2) → ℝ), τ' ∈ T'.elementarySimplices ↔
      ∃ τ ∈ T.elementarySimplices, τ' = insert apex (τ.image (coordLift d c₀)) := fun τ' ↦ by
    rw [mem_elementarySimplices_iff]; change τ' ∈ T'.toSimplicialComplex.faces ∧ τ'.card = d + 2 ↔ _
    rw [hT', mem_faces_and_card_coneComplex_iff T.space_eq]
    exact ⟨fun ⟨τ, hτf, hτc, heq⟩ ↦ ⟨τ, ⟨hτf, hτc⟩, heq⟩,
      fun ⟨τ, hτ, heq⟩ ↦ ⟨τ, hτ.1, hτ.2, heq⟩⟩
  have hinj_cone : ∀ {τ₁ τ₂ : Finset (Fin (d + 1) → ℝ)},
      insert apex (τ₁.image (coordLift d c₀)) = insert apex (τ₂.image (coordLift d c₀)) →
      τ₁ = τ₂ := fun {τ₁ τ₂} heq ↦ by
    have h1 := congrArg (fun s ↦ s.erase apex) heq
    rw [Finset.erase_insert (apex_notMem_image_coordLift τ₁),
      Finset.erase_insert (apex_notMem_image_coordLift τ₂)] at h1
    ext x; have hx := congrArg (fun s ↦ coordLift d c₀ x ∈ s) h1
    simpa [c₀, (coordLift_injective d c₀).eq_iff] using hx
  refine and_congr (iff_of_true hσ ((helem'_iff _).mpr ⟨σ, hσ, rfl⟩)) ⟨?_, ?_⟩
  · rintro ⟨L, hL, huniq⟩
    let L' : (Fin (d + 2) → ℝ) → Fin (d + 2) := fun x ↦
      if x = apex then c₀ else (L (coordDrop d c₀ x)).castSucc
    have hL'_apex : L' apex = c₀ := by simp [L']
    have hL'_cast : ∀ v, (L v).castSucc = L' (coordLift d c₀ v) := fun v ↦ by
      dsimp [L']; split_ifs with h
      exacts [absurd h (apex_ne_coordLift v), by rw [coordDrop_coordLift]]
    refine ⟨L', ⟨fun c ↦ ?_, fun x hx c hxc heq ↦ ?_⟩, fun τ' hτ' ↦ ?_⟩
    · by_cases hc : c = c₀
      · subst hc; simp [L', apex]
      · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hc
        have hne : simplexVertex (d + 1) c ≠ apex := fun h ↦ hc (simplexVertex_injective (d + 1) h)
        dsimp [L']; split_ifs with h
        · exact absurd h hne
        · rw [← hi, coordDrop_simplexVertex_succAbove, hL.1 i, Equiv.Perm.one_apply]
          dsimp only [c₀]; rw [Fin.succAbove_last]
    · have hx' : x ∈ (coneComplex T.toSimplicialComplex).vertices := by
        change x ∈ T'.toSimplicialComplex.vertices at hx; rwa [← hT']
      rw [vertices_coneComplex T.space_eq, Set.mem_insert_iff, Set.mem_image] at hx'
      rcases hx' with rfl | ⟨v, hv, rfl⟩
      · rw [Equiv.Perm.one_apply] at heq; change L' apex = c at heq; rw [hL'_apex] at heq
        rw [← heq] at hxc; simp [c₀] at hxc
      · rw [← hL'_cast v, Equiv.Perm.one_apply] at heq
        by_cases hc : c = c₀
        · exact Fin.castSucc_ne_last _ (heq.trans hc)
        · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hc
          have hi_eq : i.castSucc = c := by dsimp only [c₀] at hi; rw [← Fin.succAbove_last, hi]
          have hvi0 : v i = 0 := by
            rw [← coordLift_succAbove d c₀ v i]; dsimp only [c₀]; rw [Fin.succAbove_last, hi_eq]
            exact hxc
          exact hL.2 v hv i hvi0 (Fin.castSucc_injective (d + 1) (heq.trans hi_eq.symm))
    · obtain ⟨τ, hτ, rfl⟩ := (helem'_iff τ').mp hτ'
      rw [← isPanchromatic_cone_iff hτ.2 hL'_apex fun v _ ↦ hL'_cast v, huniq τ hτ]
      exact ⟨fun h ↦ by subst h; rfl, fun h ↦ hinj_cone h⟩
  · rintro ⟨L', hL', huniq⟩
    let L : (Fin (d + 1) → ℝ) → Fin (d + 1) := fun y ↦
      let z := L' (coordLift d c₀ y)
      if h : z = c₀ then 0 else ⟨z.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ z.isLt)
        (Fin.val_ne_of_ne h)⟩
    have hL'_apex : L' apex = c₀ := by simpa [Equiv.Perm.one_apply] using hL'.1 c₀
    have hL_cast : ∀ {v : Fin (d + 1) → ℝ}, v ∈ T.vertices →
        (L v).castSucc = L' (coordLift d c₀ v) := fun {v} hv ↦ by
      have hv' : coordLift d c₀ v ∈ T'.vertices := by
        rw [hT', vertices_coneComplex T.space_eq]; exact Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩
      have hne : L' (coordLift d c₀ v) ≠ c₀ := by
        simpa [Equiv.Perm.one_apply] using hL'.2 (coordLift d c₀ v) hv' c₀ (coordLift_self d c₀ v)
      ext; simp [L, hne]
    refine ⟨L, ⟨fun i ↦ ?_, fun v hv i hvi heq ↦ ?_⟩, fun τ hτ ↦ ?_⟩
    · apply Fin.castSucc_injective (d + 1)
      rw [hL_cast (T.simplexVertex_mem_vertices i), coordLift_simplexVertex, hL'.1,
        Fin.succAbove_last, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
    · have hv' : coordLift d c₀ v ∈ T'.vertices := by
        rw [hT', vertices_coneComplex T.space_eq]; exact Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩
      have hvc : coordLift d c₀ v i.castSucc = 0 := by
        rw [← Fin.succAbove_last, coordLift_succAbove]; exact hvi
      rw [Equiv.Perm.one_apply] at heq
      exact hL'.2 _ hv' i.castSucc hvc (by rw [← hL_cast hv, heq, Equiv.Perm.one_apply])
    · have hτ' : insert apex (τ.image (coordLift d c₀)) ∈ T'.elementarySimplices :=
        (helem'_iff _).mpr ⟨τ, hτ, rfl⟩
      have hvert : ∀ v ∈ τ, v ∈ T.vertices := fun v hv ↦
        T.down_closed hτ.1 (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      rw [isPanchromatic_cone_iff hτ.2 hL'_apex fun v hv ↦ hL_cast (hvert v hv), huniq _ hτ']
      exact ⟨fun h ↦ hinj_cone h, fun h ↦ by subst h; rfl⟩

end SimplexTriangulation

end ConeConstruction

section StellarSubdivision

/-- The barycenter of a face `τ ∈ K.faces` of cardinality at least $2$ is not a vertex of `K`. -/
theorem centroid_notMem_vertices_of_two_le_card {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} {τ : Finset E} (hτ : τ ∈ K.faces)
    (hcard : 2 ≤ τ.card) : τ.centroid ℝ id ∉ K.vertices := by
  classical
  intro hb; have hτne : τ.Nonempty := Finset.card_pos.mp (by omega); let b := τ.centroid ℝ id
  have hbm : b ∈ τ := (K.vertex_mem_convexHull_iff hb hτ).mp (τ.centroid_mem_convexHull hτne)
  let w₂ : E → ℝ := fun v ↦ if v = b then 1 else 0
  have hs1 : ∑ v ∈ τ, τ.centroidWeights ℝ v = 1 :=
    Finset.sum_centroidWeights_eq_one_of_nonempty ℝ τ hτne
  have hc1 : ∑ v ∈ τ, τ.centroidWeights ℝ v • v = b := by
    change ∑ v ∈ τ, τ.centroidWeights ℝ v • id v = τ.centroid ℝ id
    rw [τ.centroid_eq_centerMass hτne id, Finset.centerMass_eq_of_sum_1 _ _ hs1]
  have heq := (K.indep hτ).eq_of_sum_eq_sum_subtype (hs1.trans (by simp [w₂, hbm] :
    (1 : ℝ) = ∑ v ∈ τ, w₂ v)) (hc1.trans (by simp [w₂, hbm] : b = ∑ v ∈ τ, w₂ v • v)) b hbm
  have hnat : τ.card = 1 := by
    exact_mod_cast (by simpa [w₂, Finset.centroidWeights_apply, inv_eq_one] using heq :
      (τ.card : ℝ) = 1)
  omega

private lemma bary_replace_sums {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {τ σ : Finset E} {b u : E} (hτσ : τ ⊆ σ) (huτ : u ∈ τ) (hb : b ∉ σ)
    (hcard : 2 ≤ τ.card) (hb_eq : b = ∑ v ∈ τ, (τ.card : ℝ)⁻¹ • v) (μ : E → ℝ) :
    let ν : E → ℝ :=
      fun v ↦ (if v ∈ τ then μ b * (τ.card : ℝ)⁻¹ else 0) + (if v = u then 0 else μ v)
    (∑ v ∈ σ, ν v = ∑ v ∈ insert b (σ.erase u), μ v) ∧
      (∑ v ∈ σ, ν v • v = ∑ v ∈ insert b (σ.erase u), μ v • v) := by
  intro ν; have hnz : (τ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hber : b ∉ σ.erase u := fun h ↦ hb (Finset.mem_of_mem_erase h)
  have h1 : ∑ v ∈ σ, (if v ∈ τ then μ b * (τ.card : ℝ)⁻¹ else 0) = μ b := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hτσ,
      Finset.sum_const, nsmul_eq_mul, mul_left_comm, mul_inv_cancel₀ hnz, mul_one]
  have h2 : ∑ v ∈ σ, (if v = u then 0 else μ v) = ∑ v ∈ σ.erase u, μ v := by
    rw [← Finset.add_sum_erase σ _ (hτσ huτ)]; simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
  have h1c : ∑ v ∈ σ, (if v ∈ τ then μ b * (τ.card : ℝ)⁻¹ else 0) • v = μ b • b := by
    have hite : ∀ v : E, (if v ∈ τ then μ b * (τ.card : ℝ)⁻¹ else 0) • v =
        if v ∈ τ then (μ b * (τ.card : ℝ)⁻¹) • v else 0 := fun v ↦ by split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hτσ, hb_eq, Finset.smul_sum, smul_smul]
  have h2c : ∑ v ∈ σ, (if v = u then (0 : ℝ) else μ v) • v = ∑ v ∈ σ.erase u, μ v • v := by
    rw [← Finset.add_sum_erase σ _ (hτσ huτ)]; simp only [↓reduceIte, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
  exact ⟨by simp only [ν, Finset.sum_add_distrib, h1, h2]; exact (Finset.sum_insert hber).symm,
    by simp only [ν, add_smul, Finset.sum_add_distrib, h1c, h2c]
       exact (Finset.sum_insert (f := fun v ↦ μ v • v) hber).symm⟩

private lemma stellar_redist_sums {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {τ ω ω_rest : Finset E} {b : E} {m : ℝ} {lw : E → ℝ}
    (hsub : ω_rest ⊆ ω) (hb : b ∉ ω) (hcard : 2 ≤ τ.card)
    (hb_eq : b = ∑ v ∈ τ, (τ.card : ℝ)⁻¹ • v)
    (hpart : ∀ v ∈ ω \ ω_rest, v ∈ τ ∧ lw v = m) (htau_diff : τ \ ω_rest = ω \ ω_rest) :
    let w : E → ℝ := fun v ↦
      if v = b then (τ.card : ℝ) * m else if v ∈ τ then lw v - m else lw v
    (∑ v ∈ insert b ω_rest, w v = ∑ v ∈ ω, lw v) ∧
      (∑ v ∈ insert b ω_rest, w v • v = ∑ v ∈ ω, lw v • v) := by
  intro w; have hnz : (τ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbr : b ∉ ω_rest := fun h ↦ hb (hsub h)
  have h1 : ∀ v ∈ ω_rest, w v = lw v - if v ∈ τ then m else 0 := fun v hv ↦ by
    have hne : v ≠ b := fun e ↦ hbr (e ▸ hv)
    dsimp [w]; simp only [hne, ↓reduceIte]; split_ifs <;> ring
  have h1c : ∀ v ∈ ω_rest, w v • v = lw v • v - (if v ∈ τ then m else 0) • v := fun v hv ↦ by
    have hne : v ≠ b := fun e ↦ hbr (e ▸ hv)
    dsimp [w]; simp only [hne, ↓reduceIte]; split_ifs <;> simp [sub_smul]
  have hbm : ((τ.card : ℝ) * m) • b = ∑ v ∈ τ, m • v := by
    rw [hb_eq, Finset.smul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by
      rw [smul_smul, mul_right_comm, mul_inv_cancel₀ hnz, one_mul]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_insert hbr, show w b = (τ.card : ℝ) * m from by simp [w],
      Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul]
    have hsplit := Finset.sum_sdiff (f := lw) hsub
    have hsd : ∑ v ∈ ω \ ω_rest, lw v = ((ω \ ω_rest).card : ℝ) * m := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_congr rfl fun v hv ↦ (hpart v hv).2
    have hcast : ((ω_rest ∩ τ).card : ℝ) + ((ω \ ω_rest).card : ℝ) = (τ.card : ℝ) := by
      rw [← htau_diff, Finset.inter_comm]; exact_mod_cast Finset.card_inter_add_card_sdiff τ ω_rest
    linarith [show ((ω_rest ∩ τ).card : ℝ) * m + ((ω \ ω_rest).card : ℝ) * m = (τ.card : ℝ) * m
      from by rw [← add_mul, hcast]]
  · rw [Finset.sum_insert hbr, show w b = (τ.card : ℝ) * m from by simp [w],
      Finset.sum_congr rfl h1c, Finset.sum_sub_distrib, hbm]
    have h2 : ∀ v ∈ ω_rest, (if v ∈ τ then m else 0) • v = if v ∈ τ then m • v else 0 :=
      fun v _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
    have hsplit := Finset.sum_sdiff (f := fun v ↦ lw v • v) hsub
    have hsd : ∑ v ∈ ω \ ω_rest, lw v • v = ∑ v ∈ τ \ ω_rest, m • v := by
      rw [htau_diff]; exact Finset.sum_congr rfl fun v hv ↦ by rw [(hpart v hv).2]
    have htau_sp : ∑ v ∈ ω_rest ∩ τ, m • v + ∑ v ∈ τ \ ω_rest, m • v = ∑ v ∈ τ, m • v := by
      rw [Finset.inter_comm, add_comm]; simpa [Finset.sdiff_inter_self_left, Finset.inter_comm]
        using Finset.sum_sdiff (f := fun v ↦ m • v)
          (Finset.inter_subset_left (s₁ := τ) (s₂ := ω_rest))
    rw [← hsplit, hsd, ← htau_sp]; abel

private lemma stellar_redist_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {τ ω ω_rest : Finset E} {b : E} {m : ℝ} {lw : E → ℝ} {x : E}
    (hsub : ω_rest ⊆ ω) (hb : b ∉ ω) (hcard : 2 ≤ τ.card)
    (hb_eq : b = ∑ v ∈ τ, (τ.card : ℝ)⁻¹ • v) (hsum_ω : ∑ v ∈ ω, lw v = 1)
    (hx_ω : ∑ v ∈ ω, lw v • v = x) (hm0 : 0 ≤ m) (hlw0 : ∀ v, 0 ≤ lw v)
    (hm_le : ∀ v ∈ τ, m ≤ lw v) (hpart : ∀ v ∈ ω \ ω_rest, v ∈ τ ∧ lw v = m)
    (htau_diff : τ \ ω_rest = ω \ ω_rest) :
    x ∈ convexHull ℝ ((insert b ω_rest : Finset E) : Set E) := by
  let w : E → ℝ := fun v ↦ if v = b then (τ.card : ℝ) * m else if v ∈ τ then lw v - m else lw v
  have hbr : b ∉ ω_rest := fun h ↦ hb (hsub h)
  have hw0 : ∀ v ∈ insert b ω_rest, 0 ≤ w v := fun v hv ↦ by
    dsimp [w]; rcases Finset.mem_insert.mp hv with rfl | hm
    · simp only [↓reduceIte]; exact mul_nonneg (Nat.cast_nonneg _) hm0
    · have hne : v ≠ b := fun e ↦ hbr (e ▸ hm)
      simp only [hne, ↓reduceIte]; split_ifs with hvτ; exacts [by linarith [hm_le v hvτ], hlw0 v]
  obtain ⟨hs, hc⟩ := stellar_redist_sums hsub hb hcard hb_eq hpart htau_diff
  exact mem_convexHull_of_weights hw0 (hs.trans hsum_ω) (hc.trans hx_ω)

private lemma stellar_sub_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {τ σ s : Finset E} {u : E} (hτσ : τ ⊆ σ) (hτne : τ.Nonempty)
    (hs : s ⊆ insert (τ.centroid ℝ id) (σ.erase u)) :
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (σ : Set E) := by
  refine convexHull_min (fun v hv ↦ ?_) (convex_convexHull ℝ _)
  rcases Finset.mem_insert.mp (hs (Finset.mem_coe.mp hv)) with rfl | hm
  · exact convexHull_mono (Finset.coe_subset.mpr hτσ) (τ.centroid_mem_convexHull hτne)
  · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hm))

private lemma stellar_branch {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {K : Geometry.SimplicialComplex ℝ E} {τ ω s : Finset E} {lw : E → ℝ} {x : E}
    (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card)
    (hω_pos : ∀ v ∈ ω, 0 < lw v) (hlw0 : ∀ v, 0 ≤ lw v) (hlw_out : ∀ v, v ∉ ω → lw v = 0)
    (hsum_ω : ∑ v ∈ ω, lw v = 1) (hx_ω_eq : ∑ v ∈ ω, lw v • v = x)
    (hω_sub_conv : ∀ {σ : Finset E}, σ ∈ K.faces → x ∈ convexHull ℝ (σ : Set E) → ω ⊆ σ)
    (hcase : (∃ σ ∈ K.faces, ¬ τ ⊆ σ ∧ s ⊆ σ) ∨
      (∃ σ ∈ K.faces, τ ⊆ σ ∧ ∃ u ∈ τ, s ⊆ insert (τ.centroid ℝ id) (σ.erase u)))
    (hxs : x ∈ convexHull ℝ (s : Set E)) :
    (¬ τ ⊆ ω ∧ ω ⊆ s) ∨
      (τ ⊆ ω ∧ ∃ u ∈ τ, (∀ w ∈ τ, lw u ≤ lw w) ∧ (∀ v ∈ ω, v ∉ τ → v ∈ s) ∧
        (∀ v ∈ ω, v ∈ τ → lw u < lw v → v ∈ s) ∧ τ.centroid ℝ id ∈ s) := by
  let b := τ.centroid ℝ id; have hτne : τ.Nonempty := Finset.card_pos.mp (by omega)
  have hb_eq : b = ∑ v ∈ τ, (τ.card : ℝ)⁻¹ • v := centroid_eq_sum_inv_card hτne
  obtain ⟨μ, hμ0, hμ_sup, hμ_sum, hμ_comb⟩ := exists_weights_of_mem_convexHull hxs
  have hμ_out : ∀ v, v ∉ s → μ v = 0 := fun v hv ↦ by by_contra h; exact hv (hμ_sup v h)
  have hμ_mem : ∀ v, 0 < μ v → v ∈ s := fun v hv ↦ hμ_sup v (ne_of_gt hv)
  rcases hcase with ⟨σ, hσ, hnot, hsσ⟩ | ⟨σ, hσ, hτσ, u, huτ, hsσ⟩
  · have hωσ := hω_sub_conv hσ (convexHull_mono (Finset.coe_subset.mpr hsσ) hxs)
    have hμ_eq := eq_weights_of_affineIndep (K.indep hσ) hsσ hωσ hμ_out hlw_out
      hμ_sum hsum_ω hμ_comb hx_ω_eq
    have hωs : ω ⊆ s := fun v hv ↦ hμ_mem v (by rw [hμ_eq v (hωσ hv)]; exact hω_pos v hv)
    exact Or.inl ⟨fun hτω ↦ hnot (hτω.trans (hωs.trans hsσ)), hωs⟩
  · have hbσ : b ∉ σ := fun hb ↦ centroid_notMem_vertices_of_two_le_card hτ hcard
      (K.down_closed hσ (Finset.singleton_subset_iff.mpr hb) (Finset.singleton_nonempty b))
    have hωσ := hω_sub_conv hσ (stellar_sub_convexHull hτσ hτne hsσ hxs)
    obtain ⟨hνs, hνc⟩ := bary_replace_sums hτσ huτ hbσ hcard hb_eq μ
    have hν_eq := AffineIndependent.eq_of_sum_eq_sum_subtype (K.indep hσ)
      ((hνs.trans ((sum_superset_of_support hsσ hμ_out).trans hμ_sum)).trans
        (hsum_ω.symm.trans (sum_superset_of_support hωσ hlw_out).symm))
      ((hνc.trans ((sum_superset_of_support hsσ fun v hv ↦ by
        rw [hμ_out v hv, zero_smul]).trans hμ_comb)).trans
        (hx_ω_eq.symm.trans (sum_superset_of_support hωσ fun v hv ↦ by
          rw [hlw_out v hv, zero_smul]).symm))
    have hlu : lw u = μ b * (τ.card : ℝ)⁻¹ := by
      have := hν_eq u (hτσ huτ); simpa [huτ] using this.symm
    have hle_tau : ∀ w ∈ τ, lw u ≤ lw w := fun w hw ↦ by
      have h := hν_eq w (hτσ hw); simp only [hw, ↓reduceIte] at h; rw [hlu, ← h]
      by_cases hwu : w = u
      · subst hwu; simp
      · simp only [hwu, ↓reduceIte, le_add_iff_nonneg_right]; exact hμ0 w
    by_cases hτω : τ ⊆ ω
    · refine Or.inr ⟨hτω, u, huτ, hle_tau, fun v hv hvτ ↦ ?_, fun v hv hvτ hlt ↦ ?_, ?_⟩
      · have h := hν_eq v (hωσ hv)
        simp only [hvτ, ↓reduceIte, zero_add, show v ≠ u from fun e ↦ hvτ (e ▸ huτ)] at h
        exact hμ_mem v (h.symm ▸ hω_pos v hv)
      · have h := hν_eq v (hωσ hv)
        simp only [hvτ, ↓reduceIte, show v ≠ u from fun e ↦ by rw [e] at hlt; exact lt_irrefl _ hlt]
          at h
        exact hμ_mem v (by linarith [hlu, h, hω_pos v hv])
      · exact hμ_mem b (pos_of_mul_pos_left (hlu ▸ hω_pos u (hτω huτ))
          (inv_nonneg.mpr (Nat.cast_nonneg _)))
    · obtain ⟨w, hwτ, hwω⟩ := Finset.not_subset.mp hτω
      have hlu0 : lw u = 0 := le_antisymm (hlw_out w hwω ▸ hle_tau w hwτ) (hlw0 u)
      refine Or.inl ⟨hτω, fun v hv ↦ ?_⟩; have h := hν_eq v (hωσ hv)
      by_cases hvτ : v ∈ τ
      · have hvu : v ≠ u := fun e ↦ by
          have hp := hω_pos v hv; rw [e, hlu0] at hp; exact lt_irrefl 0 hp
        simp only [hvτ, ↓reduceIte, hvu] at h
        exact hμ_mem v (by linarith [hlu, hlu0, h, hω_pos v hv])
      · simp only [hvτ, ↓reduceIte, zero_add, show v ≠ u from fun e ↦ hvτ (e ▸ huτ)] at h
        exact hμ_mem v (h.symm ▸ hω_pos v hv)

/-- The stellar subdivision of a geometric simplicial complex `K` at a face `τ ∈ K.faces` of
cardinality at least $2$, inserting the barycenter `τ.centroid ℝ id`. -/
def stellarSubdivideComplex {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {τ : Finset E} (hτ : τ ∈ K.faces)
    (hcard : 2 ≤ τ.card) : Geometry.SimplicialComplex ℝ E where
  faces := {s : Finset E | s.Nonempty ∧
    ((∃ σ ∈ K.faces, ¬ τ ⊆ σ ∧ s ⊆ σ) ∨
     (∃ σ ∈ K.faces, τ ⊆ σ ∧ ∃ u ∈ τ, s ⊆ insert (τ.centroid ℝ id) (σ.erase u)))}
  indep := by
    rintro s ⟨-, ⟨σ, hσ, -, hs⟩ | ⟨σ, hσ, hτσ, u, huτ, hs⟩⟩
    · exact (K.indep hσ).mono fun v hv ↦ hs (Finset.mem_coe.mp hv)
    · let b := τ.centroid ℝ id
      have hb_not : b ∉ σ := fun hbσ ↦ centroid_notMem_vertices_of_two_le_card hτ hcard
        (K.down_closed hσ (Finset.singleton_subset_iff.mpr hbσ) (Finset.singleton_nonempty b))
      have hnz : (τ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hind_all : AffineIndependent ℝ ((↑) : (insert b (σ.erase u) : Finset E) → E) := by
        rw [affineIndependent_iff]; intro t w hw_sum hw_comb i hi
        obtain ⟨w₀, hw0_sum, hw0_comb, hw0_eq⟩ := extend_sub_weights_zero _ t w hw_sum hw_comb
        obtain ⟨hsum_eq, hcomb_eq⟩ := bary_replace_sums hτσ huτ hb_not hcard
          (centroid_eq_sum_inv_card (Finset.card_pos.mp (by omega))) w₀
        have hall := AffineIndependent.eq_zero_of_sum_eq_zero_subtype (K.indep hσ)
          (hsum_eq.trans hw0_sum) (hcomb_eq.trans hw0_comb)
        have hwb : w₀ b = 0 := by
          have hu := hall u (hτσ huτ)
          simp only [huτ, ↓reduceIte, add_zero, mul_eq_zero, inv_eq_zero] at hu
          exact hu.resolve_right hnz
        rw [hw0_eq i hi]; rcases Finset.mem_insert.mp i.property with hib | him
        · rw [hib, hwb]
        · simpa [hwb, (Finset.mem_erase.mp him).1] using hall i.val (Finset.mem_of_mem_erase him)
      exact hind_all.mono fun v hv ↦ hs (Finset.mem_coe.mp hv)
  isRelLowerSet_faces := fun {s} ⟨hsne, hcase⟩ ↦ ⟨hsne, fun _ hts htne ↦ ⟨htne, hcase.elim
    (fun ⟨σ, hσ, hnot, hs⟩ ↦ Or.inl ⟨σ, hσ, hnot, hts.trans hs⟩)
    (fun ⟨σ, hσ, hsub, u, hu, hs⟩ ↦ Or.inr ⟨σ, hσ, hsub, u, hu, hts.trans hs⟩)⟩⟩
  inter_subset_convexHull := by
    rintro s₁ s₂ ⟨_, hcase1⟩ ⟨_, hcase2⟩ x ⟨hx1, hx2⟩
    let b := τ.centroid ℝ id; have hτne : τ.Nonempty := Finset.card_pos.mp (by omega)
    have hsub_K : ∀ {s : Finset E},
        ((∃ σ ∈ K.faces, ¬ τ ⊆ σ ∧ s ⊆ σ) ∨
         (∃ σ ∈ K.faces, τ ⊆ σ ∧ ∃ u ∈ τ, s ⊆ insert b (σ.erase u))) →
        ∃ σ ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (σ : Set E) := by
      rintro s (⟨σ, hσ, -, hs⟩ | ⟨σ, hσ, hτσ, u, -, hs⟩)
      · exact ⟨σ, hσ, convexHull_mono (Finset.coe_subset.mpr hs)⟩
      · exact ⟨σ, hσ, stellar_sub_convexHull hτσ hτne hs⟩
    obtain ⟨σ₁, hσ₁, hsub1⟩ := hsub_K hcase1; obtain ⟨σ₂, hσ₂, hsub2⟩ := hsub_K hcase2
    have hx_inter := K.inter_subset_convexHull hσ₁ hσ₂ ⟨hsub1 hx1, hsub2 hx2⟩
    rw [← Finset.coe_inter] at hx_inter
    obtain ⟨lw, hlw0, hlw_sup, hlw_sum, hlw_comb⟩ := exists_weights_of_mem_convexHull hx_inter
    obtain ⟨ω, hω_sub, hω_pos, hlw_out, hsum_ω, hx_ω_eq⟩ :=
      filter_pos_weights hlw0 hlw_sup hlw_sum hlw_comb
    have hω_ne : ω.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hsum_ω
    have hω_conv : x ∈ convexHull ℝ (ω : Set E) :=
      mem_convexHull_of_weights (fun v _ ↦ hlw0 v) hsum_ω hx_ω_eq
    have hω_face : ω ∈ K.faces := K.down_closed hσ₁ (hω_sub.trans Finset.inter_subset_left) hω_ne
    have hω_sub_conv : ∀ {σ : Finset E}, σ ∈ K.faces → x ∈ convexHull ℝ (σ : Set E) → ω ⊆ σ :=
      fun {σ} hσ hxs v hv ↦ by
        have hinter := K.inter_subset_convexHull hσ hω_face ⟨hxs, hω_conv⟩
        rw [← Finset.coe_inter] at hinter
        obtain ⟨γ, -, hγ_sup, hγ_sum, hγ_comb⟩ := exists_weights_of_mem_convexHull hinter
        have hγ_out : ∀ z, z ∉ σ ∩ ω → γ z = 0 := fun z hz ↦ by by_contra h; exact hz (hγ_sup z h)
        have hγ_eq := eq_weights_of_affineIndep (K.indep hω_face) Finset.inter_subset_right
          Finset.Subset.rfl hγ_out hlw_out hγ_sum hsum_ω hγ_comb hx_ω_eq
        exact (Finset.mem_inter.mp (hγ_sup v (ne_of_gt (by rw [hγ_eq v hv]; exact hω_pos v hv)))).1
    let hbr := fun {s : Finset E}
        (hc : (∃ σ ∈ K.faces, ¬ τ ⊆ σ ∧ s ⊆ σ) ∨
          (∃ σ ∈ K.faces, τ ⊆ σ ∧ ∃ u ∈ τ, s ⊆ insert (τ.centroid ℝ id) (σ.erase u)))
        (hxs : x ∈ convexHull ℝ (s : Set E)) ↦
      stellar_branch hτ hcard hω_pos hlw0 hlw_out hsum_ω hx_ω_eq hω_sub_conv hc hxs
    rw [← Finset.coe_inter]
    rcases hbr hcase1 hx1 with ⟨hnot, hs1⟩ | ⟨hτω, u₁, hu₁, hle₁, hout₁, hin₁, hb₁⟩
    · rcases hbr hcase2 hx2 with ⟨-, hs2⟩ | ⟨hτω, -⟩
      · exact convexHull_mono (Finset.coe_subset.mpr (Finset.subset_inter hs1 hs2)) hω_conv
      · exact absurd hτω hnot
    · rcases hbr hcase2 hx2 with ⟨hnot, -⟩ | ⟨-, u₂, hu₂, hle₂, hout₂, hin₂, hb₂⟩
      · exact absurd hτω hnot
      · have hlu_eq : lw u₁ = lw u₂ := le_antisymm (hle₁ u₂ hu₂) (hle₂ u₁ hu₁)
        let m := lw u₁; let ωr := ω.filter fun v ↦ v ∉ τ ∨ m < lw v
        have hsub : insert b ωr ⊆ s₁ ∩ s₂ := fun v hv ↦ by
          rcases Finset.mem_insert.mp hv with rfl | hm
          · exact Finset.mem_inter.mpr ⟨hb₁, hb₂⟩
          · obtain ⟨hvω, hc⟩ := Finset.mem_filter.mp hm
            by_cases hvτ : v ∈ τ
            · have hlt : m < lw v := hc.resolve_left (fun h ↦ h hvτ)
              exact Finset.mem_inter.mpr ⟨hin₁ v hvω hvτ hlt, hin₂ v hvω hvτ (hlu_eq ▸ hlt)⟩
            · exact Finset.mem_inter.mpr ⟨hout₁ v hvω hvτ, hout₂ v hvω hvτ⟩
        have hpart : ∀ v ∈ ω \ ωr, v ∈ τ ∧ lw v = m := fun v hv ↦ by
          obtain ⟨hvω, hvnot⟩ := Finset.mem_sdiff.mp hv
          simp only [ωr, Finset.mem_filter, not_and, not_or, not_not, not_lt] at hvnot
          exact ⟨(hvnot hvω).1, le_antisymm (hvnot hvω).2 (hle₁ v (hvnot hvω).1)⟩
        have htd : τ \ ωr = ω \ ωr := by
          ext v; simp only [Finset.mem_sdiff, ωr, Finset.mem_filter]
          refine ⟨fun ⟨hvτ, h⟩ ↦ ⟨hτω hvτ, fun h' ↦ h ⟨hτω hvτ, h'.2⟩⟩, fun ⟨hvω, h⟩ ↦
            ⟨by by_contra hnt; exact h ⟨hvω, Or.inl hnt⟩, fun h' ↦ h ⟨hvω, h'.2⟩⟩⟩
        have hbω : b ∉ ω := fun hb ↦ centroid_notMem_vertices_of_two_le_card hτ hcard
          (K.down_closed hω_face (Finset.singleton_subset_iff.mpr hb) (Finset.singleton_nonempty b))
        exact convexHull_mono (Finset.coe_subset.mpr hsub) (stellar_redist_mem_convexHull
          (Finset.filter_subset _ _) hbω hcard (centroid_eq_sum_inv_card hτne) hsum_ω hx_ω_eq
          (hlw0 u₁) hlw0 hle₁ hpart htd)

/-- Definitional equation for the face set of `Geometry.stellarSubdivideComplex`. -/
theorem stellarSubdivideComplex_faces_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) {τ : Finset E} (hτ : τ ∈ K.faces)
    (hcard : 2 ≤ τ.card) :
    (stellarSubdivideComplex K hτ hcard).faces =
      {s : Finset E | s.Nonempty ∧
        ((∃ σ ∈ K.faces, ¬ τ ⊆ σ ∧ s ⊆ σ) ∨
         (∃ σ ∈ K.faces, τ ⊆ σ ∧ ∃ u ∈ τ,
           s ⊆ insert (τ.centroid ℝ id) (σ.erase u)))} := by rfl

/-- Membership characterization for `Geometry.stellarSubdivideComplex`. -/
@[simp, grind =]
theorem mem_stellarSubdivideComplex_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {K : Geometry.SimplicialComplex ℝ E} {τ : Finset E} {hτ : τ ∈ K.faces}
    {hcard : 2 ≤ τ.card} {s : Finset E} :
    s ∈ (stellarSubdivideComplex K hτ hcard).faces ↔
      s.Nonempty ∧ ((∃ σ ∈ K.faces, ¬ τ ⊆ σ ∧ s ⊆ σ) ∨
        (∃ σ ∈ K.faces, τ ⊆ σ ∧ ∃ u ∈ τ, s ⊆ insert (τ.centroid ℝ id) (σ.erase u))) := by rfl

/-- If `K` has finitely many faces, then `stellarSubdivideComplex K hτ hcard` has finitely many
faces. -/
theorem finite_faces_stellarSubdivideComplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} {τ : Finset E} (hτ : τ ∈ K.faces)
    (hcard : 2 ≤ τ.card) (hfin : K.faces.Finite) :
    (stellarSubdivideComplex K hτ hcard).faces.Finite := by
  have hVfin : (insert (τ.centroid ℝ id) K.vertices).Finite := by
    rw [Geometry.SimplicialComplex.vertices_eq]
    exact (hfin.biUnion fun σ _ ↦ σ.finite_toSet).insert (τ.centroid ℝ id)
  refine hVfin.toFinset.powerset.finite_toSet.subset
    fun s hs ↦ Finset.mem_powerset.mpr fun v hv ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_insert_iff]
  obtain ⟨-, ⟨σ, hσ, -, hsσ⟩ | ⟨σ, hσ, -, u, -, hsσ⟩⟩ := mem_stellarSubdivideComplex_iff.mp hs
  · exact Or.inr (K.down_closed hσ (Finset.singleton_subset_iff.mpr (hsσ hv))
      (Finset.singleton_nonempty v))
  · rcases Finset.mem_insert.mp (hsσ hv) with hvb | hmem
    · exact Or.inl hvb
    · exact Or.inr (K.down_closed hσ (Finset.singleton_subset_iff.mpr
        (Finset.mem_of_mem_erase hmem)) (Finset.singleton_nonempty v))

/-- Stellar subdivision preserves the underlying geometric realization of `K`. -/
theorem space_stellarSubdivideComplex {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {K : Geometry.SimplicialComplex ℝ E} {τ : Finset E} (hτ : τ ∈ K.faces)
    (hcard : 2 ≤ τ.card) : (stellarSubdivideComplex K hτ hcard).space = K.space := by
  let b := τ.centroid ℝ id; have hτne : τ.Nonempty := Finset.card_pos.mp (by omega)
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun s hs ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨-, ⟨σ, hσ, -, hsσ⟩ | ⟨σ, hσ, hτσ, u, -, hsσ⟩⟩ := mem_stellarSubdivideComplex_iff.mp hs
    · exact (convexHull_mono (Finset.coe_subset.mpr hsσ)).trans (K.convexHull_subset_space hσ)
    · exact (stellar_sub_convexHull hτσ hτne hsσ).trans (K.convexHull_subset_space hσ)
  · rw [Geometry.SimplicialComplex.mem_space_iff] at hx ⊢; obtain ⟨σ, hσ, hxσ⟩ := hx
    by_cases hτσ : τ ⊆ σ
    · obtain ⟨lw, hlw0, -, hlw_sum, hlw_comb⟩ := exists_weights_of_mem_convexHull hxσ
      obtain ⟨u, huτ, humin⟩ := τ.exists_min_image lw hτne
      have hb_not : b ∉ σ := fun hbσ ↦ centroid_notMem_vertices_of_two_le_card hτ hcard
        (K.down_closed hσ (Finset.singleton_subset_iff.mpr hbσ) (Finset.singleton_nonempty b))
      have hpart : ∀ v ∈ σ \ σ.erase u, v ∈ τ ∧ lw v = lw u := fun v hv ↦ by
        obtain ⟨hvσ, hvn⟩ := Finset.mem_sdiff.mp hv
        have : v = u := by by_contra hne; exact hvn (Finset.mem_erase.mpr ⟨hne, hvσ⟩)
        subst this; exact ⟨huτ, rfl⟩
      have htd : τ \ σ.erase u = σ \ σ.erase u := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_erase]
        exact ⟨fun ⟨hvτ, hvn⟩ ↦ ⟨hτσ hvτ, fun h ↦ hvn h⟩, fun ⟨hvσ, hvn⟩ ↦
          ⟨by by_contra hvu; exact hvn ⟨fun h ↦ hvu (h ▸ huτ), hvσ⟩, hvn⟩⟩
      exact ⟨insert b (σ.erase u), mem_stellarSubdivideComplex_iff.mpr
        ⟨Finset.insert_nonempty _ _, Or.inr ⟨σ, hσ, hτσ, u, huτ, Finset.Subset.rfl⟩⟩,
        stellar_redist_mem_convexHull (Finset.erase_subset _ _) hb_not hcard
          (centroid_eq_sum_inv_card hτne) hlw_sum hlw_comb (hlw0 u) hlw0 humin hpart htd⟩
    · exact ⟨σ, mem_stellarSubdivideComplex_iff.mpr
        ⟨K.nonempty_of_mem_faces hσ, Or.inl ⟨σ, hσ, hτσ, Finset.Subset.rfl⟩⟩, hxσ⟩

/-- The vertex set of `stellarSubdivideComplex K hτ hcard` is
`insert (τ.centroid ℝ id) K.vertices`. -/
theorem vertices_stellarSubdivideComplex {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {K : Geometry.SimplicialComplex ℝ E} {τ : Finset E} (hτ : τ ∈ K.faces)
    (hcard : 2 ≤ τ.card) :
    (stellarSubdivideComplex K hτ hcard).vertices = insert (τ.centroid ℝ id) K.vertices := by
  ext v; simp only [Geometry.SimplicialComplex.mem_vertices, mem_stellarSubdivideComplex_iff,
    Set.mem_insert_iff, Finset.singleton_nonempty, true_and, Finset.singleton_subset_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨σ, hσ, -, hv⟩ | ⟨σ, hσ, -, u, -, hv⟩)
    · exact Or.inr (K.down_closed hσ (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v))
    · rcases Finset.mem_insert.mp hv with hvb | hmem
      · exact Or.inl hvb
      · exact Or.inr (K.down_closed hσ (Finset.singleton_subset_iff.mpr
          (Finset.mem_of_mem_erase hmem)) (Finset.singleton_nonempty v))
  · rintro (rfl | hv)
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < τ.card)
      exact Or.inr ⟨τ, hτ, Finset.Subset.rfl, u, hu, Finset.mem_insert_self _ _⟩
    · refine Or.inl ⟨{v}, hv, fun hsub ↦ ?_, Finset.mem_singleton_self v⟩
      have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega

/-- Any face `σ ∈ K.faces` not containing `τ` remains a face of `stellarSubdivideComplex`. -/
theorem mem_faces_stellarSubdivideComplex_of_not_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} {τ : Finset E} (hτ : τ ∈ K.faces)
    (hcard : 2 ≤ τ.card) {σ : Finset E} (hσ : σ ∈ K.faces) (hnot : ¬ τ ⊆ σ) :
    σ ∈ (stellarSubdivideComplex K hτ hcard).faces :=
  mem_stellarSubdivideComplex_iff.mpr
    ⟨K.nonempty_of_mem_faces hσ, Or.inl ⟨σ, hσ, hnot, Finset.Subset.rfl⟩⟩

/-- Characterization of $(d + 1)$-element faces of `stellarSubdivideComplex K hτ hcard` when `K` is
pure of dimension `d`. -/
theorem mem_faces_and_card_stellarSubdivideComplex_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {d : ℕ} {K : Geometry.SimplicialComplex ℝ E}
    (hpure : K.toPreAbstractSimplicialComplex.IsPure d) {τ : Finset E} (hτ : τ ∈ K.faces)
    (hcard : 2 ≤ τ.card) {s : Finset E} :
    s ∈ (stellarSubdivideComplex K hτ hcard).faces ∧ s.card = d + 1 ↔
      (∃ σ ∈ K.faces, σ.card = d + 1 ∧ ¬ τ ⊆ σ ∧ s = σ) ∨
      (∃ σ ∈ K.faces, σ.card = d + 1 ∧ τ ⊆ σ ∧ ∃ u ∈ τ,
        s = insert (τ.centroid ℝ id) (σ.erase u)) := by
  have hb_not : ∀ {σ : Finset E}, σ ∈ K.faces → τ.centroid ℝ id ∉ σ := fun hσ hbσ ↦
    centroid_notMem_vertices_of_two_le_card hτ hcard
      (K.down_closed hσ (Finset.singleton_subset_iff.mpr hbσ)
        (Finset.singleton_nonempty (τ.centroid ℝ id)))
  refine ⟨fun ⟨hs, hscard⟩ ↦ ?_, ?_⟩
  · obtain ⟨-, ⟨σ, hσ, hnot, hsσ⟩ | ⟨σ, hσ, hτσ, u, hu, hsσ⟩⟩ :=
      mem_stellarSubdivideComplex_iff.mp hs
    · have hle := hpure.card_le hσ; have hseq := Finset.eq_of_subset_of_card_le hsσ (by omega)
      exact Or.inl ⟨σ, hσ, by rw [← hseq, hscard], hnot, hseq⟩
    · have hle := hpure.card_le hσ
      have hci : (insert (τ.centroid ℝ id) (σ.erase u)).card = σ.card := by
        rw [Finset.card_insert_of_notMem fun h ↦ hb_not hσ (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem (hτσ hu)]
        have := Finset.card_pos.mpr (K.nonempty_of_mem_faces hσ); omega
      have hseq := Finset.eq_of_subset_of_card_le hsσ (by omega)
      exact Or.inr ⟨σ, hσ, by rw [← hci, ← hseq, hscard], hτσ, u, hu, hseq⟩
  · rintro (⟨σ, hσ, hσcard, hnot, rfl⟩ | ⟨σ, hσ, hσcard, hτσ, u, hu, rfl⟩)
    · exact ⟨mem_faces_stellarSubdivideComplex_of_not_subset hτ hcard hσ hnot, hσcard⟩
    · refine ⟨mem_stellarSubdivideComplex_iff.mpr ⟨Finset.insert_nonempty _ _,
        Or.inr ⟨σ, hσ, hτσ, u, hu, Finset.Subset.rfl⟩⟩, ?_⟩
      rw [Finset.card_insert_of_notMem fun h ↦ hb_not hσ (Finset.mem_of_mem_erase h),
        Finset.card_erase_of_mem (hτσ hu), hσcard]; omega

namespace SimplexTriangulation

/-- Stellar subdivision at an elementary simplex `τ₀ ≠ σ` preserves the failure of the unique
panchromatic property at `σ`. -/
theorem not_hasUniquePanchromatic_of_stellarSubdivideComplex {d : ℕ}
    {T : SimplexTriangulation d} {π : Equiv.Perm (Fin (d + 1))}
    {τ₀ σ : Finset (Fin (d + 1) → ℝ)} (hτ₀ : τ₀ ∈ T.elementarySimplices)
    (hσ : σ ∈ T.elementarySimplices) (hne : τ₀ ≠ σ)
    {hτ₀_face : τ₀ ∈ T.faces} {hτ₀_card : 2 ≤ τ₀.card} {T' : SimplexTriangulation d}
    (hT' : T'.toSimplicialComplex =
      stellarSubdivideComplex T.toSimplicialComplex hτ₀_face hτ₀_card)
    (hnot : ¬ T.HasUniquePanchromatic π σ) : ¬ T'.HasUniquePanchromatic π σ := by
  classical
  rintro ⟨-, L, hL', huniq⟩
  have hL : T.IsSpernerLabelling π L := ⟨hL'.1, fun v hv c hvc ↦ hL'.2 v (by
    rw [show T'.vertices = T'.toSimplicialComplex.vertices from rfl, hT',
      vertices_stellarSubdivideComplex]
    exact Set.mem_insert_of_mem _ hv) c hvc⟩
  have hstay : ∀ {ω : Finset (Fin (d + 1) → ℝ)}, ω ∈ T.elementarySimplices → ω ≠ τ₀ →
      ω ∈ T'.elementarySimplices := fun {ω} hω hωne ↦ by
    have hnsub : ¬ τ₀ ⊆ ω := fun hsub ↦
      hωne (Finset.eq_of_subset_of_card_le hsub (by rw [hω.2, hτ₀.2])).symm
    rw [mem_elementarySimplices_iff]; refine ⟨?_, hω.2⟩
    rw [show ω ∈ T'.faces ↔ ω ∈ T'.toSimplicialComplex.faces from Iff.rfl, hT']
    exact mem_faces_stellarSubdivideComplex_of_not_subset hτ₀_face hτ₀_card hω.1 hnsub
  have hσ_pan : IsPanchromatic d L σ := (huniq σ (hstay hσ hne.symm)).mpr rfl
  let S := {ω : Finset (Fin (d + 1) → ℝ) | ω ∈ T.elementarySimplices ∧ IsPanchromatic d L ω}
  by_cases hτ₀_pan : IsPanchromatic d L τ₀
  · have hS_eq : S = {σ, τ₀} := by
      ext ω; simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hω, hpan⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩⟩
      by_cases hωne : ω = τ₀
      · exact Or.inr hωne
      · exact Or.inl ((huniq ω (hstay hω hωne)).mp hpan)
    have hodd := T.odd_ncard_isPanchromatic_of_isSpernerLabelling hL
    change Odd S.ncard at hodd; rw [hS_eq, Set.ncard_pair hne.symm] at hodd
    exact absurd hodd (by decide)
  · apply hnot; refine ⟨hσ, L, hL, fun ω hω ↦ ⟨fun hpan ↦ ?_, fun h ↦ h ▸ hσ_pan⟩⟩
    exact (huniq ω (hstay hω (fun h ↦ hτ₀_pan (h ▸ hpan)))).mp hpan

end SimplexTriangulation

end StellarSubdivision

end Geometry
