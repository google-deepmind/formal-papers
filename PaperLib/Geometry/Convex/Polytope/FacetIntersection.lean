module

public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Facet-Intersection Characterization of Polytope Faces

Fundamental face-lattice theorem for convex polytopes in finite-dimensional real inner product
spaces, built on `Convex.IsPolytope`, `Convex.IsFace`, `Convex.IsFacet`, `Convex.dualFace`, and
`InnerProductSpace.oneSidedPolar`:

- **Facet-intersection representation (`Convex.IsFace.eq_sInter_facets`)**: every nonempty proper
  face $F$ of a convex polytope $P$ in a finite-dimensional real inner product space equals the
  intersection of all facets of $P$ containing $F$.
- **Vertex-facet separation (`Convex.exists_isFacet_mem_notMem_of_mem_extremePoints`)**: for any two
  distinct extreme points $a \ne b$ of a convex polytope $P$, there exists a facet $H$ of $P$
  containing $a$ and excluding $b$.
- **Concrete witness on `ℝ`**: explicit verification on the interval $[-1, 1] \subset \mathbb{R}$
  that $1$ is the intersection of the facets containing it and is separated from $-1$ by a facet.

## Main declarations

- `Convex.IsFace.eq_sInter_facets`: every nonempty proper face of a convex polytope equals the
  intersection of the facets containing it.
- `Convex.exists_isFacet_mem_notMem_of_mem_extremePoints`: any two distinct extreme points of a
  convex polytope are separated by a facet.
- `Convex.exists_vertex_eq_sInter_facets_real`: concrete positive witness on `ℝ`.

## References

* Antoine Deza, David Martínez-Rubio, Javier Peña, Elias Wirth, *Facial distance and diameter*,
  arXiv:2609.32440 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

section FacetIntersection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma eq_sInter_facets_of_zero_mem_interior {P F : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hF : IsFace P F) (hFne : F.Nonempty) (hFP : F ≠ P) :
    F = ⋂₀ {H : Set E | IsFacet P H ∧ F ⊆ H} := by
  have hNontriv : Nontrivial E := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    obtain ⟨x₀, hx₀F⟩ := hFne
    exact hFP (Subset.antisymm hF.subset fun y _ ↦ Subsingleton.elim y x₀ ▸ hx₀F)
  refine Subset.antisymm (fun x hxF H ⟨_, hFH⟩ ↦ hFH hxF) fun x hxInter ↦ ?_
  obtain ⟨H₀, hH₀, hFH₀⟩ := exists_isFacet_superset hP hF hFne hFP
  have hxP : x ∈ P := hH₀.isFace.subset (hxInter H₀ ⟨hH₀, hFH₀⟩)
  let P' := InnerProductSpace.oneSidedPolar P
  obtain ⟨hP'_poly, h0', hP''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  let F' := dualFace P' F
  have hF'_face : IsFace P' F' := isFace_dualFace_of_isPolytope hP hF
  have hF_bidual : dualFace P F' = F := dualFace_dualFace_of_zero_mem_interior hP h0 hF
  rw [← hF_bidual, mem_dualFace_iff]
  refine ⟨hxP, ?_⟩
  have hF'_hull : F' = convexHull ℝ (P'.extremePoints ℝ ∩ F') :=
    IsFace.eq_convexHull_extremePoints hP'_poly hF'_face
  rw [hF'_hull]
  have hconv_eq : Convex ℝ {y : E | ⟪y, x⟫ = 1} := by
    intro y₁ hy₁ y₂ hy₂ a b _ _ hab
    simp only [mem_ofPred_eq] at hy₁ hy₂ ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hy₁, hy₂]
    linarith
  intro y hy
  refine convexHull_min ?_ hconv_eq hy
  rintro w ⟨hw_ext, hwF'⟩
  let H := dualFace P {w}
  have hH_fac : IsFacet P H := by
    have h := isFacet_dualFace_singleton_of_mem_extremePoints hP'_poly h0' hw_ext
    rwa [hP''] at h
  have hFH : F ⊆ H := by
    have h := dualFace_antitone P (singleton_subset_iff.mpr hwF')
    rwa [hF_bidual] at h
  have hxH : x ∈ H := hxInter H ⟨hH_fac, hFH⟩
  exact (mem_dualFace_iff.mp hxH).2 w (mem_singleton w)

private def affineEmbedOfPoint {F : Type*} [AddCommGroup F] [Module ℝ F]
    (W : Submodule ℝ F) (p₀ : F) : W →ᵃ[ℝ] F :=
  (AffineEquiv.vaddConst ℝ p₀).toAffineMap.comp W.subtype.toAffineMap

private lemma affineEmbedOfPoint_apply {F : Type*} [AddCommGroup F] [Module ℝ F]
    (W : Submodule ℝ F) (p₀ : F) (w : W) :
    affineEmbedOfPoint W p₀ w = p₀ + (w : F) :=
  add_comm (w : F) p₀

private lemma affineEmbedOfPoint_injective {F : Type*} [AddCommGroup F] [Module ℝ F]
    (W : Submodule ℝ F) (p₀ : F) :
    Function.Injective (affineEmbedOfPoint W p₀) := by
  intro w₁ w₂ h
  rw [affineEmbedOfPoint_apply, affineEmbedOfPoint_apply] at h
  exact Subtype.ext (add_left_cancel h)

private lemma affineEmbedOfPoint_preimage_image {F : Type*} [AddCommGroup F] [Module ℝ F]
    {W : Submodule ℝ F} {p₀ : F} {S : Set F}
    (hS : S ⊆ Set.range (affineEmbedOfPoint W p₀)) :
    affineEmbedOfPoint W p₀ '' (affineEmbedOfPoint W p₀ ⁻¹' S) = S :=
  Set.image_preimage_eq_of_subset hS

omit [FiniteDimensional ℝ E] in
private lemma isPolytope_preimage_affineEmbed {W : Submodule ℝ E} {p₀ : E} {P : Set E}
    (hP : IsPolytope P) (hP_sub : P ⊆ Set.range (affineEmbedOfPoint W p₀)) :
    IsPolytope (affineEmbedOfPoint W p₀ ⁻¹' P) := by
  classical
  let e := affineEmbedOfPoint W p₀
  have hinj := affineEmbedOfPoint_injective W p₀
  obtain ⟨S, hS⟩ := hP
  let S' : Finset W := (S.filter (· ∈ P)).preimage e hinj.injOn
  refine ⟨S', Subset.antisymm (convexHull_min (fun w hw ↦ ?_) ?_) fun w hw ↦ ?_⟩
  · have hw' := Finset.mem_preimage.mp (Finset.mem_coe.mp hw)
    exact (Finset.mem_filter.mp hw').2
  · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change e (a • w₁ + b • w₂) ∈ P
    have he_aff : e (a • w₁ + b • w₂) = a • e w₁ + b • e w₂ := by
      have h1 := e.apply_lineMap w₁ w₂ b
      have hlin : AffineMap.lineMap w₁ w₂ b = a • w₁ + b • w₂ := by
        rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith, add_comm]
      have hlin2 : AffineMap.lineMap (e w₁) (e w₂) b = a • e w₁ + b • e w₂ := by
        rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith, add_comm]
      rw [← hlin, h1, hlin2]
    rw [he_aff]
    exact (hS ▸ convex_convexHull ℝ (S : Set E)) hw₁ hw₂ ha hb hab
  · have hwP : e w ∈ convexHull ℝ (S : Set E) := hS ▸ hw
    obtain ⟨f, hf_nn, hf_sum, hfw⟩ := Finset.mem_convexHull'.mp hwP
    set T := S.filter (· ∈ P)
    have hf_zero : ∀ s ∈ S, s ∉ P → f s = 0 := by
      intro s hsS hsnotP
      by_contra hfs0
      have hfs_pos : 0 < f s := lt_of_le_of_ne (hf_nn s hsS) (Ne.symm hfs0)
      have hsP : s ∈ P := by
        by_cases hfs1 : f s = 1
        · have heq : e w = s := by
            rw [← hfw, Finset.sum_eq_single s]
            · simp [hfs1]
            · intro s' hs'S hs'ne
              have hle : f s' ≤ 1 - f s := by
                have hpair := Finset.add_sum_erase S f hsS
                have hsingle := Finset.single_le_sum
                  (fun x hx ↦ hf_nn x (Finset.mem_of_mem_erase hx))
                  (Finset.mem_erase.mpr ⟨hs'ne, hs'S⟩)
                linarith
              have h0 : f s' = 0 := le_antisymm (by linarith) (hf_nn s' hs'S)
              simp [h0]
            · intro hnot; exact False.elim (hnot hsS)
          have hmem : e w ∈ P := hw
          rwa [heq] at hmem
        · have hlt1 : f s < 1 := lt_of_le_of_ne
            ((Finset.single_le_sum hf_nn hsS).trans_eq hf_sum) hfs1
          let r : ℝ := 1 - f s
          have hr_pos : 0 < r := sub_pos.mpr hlt1
          let y : E := ∑ s' ∈ S.erase s, (f s' / r) • s'
          have hyP : y ∈ P := by
            rw [← hS]
            refine (convex_convexHull ℝ (S : Set E)).sum_mem
              (fun s' hs' ↦ div_nonneg (hf_nn s' (Finset.mem_of_mem_erase hs')) hr_pos.le)
              ?_ (fun s' hs' ↦ subset_convexHull ℝ (S : Set E) (Finset.mem_of_mem_erase hs'))
            have hsum_er : ∑ s' ∈ S.erase s, f s' = 1 - f s := by
              have hpair := Finset.add_sum_erase S f hsS
              linarith
            rw [← Finset.sum_div, hsum_er, div_self hr_pos.ne']
          have hcomb : (1 - f s) • y + f s • s = e w := by
            rw [← hfw, ← Finset.add_sum_erase S (fun x ↦ f x • x) hsS, add_comm]
            congr 1
            dsimp [y, r]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne']
          have hfaceP := isFace_self P
          exact hfaceP.mem_right_of_open_combo hyP (hS ▸ subset_convexHull ℝ (S : Set E) hsS)
            ⟨hfs_pos, hlt1⟩ (hcomb.symm ▸ hw)
      exact hsnotP hsP
    have hew_T : e w = ∑ s ∈ T, f s • s := by
      dsimp [T]
      rw [← hfw]
      exact (Finset.sum_filter_of_ne (s := S) (p := (· ∈ P)) (f := fun s ↦ f s • s)
        fun s hsS hne ↦ by_contra fun hsnotP ↦ hne (by simp [hf_zero s hsS hsnotP])).symm
    have hsum_T : ∑ s ∈ T, f s = 1 := by
      dsimp [T]
      rw [← hf_sum]
      exact Finset.sum_filter_of_ne (s := S) (p := (· ∈ P)) (f := f)
        fun s hsS hne ↦ by_contra fun hsnotP ↦ hne (hf_zero s hsS hsnotP)
    have hT_sub : (T : Set E) ⊆ Set.range e := fun s hs ↦
      hP_sub (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
    have hw_eq : w = ∑ u ∈ S', f (e u) • u := by
      apply hinj
      have hsumS' : ∑ u ∈ S', f (e u) = 1 := by
        rw [← hsum_T]
        refine Finset.sum_nbij e (fun u hu ↦ Finset.mem_preimage.mp hu) hinj.injOn ?_
          fun _ _ ↦ rfl
        intro s hsT
        obtain ⟨u, rfl⟩ := hT_sub hsT
        exact ⟨u, Finset.mem_preimage.mpr hsT, rfl⟩
      have haff_sum : e (∑ u ∈ S', f (e u) • u) = ∑ u ∈ S', f (e u) • e u := by
        calc
          e (∑ u ∈ S', f (e u) • u)
              = p₀ + ∑ u ∈ S', f (e u) • (u : E) := by
                  rw [affineEmbedOfPoint_apply]
                  simp
          _ = (∑ u ∈ S', f (e u)) • p₀ + ∑ u ∈ S', f (e u) • (u : E) := by rw [hsumS', one_smul]
          _ = ∑ u ∈ S', f (e u) • (p₀ + (u : E)) := by
              rw [Finset.sum_smul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [smul_add]
          _ = ∑ u ∈ S', f (e u) • e u := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [affineEmbedOfPoint_apply]
      rw [hew_T, haff_sum]
      refine (Finset.sum_nbij e (fun u hu ↦ Finset.mem_preimage.mp hu) hinj.injOn ?_
        fun _ _ ↦ rfl).symm
      intro s hsT
      obtain ⟨u, rfl⟩ := hT_sub hsT
      exact ⟨u, Finset.mem_preimage.mpr hsT, rfl⟩
    rw [hw_eq]
    exact (convex_convexHull ℝ (S' : Set W)).sum_mem
      (fun u hu ↦ hf_nn (e u) (Finset.mem_filter.mp (Finset.mem_preimage.mp hu)).1)
      (by
        rw [← hsum_T]
        refine Finset.sum_nbij e (fun u hu ↦ Finset.mem_preimage.mp hu) hinj.injOn ?_
          fun _ _ ↦ rfl
        intro s hsT
        obtain ⟨u, rfl⟩ := hT_sub hsT
        exact ⟨u, Finset.mem_preimage.mpr hsT, rfl⟩)
      (fun u hu ↦ subset_convexHull ℝ (S' : Set W) (Finset.mem_coe.mpr hu))

private lemma isFace_preimage_affineEmbed_iff {W : Submodule ℝ E} {p₀ : E} {P G : Set E}
    (hP_sub : P ⊆ Set.range (affineEmbedOfPoint W p₀)) (hG_sub : G ⊆ P) :
    IsFace (affineEmbedOfPoint W p₀ ⁻¹' P) (affineEmbedOfPoint W p₀ ⁻¹' G) ↔ IsFace P G := by
  let e := affineEmbedOfPoint W p₀
  constructor
  · intro hGW hGne
    obtain ⟨x₀, hx₀G⟩ := hGne
    obtain ⟨w₀, rfl⟩ := hG_sub.trans hP_sub hx₀G
    obtain ⟨l, hl⟩ := hGW ⟨w₀, hx₀G⟩
    let lE : StrongDual ℝ E :=
      (l.toLinearMap.comp (W.starProjection.toLinearMap.codRestrict W fun x ↦
        Submodule.starProjection_apply_mem W x)).toContinuousLinearMap
    have hproj (u : W) : lE (e u) = lE p₀ + l u := by
      have hu : W.starProjection (u : E) = (u : E) :=
          Submodule.starProjection_eq_self_iff.mpr u.property
      have huW : (W.starProjection.toLinearMap.codRestrict W fun x ↦
          Submodule.starProjection_apply_mem W x) (u : E) = u := Subtype.ext hu
      calc
        lE (e u) = l ((W.starProjection.toLinearMap.codRestrict W fun x ↦
          Submodule.starProjection_apply_mem W x) (p₀ + (u : E))) := by
            rw [affineEmbedOfPoint_apply]; rfl
        _ = l ((W.starProjection.toLinearMap.codRestrict W fun x ↦
          Submodule.starProjection_apply_mem W x) p₀) + l u := by
            rw [map_add, map_add, huW]
        _ = lE p₀ + l u := rfl
    refine ⟨lE, Subset.antisymm (fun x hxG ↦ ⟨hG_sub hxG, fun y hyP ↦ ?_⟩) fun x ⟨hxP, hmax⟩ ↦ ?_⟩
    · obtain ⟨wx, rfl⟩ := hP_sub (hG_sub hxG)
      obtain ⟨wy, rfl⟩ := hP_sub hyP
      have hwxG : wx ∈ e ⁻¹' G := hxG
      have hwyP : wy ∈ e ⁻¹' P := hyP
      have hle := ((hl ▸ hwxG).2 wy hwyP)
      rw [hproj wy, hproj wx]; linarith
    · obtain ⟨wx, rfl⟩ := hP_sub hxP
      change wx ∈ e ⁻¹' G
      rw [hl]
      refine ⟨hxP, fun wy hwyP ↦ ?_⟩
      have hle := hmax (e wy) hwyP
      rw [hproj wy, hproj wx] at hle; linarith
  · intro hFG hGne
    obtain ⟨w₀, hw₀G⟩ := (hGne : (e ⁻¹' G).Nonempty)
    obtain ⟨lE, hlE⟩ := hFG ⟨e w₀, hw₀G⟩
    let l : StrongDual ℝ W := lE.comp W.subtypeL
    have hval (z : W) : lE (e z) = lE p₀ + l z := by
      calc
        lE (e z) = lE (p₀ + (z : E)) := by rw [affineEmbedOfPoint_apply]
        _ = lE p₀ + lE (z : E) := map_add lE p₀ (z : E)
        _ = lE p₀ + l z := rfl
    refine ⟨l, Subset.antisymm (fun w hwG ↦ ⟨hG_sub hwG, fun u huP ↦ ?_⟩) fun w ⟨hwP, hmax⟩ ↦ ?_⟩
    · have hle := (hlE ▸ (hwG : e w ∈ G)).2 (e u) huP
      rw [hval u, hval w] at hle; linarith
    · change e w ∈ G
      rw [hlE]
      refine ⟨hwP, fun y hyP ↦ ?_⟩
      obtain ⟨u, rfl⟩ := hP_sub hyP
      have hle := hmax u hyP
      rw [hval u, hval w]; linarith

private lemma isFacet_preimage_affineEmbed_iff {W : Submodule ℝ E} {p₀ : E} {P H : Set E}
    (hP_sub : P ⊆ Set.range (affineEmbedOfPoint W p₀)) (hH_sub : H ⊆ P) :
    IsFacet (affineEmbedOfPoint W p₀ ⁻¹' P) (affineEmbedOfPoint W p₀ ⁻¹' H) ↔ IsFacet P H := by
  let e := affineEmbedOfPoint W p₀
  have hdim (S : Set E) (hS : S ⊆ Set.range e) : affineDim (e ⁻¹' S) = affineDim S := by
    have hmap : vectorSpan ℝ S = (vectorSpan ℝ (e ⁻¹' S)).map W.subtype := by
      rw [← affineEmbedOfPoint_preimage_image hS]
      rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
      congr 1; ext v
      simp only [Set.mem_image, Set.mem_vsub, vsub_eq_sub, Set.mem_preimage]
      constructor
      · rintro ⟨a, ⟨w₁, hw₁_in, hw₁_eq⟩, ⟨b, ⟨w₂, hw₂_in, hw₂_eq⟩, hab⟩⟩
        rw [← hw₁_eq, ← hw₂_eq, affineEmbedOfPoint_apply, affineEmbedOfPoint_apply,
          add_sub_add_left_eq_sub] at hab
        exact ⟨w₁ - w₂, ⟨w₁, ⟨w₁, hw₁_in, rfl⟩, w₂, ⟨w₂, hw₂_in, rfl⟩, rfl⟩, hab⟩
      · rintro ⟨u, ⟨w₁, hw₁_ex, ⟨w₂, hw₂_ex, hab⟩⟩, rfl⟩
        exact ⟨e w₁, hw₁_ex, e w₂, hw₂_ex, by
          rw [affineEmbedOfPoint_apply, affineEmbedOfPoint_apply, ← hab]
          simp [add_sub_add_left_eq_sub]⟩
    rw [affineDim_def, affineDim_def, hmap, Submodule.finrank_map_subtype_eq]
  rw [isFacet_iff, isFacet_iff, isFace_preimage_affineEmbed_iff hP_sub hH_sub,
    hdim H (hH_sub.trans hP_sub), hdim P hP_sub]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ Iff.rfl))
  · exact ⟨fun ⟨w, hw⟩ ↦ ⟨e w, hw⟩, fun ⟨x, hx⟩ ↦ by
      obtain ⟨w, rfl⟩ := hH_sub.trans hP_sub hx; exact ⟨w, hx⟩⟩
  · refine ⟨fun hne hEq ↦ hne (by rw [hEq]), fun hne hEq ↦ hne ?_⟩
    have h1 := affineEmbedOfPoint_preimage_image (hH_sub.trans hP_sub)
    have h2 := affineEmbedOfPoint_preimage_image hP_sub
    rw [← h1, hEq, h2]

/-- **Facet-intersection characterization of polytope faces**: every nonempty proper face `F` of
a convex polytope `P` in a finite-dimensional real inner product space equals the intersection of
all facets of `P` containing `F`. -/
theorem IsFace.eq_sInter_facets {P F : Set E} (hP : IsPolytope P) (hF : IsFace P F)
    (hFne : F.Nonempty) (hFP : F ≠ P) :
    F = ⋂₀ {H : Set E | IsFacet P H ∧ F ⊆ H} := by
  have hPne : P.Nonempty := hFne.mono hF.subset
  obtain ⟨p₀, hp₀int⟩ := hPne.intrinsicInterior hP.convex
  have hp₀P : p₀ ∈ P := intrinsicInterior_subset hp₀int
  let W : Submodule ℝ E := vectorSpan ℝ P
  let e := affineEmbedOfPoint W p₀
  have hP_sub : P ⊆ Set.range e := by
    intro x hxP
    refine ⟨⟨x - p₀, vsub_mem_vectorSpan ℝ hxP hp₀P⟩, ?_⟩
    rw [affineEmbedOfPoint_apply]
    exact add_sub_cancel p₀ x
  let P_W : Set W := e ⁻¹' P
  let F_W : Set W := e ⁻¹' F
  have hPW_poly : IsPolytope P_W := isPolytope_preimage_affineEmbed hP hP_sub
  have h0_PW : (0 : W) ∈ interior P_W := by
    obtain ⟨pA, hpA_int, hpA_eq⟩ := mem_intrinsicInterior.mp hp₀int
    rw [mem_interior] at hpA_int ⊢
    obtain ⟨U, hUP, hUopen, hpAU⟩ := hpA_int
    let φ : W → affineSpan ℝ P := fun w ↦ ⟨p₀ + (w : E), by
      rw [add_comm, ← vadd_eq_add]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (direction_affineSpan ℝ P ▸ w.property) (subset_affineSpan ℝ P hp₀P)⟩
    have hφ_cont : Continuous φ :=
      (continuous_const.add W.subtypeL.continuous).subtype_mk _
    refine ⟨φ ⁻¹' U, fun w hw ↦ ?_, hUopen.preimage hφ_cont, ?_⟩
    · have hmem : (φ w : E) ∈ P := hUP hw
      change e w ∈ P
      rw [affineEmbedOfPoint_apply]
      exact hmem
    · have hφ0 : φ 0 = pA := Subtype.ext (by simp [φ, hpA_eq])
      simpa [hφ0] using hpAU
  have hFW_face : IsFace P_W F_W := (isFace_preimage_affineEmbed_iff hP_sub hF.subset).mpr hF
  have hFW_ne : F_W.Nonempty := by
    obtain ⟨x, hxF⟩ := hFne
    obtain ⟨w, rfl⟩ := hP_sub (hF.subset hxF)
    exact ⟨w, hxF⟩
  have hFW_ne_PW : F_W ≠ P_W := fun hEq ↦ hFP <| by
    have h1 := affineEmbedOfPoint_preimage_image (hF.subset.trans hP_sub)
    have h2 := affineEmbedOfPoint_preimage_image hP_sub
    rw [← h1]
    change e '' F_W = P
    rw [hEq, h2]
  have hFW_inter := eq_sInter_facets_of_zero_mem_interior hPW_poly h0_PW hFW_face hFW_ne hFW_ne_PW
  refine Subset.antisymm (fun x hxF H ⟨_, hFH⟩ ↦ hFH hxF) fun x hxInter ↦ ?_
  obtain ⟨H₀, hH₀, hFH₀⟩ := exists_isFacet_superset hP hF hFne hFP
  obtain ⟨w, rfl⟩ := hP_sub (hH₀.isFace.subset (hxInter H₀ ⟨hH₀, hFH₀⟩))
  change w ∈ F_W
  rw [hFW_inter]
  intro H_W ⟨hHW_fac, hFW_HW⟩
  let H : Set E := e '' H_W
  have hHW_eq : e ⁻¹' H = H_W := Set.preimage_image_eq H_W (affineEmbedOfPoint_injective W p₀)
  have hH_sub_P : H ⊆ P := by
    rintro _ ⟨u, hu, rfl⟩; exact hHW_fac.isFace.subset hu
  have hH_fac : IsFacet P H :=
    (isFacet_preimage_affineEmbed_iff hP_sub hH_sub_P).mp (hHW_eq ▸ hHW_fac)
  have hFH : F ⊆ H := by
    intro y hyF
    obtain ⟨u, rfl⟩ := hP_sub (hF.subset hyF)
    exact ⟨u, hFW_HW hyF, rfl⟩
  have hewH : e w ∈ H := hxInter H ⟨hH_fac, hFH⟩
  have hw_mem : w ∈ e ⁻¹' H := hewH
  rwa [hHW_eq] at hw_mem

/-- **Vertex-facet separation**: for any two distinct extreme points `a ≠ b` of a convex polytope
`P` in a finite-dimensional real inner product space, there exists a facet `H` of `P` containing
`a` and excluding `b`. -/
theorem exists_isFacet_mem_notMem_of_mem_extremePoints {P : Set E} (hP : IsPolytope P)
    {a b : E} (ha : a ∈ P.extremePoints ℝ) (hb : b ∈ P.extremePoints ℝ) (hab : a ≠ b) :
    ∃ H : Set E, IsFacet P H ∧ a ∈ H ∧ b ∉ H := by
  have ha_face : IsFace P {a} := (hP.isFace_iff_isExtreme (convex_singleton a)).mpr
    (isExtreme_singleton.mpr ha)
  have ha_ne_P : ({a} : Set E) ≠ P := fun hEq ↦ hab <| by
    have hbP : b ∈ ({a} : Set E) := hEq ▸ extremePoints_subset hb
    exact (mem_singleton_iff.mp hbP).symm
  have ha_inter := ha_face.eq_sInter_facets hP (singleton_nonempty a) ha_ne_P
  by_contra hnone; push Not at hnone
  have hb_in : b ∈ ⋂₀ {H : Set E | IsFacet P H ∧ ({a} : Set E) ⊆ H} := by
    intro H ⟨hH_fac, haH⟩
    exact hnone H hH_fac (haH (mem_singleton a))
  rw [← ha_inter, mem_singleton_iff] at hb_in
  exact hab hb_in.symm

end FacetIntersection

/-! ### Concrete witness on `ℝ` -/

section Witness

/-- Concrete witness on `ℝ`: the closed interval `[-1, 1]` admits distinct extreme points `1` and
`-1` separated by a facet, and `{1}` equals the intersection of all facets containing `1`. -/
theorem exists_vertex_eq_sInter_facets_real :
    ∃ (P : Set ℝ) (a b : ℝ),
      IsPolytope P ∧ a ∈ P.extremePoints ℝ ∧ b ∈ P.extremePoints ℝ ∧ a ≠ b ∧
        ({a} : Set ℝ) = ⋂₀ {H : Set ℝ | IsFacet P H ∧ a ∈ H} ∧
        ∃ H : Set ℝ, IsFacet P H ∧ a ∈ H ∧ b ∉ H := by
  let P : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hP_poly : IsPolytope P := by
    refine ⟨{-1, 1}, Subset.antisymm (convexHull_min (fun x hx ↦ ?_) (convex_Icc (-1 : ℝ) 1)) ?_⟩
    · simp only [Finset.coe_pair, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> norm_num [P]
    · intro x hx
      have hx1 : -1 ≤ x := hx.1
      have hx2 : x ≤ 1 := hx.2
      rw [Finset.coe_pair, convexHull_pair]
      refine ⟨(1 - x) / 2, (1 + x) / 2, by linarith, by linarith, by linarith, ?_⟩
      simp only [smul_eq_mul]; linarith
  have h1_ext : (1 : ℝ) ∈ P.extremePoints ℝ := by
    rw [mem_extremePoints]
    refine ⟨by norm_num [P], fun x₁ hx₁ x₂ hx₂ hx ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hx
    have hx₁' : -1 ≤ x₁ ∧ x₁ ≤ 1 := hx₁
    have hx₂' : -1 ≤ x₂ ∧ x₂ ≤ 1 := hx₂
    simp only [smul_eq_mul] at hcomb
    exact ⟨by nlinarith, by nlinarith⟩
  have hm1_ext : (-1 : ℝ) ∈ P.extremePoints ℝ := by
    rw [mem_extremePoints]
    refine ⟨by norm_num [P], fun x₁ hx₁ x₂ hx₂ hx ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hx
    have hx₁' : -1 ≤ x₁ ∧ x₁ ≤ 1 := hx₁
    have hx₂' : -1 ≤ x₂ ∧ x₂ ≤ 1 := hx₂
    simp only [smul_eq_mul] at hcomb
    exact ⟨by nlinarith, by nlinarith⟩
  have h1_face : IsFace P ({1} : Set ℝ) :=
    (hP_poly.isFace_iff_isExtreme (convex_singleton 1)).mpr (isExtreme_singleton.mpr h1_ext)
  have h1_ne_P : ({1} : Set ℝ) ≠ P := fun hEq ↦ by
    have hm1P : (-1 : ℝ) ∈ ({1} : Set ℝ) := hEq ▸ (by norm_num [P] : (-1 : ℝ) ∈ P)
    norm_num at hm1P
  have h1_inter : ({1} : Set ℝ) = ⋂₀ {H : Set ℝ | IsFacet P H ∧ (1 : ℝ) ∈ H} := by
    rw [h1_face.eq_sInter_facets hP_poly (singleton_nonempty (1 : ℝ)) h1_ne_P]
    congr 1; ext H
    simp only [mem_ofPred_eq, singleton_subset_iff]
  obtain ⟨H, hH_fac, h1H⟩ := exists_isFacet_superset hP_poly h1_face (singleton_nonempty 1) h1_ne_P
  refine ⟨P, 1, -1, hP_poly, h1_ext, hm1_ext, by norm_num, h1_inter, H, hH_fac,
    h1H (mem_singleton 1), fun hm1H ↦ ?_⟩
  have hseg_sub : segment ℝ (-1 : ℝ) 1 ⊆ H :=
    (hH_fac.isFace.convex hP_poly.convex).segment_subset hm1H (h1H (mem_singleton 1))
  have hP_sub : P ⊆ segment ℝ (-1 : ℝ) 1 := by
    intro x hx
    have hx1 : -1 ≤ x := hx.1
    have hx2 : x ≤ 1 := hx.2
    refine ⟨(1 - x) / 2, (1 + x) / 2, by linarith, by linarith, by linarith, ?_⟩
    simp only [smul_eq_mul]; linarith
  exact hH_fac.ne (Subset.antisymm hH_fac.isFace.subset (hP_sub.trans hseg_sub))

end Witness

end Convex
