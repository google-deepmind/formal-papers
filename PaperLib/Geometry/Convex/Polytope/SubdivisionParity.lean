module

public import PaperLib.Analysis.PolyhedralBanach.Subdivision
public import PaperLib.Geometry.Convex.Polytope.Diamond
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Facet Incidence Parity for Polyhedral Subdivisions

Reusable theory for ridge incidence parity in polyhedral subdivisions
`Convex.IsPolyhedralSubdivision Q 𝒴` of a convex polytope `Q` in a finite-dimensional real normed
space, built on `PaperLib.Analysis.PolyhedralBanach.Subdivision` and
`PaperLib.Geometry.Convex.Polytope.Diamond`:

- **Top-cell coverage**: the union of all top-dimensional cells (`affineDim C = affineDim Q`) in
  `𝒴` equals `Q` (`Convex.IsPolyhedralSubdivision.biUnion_topCells_eq`), and every cell of `𝒴`
  lies in at least one top-dimensional cell
  (`Convex.IsPolyhedralSubdivision.exists_topCell_superset`).
- **Codimension-one carrier dichotomy** (`Convex.faceCarrier_eq_self_or_isFacet_of_codimOne`):
  for any `(affineDim Q - 1)`-cell `D ∈ 𝒴`, either `faceCarrier Q D = Q` (internal ridge) or
  `faceCarrier Q D` is the unique facet `F` of `Q` containing `D` (boundary ridge).
- **Ridge incidence parity** (`Convex.ncard_topCells_containing_eq_two_of_faceCarrier_eq_self`,
  `Convex.ncard_topCells_containing_eq_one_of_subset_isFacet`): an internal ridge lies in precisely
  `2` top-dimensional cells of `𝒴`, while a boundary ridge lies in precisely `1` top-dimensional
  cell of `𝒴`.
- **Boundary restriction and mod-2 cancellation**
  (`Convex.topCells_subdivisionRestrict_eq_filter_subset`,
  `Convex.zmodTwo_sum_subdivision_facets`,
  `Convex.zmodTwo_sum_boundary_subdivision_facets_eq_zero`):
  summing any `ZMod 2`-valued cell function over all facets of all top-dimensional cells of `𝒴`
  cancels internal ridges in pairs and reduces to the sum over top-dimensional cells of the
  restrictions `subdivisionRestrict 𝒴 F` along all facets `F` of `Q`.
- **Concrete witnesses on `Fin 2 → ℝ`**: splitting `[0, 1]²` along the diagonal `x₀ = x₁` via
  `maxSubdivision` produces an internal diagonal ridge in `2` triangles, a boundary edge in `1`
  triangle, and concrete mod-2 boundary cancellation.

## Main declarations

- `Convex.IsPolyhedralSubdivision.biUnion_topCells_eq`,
  `Convex.IsPolyhedralSubdivision.exists_topCell_superset`.
- `Convex.faceCarrier_eq_self_or_isFacet_of_subset`,
  `Convex.faceCarrier_eq_self_or_isFacet_of_codimOne`.
- `Convex.exists_unique_pair_topCells_of_faceCarrier_eq_self`,
  `Convex.ncard_topCells_containing_eq_two_of_faceCarrier_eq_self`,
  `Convex.card_topCells_containing_eq_two_of_faceCarrier_eq_self`.
- `Convex.existsUnique_topCell_containing_of_subset_isFacet`,
  `Convex.ncard_topCells_containing_eq_one_of_subset_isFacet`,
  `Convex.card_topCells_containing_eq_one_of_subset_isFacet`.
- `Convex.topCells_subdivisionRestrict_eq_filter_subset`,
  `Convex.sum_subdivision_facets_of_add_self_eq_zero`,
  `Convex.zmodTwo_sum_subdivision_facets`,
  `Convex.zmodTwo_sum_boundary_subdivision_facets_eq_zero`.
- `Convex.exists_subdivision_internal_and_boundary_ridge_fin_two`,
  `Convex.exists_zmodTwo_subdivision_facets_witness_fin_two`.

## References

* Hehui Wu, Ningyuan Yang, *A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's
  Antipodal-Coloring Conjecture*, arXiv:2607.19276 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace Convex

/-! ### 1. Top-dimensional cell coverage and carrier dichotomy -/

section CoverageAndDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma affineDim_le_of_affineSpan_le' {A B : Set E}
    (hle : affineSpan ℝ A ≤ affineSpan ℝ B) : affineDim A ≤ affineDim B := by
  have h := AffineSubspace.direction_le hle
  rw [affineDim_def, affineDim_def, ← direction_affineSpan, ← direction_affineSpan]
  exact Submodule.finrank_mono h

private lemma affineSpan_eq_of_subset_of_affineDim_eq' {C Q : Set E}
    (hCne : C.Nonempty) (hCQ : C ⊆ Q) (hdim : affineDim C = affineDim Q) :
    affineSpan ℝ C = affineSpan ℝ Q := by
  obtain ⟨x, hxC⟩ := hCne
  refine AffineSubspace.ext_of_direction_eq ?_
    ⟨x, subset_affineSpan ℝ C hxC, subset_affineSpan ℝ Q (hCQ hxC)⟩
  rw [direction_affineSpan, direction_affineSpan]
  exact Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hCQ) hdim

/-- **Top-cell coverage**: the union of all `affineDim Q`-dimensional cells of a polyhedral
subdivision `𝒴` of `Q` equals `Q`. -/
theorem IsPolyhedralSubdivision.biUnion_topCells_eq {Q : Set E} (hQ : IsPolytope Q)
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴) :
    (⋃ C ∈ 𝒴.filter (fun C ↦ affineDim C = affineDim Q), C) = Q := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · refine Subset.antisymm (iUnion₂_subset fun C hC ↦
        h𝒴.subset_of_mem (Finset.mem_filter.mp hC).1) (empty_subset _)
  set U := ⋃ C ∈ 𝒴.filter (fun C ↦ affineDim C = affineDim Q), C
  refine Subset.antisymm (iUnion₂_subset fun C hC ↦
    h𝒴.subset_of_mem (Finset.mem_filter.mp hC).1) ?_
  have hUclosed : IsClosed U := isClosed_biUnion_finset fun C hC ↦
    (h𝒴.isPolytope_of_mem (Finset.mem_filter.mp hC).1).isCompact.isClosed
  rw [← closure_intrinsicInterior_eq_of_isClosed hQ.convex hQ.isCompact.isClosed]
  refine hUclosed.closure_subset_iff.mpr fun x hxint ↦ ?_
  rw [← hUclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (TauCeti.mem_intrinsicInterior_iff_eventually.mp hxint).2
  let r := min (ε / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hδ_pos)
  let B := Metric.closedBall x r ∩ (affineSpan ℝ Q : Set E)
  have hxB : x ∈ B :=
    ⟨Metric.mem_closedBall_self hr_pos.le, subset_affineSpan ℝ Q (intrinsicInterior_subset hxint)⟩
  have hBQ : B ⊆ Q := fun y ⟨hyB, hyA⟩ ↦ hδ_sub (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hyB).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))))
    hyA
  have hBdim : affineDim B = affineDim Q := by
    refine le_antisymm (affineDim_mono hBQ) ?_
    rw [affineDim_def, affineDim_def]
    refine Submodule.finrank_mono fun v hv ↦ ?_
    let t : ℝ := r / (‖v‖ + 1)
    have htp : 0 < t := div_pos hr_pos (by positivity)
    have hxv : x + t • v ∈ B := ⟨by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg htp.le]
      dsimp [t]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < ‖v‖ + 1)]
      nlinarith, by
      rw [add_comm, ← vadd_eq_add]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ t (direction_affineSpan ℝ Q ▸ hv)) hxB.2⟩
    have htv : t • v ∈ vectorSpan ℝ B := by
      simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hxv hxB
    simpa [inv_smul_smul₀ htp.ne'] using (vectorSpan ℝ B).smul_mem t⁻¹ htv
  obtain ⟨y, hyintB, hynot⟩ := exists_mem_intrinsicInterior_not_mem_biUnion ⟨x, hxB⟩
    ((convex_closedBall x r).inter (affineSpan ℝ Q).convex)
    ((𝒴.filter fun C ↦ affineDim C < affineDim Q).image (affineSpan ℝ)) fun A hA hle ↦ by
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
      have hClt := (Finset.mem_filter.mp hC).2
      have hBA := affineDim_le_of_affineSpan_le' hle
      omega
  have hyB := intrinsicInterior_subset hyintB
  obtain ⟨C, hC𝒴, hyC⟩ := mem_iUnion₂.mp (h𝒴.biUnion_eq.symm ▸ hBQ hyB)
  have hCdim : affineDim C = affineDim Q := by
    by_contra hne
    have hClt : affineDim C < affineDim Q :=
      lt_of_le_of_ne (affineDim_mono (h𝒴.subset_of_mem hC𝒴)) hne
    exact hynot (affineSpan ℝ C) (Finset.mem_image.mpr
      ⟨C, Finset.mem_filter.mpr ⟨hC𝒴, hClt⟩, rfl⟩) (subset_affineSpan ℝ C hyC)
  exact ⟨y, mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC𝒴, hCdim⟩, hyC⟩,
    dist_comm y x ▸ (Metric.mem_closedBall.mp hyB.1).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε))⟩

/-- Every cell of a polyhedral subdivision `𝒴` of a polytope `Q` is contained in at least one
top-dimensional cell of `𝒴`. -/
theorem IsPolyhedralSubdivision.exists_topCell_superset {Q D : Set E} (hQ : IsPolytope Q)
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (hD : D ∈ 𝒴) :
    ∃ C ∈ 𝒴, affineDim C = affineDim Q ∧ D ⊆ C := by
  obtain ⟨xD, hxDint⟩ := (h𝒴.nonempty_of_mem hD).intrinsicInterior (h𝒴.isPolytope_of_mem hD).convex
  have hxDQ : xD ∈ Q := h𝒴.subset_of_mem hD (intrinsicInterior_subset hxDint)
  rw [← h𝒴.biUnion_topCells_eq hQ] at hxDQ
  obtain ⟨C, hCfilt, hxC⟩ := mem_iUnion₂.mp hxDQ
  obtain ⟨hC𝒴, hCdim⟩ := Finset.mem_filter.mp hCfilt
  have hCD : C ∩ D = D :=
    (h𝒴.isFace_inter_right hC𝒴 hD).eq_of_mem_intrinsicInterior
      ⟨hxC, intrinsicInterior_subset hxDint⟩ hxDint
  exact ⟨C, hC𝒴, hCdim, hCD ▸ inter_subset_left⟩

/-- **Codimension-one carrier dichotomy** for arbitrary nonempty subsets `D ⊆ Q` with
`affineDim D + 1 = affineDim Q`: either `faceCarrier Q D = Q`, or `faceCarrier Q D` is the unique
facet of `Q` containing `D`. -/
theorem faceCarrier_eq_self_or_isFacet_of_subset {Q D : Set E} (hQ : IsPolytope Q)
    (hDQ : D ⊆ Q) (hDne : D.Nonempty) (hDdim : affineDim D + 1 = affineDim Q) :
    faceCarrier Q D = Q ∨
      (IsFacet Q (faceCarrier Q D) ∧ ∀ F, IsFacet Q F → D ⊆ F → F = faceCarrier Q D) := by
  by_cases hcar : faceCarrier Q D = Q
  · exact Or.inl hcar
  right
  have hCF : IsFace Q (faceCarrier Q D) := isFace_faceCarrier hQ hDQ
  have hCne : (faceCarrier Q D).Nonempty := faceCarrier_nonempty hDne
  have hlt : affineDim (faceCarrier Q D) < affineDim Q :=
    affineDim_lt_of_isFace_ne hQ.convex hCF hCne hcar
  have hge : affineDim D ≤ affineDim (faceCarrier Q D) := affineDim_mono (subset_faceCarrier Q D)
  have hCfac : IsFacet Q (faceCarrier Q D) := by
    rw [isFacet_iff]
    exact ⟨hCF, hCne, hcar, by omega⟩
  refine ⟨hCfac, fun F hF hDF ↦ ?_⟩
  have hsub : faceCarrier Q D ⊆ F := faceCarrier_minimal hF.isFace hDF
  by_contra hne
  have hCF_face_F : IsFace F (faceCarrier Q D) := by
    rw [isFace_iff]
    simpa [Set.inter_eq_left.mpr hsub] using (isFace_iff.mp hCF).inter_of_subset hF.isFace.subset
  have hltF := affineDim_lt_of_isFace_ne (hF.isFace.convex hQ.convex) hCF_face_F hCne (Ne.symm hne)
  have hdimF := hF.finrank_vectorSpan
  rw [← affineDim_def, ← affineDim_def] at hdimF
  omega

/-- **Codimension-one carrier dichotomy** in a polyhedral subdivision `IsPolyhedralSubdivision Q 𝒴`:
for any cell `D ∈ 𝒴` with `affineDim D + 1 = affineDim Q`, either `faceCarrier Q D = Q` (internal
ridge) or `faceCarrier Q D` is the unique facet of `Q` containing `D` (boundary ridge). -/
theorem faceCarrier_eq_self_or_isFacet_of_codimOne {Q D : Set E} (hQ : IsPolytope Q)
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (hD : D ∈ 𝒴)
    (hDdim : affineDim D + 1 = affineDim Q) :
    faceCarrier Q D = Q ∨
      (IsFacet Q (faceCarrier Q D) ∧ ∀ F, IsFacet Q F → D ⊆ F → F = faceCarrier Q D) :=
  faceCarrier_eq_self_or_isFacet_of_subset hQ (h𝒴.subset_of_mem hD)
    (h𝒴.nonempty_of_mem hD) hDdim

end CoverageAndDichotomy

/-! ### 2. Private local halfspace and separating-functional machinery -/

section LocalHalfspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma continuous_lineMap' (x y : E) :
    Continuous (fun t : ℝ ↦ AffineMap.lineMap x y t) := by
  rw [show (fun t : ℝ ↦ AffineMap.lineMap x y t) = fun t : ℝ ↦ (1 - t) • x + t • y from
    funext fun t ↦ by simp [AffineMap.lineMap_apply_module, add_comm]]
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

private lemma exists_eq_smul_of_ker_le' {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L G : V →ₗ[ℝ] ℝ} (hL : L ≠ 0) (hker : LinearMap.ker L ≤ LinearMap.ker G) :
    ∃ c : ℝ, G = c • L := by
  have ⟨v, hv⟩ : ∃ v : V, L v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hL (LinearMap.ext hall)
  refine ⟨G v / L v, LinearMap.ext fun w ↦ ?_⟩
  have hG0 : G (w - (L w / L v) • v) = 0 := LinearMap.mem_ker.mp <| hker <| by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hG0
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [hG0]
  ring

private lemma vectorSpan_le_ker_of_const' {D : Set E} {f : E →ₗ[ℝ] ℝ}
    (hf : ∀ a ∈ D, ∀ b ∈ D, f a = f b) : vectorSpan ℝ D ≤ LinearMap.ker f := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  change f (a - b) = 0
  rw [map_sub, hf a ha b hb, sub_self]

variable [FiniteDimensional ℝ E]

private lemma ker_domRestrict_eq_comap_vectorSpan' {D Q : Set E}
    (hDQ : D ⊆ Q) (hdimD : affineDim D + 1 = affineDim Q) {l : StrongDual ℝ E}
    (hlD : ∀ a ∈ D, ∀ b ∈ D, l a = l b)
    (hLq_ne : l.toLinearMap.domRestrict (vectorSpan ℝ Q) ≠ 0) :
    LinearMap.ker (l.toLinearMap.domRestrict (vectorSpan ℝ Q)) =
      (vectorSpan ℝ D).comap (vectorSpan ℝ Q).subtype := by
  have hle : (vectorSpan ℝ D).comap (vectorSpan ℝ Q).subtype ≤
      LinearMap.ker (l.toLinearMap.domRestrict (vectorSpan ℝ Q)) := fun ⟨_, _⟩ hvD ↦
    vectorSpan_le_ker_of_const' (f := l.toLinearMap) hlD hvD
  have hfr_comap : Module.finrank ℝ ((vectorSpan ℝ D).comap (vectorSpan ℝ Q).subtype) =
      affineDim D := by
    have h1 := Submodule.finrank_map_subtype_eq (vectorSpan ℝ Q)
      ((vectorSpan ℝ D).comap (vectorSpan ℝ Q).subtype)
    rw [Submodule.map_comap_eq_self
      (by simpa [Submodule.range_subtype] using vectorSpan_mono ℝ hDQ), affineDim_def] at *
    exact h1.symm
  have hfr_ker := Module.Dual.finrank_ker_add_one_of_ne_zero hLq_ne
  rw [← affineDim_def] at hfr_ker
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma exists_separating_functional_codimOne {Q D : Set E}
    (hDQ : D ⊆ Q) (hDdim : affineDim D + 1 = affineDim Q) {xD : E} (hxD : xD ∈ D) :
    ∃ (l : StrongDual ℝ E) (q₀ : E),
      q₀ ∈ Q ∧ l q₀ = l xD + 1 ∧ (∀ y ∈ D, l y = l xD) ∧
      l.toLinearMap.domRestrict (vectorSpan ℝ Q) ≠ 0 ∧
      LinearMap.ker (l.toLinearMap.domRestrict (vectorSpan ℝ Q)) =
        (vectorSpan ℝ D).comap (vectorSpan ℝ Q).subtype := by
  have hnot_sub : ¬ Q ⊆ affineSpan ℝ D := fun hsub ↦ by
    have hle := affineDim_le_of_affineSpan_le' (affineSpan_le.mpr hsub)
    omega
  rw [Set.not_subset] at hnot_sub
  obtain ⟨q₀, hq₀Q, hq₀not⟩ := hnot_sub
  have hnot_mem : q₀ - xD ∉ vectorSpan ℝ D := fun hmem ↦ hq₀not <| by
    have h := AffineSubspace.vadd_mem_of_mem_direction
      (direction_affineSpan ℝ D ▸ hmem) (subset_affineSpan ℝ D hxD)
    rwa [vadd_eq_add, sub_add_cancel] at h
  obtain ⟨f, hfv, hker⟩ := Submodule.exists_le_ker_of_notMem hnot_mem
  let l : StrongDual ℝ E := ((f (q₀ - xD))⁻¹ • f).toContinuousLinearMap
  have hl_const : ∀ y ∈ D, l y = l xD := fun y hy ↦ by
    have hfy : f (y - xD) = 0 := by
      simpa [vsub_eq_sub] using LinearMap.mem_ker.mp (hker (vsub_mem_vectorSpan ℝ hy hxD))
    have h0 : l (y - xD) = 0 := by
      change (f (q₀ - xD))⁻¹ * f (y - xD) = 0
      rw [hfy, mul_zero]
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hl_q₀ : l q₀ = l xD + 1 := by
    have h1 : l (q₀ - xD) = 1 := by
      change (f (q₀ - xD))⁻¹ * f (q₀ - xD) = 1
      exact inv_mul_cancel₀ hfv
    rw [map_sub] at h1
    linarith
  have hLq_ne : l.toLinearMap.domRestrict (vectorSpan ℝ Q) ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun h0 ⟨q₀ - xD, vsub_mem_vectorSpan ℝ hq₀Q (hDQ hxD)⟩
    change l (q₀ - xD) = 0 at hev
    rw [map_sub] at hev
    linarith
  exact ⟨l, q₀, hq₀Q, hl_q₀, hl_const, hLq_ne,
    ker_domRestrict_eq_comap_vectorSpan' hDQ hDdim (fun a ha b hb ↦ by
      rw [hl_const a ha, hl_const b hb]) hLq_ne⟩

private lemma local_halfspace_near_facet' {Q D C : Set E} {l : StrongDual ℝ E} {xD : E}
    (hDQ : D ⊆ Q) (hDne : D.Nonempty) (hxDint : xD ∈ intrinsicInterior ℝ D)
    (hCpoly : IsPolytope C) (hCQ : C ⊆ Q) (hDC : IsFace C D) (hp_ex : ∃ p ∈ C, l p < l xD)
    (hLq_ne : l.toLinearMap.domRestrict (vectorSpan ℝ Q) ≠ 0)
    (hker_eq : LinearMap.ker (l.toLinearMap.domRestrict (vectorSpan ℝ Q)) =
      (vectorSpan ℝ D).comap (vectorSpan ℝ Q).subtype) :
    ∀ᶠ y in 𝓝 xD, y ∈ affineSpan ℝ Q → l y < l xD → y ∈ C := by
  have hxD := intrinsicInterior_subset hxDint
  have hCne := hDne.mono hDC.subset
  obtain ⟨q, hqC, hqlt⟩ := hp_ex
  obtain ⟨n, g, hCeq⟩ := TauCeti.isConvexPolyhedron_iff.mp
    (isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hCne, hCpoly⟩).isConvexPolyhedron
  have hle_row (i : Fin n) (y : E) (hy : y ∈ C) : g i y ≤ 0 := by
    rw [hCeq] at hy
    exact hy i
  have hact (i : Fin n) (hgi0 : g i xD = 0) :
      ∀ y ∈ affineSpan ℝ Q, l y < l xD → g i y ≤ 0 := by
    have hgiD (z : E) (hz : z ∈ D) : g i z = 0 := by
      simpa using TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
        (g := -(g i).toAffineMap) (fun w hw ↦ by simpa using hle_row i w (hDC.subset hw))
        hxDint (by simp [hgi0]) hz
    obtain ⟨c, hc⟩ := exists_eq_smul_of_ker_le' hLq_ne
      (G := (g i).contLinear.toLinearMap.domRestrict (vectorSpan ℝ Q)) (by
      rw [hker_eq]
      rintro ⟨_, _⟩ hvD
      refine vectorSpan_le_ker_of_const'
        (f := (g i).contLinear.toLinearMap) (fun a ha b hb ↦ ?_) hvD
      have hsub : (g i).contLinear (a - b) = 0 := by
        rw [← vsub_eq_sub, (g i).contLinear_apply_vsub a b, vsub_eq_sub,
          hgiD a ha, hgiD b hb, sub_self]
      rw [map_sub, sub_eq_zero] at hsub
      exact hsub)
    have hgi_eval (y : E) (hyQ : y ∈ affineSpan ℝ Q) : g i y = c * (l y - l xD) := by
      have hv := AffineSubspace.vsub_mem_direction hyQ (subset_affineSpan ℝ Q (hDQ hxD))
      rw [direction_affineSpan] at hv
      have hG := LinearMap.congr_fun hc ⟨y - xD, hv⟩
      simp only [LinearMap.smul_apply, LinearMap.domRestrict_apply,
        ContinuousLinearMap.coe_coe, smul_eq_mul] at hG
      have h1 : (g i).contLinear (y - xD) = g i y := by
        simpa [vsub_eq_sub, hgi0] using (g i).contLinear_apply_vsub y xD
      rw [← h1, hG, map_sub]
    have hc_nn : 0 ≤ c := by
      have hq := hle_row i q hqC
      rw [hgi_eval q (subset_affineSpan ℝ Q (hCQ hqC))] at hq
      nlinarith
    intro y hyQ hylt
    rw [hgi_eval y hyQ]
    exact mul_nonpos_of_nonneg_of_nonpos hc_nn (sub_neg.mpr hylt).le
  filter_upwards [Filter.eventually_all.mpr fun i : Fin n ↦
    Filter.eventually_imp_distrib_left.mpr fun hi : g i xD ≠ 0 ↦
      (g i).continuous.continuousAt.eventually_lt continuousAt_const
        ((hle_row i xD (hDC.subset hxD)).lt_of_ne hi)] with y hy hyQ hylt
  rw [hCeq]
  intro i
  exact if hi : g i xD = 0 then hact i hi y hyQ hylt else (hy i hi).le

omit [FiniteDimensional ℝ E] in
private lemma topCell_side_dichotomy {Q D C : Set E} {l : StrongDual ℝ E} {xD : E}
    (hDQ : D ⊆ Q) (hDne : D.Nonempty) (hxD : xD ∈ D) (hDdim : affineDim D + 1 = affineDim Q)
    (hCdim : affineDim C = affineDim Q) (hCQ : C ⊆ Q) (hDC : IsFace C D)
    (hLq_ne : l.toLinearMap.domRestrict (vectorSpan ℝ Q) ≠ 0)
    (hker_eq : LinearMap.ker (l.toLinearMap.domRestrict (vectorSpan ℝ Q)) =
      (vectorSpan ℝ D).comap (vectorSpan ℝ Q).subtype) :
    ((∀ y ∈ C, l y ≤ l xD) ∧ ∃ p ∈ C, l p < l xD) ∨
      ((∀ y ∈ C, l xD ≤ l y) ∧ ∃ p ∈ C, l xD < l p) := by
  obtain ⟨φ, hφ⟩ := hDC hDne
  have hxD_pair : xD ∈ C ∧ ∀ y ∈ C, φ y ≤ φ xD := by
    have hmem := hxD
    rwa [hφ] at hmem
  have hφ_const (a : E) (ha : a ∈ D) (b : E) (hb : b ∈ D) : φ a = φ b := by
    rw [hφ] at ha hb
    linarith [hxD_pair.2 a ha.1, ha.2 xD hxD_pair.1, hxD_pair.2 b hb.1, hb.2 xD hxD_pair.1]
  have ⟨p, hpC, hp_lt⟩ : ∃ p ∈ C, φ p < φ xD := by
    by_contra hnot
    push Not at hnot
    have hCD : C = D := Subset.antisymm (fun y hy ↦ by
      rw [hφ]
      exact ⟨hy, fun z hz ↦ (hxD_pair.2 z hz).trans (hnot y hy)⟩) hDC.subset
    rw [← hCD, hCdim] at hDdim
    omega
  obtain ⟨c, hc⟩ := exists_eq_smul_of_ker_le' hLq_ne
    (G := φ.toLinearMap.domRestrict (vectorSpan ℝ Q)) (by
    rw [hker_eq]
    rintro ⟨_, _⟩ hvD
    exact vectorSpan_le_ker_of_const' (f := φ.toLinearMap) hφ_const hvD)
  have hφ_eval (y : E) (hyC : y ∈ C) : φ y - φ xD = c * (l y - l xD) := by
    simpa [smul_eq_mul, map_sub] using
      LinearMap.congr_fun hc ⟨y - xD, vsub_mem_vectorSpan ℝ (hCQ hyC) (hDQ hxD)⟩
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have he := hφ_eval p hpC
    rw [hc0, zero_mul] at he
    linarith
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · right
    refine ⟨fun y hyC ↦ ?_, p, hpC, ?_⟩
    · have h1 := hφ_eval y hyC
      have hle := hxD_pair.2 y hyC
      nlinarith
    · have h1 := hφ_eval p hpC
      nlinarith
  · left
    refine ⟨fun y hyC ↦ ?_, p, hpC, ?_⟩
    · have h1 := hφ_eval y hyC
      have hle := hxD_pair.2 y hyC
      nlinarith
    · have h1 := hφ_eval p hpC
      nlinarith

private lemma eq_of_same_side_neg {Q D C₁ C₂ : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (hDQ : D ⊆ Q) (hDne : D.Nonempty)
    {xD : E} (hxDint : xD ∈ intrinsicInterior ℝ D) (hC₁ : C₁ ∈ 𝒴) (hC₂ : C₂ ∈ 𝒴)
    (hdim₁ : affineDim C₁ = affineDim Q) (hdim₂ : affineDim C₂ = affineDim Q)
    (hDC₁ : IsFace C₁ D) (hDC₂ : IsFace C₂ D)
    {l : StrongDual ℝ E} (hp₁ : ∃ p₁ ∈ C₁, l p₁ < l xD) (hp₂ : ∃ p₂ ∈ C₂, l p₂ < l xD)
    (hLq_ne : l.toLinearMap.domRestrict (vectorSpan ℝ Q) ≠ 0)
    (hker_eq : LinearMap.ker (l.toLinearMap.domRestrict (vectorSpan ℝ Q)) =
      (vectorSpan ℝ D).comap (vectorSpan ℝ Q).subtype) :
    C₁ = C₂ := by
  by_contra hne
  have hev₁ := local_halfspace_near_facet' hDQ hDne hxDint (h𝒴.isPolytope_of_mem hC₁)
    (h𝒴.subset_of_mem hC₁) hDC₁ hp₁ hLq_ne hker_eq
  have hev₂ := local_halfspace_near_facet' hDQ hDne hxDint (h𝒴.isPolytope_of_mem hC₂)
    (h𝒴.subset_of_mem hC₂) hDC₂ hp₂ hLq_ne hker_eq
  obtain ⟨U, hUsub, hUopen, hxDU⟩ := mem_nhds_iff.mp (hev₁.and hev₂)
  obtain ⟨p₁, hp₁C₁, hp₁lt⟩ := hp₁
  have hxD := intrinsicInterior_subset hxDint
  have htend : Tendsto (fun t : ℝ ↦ AffineMap.lineMap xD p₁ t) (𝓝[>] (0 : ℝ)) (𝓝 xD) := by
    simpa using ((continuous_lineMap' xD p₁).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t', ht'pos, ht'U⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (htend.eventually (hUopen.mem_nhds hxDU))).exists
  set w := AffineMap.lineMap xD p₁ t'
  have hwA : w ∈ affineSpan ℝ Q := AffineMap.lineMap_mem t'
    (subset_affineSpan ℝ Q (hDQ hxD)) (subset_affineSpan ℝ Q (h𝒴.subset_of_mem hC₁ hp₁C₁))
  have hwl : l w < l xD := by
    rw [show l w = (1 - t') * l xD + t' * l p₁ by
      simp [w, AffineMap.lineMap_apply_module, add_comm]]
    nlinarith [mem_Ioi.mp ht'pos]
  have hsp₁ := affineSpan_eq_of_subset_of_affineDim_eq'
    (h𝒴.nonempty_of_mem hC₁) (h𝒴.subset_of_mem hC₁) hdim₁
  have hsp₂ := affineSpan_eq_of_subset_of_affineDim_eq'
    (h𝒴.nonempty_of_mem hC₂) (h𝒴.subset_of_mem hC₂) hdim₂
  have hopen : IsOpen {y : E | l y < l xD} := isOpen_lt l.continuous continuous_const
  refine Set.disjoint_left.mp (h𝒴.disjoint_intrinsicInterior hC₁ hC₂ hne)
    (TauCeti.mem_intrinsicInterior_iff_eventually.mpr ⟨hsp₁.symm ▸ hwA, ?_⟩)
    (TauCeti.mem_intrinsicInterior_iff_eventually.mpr ⟨hsp₂.symm ▸ hwA, ?_⟩)
  · filter_upwards [(hUopen.inter hopen).mem_nhds ⟨ht'U, hwl⟩] with y ⟨hyU, hyl⟩ hyC₁
    exact (hUsub hyU).1 (hsp₁ ▸ hyC₁) hyl
  · filter_upwards [(hUopen.inter hopen).mem_nhds ⟨ht'U, hwl⟩] with y ⟨hyU, hyl⟩ hyC₂
    exact (hUsub hyU).2 (hsp₂ ▸ hyC₂) hyl

end LocalHalfspace

/-! ### 3. Internal and boundary ridge incidence counts -/

section RidgeParity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma isFace_of_cell_subset {Q D C : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (hD : D ∈ 𝒴) (hC : C ∈ 𝒴) (hDC : D ⊆ C) :
    IsFace C D := by
  have hinter : C ∩ D = D := inter_eq_right.mpr hDC
  exact hinter ▸ h𝒴.isFace_inter_left hC hD

omit [FiniteDimensional ℝ E] in
private lemma neg_domRestrict_ne_zero {Q : Set E} {l : StrongDual ℝ E}
    (hLq_ne : l.toLinearMap.domRestrict (vectorSpan ℝ Q) ≠ 0) :
    (-l).toLinearMap.domRestrict (vectorSpan ℝ Q) ≠ 0 := by
  intro h0
  apply hLq_ne
  ext v
  have hv := LinearMap.congr_fun h0 v
  simp only [ContinuousLinearMap.toLinearMap_neg, LinearMap.domRestrict_apply,
    LinearMap.neg_apply, ContinuousLinearMap.coe_coe, LinearMap.zero_apply, neg_eq_zero] at hv
  exact hv

omit [FiniteDimensional ℝ E] in
private lemma ker_neg_domRestrict_eq {Q D : Set E} {l : StrongDual ℝ E}
    (hker_eq : LinearMap.ker (l.toLinearMap.domRestrict (vectorSpan ℝ Q)) =
      (vectorSpan ℝ D).comap (vectorSpan ℝ Q).subtype) :
    LinearMap.ker ((-l).toLinearMap.domRestrict (vectorSpan ℝ Q)) =
      (vectorSpan ℝ D).comap (vectorSpan ℝ Q).subtype := by
  rw [← hker_eq]
  ext v
  simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply,
    ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
    neg_eq_zero]

/-- **Internal ridge unique-pair theorem**: if `D ∈ 𝒴` has `affineDim D + 1 = affineDim Q` and
`faceCarrier Q D = Q`, then there exist two distinct top-dimensional cells `C₁ ≠ C₂` in `𝒴`
containing `D`, and no other top-dimensional cell of `𝒴` contains `D`. -/
theorem exists_unique_pair_topCells_of_faceCarrier_eq_self {Q D : Set E} (hQ : IsPolytope Q)
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (hD : D ∈ 𝒴)
    (hDdim : affineDim D + 1 = affineDim Q) (hcar : faceCarrier Q D = Q) :
    ∃ C₁ C₂ : Set E, C₁ ≠ C₂ ∧
      C₁ ∈ 𝒴 ∧ affineDim C₁ = affineDim Q ∧ D ⊆ C₁ ∧
      C₂ ∈ 𝒴 ∧ affineDim C₂ = affineDim Q ∧ D ⊆ C₂ ∧
      {C : Set E | C ∈ 𝒴 ∧ affineDim C = affineDim Q ∧ D ⊆ C} = {C₁, C₂} := by
  classical
  have hDQ : D ⊆ Q := h𝒴.subset_of_mem hD
  have hDne : D.Nonempty := h𝒴.nonempty_of_mem hD
  obtain ⟨xD, hxDint⟩ := hDne.intrinsicInterior (h𝒴.isPolytope_of_mem hD).convex
  have hxD : xD ∈ D := intrinsicInterior_subset hxDint
  have hxQint : xD ∈ intrinsicInterior ℝ Q := hcar ▸
    intrinsicInterior_subset_intrinsicInterior_faceCarrier hQ hDQ hxDint
  obtain ⟨l, q₀, hq₀Q, hl_q₀, hl_const, hLq_ne, hker_eq⟩ :=
    exists_separating_functional_codimOne hDQ hDdim hxD
  let avoid := 𝒴.filter fun C ↦ xD ∉ C
  have hU_open : IsOpen ((⋃ C ∈ avoid, C)ᶜ) :=
    (isClosed_biUnion_finset fun C hC ↦
      (h𝒴.isPolytope_of_mem (Finset.mem_filter.mp hC).1).isCompact.isClosed).isOpen_compl
  have hxD_avoid : xD ∈ (⋃ C ∈ avoid, C)ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, exists_prop, avoid, Finset.mem_filter]
    rintro ⟨C, ⟨_, hxC⟩, hxC'⟩
    exact hxC hxC'
  have hev_avoid : ∀ᶠ y in 𝓝 xD, y ∈ (⋃ C ∈ avoid, C)ᶜ := hU_open.mem_nhds hxD_avoid
  have hev_Q : ∀ᶠ y in 𝓝 xD, y ∈ affineSpan ℝ Q → y ∈ Q :=
    (TauCeti.mem_intrinsicInterior_iff_eventually.mp hxQint).2
  let γ_pos : ℝ → E := fun t ↦ xD + t • (q₀ - xD)
  let γ_neg : ℝ → E := fun t ↦ xD - t • (q₀ - xD)
  have htend_pos : Tendsto γ_pos (𝓝[>] (0 : ℝ)) (𝓝 xD) := by
    have hcont : Continuous γ_pos := by fun_prop
    simpa [γ_pos, zero_smul, add_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have htend_neg : Tendsto γ_neg (𝓝[>] (0 : ℝ)) (𝓝 xD) := by
    have hcont : Continuous γ_neg := by fun_prop
    simpa [γ_neg, zero_smul, sub_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t, ht_pos, ht_p_av, ht_p_Q, ht_n_av, ht_n_Q⟩ :=
    (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (Filter.Eventually.and (htend_pos.eventually hev_avoid)
        (Filter.Eventually.and (htend_pos.eventually hev_Q)
          (Filter.Eventually.and (htend_neg.eventually hev_avoid)
            (htend_neg.eventually hev_Q))))).exists
  have ht_pos' : 0 < t := mem_Ioi.mp ht_pos
  have hdir_q₀ : q₀ - xD ∈ (affineSpan ℝ Q).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hq₀Q (hDQ hxD)
  have hy_pos_A : γ_pos t ∈ affineSpan ℝ Q := by
    rw [show γ_pos t = t • (q₀ - xD) +ᵥ xD by simp [γ_pos, vadd_eq_add, add_comm]]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hdir_q₀)
      (subset_affineSpan ℝ Q (hDQ hxD))
  have hy_neg_A : γ_neg t ∈ affineSpan ℝ Q := by
    rw [show γ_neg t = (-t) • (q₀ - xD) +ᵥ xD by
      simp [γ_neg, vadd_eq_add, sub_eq_add_neg, neg_smul, add_comm]]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ (-t) hdir_q₀)
      (subset_affineSpan ℝ Q (hDQ hxD))
  have hy_pos_Q : γ_pos t ∈ Q := ht_p_Q hy_pos_A
  have hy_neg_Q : γ_neg t ∈ Q := ht_n_Q hy_neg_A
  rw [← h𝒴.biUnion_topCells_eq hQ] at hy_pos_Q hy_neg_Q
  obtain ⟨C_pos, hC_pos_filt, hy_pos_C⟩ := mem_iUnion₂.mp hy_pos_Q
  obtain ⟨hC_pos_𝒴, hC_pos_dim⟩ := Finset.mem_filter.mp hC_pos_filt
  obtain ⟨C_neg, hC_neg_filt, hy_neg_C⟩ := mem_iUnion₂.mp hy_neg_Q
  obtain ⟨hC_neg_𝒴, hC_neg_dim⟩ := Finset.mem_filter.mp hC_neg_filt
  have hxD_pos : xD ∈ C_pos := by
    by_contra hnot
    exact ht_p_av (mem_iUnion₂.mpr ⟨C_pos, Finset.mem_filter.mpr ⟨hC_pos_𝒴, hnot⟩, hy_pos_C⟩)
  have hxD_neg : xD ∈ C_neg := by
    by_contra hnot
    exact ht_n_av (mem_iUnion₂.mpr ⟨C_neg, Finset.mem_filter.mpr ⟨hC_neg_𝒴, hnot⟩, hy_neg_C⟩)
  have hDC_pos_sub : D ⊆ C_pos := by
    have hCD := (h𝒴.isFace_inter_right hC_pos_𝒴 hD).eq_of_mem_intrinsicInterior
      ⟨hxD_pos, hxD⟩ hxDint
    exact hCD ▸ inter_subset_left
  have hDC_neg_sub : D ⊆ C_neg := by
    have hCD := (h𝒴.isFace_inter_right hC_neg_𝒴 hD).eq_of_mem_intrinsicInterior
      ⟨hxD_neg, hxD⟩ hxDint
    exact hCD ▸ inter_subset_left
  have hl_pos_gt : l xD < l (γ_pos t) := by
    have hval : l (γ_pos t) = l xD + t * (l q₀ - l xD) := by
      simp [γ_pos, map_add, map_smul, map_sub, smul_eq_mul]
    rw [hval, hl_q₀]
    linarith
  have hl_neg_lt : l (γ_neg t) < l xD := by
    have hval : l (γ_neg t) = l xD - t * (l q₀ - l xD) := by
      simp [γ_neg, map_sub, map_smul, smul_eq_mul]
    rw [hval, hl_q₀]
    linarith
  have hside_pos : (∀ y ∈ C_pos, l xD ≤ l y) ∧ ∃ p ∈ C_pos, l xD < l p := by
    rcases topCell_side_dichotomy hDQ hDne hxD hDdim hC_pos_dim (h𝒴.subset_of_mem hC_pos_𝒴)
        (isFace_of_cell_subset h𝒴 hD hC_pos_𝒴 hDC_pos_sub) hLq_ne hker_eq with hneg | hpos
    · exact False.elim (not_le_of_gt hl_pos_gt (hneg.1 (γ_pos t) hy_pos_C))
    · exact hpos
  have hside_neg : (∀ y ∈ C_neg, l y ≤ l xD) ∧ ∃ p ∈ C_neg, l p < l xD := by
    rcases topCell_side_dichotomy hDQ hDne hxD hDdim hC_neg_dim (h𝒴.subset_of_mem hC_neg_𝒴)
        (isFace_of_cell_subset h𝒴 hD hC_neg_𝒴 hDC_neg_sub) hLq_ne hker_eq with hneg | hpos
    · exact hneg
    · exact False.elim (not_le_of_gt hl_neg_lt (hpos.1 (γ_neg t) hy_neg_C))
  have hne : C_neg ≠ C_pos := fun heq ↦ by
    have hle := hside_neg.1 (γ_pos t) (heq ▸ hy_pos_C)
    linarith
  refine ⟨C_neg, C_pos, hne, hC_neg_𝒴, hC_neg_dim, hDC_neg_sub,
    hC_pos_𝒴, hC_pos_dim, hDC_pos_sub, ?_⟩
  ext C
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hC𝒴, hCdim, hDC⟩ ↦ ?_, ?_⟩
  · rcases topCell_side_dichotomy hDQ hDne hxD hDdim hCdim (h𝒴.subset_of_mem hC𝒴)
        (isFace_of_cell_subset h𝒴 hD hC𝒴 hDC) hLq_ne hker_eq with hneg | hpos
    · exact Or.inl (eq_of_same_side_neg h𝒴 hDQ hDne hxDint hC𝒴 hC_neg_𝒴 hCdim hC_neg_dim
        (isFace_of_cell_subset h𝒴 hD hC𝒴 hDC)
        (isFace_of_cell_subset h𝒴 hD hC_neg_𝒴 hDC_neg_sub)
        hneg.2 hside_neg.2 hLq_ne hker_eq)
    · refine Or.inr (eq_of_same_side_neg h𝒴 hDQ hDne hxDint hC𝒴 hC_pos_𝒴 hCdim hC_pos_dim
        (isFace_of_cell_subset h𝒴 hD hC𝒴 hDC)
        (isFace_of_cell_subset h𝒴 hD hC_pos_𝒴 hDC_pos_sub)
        (l := -l) ?_ ?_ (neg_domRestrict_ne_zero hLq_ne)
        (ker_neg_domRestrict_eq hker_eq))
      · obtain ⟨p, hpC, hpl⟩ := hpos.2
        exact ⟨p, hpC, by simpa only [neg_apply, neg_lt_neg_iff] using hpl⟩
      · obtain ⟨p, hpC, hpl⟩ := hside_pos.2
        exact ⟨p, hpC, by simpa only [neg_apply, neg_lt_neg_iff] using hpl⟩
  · rintro (rfl | rfl)
    · exact ⟨hC_neg_𝒴, hC_neg_dim, hDC_neg_sub⟩
    · exact ⟨hC_pos_𝒴, hC_pos_dim, hDC_pos_sub⟩

/-- **Internal ridge incidence parity**: an `(affineDim Q - 1)`-cell `D ∈ 𝒴` with
`faceCarrier Q D = Q` lies in precisely `2` top-dimensional cells of `𝒴`. -/
theorem ncard_topCells_containing_eq_two_of_faceCarrier_eq_self {Q D : Set E} (hQ : IsPolytope Q)
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (hD : D ∈ 𝒴)
    (hDdim : affineDim D + 1 = affineDim Q) (hcar : faceCarrier Q D = Q) :
    {C : Set E | C ∈ 𝒴 ∧ affineDim C = affineDim Q ∧ D ⊆ C}.ncard = 2 := by
  obtain ⟨C₁, C₂, hne, -, -, -, -, -, -, hset⟩ :=
    exists_unique_pair_topCells_of_faceCarrier_eq_self hQ h𝒴 hD hDdim hcar
  rw [hset, Set.ncard_pair hne]

/-- `Finset.card` version of `ncard_topCells_containing_eq_two_of_faceCarrier_eq_self`. -/
theorem card_topCells_containing_eq_two_of_faceCarrier_eq_self {Q D : Set E} (hQ : IsPolytope Q)
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (hD : D ∈ 𝒴)
    (hDdim : affineDim D + 1 = affineDim Q) (hcar : faceCarrier Q D = Q)
    [DecidablePred fun C : Set E ↦ D ⊆ C] :
    ((𝒴.filter fun C ↦ affineDim C = affineDim Q).filter fun C ↦ D ⊆ C).card = 2 := by
  have hcoe : ((((𝒴.filter fun C ↦ affineDim C = affineDim Q).filter
      fun C ↦ D ⊆ C : Finset (Set E)) : Set (Set E))) =
      {C : Set E | C ∈ 𝒴 ∧ affineDim C = affineDim Q ∧ D ⊆ C} := by
    ext C
    simp [and_assoc]
  rw [← Set.ncard_coe_finset, hcoe]
  exact ncard_topCells_containing_eq_two_of_faceCarrier_eq_self hQ h𝒴 hD hDdim hcar

/-- **Boundary ridge uniqueness theorem**: if `D ∈ 𝒴` has `affineDim D + 1 = affineDim Q` and
lies in a facet `F` of `Q`, then there is a unique top-dimensional cell `C` of `𝒴` containing `D`.
-/
theorem existsUnique_topCell_containing_of_subset_isFacet {Q F D : Set E} (hQ : IsPolytope Q)
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (hF : IsFacet Q F)
    (hD : D ∈ 𝒴) (hDdim : affineDim D + 1 = affineDim Q) (hDF : D ⊆ F) :
    ∃! C : Set E, C ∈ 𝒴 ∧ affineDim C = affineDim Q ∧ D ⊆ C := by
  obtain ⟨C₀, hC₀𝒴, hC₀dim, hDC₀⟩ := h𝒴.exists_topCell_superset hQ hD
  refine ⟨C₀, ⟨hC₀𝒴, hC₀dim, hDC₀⟩, fun C ⟨hC𝒴, hCdim, hDC⟩ ↦ ?_⟩
  have hDQ : D ⊆ Q := h𝒴.subset_of_mem hD
  have hDne : D.Nonempty := h𝒴.nonempty_of_mem hD
  obtain ⟨xD, hxDint⟩ := hDne.intrinsicInterior (h𝒴.isPolytope_of_mem hD).convex
  have hxD : xD ∈ D := intrinsicInterior_subset hxDint
  obtain ⟨l, _, _, _, _, hLq_ne, hker_eq⟩ :=
    exists_separating_functional_codimOne hDQ hDdim hxD
  obtain ⟨φ, hφ⟩ := hF.isFace hF.nonempty
  have hxD_pair : xD ∈ Q ∧ ∀ y ∈ Q, φ y ≤ φ xD := by
    have hmem := hDF hxD
    rwa [hφ] at hmem
  have hφ_const (a : E) (ha : a ∈ D) (b : E) (hb : b ∈ D) : φ a = φ b := by
    have haF := hDF ha
    have hbF := hDF hb
    rw [hφ] at haF hbF
    linarith [hxD_pair.2 a haF.1, haF.2 xD hxD_pair.1, hxD_pair.2 b hbF.1, hbF.2 xD hxD_pair.1]
  have ⟨pQ, hpQ, hpQ_lt⟩ : ∃ p ∈ Q, φ p < φ xD := by
    by_contra hnot
    push Not at hnot
    exact hF.ne (Subset.antisymm hF.isFace.subset fun y hy ↦ by
      rw [hφ]
      exact ⟨hy, fun z hz ↦ (hxD_pair.2 z hz).trans (hnot y hy)⟩)
  obtain ⟨c, hc⟩ := exists_eq_smul_of_ker_le' hLq_ne
    (G := φ.toLinearMap.domRestrict (vectorSpan ℝ Q)) (by
    rw [hker_eq]
    rintro ⟨_, _⟩ hvD
    exact vectorSpan_le_ker_of_const' (f := φ.toLinearMap) hφ_const hvD)
  have hφ_eval (y : E) (hyQ : y ∈ Q) : φ y - φ xD = c * (l y - l xD) := by
    simpa [smul_eq_mul, map_sub] using
      LinearMap.congr_fun hc ⟨y - xD, vsub_mem_vectorSpan ℝ hyQ (hDQ hxD)⟩
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have he := hφ_eval pQ hpQ
    rw [hc0, zero_mul] at he
    linarith
  have hside_neg : ∀ C' ∈ 𝒴, affineDim C' = affineDim Q → D ⊆ C' →
      (∀ y ∈ C', l y ≤ l xD) → ∃ p ∈ C', l p < l xD := fun C' hC' hC'dim hDC' hle ↦
    (topCell_side_dichotomy hDQ hDne hxD hDdim hC'dim (h𝒴.subset_of_mem hC')
      (isFace_of_cell_subset h𝒴 hD hC' hDC') hLq_ne hker_eq).elim
      And.right fun hpos ↦ by
        obtain ⟨p, hpC', hplt⟩ := hpos.2
        linarith [hle p hpC']
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · have hQ_ge : ∀ y ∈ Q, l xD ≤ l y := fun y hyQ ↦ by
      have h1 := hφ_eval y hyQ
      have hle := hxD_pair.2 y hyQ
      nlinarith
    have hC_ge : ∀ y ∈ C, (-l) y ≤ (-l) xD := fun y hyC ↦ by
      simpa only [neg_apply, neg_le_neg_iff] using hQ_ge y (h𝒴.subset_of_mem hC𝒴 hyC)
    have hC₀_ge : ∀ y ∈ C₀, (-l) y ≤ (-l) xD := fun y hyC₀ ↦ by
      simpa only [neg_apply, neg_le_neg_iff] using hQ_ge y (h𝒴.subset_of_mem hC₀𝒴 hyC₀)
    have hpC : ∃ p ∈ C, (-l) p < (-l) xD := by
      rcases topCell_side_dichotomy hDQ hDne hxD hDdim hCdim (h𝒴.subset_of_mem hC𝒴)
          (isFace_of_cell_subset h𝒴 hD hC𝒴 hDC) hLq_ne hker_eq with hneg | hpos
      · obtain ⟨p, hpC, hplt⟩ := hneg.2
        have hge := hQ_ge p (h𝒴.subset_of_mem hC𝒴 hpC)
        linarith
      · obtain ⟨p, hpC, hplt⟩ := hpos.2
        exact ⟨p, hpC, by simpa only [neg_apply, neg_lt_neg_iff] using hplt⟩
    have hpC₀ : ∃ p ∈ C₀, (-l) p < (-l) xD := by
      rcases topCell_side_dichotomy hDQ hDne hxD hDdim hC₀dim (h𝒴.subset_of_mem hC₀𝒴)
          (isFace_of_cell_subset h𝒴 hD hC₀𝒴 hDC₀) hLq_ne hker_eq with hneg | hpos
      · obtain ⟨p, hpC₀, hplt⟩ := hneg.2
        have hge := hQ_ge p (h𝒴.subset_of_mem hC₀𝒴 hpC₀)
        linarith
      · obtain ⟨p, hpC₀, hplt⟩ := hpos.2
        exact ⟨p, hpC₀, by simpa only [neg_apply, neg_lt_neg_iff] using hplt⟩
    exact eq_of_same_side_neg h𝒴 hDQ hDne hxDint hC𝒴 hC₀𝒴 hCdim hC₀dim
      (isFace_of_cell_subset h𝒴 hD hC𝒴 hDC) (isFace_of_cell_subset h𝒴 hD hC₀𝒴 hDC₀)
      hpC hpC₀ (neg_domRestrict_ne_zero hLq_ne) (ker_neg_domRestrict_eq hker_eq)
  · have hQ_le : ∀ y ∈ Q, l y ≤ l xD := fun y hyQ ↦ by
      have h1 := hφ_eval y hyQ
      have hle := hxD_pair.2 y hyQ
      nlinarith
    have hC_le : ∀ y ∈ C, l y ≤ l xD := fun y hyC ↦ hQ_le y (h𝒴.subset_of_mem hC𝒴 hyC)
    have hC₀_le : ∀ y ∈ C₀, l y ≤ l xD := fun y hyC₀ ↦ hQ_le y (h𝒴.subset_of_mem hC₀𝒴 hyC₀)
    exact eq_of_same_side_neg h𝒴 hDQ hDne hxDint hC𝒴 hC₀𝒴 hCdim hC₀dim
      (isFace_of_cell_subset h𝒴 hD hC𝒴 hDC) (isFace_of_cell_subset h𝒴 hD hC₀𝒴 hDC₀)
      (hside_neg C hC𝒴 hCdim hDC hC_le) (hside_neg C₀ hC₀𝒴 hC₀dim hDC₀ hC₀_le)
      hLq_ne hker_eq

/-- **Boundary ridge incidence parity**: an `(affineDim Q - 1)`-cell `D ∈ 𝒴` contained in a
facet `F` of `Q` lies in precisely `1` top-dimensional cell of `𝒴`. -/
theorem ncard_topCells_containing_eq_one_of_subset_isFacet {Q F D : Set E} (hQ : IsPolytope Q)
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (hF : IsFacet Q F)
    (hD : D ∈ 𝒴) (hDdim : affineDim D + 1 = affineDim Q) (hDF : D ⊆ F) :
    {C : Set E | C ∈ 𝒴 ∧ affineDim C = affineDim Q ∧ D ⊆ C}.ncard = 1 := by
  obtain ⟨C₀, hC₀, huniq⟩ := existsUnique_topCell_containing_of_subset_isFacet hQ h𝒴 hF hD hDdim hDF
  have hset : {C : Set E | C ∈ 𝒴 ∧ affineDim C = affineDim Q ∧ D ⊆ C} = {C₀} := by
    ext C
    exact ⟨fun hC ↦ mem_singleton_iff.mpr (huniq C hC), fun hC ↦ (mem_singleton_iff.mp hC) ▸ hC₀⟩
  rw [hset, Set.ncard_singleton]

/-- `Finset.card` version of `ncard_topCells_containing_eq_one_of_subset_isFacet`. -/
theorem card_topCells_containing_eq_one_of_subset_isFacet {Q F D : Set E} (hQ : IsPolytope Q)
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (hF : IsFacet Q F)
    (hD : D ∈ 𝒴) (hDdim : affineDim D + 1 = affineDim Q) (hDF : D ⊆ F)
    [DecidablePred fun C : Set E ↦ D ⊆ C] :
    ((𝒴.filter fun C ↦ affineDim C = affineDim Q).filter fun C ↦ D ⊆ C).card = 1 := by
  have hcoe : ((((𝒴.filter fun C ↦ affineDim C = affineDim Q).filter
      fun C ↦ D ⊆ C : Finset (Set E)) : Set (Set E))) =
      {C : Set E | C ∈ 𝒴 ∧ affineDim C = affineDim Q ∧ D ⊆ C} := by
    ext C
    simp [and_assoc]
  rw [← Set.ncard_coe_finset, hcoe]
  exact ncard_topCells_containing_eq_one_of_subset_isFacet hQ h𝒴 hF hD hDdim hDF

end RidgeParity

/-! ### 4. Boundary restriction and mod-2 boundary cancellation -/

section Mod2Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- For a facet `F` of `Q`, the top-dimensional cells of `subdivisionRestrict 𝒴 F` are precisely
the `(affineDim Q - 1)`-cells of `𝒴` contained in `F`. -/
theorem topCells_subdivisionRestrict_eq_filter_subset {Q F : Set E}
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (hF : IsFacet Q F)
    [DecidablePred fun D : Set E ↦ D ⊆ F] :
    (subdivisionRestrict 𝒴 F).filter (fun D ↦ affineDim D = affineDim F) =
      (𝒴.filter fun D ↦ affineDim D + 1 = affineDim Q).filter fun D ↦ D ⊆ F := by
  have hFdim : affineDim F + 1 = affineDim Q := by
    have h := hF.finrank_vectorSpan
    rw [← affineDim_def, ← affineDim_def] at h
    exact h
  rw [h𝒴.subdivisionRestrict_eq_filter hF.isFace]
  ext D
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨hD, hDF⟩, hdim⟩ ↦ ⟨⟨hD, by omega⟩, hDF⟩,
    fun ⟨⟨hD, hdim⟩, hDF⟩ ↦ ⟨⟨hD, hDF⟩, by omega⟩⟩

/-- **Boundary cancellation for polyhedral subdivisions** in any additive commutative monoid of
characteristic `2`: summing `f D` over all facets `D` of all top-dimensional cells `C` of `𝒴`
equals summing `f D` over all top-dimensional cells `D` of `subdivisionRestrict 𝒴 F` across all
facets `F` of `Q`. -/
theorem sum_subdivision_facets_of_add_self_eq_zero {M : Type*} [AddCommMonoid M]
    (h2 : ∀ m : M, m + m = 0) {Q : Set E} (hQ : IsPolytope Q)
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (f : Set E → M) :
    ∑ C ∈ 𝒴.filter (fun C ↦ affineDim C = affineDim Q), ∑ D ∈ facetsFinset C, f D =
      ∑ F ∈ facetsFinset Q,
        ∑ D ∈ (subdivisionRestrict 𝒴 F).filter (fun D ↦ affineDim D = affineDim F), f D := by
  classical
  rcases Nat.eq_zero_or_pos (affineDim Q) with hQ0 | hQpos
  · have hLHS : ∑ C ∈ 𝒴.filter (fun C ↦ affineDim C = affineDim Q),
        ∑ D ∈ facetsFinset C, f D = 0 := by
      refine Finset.sum_eq_zero fun C hC ↦ ?_
      have hC𝒴 := (Finset.mem_filter.mp hC).1
      have hCdim := (Finset.mem_filter.mp hC).2
      have hCpoly := h𝒴.isPolytope_of_mem hC𝒴
      have hbot : facetsFinset C = ∅ := Finset.eq_empty_of_forall_notMem fun D hD ↦ by
        have hDF := (mem_facetsFinset_iff hCpoly).mp hD
        have hdim := hDF.finrank_vectorSpan
        rw [← affineDim_def, ← affineDim_def] at hdim
        omega
      rw [hbot, Finset.sum_empty]
    have hRHS : ∑ F ∈ facetsFinset Q,
        ∑ D ∈ (subdivisionRestrict 𝒴 F).filter (fun D ↦ affineDim D = affineDim F), f D = 0 := by
      have hbot : facetsFinset Q = ∅ := Finset.eq_empty_of_forall_notMem fun F hF ↦ by
        have hFQ := (mem_facetsFinset_iff hQ).mp hF
        have hdim := hFQ.finrank_vectorSpan
        rw [← affineDim_def, ← affineDim_def] at hdim
        omega
      rw [hbot, Finset.sum_empty]
    rw [hLHS, hRHS]
  let topCells := 𝒴.filter (fun C ↦ affineDim C = affineDim Q)
  let ridges := 𝒴.filter (fun D ↦ affineDim D + 1 = affineDim Q)
  have hinner (C : Set E) (hC : C ∈ topCells) :
      (∑ D ∈ facetsFinset C, f D) = ∑ D ∈ ridges, if D ⊆ C then f D else 0 := by
    have hC𝒴 := (Finset.mem_filter.mp hC).1
    have hCdim := (Finset.mem_filter.mp hC).2
    have hCpoly := h𝒴.isPolytope_of_mem hC𝒴
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext D
    rw [Finset.mem_filter, mem_facetsFinset_iff hCpoly]
    constructor
    · intro hDC_fac
      have hD𝒴 : D ∈ 𝒴 := h𝒴.face_mem hC𝒴 hDC_fac.isFace hDC_fac.nonempty
      have hDdim : affineDim D + 1 = affineDim Q := by
        have h := hDC_fac.finrank_vectorSpan
        rw [← affineDim_def, ← affineDim_def] at h
        omega
      exact ⟨Finset.mem_filter.mpr ⟨hD𝒴, hDdim⟩, hDC_fac.isFace.subset⟩
    · rintro ⟨hDr, hDC⟩
      have hD𝒴 := (Finset.mem_filter.mp hDr).1
      have hDdim := (Finset.mem_filter.mp hDr).2
      rw [isFacet_iff]
      exact ⟨isFace_of_cell_subset h𝒴 hD𝒴 hC𝒴 hDC, h𝒴.nonempty_of_mem hD𝒴,
        fun heq ↦ by rw [heq] at hDdim; omega, by omega⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hLHS_split :
      (∑ D ∈ ridges, ∑ C ∈ topCells, if D ⊆ C then f D else 0) =
        ∑ D ∈ ridges.filter (fun D ↦ faceCarrier Q D ≠ Q), f D := by
    rw [← Finset.sum_filter_add_sum_filter_not ridges (fun D ↦ faceCarrier Q D = Q)]
    have hzero : (∑ D ∈ ridges.filter (fun D ↦ faceCarrier Q D = Q),
        ∑ C ∈ topCells, if D ⊆ C then f D else 0) = 0 := by
      refine Finset.sum_eq_zero fun D hD ↦ ?_
      have hD𝒴 := (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).1
      have hDdim := (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).2
      have hcar := (Finset.mem_filter.mp hD).2
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        card_topCells_containing_eq_two_of_faceCarrier_eq_self hQ h𝒴 hD𝒴 hDdim hcar,
        two_nsmul, h2]
    have hone : (∑ D ∈ ridges.filter (fun D ↦ faceCarrier Q D ≠ Q),
        ∑ C ∈ topCells, if D ⊆ C then f D else 0) =
        ∑ D ∈ ridges.filter (fun D ↦ faceCarrier Q D ≠ Q), f D := by
      refine Finset.sum_congr rfl fun D hD ↦ ?_
      have hD𝒴 := (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).1
      have hDdim := (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).2
      have hne := (Finset.mem_filter.mp hD).2
      have hfac := ((faceCarrier_eq_self_or_isFacet_of_codimOne hQ h𝒴 hD𝒴 hDdim).resolve_left hne).1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        card_topCells_containing_eq_one_of_subset_isFacet hQ h𝒴 hfac hD𝒴 hDdim
          (subset_faceCarrier Q D)]
      simp only [one_smul]
    rw [hzero, zero_add, hone]
  rw [hLHS_split]
  have hRHS_eq :
      (∑ F ∈ facetsFinset Q,
        ∑ D ∈ (subdivisionRestrict 𝒴 F).filter (fun D ↦ affineDim D = affineDim F), f D) =
      ∑ F ∈ facetsFinset Q,
        ∑ D ∈ (ridges.filter (fun D ↦ faceCarrier Q D ≠ Q)).filter
          (fun D ↦ faceCarrier Q D = F), f D := by
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    have hFfac := (mem_facetsFinset_iff hQ).mp hF
    rw [topCells_subdivisionRestrict_eq_filter_subset h𝒴 hFfac]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext D
    simp only [Finset.mem_filter, ridges]
    constructor
    · rintro ⟨⟨hD𝒴, hDdim⟩, hDF⟩
      have hne : faceCarrier Q D ≠ Q := fun hcar ↦ hFfac.ne <|
        Subset.antisymm hFfac.isFace.subset (hcar ▸ faceCarrier_minimal hFfac.isFace hDF)
      have hFeq := ((faceCarrier_eq_self_or_isFacet_of_codimOne hQ h𝒴 hD𝒴 hDdim).resolve_left hne).2
        F hFfac hDF
      exact ⟨⟨⟨hD𝒴, hDdim⟩, hne⟩, hFeq.symm⟩
    · rintro ⟨⟨⟨hD𝒴, hDdim⟩, _⟩, rfl⟩
      exact ⟨⟨hD𝒴, hDdim⟩, subset_faceCarrier Q D⟩
  rw [hRHS_eq]
  exact (Finset.sum_fiberwise_of_maps_to (g := faceCarrier Q) (f := f) fun D hD ↦ by
    have hD𝒴 := (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).1
    have hDdim := (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).2
    have hne := (Finset.mem_filter.mp hD).2
    rw [mem_facetsFinset_iff hQ]
    exact ((faceCarrier_eq_self_or_isFacet_of_codimOne hQ h𝒴 hD𝒴 hDdim).resolve_left hne).1).symm

/-- **Mod-2 subdivision boundary cancellation**: for any polyhedral subdivision `𝒴` of a convex
polytope `Q` and any `f : Set E → ZMod 2`, summing `f D` over all facets `D` of all
top-dimensional cells of `𝒴` equals summing `f D` over all top-dimensional cells `D` of
`subdivisionRestrict 𝒴 F` along all facets `F` of `Q`. -/
theorem zmodTwo_sum_subdivision_facets {Q : Set E} (hQ : IsPolytope Q)
    {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (f : Set E → ZMod 2) :
    ∑ C ∈ 𝒴.filter (fun C ↦ affineDim C = affineDim Q), ∑ D ∈ facetsFinset C, f D =
      ∑ F ∈ facetsFinset Q,
        ∑ D ∈ (subdivisionRestrict 𝒴 F).filter (fun D ↦ affineDim D = affineDim F), f D :=
  sum_subdivision_facets_of_add_self_eq_zero (fun m ↦ by fin_cases m <;> decide) hQ h𝒴 f

/-- **Mod-2 double-boundary vanishing for polyhedral subdivisions**: when `2 ≤ affineDim Q`,
summing `f G` over all codimension-one faces `G` of all top-dimensional cells of
`subdivisionRestrict 𝒴 F` across all facets `F` of `Q` vanishes in `ZMod 2`. -/
theorem zmodTwo_sum_boundary_subdivision_facets_eq_zero {Q : Set E} (hQ : IsPolytope Q)
    (hd : 2 ≤ affineDim Q) {𝒴 : Finset (Set E)} (h𝒴 : IsPolyhedralSubdivision Q 𝒴)
    (f : Set E → ZMod 2) :
    ∑ F ∈ facetsFinset Q,
      ∑ D ∈ (subdivisionRestrict 𝒴 F).filter (fun D ↦ affineDim D = affineDim F),
        ∑ G ∈ facetsFinset D, f G = 0 := by
  rw [← zmodTwo_sum_subdivision_facets hQ h𝒴 (fun D ↦ ∑ G ∈ facetsFinset D, f G)]
  refine Finset.sum_eq_zero fun C hC ↦ ?_
  have hC𝒴 := (Finset.mem_filter.mp hC).1
  have hCdim := (Finset.mem_filter.mp hC).2
  exact zmodTwo_sum_facet_facets_eq_zero (h𝒴.isPolytope_of_mem hC𝒴) (by omega) f

end Mod2Boundary

/-! ### 5. Concrete witnesses on `Fin 2 → ℝ` -/

section Witnesses

private def toContAffine' (f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ :=
  ⟨f, f.continuous_of_finiteDimensional⟩

private def unitSquare01 : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

private def diagPair : Fin 2 → ((Fin 2 → ℝ) →ᵃ[ℝ] ℝ) :=
  ![AffineMap.proj 0, AffineMap.proj 1]

private lemma isPolytope_unitSquare01 : IsPolytope unitSquare01 := by
  let g : Fin 4 → ((Fin 2 → ℝ) →ᴬ[ℝ] ℝ) :=
    ![toContAffine' (-AffineMap.proj 0),
      toContAffine' (AffineMap.proj 0 - AffineMap.const ℝ _ 1),
      toContAffine' (-AffineMap.proj 1),
      toContAffine' (AffineMap.proj 1 - AffineMap.const ℝ _ 1)]
  have hQeq : unitSquare01 = {x | ∀ i : Fin 4, g i x ≤ 0} := by
    ext x
    refine ⟨fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> simp [g, toContAffine'] <;> linarith,
      fun h ↦ by
        have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
        simp [g, toContAffine'] at h0 h1 h2 h3
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  refine (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    ⟨⟨0, by simp [unitSquare01]⟩, (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset
      (hQeq ▸ (TauCeti.isConvexPolyhedron_setOf_forall g).isClosed) fun x hx ↦ by
        obtain ⟨h0, h1, h2, h3⟩ := hx
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Real.norm_eq_abs, abs_le] <;>
          constructor <;> linarith,
      hQeq ▸ TauCeti.isConvexPolyhedron_setOf_forall g⟩).2

private lemma affineDim_eq_two_of_closedBall_subset' {S : Set (Fin 2 → ℝ)} {c : Fin 2 → ℝ}
    {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall c r ⊆ S) : affineDim S = 2 := by
  have hb : affineDim (Metric.closedBall c r) = 2 := by
    rw [affineDim_closedBall_eq_finrank c hr]; simp
  have := affineDim_mono hsub
  have hle : affineDim S ≤ 2 := by
    simpa [affineDim_def] using Submodule.finrank_le (vectorSpan ℝ S)
  omega

private lemma affineDim_unitSquare01 : affineDim unitSquare01 = 2 := by
  refine affineDim_eq_two_of_closedBall_subset' (c := fun _ ↦ (1 / 2 : ℝ)) (r := 1 / 2)
    (by norm_num) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by norm_num)] at hx
  have h0 := abs_le.mp (by simpa [Real.norm_eq_abs] using hx 0)
  have h1 := abs_le.mp (by simpa [Real.norm_eq_abs] using hx 1)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma affineDim_diag_tri (i : Fin 2) :
    affineDim (maxCell unitSquare01 diagPair i) = 2 := by
  have hball {c : Fin 2 → ℝ} {r : ℝ} (hr : 0 ≤ r) {x : Fin 2 → ℝ}
      (hx : x ∈ Metric.closedBall c r) : |x 0 - c 0| ≤ r ∧ |x 1 - c 1| ≤ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr] at hx
    exact ⟨by simpa [Real.norm_eq_abs] using hx 0, by simpa [Real.norm_eq_abs] using hx 1⟩
  fin_cases i
  · refine affineDim_eq_two_of_closedBall_subset' (c := ![3 / 4, 1 / 4]) (r := 1 / 8)
      (by norm_num) fun x hx ↦ ?_
    obtain ⟨h0, h1⟩ := hball (by norm_num) hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_le] at h0 h1
    rw [mem_maxCell_iff]
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
      fun j ↦ by fin_cases j <;> simp [diagPair]; linarith⟩
  · refine affineDim_eq_two_of_closedBall_subset' (c := ![1 / 4, 3 / 4]) (r := 1 / 8)
      (by norm_num) fun x hx ↦ ?_
    obtain ⟨h0, h1⟩ := hball (by norm_num) hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_le] at h0 h1
    rw [mem_maxCell_iff]
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
      fun j ↦ by fin_cases j <;> simp [diagPair]; linarith⟩

private lemma affineDim_segment_fin_two {a b : Fin 2 → ℝ} (hab : a ≠ b) :
    affineDim (segment ℝ a b) = 1 := by
  have hseg : segment ℝ a b = convexHull ℝ ({a, b} : Set (Fin 2 → ℝ)) := (convexHull_pair a b).symm
  have hvec : vectorSpan ℝ (segment ℝ a b) = Submodule.span ℝ {a - b} := by
    rw [hseg, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
      vectorSpan_pair, vsub_eq_sub]
  rw [affineDim_def, hvec, finrank_span_singleton (sub_ne_zero.mpr hab)]

/-- Positive witness on `Fin 2 → ℝ`: splitting `[0, 1]²` along `x₀ = x₁` via `maxSubdivision`
gives an internal ridge (the diagonal) with `faceCarrier = Q` lying in `2` triangles, and a
boundary ridge (the bottom edge) with `faceCarrier = bottomEdge` (a facet of `Q`) lying in `1`
triangle. -/
theorem exists_subdivision_internal_and_boundary_ridge_fin_two :
    ∃ (Q : Set (Fin 2 → ℝ)) (𝒴 : Finset (Set (Fin 2 → ℝ)))
      (D_int D_bdry F : Set (Fin 2 → ℝ)),
      IsPolytope Q ∧ affineDim Q = 2 ∧ IsPolyhedralSubdivision Q 𝒴 ∧
      D_int ∈ 𝒴 ∧ affineDim D_int + 1 = affineDim Q ∧ faceCarrier Q D_int = Q ∧
        {C : Set (Fin 2 → ℝ) | C ∈ 𝒴 ∧ affineDim C = affineDim Q ∧ D_int ⊆ C}.ncard = 2 ∧
      D_bdry ∈ 𝒴 ∧ affineDim D_bdry + 1 = affineDim Q ∧ IsFacet Q F ∧ D_bdry ⊆ F ∧
        faceCarrier Q D_bdry = F ∧
        {C : Set (Fin 2 → ℝ) | C ∈ 𝒴 ∧ affineDim C = affineDim Q ∧ D_bdry ⊆ C}.ncard = 1 := by
  classical
  let Q := unitSquare01
  let 𝒴 := maxSubdivision Q diagPair
  let T₀ := maxCell Q diagPair 0
  let T₁ := maxCell Q diagPair 1
  let D_int := T₀ ∩ T₁
  let D_bdry : Set (Fin 2 → ℝ) := {x ∈ Q | x 1 = 0}
  have hQ := isPolytope_unitSquare01
  have hQdim := affineDim_unitSquare01
  have h𝒴 := isPolyhedralSubdivision_maxSubdivision hQ diagPair
  have hT₀_mem : T₀ ∈ 𝒴 := (mem_maxSubdivision_iff hQ diagPair).mpr
    ⟨0, by rw [affineDim_diag_tri 0, hQdim], isFace_self _,
      ⟨![1, 0], mem_maxCell_iff.mpr ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
        fun j ↦ by fin_cases j <;> simp [diagPair]⟩⟩⟩
  have hT₁_mem : T₁ ∈ 𝒴 := (mem_maxSubdivision_iff hQ diagPair).mpr
    ⟨1, by rw [affineDim_diag_tri 1, hQdim], isFace_self _,
      ⟨![0, 1], mem_maxCell_iff.mpr ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
        fun j ↦ by fin_cases j <;> simp [diagPair]⟩⟩⟩
  have hT₀₁_ne : T₀ ≠ T₁ := fun heq ↦ by
    have h10 : (![1, 0] : Fin 2 → ℝ) ∈ T₀ := mem_maxCell_iff.mpr
      ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
        fun j ↦ by fin_cases j <;> simp [diagPair]⟩
    rw [heq] at h10
    have hle := (mem_maxCell_iff.mp h10).2 0
    simp [diagPair] at hle
    linarith
  have hD_int_eq : D_int = segment ℝ (0 : Fin 2 → ℝ) ![1, 1] := by
    ext x
    simp only [D_int, mem_inter_iff, segment_eq_image, mem_image]
    constructor
    · rintro ⟨⟨hxQ, hx0⟩, ⟨_, hx1⟩⟩
      have h01 : x 0 = x 1 := le_antisymm (by simpa [diagPair] using hx1 0)
        (by simpa [diagPair] using hx0 1)
      refine ⟨x 0, ⟨hxQ.1, hxQ.2.1⟩, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp [h01]
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hmemQ : (1 - t) • (0 : Fin 2 → ℝ) + t • ![1, 1] ∈ Q :=
        ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
      refine ⟨mem_maxCell_iff.mpr ⟨hmemQ, fun j ↦ ?_⟩,
        mem_maxCell_iff.mpr ⟨hmemQ, fun j ↦ ?_⟩⟩ <;> fin_cases j <;> simp [diagPair]
  have hD_int_ne : D_int.Nonempty := ⟨0, by rw [hD_int_eq]; exact left_mem_segment ℝ _ _⟩
  have hD_int_mem : D_int ∈ 𝒴 := h𝒴.inter_mem hT₀_mem hT₁_mem hD_int_ne
  have hD_int_dim : affineDim D_int + 1 = affineDim Q := by
    rw [hD_int_eq, affineDim_segment_fin_two (fun h ↦ by
      have := congrFun h 0; norm_num at this), hQdim]
  have hcar_int : faceCarrier Q D_int = Q :=
    h𝒴.faceCarrier_sharedFacet_eq_self hQ hT₀_mem hT₁_mem hT₀₁_ne
      (by rw [affineDim_diag_tri 0, hQdim]) (by rw [affineDim_diag_tri 1, hQdim])
      hD_int_ne hD_int_dim
  have hD_bdry_eq : D_bdry = segment ℝ (0 : Fin 2 → ℝ) ![1, 0] := by
    ext x
    simp only [D_bdry, mem_ofPred_eq, segment_eq_image, mem_image]
    constructor
    · rintro ⟨hxQ, hx1⟩
      refine ⟨x 0, ⟨hxQ.1, hxQ.2.1⟩, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp [hx1]
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨⟨by simp; linarith, by simp; linarith, by simp, by simp⟩, by simp⟩
  have hD_bdry_face_Q : IsFace Q D_bdry := by
    intro _
    refine ⟨-ContinuousLinearMap.proj 1, ?_⟩
    ext x
    simp only [D_bdry, mem_ofPred_eq, neg_apply, ContinuousLinearMap.proj_apply]
    constructor
    · rintro ⟨hxQ, hx1⟩
      exact ⟨hxQ, fun y hyQ ↦ by linarith [hyQ.2.2.1]⟩
    · rintro ⟨hxQ, hmax⟩
      have h0 : x 1 ≤ 0 := by
        simpa only [Pi.zero_apply, neg_zero, neg_nonneg] using hmax 0 (by simp [Q, unitSquare01])
      exact ⟨hxQ, le_antisymm h0 hxQ.2.2.1⟩
  have hD_bdry_face_T₀ : IsFace T₀ D_bdry := by
    have hsub : D_bdry ⊆ T₀ := fun x ⟨hxQ, hx1⟩ ↦ mem_maxCell_iff.mpr
      ⟨hxQ, fun j ↦ by fin_cases j <;> simp [diagPair]; linarith [hxQ.1]⟩
    have hinter : IsExposed ℝ T₀ (D_bdry ∩ T₀) :=
      (isFace_iff.mp hD_bdry_face_Q).inter_of_subset fun _ hx ↦ (mem_maxCell_iff.mp hx).1
    rw [Set.inter_eq_left.mpr hsub] at hinter
    exact isFace_iff.mpr hinter
  have hD_bdry_ne : D_bdry.Nonempty := ⟨0, by simp [D_bdry, Q, unitSquare01]⟩
  have hD_bdry_mem : D_bdry ∈ 𝒴 := h𝒴.face_mem hT₀_mem hD_bdry_face_T₀ hD_bdry_ne
  have hD_bdry_dim : affineDim D_bdry + 1 = affineDim Q := by
    rw [hD_bdry_eq, affineDim_segment_fin_two (fun h ↦ by
      have := congrFun h 0; norm_num at this), hQdim]
  have hD_bdry_fac : IsFacet Q D_bdry := by
    rw [isFacet_iff]
    exact ⟨hD_bdry_face_Q, hD_bdry_ne, fun heq ↦ by rw [heq] at hD_bdry_dim; omega, hD_bdry_dim⟩
  have hcar_bdry : faceCarrier Q D_bdry = D_bdry :=
    Subset.antisymm (faceCarrier_minimal hD_bdry_face_Q Subset.rfl) (subset_faceCarrier Q D_bdry)
  exact ⟨Q, 𝒴, D_int, D_bdry, D_bdry, hQ, hQdim, h𝒴,
    hD_int_mem, hD_int_dim, hcar_int,
    ncard_topCells_containing_eq_two_of_faceCarrier_eq_self hQ h𝒴 hD_int_mem hD_int_dim hcar_int,
    hD_bdry_mem, hD_bdry_dim, hD_bdry_fac, Subset.rfl, hcar_bdry,
    ncard_topCells_containing_eq_one_of_subset_isFacet hQ h𝒴 hD_bdry_fac hD_bdry_mem hD_bdry_dim
      Subset.rfl⟩

/-- Concrete mod-2 boundary cancellation witness on `Fin 2 → ℝ`: for the diagonal split of
`[0, 1]²`, summing the indicator of the bottom edge over all facets of top triangles equals `1` in
`ZMod 2`, matching the restriction sum along facets of `[0, 1]²`. -/
theorem exists_zmodTwo_subdivision_facets_witness_fin_two :
    ∃ (Q : Set (Fin 2 → ℝ)) (𝒴 : Finset (Set (Fin 2 → ℝ)))
      (f : Set (Fin 2 → ℝ) → ZMod 2),
      IsPolytope Q ∧ IsPolyhedralSubdivision Q 𝒴 ∧
      (∑ C ∈ 𝒴.filter (fun C ↦ affineDim C = affineDim Q), ∑ D ∈ facetsFinset C, f D) = 1 ∧
      (∑ F ∈ facetsFinset Q,
        ∑ D ∈ (subdivisionRestrict 𝒴 F).filter (fun D ↦ affineDim D = affineDim F), f D) = 1 := by
  classical
  obtain ⟨Q, 𝒴, _, D_bdry, F, hQ, _, h𝒴, _, _, _, _, hD_mem, hD_dim, hF_fac, hDF, _, _⟩ :=
    exists_subdivision_internal_and_boundary_ridge_fin_two
  let f : Set (Fin 2 → ℝ) → ZMod 2 := fun D ↦ if D = D_bdry then 1 else 0
  have hcancel := zmodTwo_sum_subdivision_facets hQ h𝒴 f
  have hRHS : (∑ F' ∈ facetsFinset Q,
      ∑ D ∈ (subdivisionRestrict 𝒴 F').filter (fun D ↦ affineDim D = affineDim F'), f D) = 1 := by
    have huniq_F : ∀ F' ∈ facetsFinset Q,
        (∑ D ∈ (subdivisionRestrict 𝒴 F').filter (fun D ↦ affineDim D = affineDim F'), f D) =
          if F' = F then 1 else 0 := fun F' hF' ↦ by
      have hF'_fac := (mem_facetsFinset_iff hQ).mp hF'
      rw [topCells_subdivisionRestrict_eq_filter_subset h𝒴 hF'_fac]
      by_cases hFF' : F' = F
      · subst hFF'
        have hD_in : D_bdry ∈ (𝒴.filter fun D ↦ affineDim D + 1 = affineDim Q).filter
            (fun D ↦ D ⊆ F') := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hD_mem, hD_dim⟩, hDF⟩
        rw [Finset.sum_eq_single D_bdry (fun D _ hne ↦ by simp [f, hne])
            (fun hnot ↦ False.elim (hnot hD_in))]
        simp [f]
      · simp only [hFF', ↓reduceIte]
        refine Finset.sum_eq_zero fun D hD ↦ ?_
        by_cases hDD : D = D_bdry
        · subst hDD
          have hsub := (Finset.mem_filter.mp hD).2
          have hFeq : F' = F := by
            have := ((faceCarrier_eq_self_or_isFacet_of_codimOne hQ h𝒴 hD_mem hD_dim).resolve_left
              (fun hcar ↦ hF'_fac.ne <| Subset.antisymm hF'_fac.isFace.subset
                (hcar ▸ faceCarrier_minimal hF'_fac.isFace hsub))).2
            exact (this F' hF'_fac hsub).trans (this F hF_fac hDF).symm
          exact False.elim (hFF' hFeq)
        · simp [f, hDD]
    rw [Finset.sum_congr rfl huniq_F,
      Finset.sum_eq_single F (fun F' _ hne ↦ by simp [hne])
        (fun hnot ↦ False.elim (hnot ((mem_facetsFinset_iff hQ).mpr hF_fac)))]
    simp
  exact ⟨Q, 𝒴, f, hQ, h𝒴, hcancel.trans hRHS, hRHS⟩

end Witnesses

end Convex
