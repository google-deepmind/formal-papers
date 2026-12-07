/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Parallelohedron.BeltGeometry

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Belt Cardinality Bound and McMullen Necessity for Parallelohedra

This module proves the belt-cardinality bound of McMullen's necessity theorem (McMullen 1980,
Theorem 3) and assembles the full necessity direction of the Venkov--McMullen characterization:
every convex compact body `P` with nonempty interior that tiles a finite-dimensional real inner
product space by a countable family of translates satisfies `Convex.IsParallelohedron P`
(`IsTranslationalTilingData.isParallelohedron`).

## Proof overview

Fix a subfacet `G` of the centrally symmetric polytope `P` (whose facets are centrally symmetric by
`FacetSymmetry.lean`). Let `L = vectorSpan ℝ G`, `W = Lᗮ` (`dim W = 2`), `π = subfacetProj G`,
and `Q = π '' P`.

1. Using `BeltGeometry.lean`, the belt subfacets `ℬ = {G' | BeltSubfacet P G G'}` biject with the
   `2m` vertices of `Q` (`m ≥ 2`), have equal positive `(d - 2)`-dimensional Haar volume `volG`
   in `L`, and their inward dihedral angles sum to `(2m - 2)π`.
2. On every coset `y + L` (`y ∈ W`), intersections with faces `K ∉ ℬ ∪ belt P G ∪ {P}` lie in a
   countable union of proper affine subspaces of `L`, hence form a Haar-null set `N y`.
3. At every point `x = y + z` (`z ∉ N y`), the open inward sectors of incident tiles are pairwise
   disjoint and their closures cover `W`, giving `Θ(x) + ℓ(x) * π = 2π` with each subfacet angle
   in `(0, π)`, hence `Θ(x) ≤ (2π / 3) * k(x)`.
4. Integrating `Θ_R ≤ (2π / 3) * k_{R + 2D}` over `L` on the finitely many active cosets `y ∈ Y`,
   cancelling `volG > 0` and `π > 0`, and letting `R → ∞` via `tendsto_tileBall_ncard_div` yields
   `2m - 2 ≤ (4 / 3) m`, hence `m ≤ 3` and `(belt P G).ncard ∈ {4, 6}`.

## Main declarations

- `PaperLib.Geometry.Convex.Parallelohedron.IsTranslationalTilingData.belt_ncard_eq_four_or_six`
- `PaperLib.Geometry.Convex.Parallelohedron.IsTranslationalTilingData.isParallelohedron`

## References

- P. McMullen, *Convex bodies which tile space by translation*, Mathematika **27** (1980),
  113--121, Theorem 3.
- B. A. Venkov, *On a class of Euclidean polyhedra*, Vestnik Leningrad. Univ. Ser. Mat. Fiz. Him.
  **9** (1954), 11--31.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.Geometry.Convex.Parallelohedron

open _root_.Convex

section BeltBoundMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum' t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Belt cardinality bound for convex translational tiles** (McMullen 1980, Theorem 3): for every
subfacet `G` of a convex compact body with nonempty interior that tiles a finite-dimensional real
inner product space by a countable family of translates, the belt `belt P G` has cardinality
`4` or `6`. -/
theorem IsTranslationalTilingData.belt_ncard_eq_four_or_six
    {P T G : Set E} (h : IsTranslationalTilingData P T) (hG : IsSubfacet P G) :
    (belt P G).ncard = 4 ∨ (belt P G).ncard = 6 := by
  classical
  have hP : IsPolytope P := h.isPolytope
  have hPint : (interior P).Nonempty := h.nonempty_interior
  have hPsym : PaperLib.Convex.IsCentrallySymmetric P := h.isCentrallySymmetric
  have hFacSym : ∀ F : Set E, IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F :=
    fun F hF ↦ h.facet_isCentrallySymmetric hF
  let L : Submodule ℝ E := vectorSpan ℝ G
  let W : Submodule ℝ E := Lᗮ
  let π : E →L[ℝ] W := subfacetProj G
  let Q : Set W := π '' P
  have hW : Module.finrank ℝ W = 2 := hG.finrank_orthogonal_vectorSpan hPint
  obtain ⟨hQ, hQint⟩ := isPolytope_image_subfacetProj G hP hPint
  let ℬ : Set (Set E) := {G' : Set E | BeltSubfacet P G G'}
  obtain ⟨hℬ_fin, ⟨m, hm2, hbelt_card, hℬ_card⟩, huniq_v, hall_K⟩ :=
    beltSubfacet_vertex_structure hP hPint hPsym hFacSym hG
  have hbelt_eq : belt P G = {F : Set E | IsFacet P F ∧ L ≤ vectorSpan ℝ F} :=
    belt_eq_setOf_isFacet_vectorSpan_le hP hPint hFacSym hG
  -- Set up circle angle measure on `W` and Haar measure on `L`.
  let _ : MeasurableSpace W := borel W
  have _ : BorelSpace W := ⟨rfl⟩
  let σ : Measure W := circleAngleMeasure hW
  have _ : IsFiniteMeasure σ := isFiniteMeasure_circleAngleMeasure hW
  let _ : MeasurableSpace L := borel L
  have _ : BorelSpace L := ⟨rfl⟩
  let μL : Measure L := (stdOrthonormalBasis ℝ L).toBasis.addHaar
  -- Extract canonical vertex, adjacent facets, unit normals, and dihedral angles for each `G' ∈ ℬ`.
  let subData := fun G' : {K : Set E // K ∈ ℬ} ↦
    subfacet_proj_data hP hPint hG (G'.2.isSubfacet hP hG) G'.2.vectorSpan_eq
  let vOf : {K : Set E // K ∈ ℬ} → W := fun G' ↦ (subData G').choose
  let F₁Of : {K : Set E // K ∈ ℬ} → Set E := fun G' ↦ (subData G').choose_spec.choose
  let F₂Of : {K : Set E // K ∈ ℬ} → Set E := fun G' ↦ (subData G').choose_spec.choose_spec.choose
  let w₁Of : {K : Set E // K ∈ ℬ} → W :=
    fun G' ↦ (subData G').choose_spec.choose_spec.choose_spec.choose
  let w₂Of : {K : Set E // K ∈ ℬ} → W :=
    fun G' ↦ (subData G').choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hsubSpec : ∀ G' : {K : Set E // K ∈ ℬ},
      vOf G' ∈ Q.extremePoints ℝ ∧ π '' G'.1 = {vOf G'} ∧ G'.1 = P ∩ π ⁻¹' {vOf G'} ∧
      IsFacet P (F₁Of G') ∧ IsFacet P (F₂Of G') ∧ F₁Of G' ≠ F₂Of G' ∧
      G'.1 = F₁Of G' ∩ F₂Of G' ∧
      (∀ F : Set E, IsFacet P F → G'.1 ⊆ F → F = F₁Of G' ∨ F = F₂Of G') ∧
      ‖w₁Of G'‖ = 1 ∧ ((w₁Of G' : W) : E) ∈ normalCone P (F₁Of G') ∧
      ‖w₂Of G'‖ = 1 ∧ ((w₂Of G' : W) : E) ∈ normalCone P (F₂Of G') ∧
      LinearIndependent ℝ ![w₁Of G', w₂Of G'] ∧
      normalCone Q {vOf G'} =
        {w : W | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • w₁Of G' + b • w₂Of G'} :=
    fun G' ↦ (subData G').choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let Usub : {K : Set E // K ∈ ℬ} → Set W :=
    fun G' ↦ {ω : W | ⟪ω, w₁Of G'⟫ < 0 ∧ ⟪ω, w₂Of G'⟫ < 0}
  let Csub : {K : Set E // K ∈ ℬ} → Set W :=
    fun G' ↦ {ω : W | ⟪ω, w₁Of G'⟫ ≤ 0 ∧ ⟪ω, w₂Of G'⟫ ≤ 0}
  have hdual : ∀ G' : {K : Set E // K ∈ ℬ},
      ∃ δ ∈ Set.Ioo (0 : ℝ) Real.pi,
        σ (normalCone Q {vOf G'}) = ENNReal.ofReal δ ∧
        σ (Usub G') = ENNReal.ofReal (Real.pi - δ) ∧
        σ (Csub G') = ENNReal.ofReal (Real.pi - δ) := fun G' ↦ by
    have hs := hsubSpec G'
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2]
    exact circleAngleMeasure_dual_cone hW hs.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1
      hs.2.2.2.2.2.2.2.2.2.2.2.2.1
  let θ : {K : Set E // K ∈ ℬ} → ℝ := fun G' ↦ (σ (Usub G')).toReal
  have hθ_props : ∀ G' : {K : Set E // K ∈ ℬ},
      0 < θ G' ∧ θ G' < Real.pi ∧
      σ (Usub G') = ENNReal.ofReal (θ G') ∧
      σ (Csub G') = ENNReal.ofReal (θ G') ∧
      (σ (normalCone Q {vOf G'})).toReal = Real.pi - θ G' := fun G' ↦ by
    obtain ⟨δ, hδ, hN, hU, hC⟩ := hdual G'
    have hθ_eq : θ G' = Real.pi - δ := by
      dsimp [θ]; rw [hU, ENNReal.toReal_ofReal (by linarith [hδ.2])]
    refine ⟨by linarith [hδ.2], by linarith [hδ.1], by rw [hθ_eq, hU], by rw [hθ_eq, hC], ?_⟩
    rw [hN, ENNReal.toReal_ofReal hδ.1.le, hθ_eq]; ring
  -- Compute the sum of all belt subfacet angles: `∑ G' ∈ ℬ, θ G' = (2m - 2) π`.
  let _ : Fintype {K : Set E // K ∈ ℬ} := hℬ_fin.fintype
  have hcard_ℬ : Fintype.card {K : Set E // K ∈ ℬ} = 2 * m := by
    rw [← hℬ_card, Set.ncard_eq_toFinset_card _ hℬ_fin, Set.Finite.card_toFinset]
  have hvOf_inj : Function.Injective vOf := fun G₁ G₂ hEq ↦ Subtype.ext <| by
    have h1 := (hsubSpec G₁).2.2.1
    have h2 := (hsubSpec G₂).2.2.1
    rw [h1, h2, hEq]
  have hsum_nc : ∑ G' : {K : Set E // K ∈ ℬ}, (σ (normalCone Q {vOf G'})).toReal = 2 * Real.pi := by
    have hcov : (⋃ G' ∈ (Finset.univ : Finset {K : Set E // K ∈ ℬ}),
        normalCone Q {vOf G'}) = Set.univ := by
      rw [← normalCone_extremePoints_cover hQ (hQint.mono interior_subset)]
      ext w
      simp only [Set.mem_iUnion, Finset.mem_univ, true_and, exists_prop]
      constructor
      · rintro ⟨G', hw⟩; exact ⟨vOf G', (hsubSpec G').1, hw⟩
      · rintro ⟨v, hv, hw⟩
        obtain ⟨K, ⟨hKb, hKimg⟩, -⟩ := huniq_v v hv
        have hv_eq : vOf ⟨K, hKb⟩ = v :=
          singleton_eq_singleton_iff.mp ((hsubSpec ⟨K, hKb⟩).2.1.symm.trans hKimg)
        exact ⟨⟨K, hKb⟩, hv_eq.symm ▸ hw⟩
    have hmeas_sum : σ (⋃ G' ∈ (Finset.univ : Finset {K : Set E // K ∈ ℬ}),
        normalCone Q {vOf G'}) =
        ∑ G' ∈ (Finset.univ : Finset {K : Set E // K ∈ ℬ}), σ (normalCone Q {vOf G'}) :=
      measure_biUnion_finset_of_pairwise_null σ Finset.univ (fun G' ↦ normalCone Q {vOf G'})
        (fun G' _ ↦ (isClosed_normalCone Q {vOf G'}).measurableSet)
        (fun G₁ _ G₂ _ hne ↦ by
          have hvne : vOf G₁ - vOf G₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (hvOf_inj h)
          exact measure_mono_null
            (normalCone_inter_subset_orth ((hsubSpec G₁).1.1) ((hsubSpec G₂).1.1))
            (circleAngleMeasure_orth_eq_zero hW hvne))
    rw [hcov, circleAngleMeasure_univ hW] at hmeas_sum
    have htoReal := congrArg ENNReal.toReal hmeas_sum
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sum (fun G' _ ↦ measure_ne_top σ _)]
      at htoReal
    exact htoReal.symm
  have hsum_θ : ∑ G' : {K : Set E // K ∈ ℬ}, θ G' = (2 * (m : ℝ) - 2) * Real.pi := by
    have h1 : ∑ G' : {K : Set E // K ∈ ℬ}, (σ (normalCone Q {vOf G'})).toReal =
        ∑ G' : {K : Set E // K ∈ ℬ}, (Real.pi - θ G') :=
      Finset.sum_congr rfl fun G' _ ↦ (hθ_props G').2.2.2.2
    rw [hsum_nc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_ℬ, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat] at h1
    linarith
  -- Extract canonical outward unit normals in `W` for every facet in `belt P G`.
  have hfac_normal : ∀ F ∈ belt P G, ∃ w : W, ‖w‖ = 1 ∧ (w : E) ∈ normalCone P F := by
    intro F hF
    have hF_fac : IsFacet P F := hF.1
    have hFle : L ≤ vectorSpan ℝ F := (hbelt_eq ▸ hF).2
    obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF_fac
    exact ⟨⟨u, (Submodule.orthogonal_le hFle) (normalCone_subset_orthogonal_vectorSpan P F hu_mem)⟩,
      hu_norm, hu_mem⟩
  -- Extract uniform `L`-volume `volG > 0` for all `G' ∈ ℬ`.
  obtain ⟨volG, hvolG_pos, hslice_vol⟩ := slice_intrinsicInterior_properties hP hPint hG μL
  -- Define bad faces of `P`: nonempty proper faces outside `ℬ ∪ belt P G`.
  let BadFaces : Set (Set E) :=
    {K : Set E | IsFace P K ∧ K.Nonempty ∧ K ≠ P ∧ K ∉ ℬ ∧ K ∉ belt P G}
  have hBad_fin : BadFaces.Finite := hP.finite_faces.subset fun _ hK ↦ hK.1
  have hBad_not_le : ∀ K ∈ BadFaces, ¬ (L ≤ vectorSpan ℝ K) := by
    rintro K ⟨hK_face, hK_ne, hKneP, hKnℬ, hKnBelt⟩ hle
    have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
      rw [vectorSpan_eq_top_of_nonempty_interior_aux hPint, finrank_top]
    have hdimL : Module.finrank ℝ L = Module.finrank ℝ E - 2 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal L
      have h2 : Module.finrank ℝ Lᗮ = 2 := hW
      omega
    have hdimK_ge : Module.finrank ℝ L ≤ Module.finrank ℝ (vectorSpan ℝ K) :=
      Submodule.finrank_mono hle
    have hdimK_lt : Module.finrank ℝ (vectorSpan ℝ K) < Module.finrank ℝ E := by
      obtain ⟨u, hu⟩ := (isFace_iff_exists_supportFaceSet hK_ne).mp hK_face
      have hu_ne : u ≠ 0 := fun h0 ↦ hKneP (by rw [hu, h0, supportFaceSet_zero])
      have hu_orth : u ∈ (vectorSpan ℝ K)ᗮ :=
        normalCone_subset_orthogonal_vectorSpan P K (hu ▸ Subset.rfl)
      have hpos : 0 < Module.finrank ℝ (vectorSpan ℝ K)ᗮ :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨u, hu_orth⟩, fun h0 ↦ hu_ne (congrArg Subtype.val h0)⟩
      have hsum := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ K)
      omega
    have hE2 : 2 ≤ Module.finrank ℝ E := by
      have h1 := Submodule.finrank_add_finrank_orthogonal L
      have h2 : Module.finrank ℝ Lᗮ = 2 := hW
      omega
    have hcases : Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ E - 1 ∨
        Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ E - 2 := by omega
    rcases hcases with h1 | h2
    · have hK_fac : IsFacet P K := by
        rw [isFacet_iff_finrank_vectorSpan, hdimP]; exact ⟨hK_face, hK_ne, by omega⟩
      exact hKnBelt (hbelt_eq.symm ▸ ⟨hK_fac, hle⟩)
    · have hK_sf : IsSubfacet P K := by
        rw [isSubfacet_iff, affineDim_def, affineDim_def, hdimP]
        exact ⟨hK_face, hK_ne, by omega⟩
      have hspan_eq : vectorSpan ℝ K = L :=
        (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
      exact hKnℬ (hall_K K hK_sf hspan_eq)
  -- For every `y : W`, the bad slice `N y ⊆ L` has `μL`-measure `0`.
  let N : W → Set L := fun y ↦
    ⋃ s ∈ T, ⋃ K ∈ BadFaces, {z : L | (y : E) + (z : E) ∈ s +ᵥ K}
  have hN_null : ∀ y : W, μL (N y) = 0 := fun y ↦ by
    refine (measure_biUnion_null_iff h.countable).mpr fun s _ ↦
      (measure_biUnion_null_iff hBad_fin.countable).mpr fun K hK ↦ ?_
    set S : Set L := {z : L | (y : E) + (z : E) ∈ s +ᵥ K}
    by_cases hemp : S = ∅
    · rw [hemp, measure_empty]
    obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    let M : Submodule ℝ L := (vectorSpan ℝ K).comap L.subtype
    have hM_ne_top : M ≠ ⊤ := fun htop ↦ hBad_not_le K hK fun x hxL ↦ by
      have hxM : (⟨x, hxL⟩ : L) ∈ M := htop ▸ Submodule.mem_top
      exact hxM
    have hS_sub : S ⊆ z₀ +ᵥ (M : Set L) := fun z hz ↦ by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      change (((-z₀ + z : L) : E)) ∈ vectorSpan ℝ K
      obtain ⟨p, hpK, hzp⟩ := hz
      obtain ⟨p₀, hp₀K, hz₀p₀⟩ := hz₀
      have hdiff : ((-z₀ + z : L) : E) = p - p₀ := by
        rw [Submodule.coe_add, Submodule.coe_neg]
        have h1 : (y : E) + (z : E) = s + p := hzp.symm
        have h2 : (y : E) + (z₀ : E) = s + p₀ := hz₀p₀.symm
        exact eq_of_sub_eq_zero (by
          have hsub : ((y : E) + (z : E)) - ((y : E) + (z₀ : E)) = (s + p) - (s + p₀) := by
            rw [h1, h2]
          have h3 : (z : E) - (z₀ : E) = p - p₀ := by
            convert hsub using 1 <;> abel
          rw [← h3]; abel)
      rw [hdiff]; exact vsub_mem_vectorSpan ℝ hpK hp₀K
    refine measure_mono_null hS_sub ?_
    rw [measure_vadd]
    exact Measure.addHaar_submodule μL M hM_ne_top
  -- Bound `P ⊆ closedBall 0 D` for radius shift `2 * D`.
  obtain ⟨D, hD_pos, hD⟩ := h.isCompact.isBounded.exists_pos_norm_le
  have hPD : P ⊆ Metric.closedBall (0 : E) D := fun p hp ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hD p hp
  -- Establish the key radius inequality for every `R > D`.
  have hmain_R : ∀ R : ℝ, D < R →
      (2 * (m : ℝ) - 2) ≤ (4 / 3 : ℝ) * (m : ℝ) *
        (((tileBall T (R + 2 * D)).ncard : ℝ) / ((tileBall T R).ncard : ℝ)) := by
    intro R hDR
    let SR : Finset E := (h.tileBall_finite R).toFinset
    let SR' : Finset E := (h.tileBall_finite (R + 2 * D)).toFinset
    have hSR_sub : SR ⊆ SR' := fun t ht ↦ by
      rw [Set.Finite.mem_toFinset] at ht ⊢
      exact tileBall_mono (by linarith) ht
    have hSR_card : SR.card = (tileBall T R).ncard :=
      (Set.ncard_eq_toFinset_card _ (h.tileBall_finite R)).symm
    have hSR'_card : SR'.card = (tileBall T (R + 2 * D)).ncard :=
      (Set.ncard_eq_toFinset_card _ (h.tileBall_finite (R + 2 * D))).symm
    let ΘR : W → L → ℝ := fun y z ↦
      ∑ t ∈ SR, ∑ G' : {K : Set E // K ∈ ℬ},
        Set.indicator {z : L | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'.1}
          (fun _ ↦ θ G') z
    let kR' : W → L → ℝ := fun y z ↦
      ∑ s ∈ SR', ∑ G' : {K : Set E // K ∈ ℬ},
        Set.indicator {z : L | (y : E) + (z : E) ∈ s +ᵥ intrinsicInterior ℝ G'.1}
          (fun _ ↦ (1 : ℝ)) z
    -- Pointwise inequality `ΘR y z ≤ (2π / 3) * kR' y z` for every `z ∉ N y`.
    have hptwise : ∀ (y : W) (z : L), z ∉ N y → ΘR y z ≤ (2 * Real.pi / 3) * kR' y z := by
      intro y z hzN
      by_cases hΘ0 : ΘR y z ≤ 0
      · have hk_nn : 0 ≤ kR' y z :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
        exact hΘ0.trans (mul_nonneg (by positivity) hk_nn)
      push Not at hΘ0
      let x : E := (y : E) + (z : E)
      have hex_t₀ : ∃ t₀ ∈ SR, ∃ G₀' : {K : Set E // K ∈ ℬ},
          x ∈ t₀ +ᵥ intrinsicInterior ℝ G₀'.1 := by
        by_contra hnone; push Not at hnone
        have hzero : ΘR y z = 0 := by
          refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun G' _ ↦ ?_
          exact Set.indicator_of_notMem
            (show z ∉ {z : L | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'.1} from
              hnone t ht G') _
        linarith
      obtain ⟨t₀, ht₀SR, G₀', hxt₀⟩ := hex_t₀
      have ht₀T : t₀ ∈ T := ((Set.Finite.mem_toFinset _).mp ht₀SR).1
      have ht₀_norm : ‖t₀‖ ≤ R := ((Set.Finite.mem_toFinset _).mp ht₀SR).2
      have hxt₀P : x ∈ t₀ +ᵥ P :=
        vadd_set_mono (intrinsicInterior_subset.trans (G₀'.2.isSubfacet hP hG).isFace.subset) hxt₀
      -- Every tile `s ∈ T` containing `x` lies in `SR'`.
      let Sx_set : Set E := {s ∈ T | x ∈ s +ᵥ P}
      have hSx_sub : Sx_set ⊆ tileBall T (R + 2 * D) := by
        rintro s ⟨hsT, hxs⟩
        refine ⟨hsT, ?_⟩
        obtain ⟨p₁, hp₁P, hp₁⟩ := hxt₀P
        obtain ⟨p₂, hp₂P, hp₂⟩ := hxs
        have htp : s + p₂ = t₀ + p₁ := by
          have h1 : t₀ + p₁ = x := hp₁
          have h2 : s + p₂ = x := hp₂
          exact h2.trans h1.symm
        have hs_eq : s = t₀ + p₁ - p₂ := eq_sub_of_add_eq htp
        rw [hs_eq]
        calc ‖t₀ + p₁ - p₂‖ ≤ ‖t₀ + p₁‖ + ‖p₂‖ := norm_sub_le _ _
          _ ≤ (‖t₀‖ + ‖p₁‖) + ‖p₂‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ (R + D) + D := add_le_add (add_le_add ht₀_norm (hD p₁ hp₁P)) (hD p₂ hp₂P)
          _ = R + 2 * D := by ring
      have hSx_fin : Sx_set.Finite := (h.tileBall_finite (R + 2 * D)).subset hSx_sub
      let Sx : Finset E := hSx_fin.toFinset
      -- For every `s ∈ Sx`, `minimalFace P ((-s) +ᵥ x)` lies in `ℬ` or `belt P G`.
      let Kof : E → Set E := fun s ↦ minimalFace P ((-s) +ᵥ x)
      have hKof_case : ∀ s ∈ Sx, Kof s ∈ ℬ ∨ Kof s ∈ belt P G := by
        intro s hs
        have hs' : s ∈ T ∧ x ∈ s +ᵥ P := (Set.Finite.mem_toFinset _).mp hs
        have hpx : (-s) +ᵥ x ∈ P := Set.mem_vadd_set_iff_neg_vadd_mem.mp hs'.2
        have hK_face : IsFace P (Kof s) := isFace_minimalFace hP hpx
        have hK_ne : (Kof s).Nonempty := minimalFace_nonempty P ((-s) +ᵥ x)
        have hK_neP : Kof s ≠ P := fun heq ↦ by
          have hri : (-s) +ᵥ x ∈ intrinsicInterior ℝ (Kof s) :=
            mem_intrinsicInterior_minimalFace hP hpx
          rw [heq] at hri
          have haffP : affineSpan ℝ P = ⊤ :=
            hP.convex.interior_nonempty_iff_affineSpan_eq_top.mp hPint
          have hx_intP : (-s) +ᵥ x ∈ interior P := by
            rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hri
            rw [mem_interior_iff_mem_nhds]
            exact Filter.mem_of_superset hri.2 fun q hq ↦
              hq (haffP ▸ AffineSubspace.mem_top ℝ E q)
          have hx_ints : x ∈ interior (s +ᵥ P) := by
            rwa [interior_vadd_set, Set.mem_vadd_set_iff_neg_vadd_mem]
          by_cases hst : s = t₀
          · subst hst
            have hKeq : G₀'.1 = minimalFace P ((-s) +ᵥ x) :=
              (eq_minimalFace_iff_mem_intrinsicInterior hP (G₀'.2.isSubfacet hP hG).isFace hpx).mpr
                (Set.mem_vadd_set_iff_neg_vadd_mem.mp hxt₀)
            exact (G₀'.2.isSubfacet hP hG).ne (hKeq.trans heq)
          · have hcl : t₀ +ᵥ P = closure (interior (t₀ +ᵥ P)) := by
              have h1 : closure (interior P) = P :=
                hP.convex.closure_interior_eq_closure_of_nonempty_interior hPint |>.trans
                  hP.isCompact.isClosed.closure_eq
              have h2 : t₀ +ᵥ P = (Homeomorph.addLeft t₀) '' P := rfl
              have h3 : interior (t₀ +ᵥ P) = (Homeomorph.addLeft t₀) '' interior P := by
                rw [interior_vadd_set]; rfl
              rw [h3, ← (Homeomorph.addLeft t₀).image_closure, h1, h2]
            have hmem_cl : x ∈ closure (interior (t₀ +ᵥ P)) := hcl ▸ hxt₀P
            obtain ⟨q, hqs, hqt⟩ :=
              mem_closure_iff.mp hmem_cl (interior (s +ᵥ P)) isOpen_interior hx_ints
            exact Set.disjoint_left.mp (h.disjoint_interior s hs'.1 t₀ ht₀T hst) hqs hqt
        by_contra hneither; push Not at hneither
        have hbad : Kof s ∈ BadFaces := ⟨hK_face, hK_ne, hK_neP, hneither.1, hneither.2⟩
        have hz_in : z ∈ N y := Set.mem_iUnion₂.mpr ⟨s, hs'.1, Set.mem_iUnion₂.mpr ⟨Kof s, hbad,
          Set.mem_vadd_set_iff_neg_vadd_mem.mpr (mem_minimalFace P ((-s) +ᵥ x))⟩⟩
        exact hzN hz_in
      -- Define open and closed sectors `U_s, C_s ⊆ W` for every `s ∈ Sx`.
      let U_s : E → Set W := fun s ↦
        if hℬs : Kof s ∈ ℬ then Usub ⟨Kof s, hℬs⟩
        else if hFs : Kof s ∈ belt P G then
          {ω : W | ⟪ω, (hfac_normal (Kof s) hFs).choose⟫ < 0}
        else ∅
      let C_s : E → Set W := fun s ↦
        if hℬs : Kof s ∈ ℬ then Csub ⟨Kof s, hℬs⟩
        else if hFs : Kof s ∈ belt P G then
          {ω : W | ⟪ω, (hfac_normal (Kof s) hFs).choose⟫ ≤ 0}
        else ∅
      -- Inward step: `ω ∈ U_s s → ∃ r > 0, ∀ ε ∈ Ioo 0 r, x + ε • (ω : E) ∈ interior (s +ᵥ P)`.
      have hinward : ∀ s ∈ Sx, ∀ ω ∈ U_s s,
          ∃ r : ℝ, 0 < r ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) r, x + ε • (ω : E) ∈ interior (s +ᵥ P) := by
        intro s hs ω hω
        have hs' : s ∈ T ∧ x ∈ s +ᵥ P := (Set.Finite.mem_toFinset _).mp hs
        have hpx : (-s) +ᵥ x ∈ P := Set.mem_vadd_set_iff_neg_vadd_mem.mp hs'.2
        have hri : (-s) +ᵥ x ∈ intrinsicInterior ℝ (Kof s) :=
          mem_intrinsicInterior_minimalFace hP hpx
        by_cases hℬs : Kof s ∈ ℬ
        · simp only [U_s, hℬs, ↓reduceDIte] at hω
          let G' : {K : Set E // K ∈ ℬ} := ⟨Kof s, hℬs⟩
          have hsp := hsubSpec G'
          have hK_eq : Kof s = F₁Of G' ∩ F₂Of G' := hsp.2.2.2.2.2.2.1
          obtain ⟨r, hr, hstep⟩ := exists_pos_inward_mem_interior_subfacet hP hPint
            (hℬs.isSubfacet hP hG) hsp.2.2.2.1 hsp.2.2.2.2.1
            (hK_eq ▸ Set.inter_subset_left) (hK_eq ▸ Set.inter_subset_right)
            hsp.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2.2.1
            hsp.2.2.2.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2.2.2.2.1 hri
          refine ⟨r / (‖ω‖ + 1), div_pos hr (by positivity), fun ε ⟨hε0, hεr⟩ ↦ ?_⟩
          rw [interior_vadd_set, Set.mem_vadd_set_iff_neg_vadd_mem]
          have hnorm : ‖ε • (ω : E)‖ < r := by
            rw [norm_smul, Real.norm_of_nonneg hε0.le]
            change ε * ‖ω‖ < r
            rw [lt_div_iff₀ (by positivity)] at hεr
            nlinarith
          have h1 : ⟪ε • (ω : E), ((w₁Of G' : W) : E)⟫ < 0 := by
            rw [real_inner_smul_left]; exact mul_neg_of_pos_of_neg hε0 hω.1
          have h2 : ⟪ε • (ω : E), ((w₂Of G' : W) : E)⟫ < 0 := by
            rw [real_inner_smul_left]; exact mul_neg_of_pos_of_neg hε0 hω.2
          have hmem := hstep (ε • (ω : E)) hnorm h1 h2
          convert hmem using 1
          simp only [vadd_eq_add]; abel
        · have hFs : Kof s ∈ belt P G := (hKof_case s hs).resolve_left hℬs
          simp only [U_s, hℬs, hFs, ↓reduceDIte] at hω
          let w₀ : W := (hfac_normal (Kof s) hFs).choose
          have hw₀ := (hfac_normal (Kof s) hFs).choose_spec
          obtain ⟨r, hr, hstep⟩ :=
            exists_pos_inward_mem_interior_facet hP hPint hFs.1 hw₀.1 hw₀.2 hri
          refine ⟨r / (‖ω‖ + 1), div_pos hr (by positivity), fun ε ⟨hε0, hεr⟩ ↦ ?_⟩
          rw [interior_vadd_set, Set.mem_vadd_set_iff_neg_vadd_mem]
          have hnorm : ‖ε • (ω : E)‖ < r := by
            rw [norm_smul, Real.norm_of_nonneg hε0.le]
            change ε * ‖ω‖ < r
            rw [lt_div_iff₀ (by positivity)] at hεr
            nlinarith
          have h1 : ⟪ε • (ω : E), (w₀ : E)⟫ < 0 := by
            rw [real_inner_smul_left]; exact mul_neg_of_pos_of_neg hε0 hω
          have hmem := hstep (ε • (ω : E)) hnorm h1
          convert hmem using 1
          simp only [vadd_eq_add]; abel
      -- Pairwise disjointness of open sectors `U_s`.
      have hU_disj : Set.PairwiseDisjoint (Sx : Set E) U_s := by
        intro s₁ hs₁ s₂ hs₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω hω₁ hω₂
        obtain ⟨r₁, hr₁, hstep₁⟩ := hinward s₁ hs₁ ω hω₁
        obtain ⟨r₂, hr₂, hstep₂⟩ := hinward s₂ hs₂ ω hω₂
        let ε : ℝ := min r₁ r₂ / 2
        have hε_pos : 0 < ε := half_pos (lt_min hr₁ hr₂)
        have hm₁ := hstep₁ ε ⟨hε_pos, by dsimp [ε]; linarith [min_le_left r₁ r₂]⟩
        have hm₂ := hstep₂ ε ⟨hε_pos, by dsimp [ε]; linarith [min_le_right r₁ r₂]⟩
        have hs₁T : s₁ ∈ T := ((Set.Finite.mem_toFinset _).mp hs₁).1
        have hs₂T : s₂ ∈ T := ((Set.Finite.mem_toFinset _).mp hs₂).1
        exact Set.disjoint_left.mp (h.disjoint_interior s₁ hs₁T s₂ hs₂T hne) hm₁ hm₂
      -- Covering of `W` by closed sectors `C_s`.
      have hC_cov : (⋃ s ∈ Sx, C_s s) = Set.univ := by
        ext ω
        simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
        have hstep_n : ∀ n : ℕ, ∃ s ∈ T, x + (1 / (n + 1 : ℝ)) • (ω : E) ∈ s +ᵥ P := fun n ↦ by
          have hmem : x + (1 / (n + 1 : ℝ)) • (ω : E) ∈ ⋃ s ∈ T, s +ᵥ P :=
            h.iUnion_vadd_eq_univ ▸ Set.mem_univ _
          obtain ⟨s, hsT, hxs⟩ := Set.mem_iUnion₂.mp hmem
          exact ⟨s, hsT, hxs⟩
        choose sn hsnT hxsn using hstep_n
        let Bset : Set E := {s ∈ T | ((s +ᵥ P) ∩ Metric.closedBall x (‖ω‖ + 1)).Nonempty}
        have hBfin : Bset.Finite := h.finite_inter_bounded Metric.isBounded_closedBall
        have hsn_in : ∀ n : ℕ, sn n ∈ Bset := fun n ↦ by
          refine ⟨hsnT n, x + (1 / (n + 1 : ℝ)) • (ω : E), hxsn n, ?_⟩
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity)]
          have hle1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          change (1 / (n + 1 : ℝ)) * ‖ω‖ ≤ ‖ω‖ + 1
          nlinarith [norm_nonneg ω]
        let _ : Finite Bset := hBfin.to_subtype
        obtain ⟨⟨s, hsB⟩, hinf⟩ := Finite.exists_infinite_fiber
          (fun n : ℕ ↦ (⟨sn n, hsn_in n⟩ : Bset))
        have hinf' : {n : ℕ | sn n = s}.Infinite :=
          (Set.infinite_coe_iff.mp hinf).mono fun n hn ↦ congrArg Subtype.val hn
        have hxsP : x ∈ s +ᵥ P := by
          have htend : Tendsto (fun n : ℕ ↦ x + (1 / (n + 1 : ℝ)) • (ω : E)) atTop (𝓝 x) := by
            have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa using tendsto_const_nhds.add (h0.smul_const (ω : E))
          refine (h.isCompact.vadd s).isClosed.mem_of_frequently_of_tendsto ?_ htend
          rw [Filter.frequently_atTop]
          intro N
          obtain ⟨n, hn, hN⟩ := hinf'.exists_gt N
          exact ⟨n, hN.le, hn ▸ hxsn n⟩
        have hsSx : s ∈ Sx := (Set.Finite.mem_toFinset _).mpr ⟨hsB.1, hxsP⟩
        obtain ⟨n₀, hn₀⟩ := hinf'.nonempty
        have hstep_pos : ∀ (u : E), u ∈ normalCone P (Kof s) → ⟪(ω : E), u⟫ ≤ 0 := by
          intro u hu
          have hε_pos : (0 : ℝ) < 1 / (n₀ + 1 : ℝ) := by positivity
          have hmem : (-s) +ᵥ (x + (1 / (n₀ + 1 : ℝ)) • (ω : E)) ∈ P :=
            Set.mem_vadd_set_iff_neg_vadd_mem.mp (hn₀ ▸ hxsn n₀)
          have hle := (hu (mem_minimalFace P ((-s) +ᵥ x))).2 _ hmem
          have heq : (-s) +ᵥ (x + (1 / (n₀ + 1 : ℝ)) • (ω : E)) =
              ((-s) +ᵥ x) + (1 / (n₀ + 1 : ℝ)) • (ω : E) := by
            simp only [vadd_eq_add]; abel
          rw [heq, inner_add_left, real_inner_smul_left] at hle
          have hmul : (1 / (n₀ + 1 : ℝ)) * ⟪(ω : E), u⟫ ≤ 0 := by linarith
          exact nonpos_of_mul_nonpos_right hmul hε_pos
        refine ⟨s, hsSx, ?_⟩
        by_cases hℬs : Kof s ∈ ℬ
        · simp only [C_s, hℬs, ↓reduceDIte]
          let G' : {K : Set E // K ∈ ℬ} := ⟨Kof s, hℬs⟩
          have hsp := hsubSpec G'
          have hK_eq : Kof s = F₁Of G' ∩ F₂Of G' := hsp.2.2.2.2.2.2.1
          have hu₁ : ((w₁Of G' : W) : E) ∈ normalCone P (Kof s) :=
            normalCone_antitone P (hK_eq ▸ Set.inter_subset_left) hsp.2.2.2.2.2.2.2.2.2.1
          have hu₂ : ((w₂Of G' : W) : E) ∈ normalCone P (Kof s) :=
            normalCone_antitone P (hK_eq ▸ Set.inter_subset_right) hsp.2.2.2.2.2.2.2.2.2.2.2.1
          exact ⟨hstep_pos _ hu₁, hstep_pos _ hu₂⟩
        · have hFs : Kof s ∈ belt P G := (hKof_case s hsSx).resolve_left hℬs
          simp only [C_s, hℬs, hFs, ↓reduceDIte]
          exact hstep_pos _ (hfac_normal (Kof s) hFs).choose_spec.2
      -- Compare `σ`-measures of `U_s` and `C_s`.
      have hU_meas : ∀ s ∈ Sx, MeasurableSet (U_s s) := fun s hs ↦ by
        by_cases hℬs : Kof s ∈ ℬ
        · simp only [U_s, hℬs, ↓reduceDIte, Usub]
          rw [Set.ofPred_and]
          exact ((isOpen_lt (continuous_id.inner continuous_const) continuous_const).inter
            (isOpen_lt (continuous_id.inner continuous_const) continuous_const)).measurableSet
        · have hFs : Kof s ∈ belt P G := (hKof_case s hs).resolve_left hℬs
          simp only [U_s, hℬs, hFs, ↓reduceDIte]
          exact (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
      have hUC_eq : ∀ s ∈ Sx, σ (U_s s) = σ (C_s s) := fun s hs ↦ by
        by_cases hℬs : Kof s ∈ ℬ
        · simp only [U_s, C_s, hℬs, ↓reduceDIte]
          rw [(hθ_props ⟨Kof s, hℬs⟩).2.2.1, (hθ_props ⟨Kof s, hℬs⟩).2.2.2.1]
        · have hFs : Kof s ∈ belt P G := (hKof_case s hs).resolve_left hℬs
          simp only [U_s, C_s, hℬs, hFs, ↓reduceDIte]
          rw [circleAngleMeasure_halfspace_lt hW (hfac_normal (Kof s) hFs).choose_spec.1,
            circleAngleMeasure_halfspace_le hW (hfac_normal (Kof s) hFs).choose_spec.1]
      have hsum_U : ∑ s ∈ Sx, (σ (U_s s)).toReal = 2 * Real.pi := by
        have hle1 : ∑ s ∈ Sx, σ (U_s s) ≤ ENNReal.ofReal (2 * Real.pi) := by
          rw [← measure_biUnion_finset hU_disj hU_meas, ← circleAngleMeasure_univ hW]
          exact measure_mono (Set.subset_univ _)
        have hle2 : ENNReal.ofReal (2 * Real.pi) ≤ ∑ s ∈ Sx, σ (U_s s) := by
          rw [← circleAngleMeasure_univ hW, ← hC_cov]
          calc σ (⋃ s ∈ Sx, C_s s) ≤ ∑ s ∈ Sx, σ (C_s s) := measure_biUnion_finset_le Sx C_s
            _ = ∑ s ∈ Sx, σ (U_s s) := Finset.sum_congr rfl fun s hs ↦ (hUC_eq s hs).symm
        have heq := le_antisymm hle1 hle2
        have hreal := congrArg ENNReal.toReal heq
        rw [ENNReal.toReal_sum (fun s _ ↦ measure_ne_top σ _),
          ENNReal.toReal_ofReal (by positivity)] at hreal
        exact hreal
      -- Split `Sx` into subfacet tiles `Sx_sub` and belt-facet tiles `Sx_fac`.
      let Sx_sub : Finset E := Sx.filter (fun s ↦ Kof s ∈ ℬ)
      let Sx_fac : Finset E := Sx.filter (fun s ↦ Kof s ∉ ℬ)
      have hsplit : ∑ s ∈ Sx, (σ (U_s s)).toReal =
          (∑ s ∈ Sx_sub, (σ (U_s s)).toReal) + (∑ s ∈ Sx_fac, (σ (U_s s)).toReal) :=
        (Finset.sum_filter_add_sum_filter_not Sx (fun s ↦ Kof s ∈ ℬ) _).symm
      have hfac_sum : ∑ s ∈ Sx_fac, (σ (U_s s)).toReal = (Sx_fac.card : ℝ) * Real.pi := by
        have hterm : ∀ s ∈ Sx_fac, (σ (U_s s)).toReal = Real.pi := fun s hs ↦ by
          obtain ⟨hsSx, hℬs⟩ := Finset.mem_filter.mp hs
          have hFs : Kof s ∈ belt P G := (hKof_case s hsSx).resolve_left hℬs
          simp only [U_s, hℬs, hFs, ↓reduceDIte]
          rw [circleAngleMeasure_halfspace_lt hW (hfac_normal (Kof s) hFs).choose_spec.1,
            ENNReal.toReal_ofReal Real.pi_pos.le]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hsub_lt : ∀ s ∈ Sx_sub, 0 < (σ (U_s s)).toReal ∧ (σ (U_s s)).toReal < Real.pi := by
        intro s hs
        obtain ⟨_, hℬs⟩ := Finset.mem_filter.mp hs
        simp only [U_s, hℬs, ↓reduceDIte]
        exact ⟨(hθ_props ⟨Kof s, hℬs⟩).1, (hθ_props ⟨Kof s, hℬs⟩).2.1⟩
      -- Prove `t₀ ∈ Sx_sub`, so `Sx_sub.card ≥ 1`.
      have ht₀_sub : t₀ ∈ Sx_sub := by
        refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨ht₀T, hxt₀P⟩, ?_⟩
        have hKeq : G₀'.1 = Kof t₀ :=
          (eq_minimalFace_iff_mem_intrinsicInterior hP (G₀'.2.isSubfacet hP hG).isFace
            (Set.mem_vadd_set_iff_neg_vadd_mem.mp hxt₀P)).mpr
              (Set.mem_vadd_set_iff_neg_vadd_mem.mp hxt₀)
        exact hKeq ▸ G₀'.2
      have hΘx_pos : 0 < ∑ s ∈ Sx_sub, (σ (U_s s)).toReal :=
        Finset.sum_pos (fun s hs ↦ (hsub_lt s hs).1) ⟨t₀, ht₀_sub⟩
      -- Deduce `∑ s ∈ Sx_sub, (σ (U_s s)).toReal ≤ (2π / 3) * Sx_sub.card`.
      have hΘx_eq : (∑ s ∈ Sx_sub, (σ (U_s s)).toReal) + (Sx_fac.card : ℝ) * Real.pi =
          2 * Real.pi := by linarith
      have hcomb : ∑ s ∈ Sx_sub, (σ (U_s s)).toReal ≤ (2 * Real.pi / 3) * (Sx_sub.card : ℝ) := by
        have hℓ_lt : Sx_fac.card < 2 := by
          by_contra hge; push Not at hge
          have h2 : (2 : ℝ) ≤ (Sx_fac.card : ℝ) := by exact_mod_cast hge
          nlinarith [Real.pi_pos]
        have hΘ_lt_kπ : ∑ s ∈ Sx_sub, (σ (U_s s)).toReal < (Sx_sub.card : ℝ) * Real.pi := by
          calc ∑ s ∈ Sx_sub, (σ (U_s s)).toReal
              < ∑ _s ∈ Sx_sub, Real.pi := Finset.sum_lt_sum_of_nonempty ⟨t₀, ht₀_sub⟩
                (fun s hs ↦ (hsub_lt s hs).2)
            _ = (Sx_sub.card : ℝ) * Real.pi := by rw [Finset.sum_const, nsmul_eq_mul]
        have hℓ_cases : Sx_fac.card = 0 ∨ Sx_fac.card = 1 := by omega
        rcases hℓ_cases with hℓ0 | hℓ1
        · rw [hℓ0, Nat.cast_zero, zero_mul, add_zero] at hΘx_eq
          have hk_gt2 : (2 : ℝ) < (Sx_sub.card : ℝ) := by nlinarith [Real.pi_pos]
          have hk_ge3 : 3 ≤ Sx_sub.card := by
            have : (2 : ℕ) < Sx_sub.card := by exact_mod_cast hk_gt2
            omega
          have hk3 : (3 : ℝ) ≤ (Sx_sub.card : ℝ) := by exact_mod_cast hk_ge3
          nlinarith [Real.pi_pos]
        · rw [hℓ1, Nat.cast_one, one_mul] at hΘx_eq
          have hk_gt1 : (1 : ℝ) < (Sx_sub.card : ℝ) := by nlinarith [Real.pi_pos]
          have hk_ge2 : 2 ≤ Sx_sub.card := by
            have : (1 : ℕ) < Sx_sub.card := by exact_mod_cast hk_gt1
            omega
          have hk2 : (2 : ℝ) ≤ (Sx_sub.card : ℝ) := by exact_mod_cast hk_ge2
          nlinarith [Real.pi_pos]
      -- Compare `ΘR y z ≤ ∑_{Sx_sub}` and `Sx_sub.card ≤ kR' y z`.
      have hΘ_le : ΘR y z ≤ ∑ s ∈ Sx_sub, (σ (U_s s)).toReal := by
        have hinner : ∀ t ∈ SR,
            (∑ G' : {K : Set E // K ∈ ℬ},
              Set.indicator {z : L | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'.1}
                (fun _ ↦ θ G') z) ≤
            if t ∈ Sx_sub then (σ (U_s t)).toReal else 0 := by
          intro t ht
          by_cases ht_in : t ∈ Sx_sub
          · simp only [ht_in, ↓reduceIte]
            obtain ⟨htSx, hℬt⟩ := Finset.mem_filter.mp ht_in
            have htP : (-t) +ᵥ x ∈ P :=
              Set.mem_vadd_set_iff_neg_vadd_mem.mp ((Set.Finite.mem_toFinset _).mp htSx).2
            let Gt : {K : Set E // K ∈ ℬ} := ⟨Kof t, hℬt⟩
            have hsum_single : (∑ G' : {K : Set E // K ∈ ℬ},
                Set.indicator {z : L | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'.1}
                  (fun _ ↦ θ G') z) = θ Gt := by
              rw [Finset.sum_eq_single Gt]
              · exact Set.indicator_of_mem
                  (show z ∈ {z : L | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ Gt.1} from
                    Set.mem_vadd_set_iff_neg_vadd_mem.mpr
                      (mem_intrinsicInterior_minimalFace hP htP))
                  _
              · intro G' _ hne
                refine Set.indicator_of_notMem (fun hmem ↦ hne (Subtype.ext ?_)) _
                exact (eq_minimalFace_iff_mem_intrinsicInterior hP
                  (G'.2.isSubfacet hP hG).isFace htP).mpr
                    (Set.mem_vadd_set_iff_neg_vadd_mem.mp hmem)
              · intro hnot; exact (hnot (Finset.mem_univ Gt)).elim
            rw [hsum_single]
            simp only [U_s, hℬt, ↓reduceDIte, θ, Gt]
            exact le_rfl
          · simp only [ht_in, ↓reduceIte]
            refine le_of_eq (Finset.sum_eq_zero fun G' _ ↦
              Set.indicator_of_notMem (fun hmem ↦ ?_) _)
            have htT : t ∈ T := ((Set.Finite.mem_toFinset _).mp ht).1
            have htP : x ∈ t +ᵥ P :=
              vadd_set_mono (intrinsicInterior_subset.trans (G'.2.isSubfacet hP hG).isFace.subset)
                hmem
            have hKeq : G'.1 = Kof t :=
              (eq_minimalFace_iff_mem_intrinsicInterior hP (G'.2.isSubfacet hP hG).isFace
                (Set.mem_vadd_set_iff_neg_vadd_mem.mp htP)).mpr
                  (Set.mem_vadd_set_iff_neg_vadd_mem.mp hmem)
            exact ht_in (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨htT, htP⟩,
              hKeq ▸ G'.2⟩)
        calc ΘR y z ≤ ∑ t ∈ SR, if t ∈ Sx_sub then (σ (U_s t)).toReal else 0 :=
              Finset.sum_le_sum hinner
          _ = ∑ t ∈ SR.filter (· ∈ Sx_sub), (σ (U_s t)).toReal := by rw [Finset.sum_filter]
          _ ≤ ∑ s ∈ Sx_sub, (σ (U_s s)).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ (Finset.mem_filter.mp ht).2)
                (fun s _ _ ↦ ENNReal.toReal_nonneg)
      have hk_ge : (Sx_sub.card : ℝ) ≤ kR' y z := by
        have hsub_SR' : Sx_sub ⊆ SR' := fun s hs ↦
          (Set.Finite.mem_toFinset _).mpr (hSx_sub ((Set.Finite.mem_toFinset _).mp
            (Finset.mem_filter.mp hs).1))
        calc (Sx_sub.card : ℝ) = ∑ _s ∈ Sx_sub, (1 : ℝ) := by simp
          _ ≤ ∑ s ∈ Sx_sub, ∑ G' : {K : Set E // K ∈ ℬ},
                Set.indicator {z : L | (y : E) + (z : E) ∈ s +ᵥ intrinsicInterior ℝ G'.1}
                  (fun _ ↦ (1 : ℝ)) z := by
              refine Finset.sum_le_sum fun s hs ↦ ?_
              obtain ⟨hsSx, hℬs⟩ := Finset.mem_filter.mp hs
              have hsP : (-s) +ᵥ x ∈ P :=
                Set.mem_vadd_set_iff_neg_vadd_mem.mp ((Set.Finite.mem_toFinset _).mp hsSx).2
              let Gs : {K : Set E // K ∈ ℬ} := ⟨Kof s, hℬs⟩
              have hle := Finset.single_le_sum (f := fun G' : {K : Set E // K ∈ ℬ} ↦
                  Set.indicator {z : L | (y : E) + (z : E) ∈ s +ᵥ intrinsicInterior ℝ G'.1}
                    (fun _ ↦ (1 : ℝ)) z)
                (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
                (Finset.mem_univ Gs)
              have hval : Set.indicator {z : L | (y : E) + (z : E) ∈ s +ᵥ intrinsicInterior ℝ Gs.1}
                  (fun _ ↦ (1 : ℝ)) z = 1 :=
                Set.indicator_of_mem
                  (show z ∈ {z : L | (y : E) + (z : E) ∈ s +ᵥ intrinsicInterior ℝ Gs.1} from
                    Set.mem_vadd_set_iff_neg_vadd_mem.mpr
                      (mem_intrinsicInterior_minimalFace hP hsP))
                  _
              linarith
          _ ≤ kR' y z :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_SR' fun s _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
      calc ΘR y z ≤ ∑ s ∈ Sx_sub, (σ (U_s s)).toReal := hΘ_le
        _ ≤ (2 * Real.pi / 3) * (Sx_sub.card : ℝ) := hcomb
        _ ≤ (2 * Real.pi / 3) * kR' y z :=
            mul_le_mul_of_nonneg_left hk_ge (by positivity)
    -- Integrate `ΘR y` and `kR' y` over `L` for each active coset `y ∈ Y`.
    let Y : Finset W := (SR' ×ˢ (Finset.univ : Finset {K : Set E // K ∈ ℬ})).image
      (fun p ↦ π p.1 + vOf p.2)
    have hint_ind : ∀ (t : E) (G' : {K : Set E // K ∈ ℬ}) (y : W) (c : ℝ),
        Integrable
          (Set.indicator {z : L | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'.1}
            (fun _ ↦ c)) μL ∧
        (∫ z : L,
          Set.indicator {z : L | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'.1}
            (fun _ ↦ c) z ∂μL) =
          if y = π t + vOf G' then volG * c else 0 := by
      intro t G' y c
      obtain ⟨hopen, hlt, heq_y, hne_y⟩ := hslice_vol G'.1 G'.2 (vOf G') (hsubSpec G').2.1 t y
      refine ⟨(integrable_indicator_iff hopen.measurableSet).mpr (integrableOn_const hlt.ne), ?_⟩
      rw [integral_indicator_const c hopen.measurableSet, Measure.real, smul_eq_mul]
      by_cases hy : y = π t + vOf G'
      · rw [heq_y hy, ENNReal.toReal_ofReal hvolG_pos.le]
        simp only [hy, ↓reduceIte]
      · rw [hne_y hy]
        simp only [hy, ↓reduceIte, ENNReal.toReal_zero, zero_mul]
    have hInt_le : ∀ y ∈ Y, (∫ z : L, ΘR y z ∂μL) ≤ (2 * Real.pi / 3) * (∫ z : L, kR' y z ∂μL) := by
      intro y _
      have hΘ_int : Integrable (ΘR y) μL :=
        integrable_finset_sum' SR fun t _ ↦
          integrable_finset_sum' Finset.univ fun G' _ ↦ (hint_ind t G' y (θ G')).1
      have hk_int : Integrable (kR' y) μL :=
        integrable_finset_sum' SR' fun s _ ↦
          integrable_finset_sum' Finset.univ fun G' _ ↦ (hint_ind s G' y 1).1
      rw [← integral_const_mul]
      refine integral_mono_ae hΘ_int (hk_int.const_mul _) ?_
      filter_upwards [compl_mem_ae_iff.mpr (hN_null y)] with z hz
      exact hptwise y z hz
    have hLHS : ∑ y ∈ Y, ∫ z : L, ΘR y z ∂μL =
        (SR.card : ℝ) * ((2 * (m : ℝ) - 2) * Real.pi) * volG := by
      have hterm : ∀ y ∈ Y, ∫ z : L, ΘR y z ∂μL =
          ∑ t ∈ SR, ∑ G' : {K : Set E // K ∈ ℬ},
            if y = π t + vOf G' then volG * θ G' else 0 := fun y _ ↦ by
        simp only [ΘR]
        rw [integral_finset_sum' SR fun t _ ↦
          integrable_finset_sum' Finset.univ fun G' _ ↦ (hint_ind t G' y (θ G')).1]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [integral_finset_sum' Finset.univ fun G' _ ↦ (hint_ind t G' y (θ G')).1]
        exact Finset.sum_congr rfl fun G' _ ↦ (hint_ind t G' y (θ G')).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hswap : ∀ t ∈ SR,
          (∑ y ∈ Y, ∑ G' : {K : Set E // K ∈ ℬ}, if y = π t + vOf G' then volG * θ G' else 0) =
          volG * ((2 * (m : ℝ) - 2) * Real.pi) := fun t ht ↦ by
        rw [Finset.sum_comm]
        have hinner : ∀ G' : {K : Set E // K ∈ ℬ},
            (∑ y ∈ Y, if y = π t + vOf G' then volG * θ G' else 0) = volG * θ G' := fun G' ↦ by
          have hmem : π t + vOf G' ∈ Y :=
            Finset.mem_image.mpr ⟨(t, G'), Finset.mem_product.mpr ⟨hSR_sub ht, Finset.mem_univ G'⟩,
              rfl⟩
          rw [Finset.sum_ite_eq' Y (π t + vOf G')]
          simp only [hmem, ↓reduceIte]
        rw [Finset.sum_congr rfl fun G' _ ↦ hinner G', ← Finset.mul_sum, hsum_θ]
      rw [Finset.sum_congr rfl hswap, Finset.sum_const, nsmul_eq_mul]
      ring
    have hRHS : ∑ y ∈ Y, ∫ z : L, kR' y z ∂μL =
        (SR'.card : ℝ) * (2 * (m : ℝ)) * volG := by
      have hterm : ∀ y ∈ Y, ∫ z : L, kR' y z ∂μL =
          ∑ s ∈ SR', ∑ G' : {K : Set E // K ∈ ℬ},
            if y = π s + vOf G' then volG * 1 else 0 := fun y _ ↦ by
        simp only [kR']
        rw [integral_finset_sum' SR' fun s _ ↦
          integrable_finset_sum' Finset.univ fun G' _ ↦ (hint_ind s G' y 1).1]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [integral_finset_sum' Finset.univ fun G' _ ↦ (hint_ind s G' y 1).1]
        exact Finset.sum_congr rfl fun G' _ ↦ (hint_ind s G' y 1).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hswap : ∀ s ∈ SR',
          (∑ y ∈ Y, ∑ G' : {K : Set E // K ∈ ℬ}, if y = π s + vOf G' then volG * 1 else 0) =
          (2 * (m : ℝ)) * volG := fun s hs ↦ by
        rw [Finset.sum_comm]
        have hinner : ∀ G' : {K : Set E // K ∈ ℬ},
            (∑ y ∈ Y, if y = π s + vOf G' then volG * 1 else 0) = volG := fun G' ↦ by
          have hmem : π s + vOf G' ∈ Y :=
            Finset.mem_image.mpr ⟨(s, G'), Finset.mem_product.mpr ⟨hs, Finset.mem_univ G'⟩, rfl⟩
          rw [Finset.sum_ite_eq' Y (π s + vOf G')]
          simp only [hmem, ↓reduceIte, mul_one]
        rw [Finset.sum_congr rfl fun G' _ ↦ hinner G', Finset.sum_const, Finset.card_univ, hcard_ℬ,
          nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      rw [Finset.sum_congr rfl hswap, Finset.sum_const, nsmul_eq_mul]
      ring
    have hsum_ineq : (SR.card : ℝ) * ((2 * (m : ℝ) - 2) * Real.pi) * volG ≤
        (2 * Real.pi / 3) * ((SR'.card : ℝ) * (2 * (m : ℝ)) * volG) := by
      calc (SR.card : ℝ) * ((2 * (m : ℝ) - 2) * Real.pi) * volG
          = ∑ y ∈ Y, ∫ z : L, ΘR y z ∂μL := hLHS.symm
        _ ≤ ∑ y ∈ Y, (2 * Real.pi / 3) * ∫ z : L, kR' y z ∂μL := Finset.sum_le_sum hInt_le
        _ = (2 * Real.pi / 3) * ∑ y ∈ Y, ∫ z : L, kR' y z ∂μL := (Finset.mul_sum _ _ _).symm
        _ = (2 * Real.pi / 3) * ((SR'.card : ℝ) * (2 * (m : ℝ)) * volG) := by rw [hRHS]
    rw [hSR_card, hSR'_card] at hsum_ineq
    have hcard_pos : (0 : ℝ) < ((tileBall T R).ncard : ℝ) :=
      Nat.cast_pos.mpr (h.tileBall_ncard_pos hPD hDR)
    have hfac_pos : 0 < Real.pi * volG := mul_pos Real.pi_pos hvolG_pos
    have hcancel : ((tileBall T R).ncard : ℝ) * (2 * (m : ℝ) - 2) ≤
        (4 / 3 : ℝ) * (m : ℝ) * ((tileBall T (R + 2 * D)).ncard : ℝ) := by
      nlinarith
    rw [mul_div_assoc', le_div_iff₀ hcard_pos]
    linarith
  -- Let `R → ∞` via `tendsto_tileBall_ncard_div` to get `2m - 2 ≤ (4 / 3) m`, hence `m ≤ 3`.
  have htend : Tendsto (fun R : ℝ ↦ (4 / 3 : ℝ) * (m : ℝ) *
      (((tileBall T (R + 2 * D)).ncard : ℝ) / ((tileBall T R).ncard : ℝ)))
      atTop (𝓝 ((4 / 3 : ℝ) * (m : ℝ) * 1)) :=
    (h.tendsto_tileBall_ncard_div (by positivity : (0 : ℝ) ≤ 2 * D)).const_mul _
  have hlim : (2 * (m : ℝ) - 2) ≤ (4 / 3 : ℝ) * (m : ℝ) * 1 :=
    ge_of_tendsto htend (by filter_upwards [eventually_gt_atTop D] with R hR using hmain_R R hR)
  have hm3 : m ≤ 3 := by
    have : (m : ℝ) ≤ 3 := by linarith
    exact_mod_cast this
  rw [hbelt_card]
  omega

/-- **McMullen's necessity theorem (1980)**: every convex compact body with nonempty interior that
tiles a finite-dimensional real inner product space by a countable family of translates is a
parallelohedron (`Convex.IsParallelohedron`). -/
theorem IsTranslationalTilingData.isParallelohedron
    {P T : Set E} (h : IsTranslationalTilingData P T) :
    IsParallelohedron P :=
  ⟨h.isPolytope, h.nonempty_interior, h.isCentrallySymmetric,
    fun _ hF ↦ h.facet_isCentrallySymmetric hF,
    fun _ hG ↦ h.belt_ncard_eq_four_or_six hG⟩

end BeltBoundMain

end PaperLib.Geometry.Convex.Parallelohedron
