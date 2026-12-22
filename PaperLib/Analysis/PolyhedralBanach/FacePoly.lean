module

public import PaperLib.Analysis.PolyhedralBanach.Polytope

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed

/-!
# Face Numbers, Face Polynomials, Unimodular Equivalence, and Pyramids

Affine- and unimodular-invariant enumerative face theory of convex polytopes built on
`PaperLib.Analysis.PolyhedralBanach.Polytope`, `Mathlib.Analysis.Convex`, and
`TauCeti.Analysis.Convex`: relative-interior avoidance and closure, tight-inequality face
characterization, affine-equivalence invariance, face counts $f_k(Q)$, face polynomials
$F_Q(t) = \sum_{k=0}^{\dim Q} f_k(Q)\, t^k \in \mathbb{Z}[t]$, unimodular equivalence via
$\mathrm{GL}_n(\mathbb{Z})$, pyramids with $F_{\mathrm{pyr}(Q)}(t) = 1 + (1 + t) F_Q(t)$, and
concrete `Fin 2 → ℝ` witnesses.

## Main declarations

- `Convex.exists_mem_intrinsicInterior_not_mem_biUnion`,
  `Convex.not_subset_biUnion_proper_affineSubspace`,
  `Convex.closure_intrinsicInterior_eq_closure`, `Convex.closure_intrinsicInterior_eq_of_isClosed`,
  `Convex.isFace_eq_inter_tight_defining`, `Convex.affineDim_lt_of_isFace_ne`,
  `Convex.disjoint_intrinsicInterior_of_isFace_ne`,
  `Convex.eq_biUnion_intrinsicInterior_nonemptyFaces`.
- `Convex.IsPolytope.image_affineEquiv`, `Convex.affineDim_image_affineEquiv`,
  `Convex.IsFace.image_affineEquiv`, `Convex.IsKFace.image_affineEquiv`,
  `Convex.IsFacet.image_affineEquiv`, `Convex.IsEdge.image_affineEquiv`.
- `Convex.faceCount`, `Convex.faceCount_eq_zero_of_gt`, `Convex.faceCount_affineDim_eq_one`,
  `Convex.faceCount_zero_eq_card_extremePoints`, `Convex.facePoly`, `Convex.coeff_facePoly_of_le`,
  `Convex.coeff_facePoly`, `Convex.natDegree_facePoly_le`, `Convex.IsPolytope.nonemptyFacesFinset`,
  `Convex.facePoly_eq_sum_nonemptyFaces`, `Convex.faceCount_image_affineEquiv`,
  `Convex.facePoly_image_affineEquiv`.
- `Convex.UnimodularlyEquivalent`, `Convex.UnimodularlyEquivalent.{refl,symm,trans}`,
  `Convex.UnimodularlyEquivalent.{faceCount_eq,facePoly_eq}`,
  `Convex.unimodularlyEquivalent_iff_matrix`.
- `Convex.pyramid`, `Convex.isPolytope_pyramid`, `Convex.affineDim_pyramid`,
  `Convex.isFace_base_pyramid`, `Convex.isFace_apex_pyramid`, `Convex.isFace_pyramid_of_isFace`,
  `Convex.pyramid_inter_base_eq`, `Convex.isFace_pyramid_iff`, `Convex.faceCount_pyramid`,
  `Convex.facePoly_pyramid`.
-/

@[expose] public section

open Set Filter Topology
open scoped Polynomial Matrix

namespace Convex

/-! ### Standard affine and relative-interior polytope lemmas -/

private lemma exists_mem_submodule_not_mem_finset {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (T : Finset (Submodule ℝ E)) (hT : ∀ W ∈ T, ¬ V ≤ W) :
    ∃ v ∈ V, ∀ W ∈ T, v ∉ W := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, V.zero_mem, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert W T _ ih =>
    obtain ⟨u, huV, huT⟩ := ih fun W' hW' ↦ hT W' (Finset.mem_insert_of_mem hW')
    by_cases huW : u ∈ W
    · obtain ⟨w, hwV, hwW⟩ := not_le_iff_exists_mem_notMem.mp (hT W (Finset.mem_insert_self W T))
      have hbad : ({(0 : ℝ)} ∪ ⋃ W' ∈ T, {t : ℝ | u + t • w ∈ W'}).Finite :=
        (Set.finite_singleton 0).union <| T.finite_toSet.biUnion fun W' hW' ↦
          Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ by
            by_contra hne
            have hdiff : (t₁ - t₂) • w ∈ W' := by
              have hsub := W'.sub_mem ht₁ ht₂; rwa [add_sub_add_left_eq_sub, ← sub_smul] at hsub
            have hw' := W'.smul_mem (t₁ - t₂)⁻¹ hdiff
            rw [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at hw'
            exact huT W' hW' (by simpa using W'.sub_mem ht₁ (W'.smul_mem t₁ hw'))
      obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hbad).nonempty
      have ht0 : t ≠ 0 := fun h ↦ ht.2 (Or.inl (Set.mem_singleton_iff.mpr h))
      refine ⟨u + t • w, V.add_mem huV (V.smul_mem t hwV), fun W' hW' hmem ↦ ?_⟩
      rcases Finset.mem_insert.mp hW' with hW'eq | hW'T
      · subst hW'eq; have htw : t • w ∈ W' := by simpa using W'.sub_mem hmem huW
        have hw' := W'.smul_mem t⁻¹ htw; rw [inv_smul_smul₀ ht0] at hw'; exact hwW hw'
      · exact ht.2 (Or.inr (Set.mem_iUnion₂.mpr ⟨W', hW'T, hmem⟩))
    · exact ⟨u, huV, fun W' hW' ↦ (Finset.mem_insert.mp hW').elim (· ▸ huW) (huT W')⟩

section AffineAvoidance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A nonempty convex set in a finite-dimensional real normed space has a relative-interior point
avoiding any finite family of affine subspaces that do not contain its affine span. -/
theorem exists_mem_intrinsicInterior_not_mem_biUnion {C : Set E}
    (hCne : C.Nonempty) (hC : Convex ℝ C) (S : Finset (AffineSubspace ℝ E))
    (hS : ∀ A ∈ S, ¬ affineSpan ℝ C ≤ A) :
    ∃ x ∈ intrinsicInterior ℝ C, ∀ A ∈ S, x ∉ A := by
  classical
  obtain ⟨p, hpint⟩ := hCne.intrinsicInterior hC
  let S₂ := S.filter (fun A ↦ ¬ vectorSpan ℝ C ≤ A.direction)
  obtain ⟨v, hvC, hvnot⟩ := exists_mem_submodule_not_mem_finset (vectorSpan ℝ C)
    (S₂.image AffineSubspace.direction) fun W hW ↦ by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hW; exact (Finset.mem_filter.mp hA).2
  obtain ⟨pA, hpA_int, hpA_eq⟩ := mem_intrinsicInterior.mp hpint
  let φ : ℝ → affineSpan ℝ C := fun t ↦ ⟨p + t • v, by
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ t (direction_affineSpan ℝ C ▸ hvC)) (hpA_eq ▸ pA.property)⟩
  have hφ_cont : Continuous φ :=
    (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp <| hφ_cont.continuousAt.preimage_mem_nhds
    ((Subtype.ext (by simp [φ, hpA_eq]) : φ 0 = pA) ▸ isOpen_interior.mem_nhds hpA_int)
  have hbad : (⋃ A ∈ S₂, {t : ℝ | p + t • v ∈ A}).Finite := S₂.finite_toSet.biUnion fun A hA ↦
    Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ by
      by_contra hne
      have hdiff : (t₁ - t₂) • v ∈ A.direction := by
        have := AffineSubspace.vsub_mem_direction ht₁ ht₂
        rwa [vsub_eq_sub, add_sub_add_left_eq_sub, ← sub_smul] at this
      have hvA := A.direction.smul_mem (t₁ - t₂)⁻¹ hdiff
      rw [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at hvA
      exact hvnot A.direction (Finset.mem_image_of_mem _ hA) hvA
  have hball_inf : (Metric.ball (0 : ℝ) δ).Infinite := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]; exact Set.Ioo_infinite (by linarith)
  obtain ⟨t, ht_ball, ht_not⟩ := (hball_inf.sdiff hbad).nonempty
  refine ⟨p + t • v, ⟨φ t, hδ_sub ht_ball, rfl⟩, fun A hAS hxA ↦ ?_⟩
  by_cases hdir : vectorSpan ℝ C ≤ A.direction
  · refine hS A hAS fun y hy ↦ ?_
    have hyx : y -ᵥ (p + t • v) ∈ A.direction :=
      hdir (direction_affineSpan ℝ C ▸ AffineSubspace.vsub_mem_direction hy (φ t).property)
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hyx hxA
  · exact ht_not (Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hAS, hdir⟩, hxA⟩)

/-- No nonempty convex set in a finite-dimensional real normed space is covered by finitely many
affine subspaces that do not contain its affine span. -/
theorem not_subset_biUnion_proper_affineSubspace {C : Set E}
    (hCne : C.Nonempty) (hC : Convex ℝ C) (S : Finset (AffineSubspace ℝ E))
    (hS : ∀ A ∈ S, ¬ affineSpan ℝ C ≤ A) : ¬ C ⊆ ⋃ A ∈ S, (A : Set E) := fun hsub ↦ by
  obtain ⟨x, hxint, hxnot⟩ := exists_mem_intrinsicInterior_not_mem_biUnion hCne hC S hS
  obtain ⟨A, hAS, hxA⟩ := mem_iUnion₂.mp (hsub (intrinsicInterior_subset hxint))
  exact hxnot A hAS hxA

/-- For any convex set `C` in a finite-dimensional real normed space, the closure of its intrinsic
interior equals `closure C`. -/
theorem closure_intrinsicInterior_eq_closure {C : Set E} (hC : Convex ℝ C) :
    closure (intrinsicInterior ℝ C) = closure C := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  refine Subset.antisymm (closure_mono intrinsicInterior_subset) fun y hy ↦ ?_
  obtain ⟨x, hxint⟩ := hCne.intrinsicInterior hC
  have hy_icl : y ∈ intrinsicClosure ℝ C := by rwa [intrinsicClosure_eq_closure]
  have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x + t • y) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have htend : Tendsto (fun t : ℝ ↦ (1 - t) • x + t • y) (𝓝[<] (1 : ℝ)) (𝓝 y) := by
    simpa [sub_self, zero_smul, one_smul, zero_add] using
      (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin]
    with t ht
  exact hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hxint hy_icl
    ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩

/-- For a closed convex set `C` in a finite-dimensional real normed space, the closure of its
intrinsic interior equals `C`. -/
theorem closure_intrinsicInterior_eq_of_isClosed {C : Set E}
    (hC : Convex ℝ C) (hCcl : IsClosed C) : closure (intrinsicInterior ℝ C) = C := by
  rw [closure_intrinsicInterior_eq_closure hC, hCcl.closure_eq]

/-- A nonempty proper face of a convex set in a finite-dimensional real normed space has strictly
smaller affine dimension. -/
theorem affineDim_lt_of_isFace_ne {P F : Set E} (hP : Convex ℝ P)
    (hF : IsFace P F) (hFne : F.Nonempty) (hFP : F ≠ P) : affineDim F < affineDim P := by
  rw [affineDim_def, affineDim_def]
  exact TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior
    (hF.convex hP) hFne hF.subset (Set.disjoint_left.mpr fun _ hxF hxP ↦
      hFP (hF.eq_of_mem_intrinsicInterior (intrinsicInterior_subset hxF) hxP))

/-- Every convex polytope in a finite-dimensional real normed space is the union of the intrinsic
interiors of its nonempty faces. -/
theorem eq_biUnion_intrinsicInterior_nonemptyFaces {P : Set E} (hP : IsPolytope P) :
    P = ⋃ F ∈ {F : Set E | IsFace P F ∧ F.Nonempty}, intrinsicInterior ℝ F :=
  Subset.antisymm
    (fun x hx ↦ mem_iUnion₂.mpr
      ⟨minimalFace P x, ⟨isFace_minimalFace hP hx, minimalFace_nonempty P x⟩,
        mem_intrinsicInterior_minimalFace hP hx⟩)
    (fun _ hx ↦ by
      obtain ⟨_, ⟨hF, -⟩, hxF⟩ := mem_iUnion₂.mp hx; exact hF.subset (intrinsicInterior_subset hxF))

end AffineAvoidance

/-- Distinct faces of a subset of a real normed space have disjoint intrinsic interiors. -/
theorem disjoint_intrinsicInterior_of_isFace_ne {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P F G : Set E}
    (hF : IsFace P F) (hG : IsFace P G) (hFG : F ≠ G) :
    Disjoint (intrinsicInterior ℝ F) (intrinsicInterior ℝ G) :=
  Set.disjoint_left.mpr fun _ hxF hxG ↦ hFG <|
    ((hF.inter hG).mono hF.subset inter_subset_left |>.eq_of_mem_intrinsicInterior
      ⟨intrinsicInterior_subset hxF, intrinsicInterior_subset hxG⟩ hxF).symm.trans
    ((hF.inter hG).mono hG.subset inter_subset_right |>.eq_of_mem_intrinsicInterior
      ⟨intrinsicInterior_subset hxF, intrinsicInterior_subset hxG⟩ hxG)

/-- A nonempty face `F` of a finitely presented convex polyhedron `Q = {x | ∀ i, g i x ≤ 0}` is
cut out from `Q` by the defining inequalities that vanish identically on `F`. -/
theorem isFace_eq_inter_tight_defining {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ)) {Q F : Set E}
    (hQ : Q = {x | ∀ i, g i x ≤ 0}) (hF : IsFace Q F) (hFne : F.Nonempty) :
    F = {x ∈ Q | ∀ i, (∀ y ∈ F, g i y = 0) → g i x = 0} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hFconv : Convex ℝ F := hF.convex (hQ ▸ (TauCeti.isConvexPolyhedron_setOf_forall g).convex)
  have hleQ : ∀ x ∈ Q, ∀ i, g i x ≤ 0 := fun x hx i ↦ by rw [hQ] at hx; exact hx i
  have hg_lin (i : ι) (y : E) : g i y = (g i).linear y + g i 0 := by
    have h := (g i).toAffineMap.linear_apply_vsub y 0
    change (g i).linear (y - 0) = g i y - g i 0 at h; rw [sub_zero] at h; linarith
  refine Subset.antisymm (fun x hxF ↦ ⟨hF.subset hxF, fun i hi ↦ hi x hxF⟩) fun x ⟨hxQ, htight⟩ ↦ ?_
  let B : Finset ι := Finset.univ.filter (fun i ↦ ¬ ∀ y ∈ F, g i y = 0)
  have hB_ex : ∀ i ∈ B, ∃ y ∈ F, g i y < 0 := fun i hi ↦ by
    have hnot := (Finset.mem_filter.mp hi).2; push Not at hnot
    obtain ⟨y, hyF, hne⟩ := hnot; exact ⟨y, hyF, lt_of_le_of_ne (hleQ y (hF.subset hyF) i) hne⟩
  obtain ⟨q₀, hq₀F, hq₀_lt⟩ : ∃ q₀ ∈ F, ∀ i ∈ B, g i q₀ < 0 := by
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · obtain ⟨q₀, hq₀F⟩ := hFne
      exact ⟨q₀, hq₀F, fun _ hi ↦ False.elim (by rw [hBe] at hi; exact Finset.notMem_empty _ hi)⟩
    · choose pts hptsF hpts_lt using hB_ex
      let p : ι → E := fun i ↦ if hi : i ∈ B then pts i hi else 0
      have hcard : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos
      have hsum_w : ∑ _i ∈ B, (B.card : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
      refine ⟨∑ i ∈ B, (B.card : ℝ)⁻¹ • p i,
        hFconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hcard.le) hsum_w
          (fun i hi ↦ by simpa [p, hi] using hptsF i hi), fun j hj ↦ ?_⟩
      have hval : g j (∑ i ∈ B, (B.card : ℝ)⁻¹ • p i) = (B.card : ℝ)⁻¹ * ∑ i ∈ B, g j (p i) := by
        rw [hg_lin j (∑ i ∈ B, (B.card : ℝ)⁻¹ • p i), map_sum, Finset.mul_sum]
        have h1 : ∑ i ∈ B, (B.card : ℝ)⁻¹ * g j (p i) =
            ∑ i ∈ B, ((B.card : ℝ)⁻¹ * (g j).linear (p i) + (B.card : ℝ)⁻¹ * g j 0) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hg_lin j (p i), mul_add]
        rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_w, one_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      rw [hval]
      refine mul_neg_of_pos_of_neg (inv_pos.mpr hcard) ?_
      simpa using Finset.sum_lt_sum (s := B) (f := fun i ↦ g j (p i)) (g := fun _ ↦ (0 : ℝ))
        (fun i hi ↦ by simpa [p, hi] using hleQ _ (hF.subset (hptsF i hi)) j)
        ⟨j, hj, by simpa [p, hj] using hpts_lt j hj⟩
  let M : ℝ := 1 + ∑ i ∈ B, |g i q₀ - g i x| / (-g i q₀)
  have hterm_nn : ∀ i ∈ B, 0 ≤ |g i q₀ - g i x| / (-g i q₀) := fun i hi ↦
    div_nonneg (abs_nonneg _) (neg_pos.mpr (hq₀_lt i hi)).le
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hterm_nn)
  let ε : ℝ := M⁻¹; have hε_pos : 0 < ε := inv_pos.mpr hM_pos; let z : E := q₀ + ε • (q₀ - x)
  have hzQ : z ∈ Q := by
    rw [hQ]; intro i
    rw [show g i z = g i q₀ + ε * (g i q₀ - g i x) by
      rw [hg_lin i z, hg_lin i q₀, hg_lin i x]; simp only [z, map_add, map_smul, map_sub,
        smul_eq_mul]; ring]
    by_cases hi : i ∈ B
    · have hsingle : |g i q₀ - g i x| / (-g i q₀) ≤ M := by
        have := Finset.single_le_sum hterm_nn hi; dsimp [M]; linarith
      have hmul : ε * |g i q₀ - g i x| ≤ -g i q₀ := by
        rw [inv_mul_le_iff₀ hM_pos]
        rw [div_le_iff₀ (neg_pos.mpr (hq₀_lt i hi))] at hsingle; linarith
      nlinarith [le_abs_self (g i q₀ - g i x)]
    · have hall : ∀ y ∈ F, g i y = 0 := by
        by_contra hnot; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩)
      rw [hall q₀ hq₀F, htight i hall, sub_self, mul_zero, add_zero]
  have h1e_pos : 0 < 1 + ε := by linarith
  exact hF.isExtreme.right_mem_of_mem_openSegment hzQ hxQ hq₀F
    ⟨(1 + ε)⁻¹, ε * (1 + ε)⁻¹, inv_pos.mpr h1e_pos, mul_pos hε_pos (inv_pos.mpr h1e_pos),
      by field_simp, by
        simp only [z, smul_add, smul_sub, smul_smul]
        rw [← add_sub_assoc, ← add_smul, show (1 + ε)⁻¹ + (1 + ε)⁻¹ * ε = 1 by field_simp,
          one_smul, mul_comm (1 + ε)⁻¹ ε, sub_add_cancel]⟩

/-! ### Invariance under affine equivalences -/

section AffineEquivAlg

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- The image of a convex polytope under an affine equivalence is a convex polytope. -/
theorem IsPolytope.image_affineEquiv {P : Set E} (hP : IsPolytope P) (e : E ≃ᵃ[ℝ] E') :
    IsPolytope (e '' P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  exact ⟨S.image e, by rw [Finset.coe_image]; simpa using (AffineMap.image_convexHull e.toAffineMap
    (S : Set E)).symm⟩

theorem isPolytope_image_affineEquiv_iff (e : E ≃ᵃ[ℝ] E') (P : Set E) :
    IsPolytope (e '' P) ↔ IsPolytope P :=
  ⟨fun h ↦ by
      have hb := h.image_affineEquiv e.symm
      rwa [← Set.image_comp, show (e.symm ∘ e : E → E) = id from funext e.symm_apply_apply,
        Set.image_id] at hb, fun h ↦ h.image_affineEquiv e⟩

/-- Affine equivalences preserve affine dimension. -/
@[simp] theorem affineDim_image_affineEquiv (e : E ≃ᵃ[ℝ] E') (P : Set E) :
    affineDim (e '' P) = affineDim P := by
  rw [affineDim_def, affineDim_def, show vectorSpan ℝ (e '' P) =
    (vectorSpan ℝ P).map e.linear.toLinearMap by
      simpa [AffineEquiv.coe_toAffineMap, AffineEquiv.linear_toAffineMap] using
        (e.toAffineMap.map_vectorSpan (s := P)).symm, e.linear.finrank_map_eq]

end AffineEquivAlg

section AffineEquivNormed

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Affine equivalences between finite-dimensional real normed spaces preserve faces. -/
theorem IsFace.image_affineEquiv {P F : Set E} (hF : IsFace P F) (e : E ≃ᵃ[ℝ] E') :
    IsFace (e '' P) (e '' F) := by
  rw [isFace_iff] at hF ⊢
  simpa only [AffineEquiv.coe_toContinuousAffineEquiv] using
    hF.image_continuousAffineEquiv e.toContinuousAffineEquiv

theorem isFace_image_affineEquiv_iff (e : E ≃ᵃ[ℝ] E') (P F : Set E) :
    IsFace (e '' P) (e '' F) ↔ IsFace P F := by
  have : FiniteDimensional ℝ E' := e.linear.finiteDimensional
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_affineEquiv e⟩
  have hb := h.image_affineEquiv e.symm
  rwa [← Set.image_comp, ← Set.image_comp,
    show (e.symm ∘ e : E → E) = id from funext e.symm_apply_apply, Set.image_id, Set.image_id] at hb

/-- Affine equivalences preserve `k`-faces. -/
theorem IsKFace.image_affineEquiv {P F : Set E} {k : ℕ} (hF : IsKFace P k F) (e : E ≃ᵃ[ℝ] E') :
    IsKFace (e '' P) k (e '' F) := by
  rw [isKFace_iff] at hF ⊢
  exact ⟨hF.1.image_affineEquiv e, hF.2.1.image _, by rw [affineDim_image_affineEquiv, hF.2.2]⟩

theorem isKFace_image_affineEquiv_iff (e : E ≃ᵃ[ℝ] E') (P F : Set E) (k : ℕ) :
    IsKFace (e '' P) k (e '' F) ↔ IsKFace P k F := by
  rw [isKFace_iff, isKFace_iff, isFace_image_affineEquiv_iff, Set.image_nonempty,
    affineDim_image_affineEquiv]

/-- Affine equivalences preserve facets. -/
theorem IsFacet.image_affineEquiv {P F : Set E} (hF : IsFacet P F) (e : E ≃ᵃ[ℝ] E') :
    IsFacet (e '' P) (e '' F) := by
  rw [isFacet_iff] at hF ⊢
  exact ⟨hF.1.image_affineEquiv e, hF.2.1.image _, fun h ↦ hF.2.2.1 (e.injective.image_injective h),
    by rw [affineDim_image_affineEquiv, affineDim_image_affineEquiv, hF.2.2.2]⟩

theorem isFacet_image_affineEquiv_iff (e : E ≃ᵃ[ℝ] E') (P F : Set E) :
    IsFacet (e '' P) (e '' F) ↔ IsFacet P F := by
  rw [isFacet_iff, isFacet_iff, isFace_image_affineEquiv_iff, Set.image_nonempty,
    e.injective.image_injective.ne_iff, affineDim_image_affineEquiv, affineDim_image_affineEquiv]

/-- Affine equivalences preserve edges. -/
theorem IsEdge.image_affineEquiv {P F : Set E} (hF : IsEdge P F) (e : E ≃ᵃ[ℝ] E') :
    IsEdge (e '' P) (e '' F) := by rw [isEdge_iff] at hF ⊢; exact hF.image_affineEquiv e

theorem isEdge_image_affineEquiv_iff (e : E ≃ᵃ[ℝ] E') (P F : Set E) :
    IsEdge (e '' P) (e '' F) ↔ IsEdge P F := by
  rw [isEdge_iff, isEdge_iff, isKFace_image_affineEquiv_iff]

end AffineEquivNormed

/-! ### Face numbers and face polynomials -/

section FacePolyBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The **number of `k`-faces** $f_k(Q)$ of a subset `Q`: the cardinality of the set of all
nonempty faces of `Q` of affine dimension `k`. -/
noncomputable def faceCount (Q : Set E) (k : ℕ) : ℕ := Nat.card {F : Set E // IsKFace Q k F}

theorem faceCount_def (Q : Set E) (k : ℕ) :
    faceCount Q k = Nat.card {F : Set E // IsKFace Q k F} := rfl

@[simp] theorem faceCount_empty (k : ℕ) : faceCount (∅ : Set E) k = 0 := by
  rw [faceCount_def]
  have : IsEmpty {F : Set E // IsKFace (∅ : Set E) k F} :=
    ⟨fun ⟨_, hF⟩ ↦ by rw [isKFace_iff] at hF; obtain ⟨x, hx⟩ := hF.2.1; exact hF.1.subset hx⟩
  exact Nat.card_of_isEmpty

/-- In a finite-dimensional space, `Q` has no `k`-faces for `k > affineDim Q`. -/
theorem faceCount_eq_zero_of_gt [FiniteDimensional ℝ E] {Q : Set E} {k : ℕ}
    (hk : affineDim Q < k) : faceCount Q k = 0 := by
  rw [faceCount_def]
  have : IsEmpty {F : Set E // IsKFace Q k F} :=
    ⟨fun ⟨_, hF⟩ ↦ by rw [isKFace_iff] at hF; have := affineDim_mono hF.1.subset; omega⟩
  exact Nat.card_of_isEmpty

/-- The **face polynomial** $F_Q(t) = \sum_{k=0}^{\dim Q} f_k(Q)\, t^k \in \mathbb{Z}[t]$ of a
subset `Q`. -/
noncomputable def facePoly (Q : Set E) : ℤ[X] :=
  ∑ k ∈ Finset.range (affineDim Q + 1), Polynomial.C (faceCount Q k : ℤ) * Polynomial.X ^ k

theorem facePoly_def (Q : Set E) :
    facePoly Q =
      ∑ k ∈ Finset.range (affineDim Q + 1), Polynomial.C (faceCount Q k : ℤ) * Polynomial.X ^ k :=
  rfl

@[simp] theorem facePoly_empty : facePoly (∅ : Set E) = 0 := by simp [facePoly_def]

@[simp, grind =] theorem coeff_facePoly_of_le {Q : Set E} {k : ℕ} (hk : k ≤ affineDim Q) :
    (facePoly Q).coeff k = (faceCount Q k : ℤ) := by
  rw [facePoly_def, Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq _ k (fun j ↦ (faceCount Q j : ℤ))]; simp [Nat.lt_succ_of_le hk]

theorem coeff_facePoly_of_gt {Q : Set E} {k : ℕ} (hk : affineDim Q < k) :
    (facePoly Q).coeff k = 0 := by
  rw [facePoly_def, Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq _ k (fun j ↦ (faceCount Q j : ℤ))]
  have hnot : k ∉ Finset.range (affineDim Q + 1) := by rw [Finset.mem_range]; omega
  simp [hnot]

/-- In a finite-dimensional space, `(facePoly Q).coeff k = (faceCount Q k : ℤ)` for all `k`. -/
theorem coeff_facePoly [FiniteDimensional ℝ E] (Q : Set E) (k : ℕ) :
    (facePoly Q).coeff k = (faceCount Q k : ℤ) := by
  by_cases hk : k ≤ affineDim Q
  · exact coeff_facePoly_of_le hk
  · rw [coeff_facePoly_of_gt (by omega), faceCount_eq_zero_of_gt (by omega), Nat.cast_zero]

/-- The natural degree of `facePoly Q` is at most `affineDim Q`. -/
theorem natDegree_facePoly_le (Q : Set E) : (facePoly Q).natDegree ≤ affineDim Q :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_facePoly_of_gt hk

end FacePolyBasic

section FacePolyNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite set of all nonempty faces of a convex polytope `Q`. -/
noncomputable def IsPolytope.nonemptyFacesFinset {Q : Set E} (hQ : IsPolytope Q) : Finset (Set E) :=
  (hQ.finite_faces.subset (t := {F : Set E | IsFace Q F ∧ F.Nonempty}) fun _ h ↦ h.1).toFinset

theorem IsPolytope.nonemptyFacesFinset_def {Q : Set E} (hQ : IsPolytope Q) :
    hQ.nonemptyFacesFinset =
      (hQ.finite_faces.subset (t := {F : Set E | IsFace Q F ∧ F.Nonempty})
        fun _ h ↦ h.1).toFinset := rfl

@[simp, grind =] theorem IsPolytope.mem_nonemptyFacesFinset_iff {Q F : Set E} (hQ : IsPolytope Q) :
    F ∈ hQ.nonemptyFacesFinset ↔ IsFace Q F ∧ F.Nonempty := by
  rw [IsPolytope.nonemptyFacesFinset_def, Set.Finite.mem_toFinset]; rfl

variable [FiniteDimensional ℝ E]

/-- A nonempty convex set in a finite-dimensional real normed space has a unique face of full
affine dimension (itself). -/
theorem faceCount_affineDim_eq_one {Q : Set E} (hQ : Convex ℝ Q) (hQne : Q.Nonempty) :
    faceCount Q (affineDim Q) = 1 := by
  rw [faceCount_def]
  have : Unique {F : Set E // IsKFace Q (affineDim Q) F} :=
    { default := ⟨Q, isKFace_iff.mpr ⟨isFace_self Q, hQne, rfl⟩⟩
      uniq := fun ⟨F, hF⟩ ↦ Subtype.ext <| by
        rw [isKFace_iff] at hF; by_contra hne
        have := affineDim_lt_of_isFace_ne hQ hF.1 hF.2.1 hne; omega }
  exact Nat.card_unique

/-- For a nonempty convex set `Q`, `facePoly Q` has degree exactly `affineDim Q`. -/
theorem natDegree_facePoly_eq {Q : Set E} (hQ : Convex ℝ Q) (hQne : Q.Nonempty) :
    (facePoly Q).natDegree = affineDim Q := by
  refine le_antisymm (natDegree_facePoly_le Q) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_facePoly_of_le le_rfl, faceCount_affineDim_eq_one hQ hQne]; norm_num

/-- For a convex polytope `Q`, the number of `0`-faces equals the number of extreme points of `Q`.
-/
theorem faceCount_zero_eq_card_extremePoints {Q : Set E} (hQ : IsPolytope Q) :
    faceCount Q 0 = Nat.card (Q.extremePoints ℝ) := by
  rw [faceCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨F, hF⟩ ↦ let hF' := isKFace_iff.mp hF
        ⟨hF'.2.1.some, by
          have hsub := affineDim_eq_zero_iff_subsingleton.mp hF'.2.2
          have hFeq : F = {hF'.2.1.some} := Subset.antisymm
            (fun y hy ↦ mem_singleton_iff.mpr (hsub hy hF'.2.1.some_mem))
            (singleton_subset_iff.mpr hF'.2.1.some_mem)
          exact exposedPoints_subset_extremePoints
            (mem_exposedPoints_iff_exposed_singleton.mpr (hFeq ▸ hF'.1))⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨{x}, isKFace_iff.mpr ⟨(hQ.isFace_iff_isExtreme (convex_singleton x)).mpr
          (isExtreme_singleton.mpr hx), singleton_nonempty x, affineDim_singleton x⟩⟩
      left_inv := fun ⟨F, hF⟩ ↦ Subtype.ext <| by
        have hF' := isKFace_iff.mp hF; have hsub := affineDim_eq_zero_iff_subsingleton.mp hF'.2.2
        exact Subset.antisymm (singleton_subset_iff.mpr hF'.2.1.some_mem)
          (fun y hy ↦ mem_singleton_iff.mpr (hsub hy hF'.2.1.some_mem))
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by simpa using (singleton_nonempty x).some_mem) }

@[simp] theorem facePoly_singleton (x : E) : facePoly ({x} : Set E) = 1 := by
  ext k; rw [coeff_facePoly]
  cases k with
  | zero =>
    have h1 : faceCount ({x} : Set E) 0 = 1 := by
      simpa [affineDim_singleton] using
        faceCount_affineDim_eq_one (convex_singleton x) (singleton_nonempty x)
    simp [h1]
  | succ m =>
    have h0 : faceCount ({x} : Set E) (m + 1) = 0 :=
      faceCount_eq_zero_of_gt (by rw [affineDim_singleton]; omega)
    simp [h0, Polynomial.coeff_one]

/-- The face polynomial of a convex polytope `Q` equals the sum of `X ^ affineDim F` over all
nonempty faces `F` of `Q`. -/
theorem facePoly_eq_sum_nonemptyFaces {Q : Set E} (hQ : IsPolytope Q) :
    facePoly Q = ∑ F ∈ hQ.nonemptyFacesFinset, (Polynomial.X : ℤ[X]) ^ affineDim F := by
  classical
  ext k; rw [coeff_facePoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]; rw [Finset.sum_boole]; norm_cast
  let S := hQ.nonemptyFacesFinset.filter (fun F ↦ k = affineDim F)
  change faceCount Q k = S.card
  rw [faceCount_def, ← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun ⟨F, hF⟩ ↦ ⟨F, Finset.mem_filter.mpr
        ⟨hQ.mem_nonemptyFacesFinset_iff.mpr ⟨(isKFace_iff.mp hF).1, (isKFace_iff.mp hF).2.1⟩,
         (isKFace_iff.mp hF).2.2.symm⟩⟩
      invFun := fun ⟨F, hF⟩ ↦ ⟨F, isKFace_iff.mpr
        ⟨(hQ.mem_nonemptyFacesFinset_iff.mp (Finset.mem_filter.mp hF).1).1,
         (hQ.mem_nonemptyFacesFinset_iff.mp (Finset.mem_filter.mp hF).1).2,
         (Finset.mem_filter.mp hF).2.symm⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Affine equivalences preserve `k`-face counts. -/
theorem faceCount_image_affineEquiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃ᵃ[ℝ] E') (Q : Set E) (k : ℕ) : faceCount (e '' Q) k = faceCount Q k := by
  have : FiniteDimensional ℝ E' := e.linear.finiteDimensional
  have hsymm (s : Set E) : e.symm '' (e '' s) = s := by rw [← Set.image_comp]; simp
  have hf (s : Set E') : e '' (e.symm '' s) = s := by rw [← Set.image_comp]; simp
  rw [faceCount_def, faceCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨G, hG⟩ ↦
        ⟨e.symm '' G, by have h := hG.image_affineEquiv e.symm; rwa [hsymm] at h⟩
      invFun := fun ⟨F, hF⟩ ↦ ⟨e '' F, hF.image_affineEquiv e⟩
      left_inv := fun ⟨G, _⟩ ↦ Subtype.ext (hf G)
      right_inv := fun ⟨F, _⟩ ↦ Subtype.ext (hsymm F) }

/-- Affine equivalences preserve the face polynomial. -/
theorem facePoly_image_affineEquiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃ᵃ[ℝ] E') (Q : Set E) : facePoly (e '' Q) = facePoly Q := by
  rw [facePoly_def, facePoly_def, affineDim_image_affineEquiv]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [faceCount_image_affineEquiv]

end FacePolyNormed

/-! ### Unimodular equivalence -/

section Unimodular

/-- Two subsets `P ⊆ (ι₁ → ℝ)` and `Q ⊆ (ι₂ → ℝ)` are **unimodularly equivalent** if there is an
affine equivalence `e : (ι₁ → ℝ) ≃ᵃ[ℝ] (ι₂ → ℝ)` carrying `P` onto `Q`, whose linear part restricts
to an additive isomorphism `L : (ι₁ → ℤ) ≃+ (ι₂ → ℤ)` and whose translation `e 0` is an integer
vector. -/
def UnimodularlyEquivalent {ι₁ ι₂ : Type*}
    (P : Set (ι₁ → ℝ)) (Q : Set (ι₂ → ℝ)) : Prop :=
  ∃ (e : (ι₁ → ℝ) ≃ᵃ[ℝ] (ι₂ → ℝ)) (L : (ι₁ → ℤ) ≃+ (ι₂ → ℤ)) (w : ι₂ → ℤ),
    (∀ z : ι₁ → ℤ, e.linear (fun i ↦ (z i : ℝ)) = fun j ↦ (L z j : ℝ)) ∧
    e 0 = (fun j ↦ (w j : ℝ)) ∧ e '' P = Q

theorem unimodularlyEquivalent_def {ι₁ ι₂ : Type*}
    (P : Set (ι₁ → ℝ)) (Q : Set (ι₂ → ℝ)) :
    UnimodularlyEquivalent P Q =
      (∃ (e : (ι₁ → ℝ) ≃ᵃ[ℝ] (ι₂ → ℝ)) (L : (ι₁ → ℤ) ≃+ (ι₂ → ℤ)) (w : ι₂ → ℤ),
        (∀ z : ι₁ → ℤ, e.linear (fun i ↦ (z i : ℝ)) = fun j ↦ (L z j : ℝ)) ∧
        e 0 = (fun j ↦ (w j : ℝ)) ∧ e '' P = Q) := rfl

@[simp] theorem UnimodularlyEquivalent.refl {ι : Type*} (P : Set (ι → ℝ)) :
    UnimodularlyEquivalent P P :=
  ⟨AffineEquiv.refl ℝ _, AddEquiv.refl _, 0, fun _ ↦ rfl, by ext; simp, Set.image_id P⟩

/-- Unimodular equivalence is symmetric. -/
theorem UnimodularlyEquivalent.symm {ι₁ ι₂ : Type*}
    {P : Set (ι₁ → ℝ)} {Q : Set (ι₂ → ℝ)} (h : UnimodularlyEquivalent P Q) :
    UnimodularlyEquivalent Q P := by
  obtain ⟨e, L, w, hL, hw, hPQ⟩ := h
  refine ⟨e.symm, L.symm, -L.symm w, fun z ↦ ?_, ?_, by rw [← hPQ, ← Set.image_comp]; simp⟩
  · apply e.linear.injective
    simpa [LinearEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] using (hL (L.symm z)).symm
  · apply e.injective
    have h0 : e (fun i ↦ ((-L.symm w) i : ℝ)) = e.linear (fun i ↦ ((-L.symm w) i : ℝ)) + e 0 := by
      simpa [vadd_eq_add] using e.map_vadd (0 : ι₁ → ℝ) (fun i ↦ ((-L.symm w) i : ℝ))
    rw [e.apply_symm_apply, h0, hL (-L.symm w), hw]; ext j; simp

/-- Unimodular equivalence is transitive. -/
theorem UnimodularlyEquivalent.trans {ι₁ ι₂ ι₃ : Type*}
    {P : Set (ι₁ → ℝ)} {Q : Set (ι₂ → ℝ)} {R : Set (ι₃ → ℝ)}
    (h₁ : UnimodularlyEquivalent P Q) (h₂ : UnimodularlyEquivalent Q R) :
    UnimodularlyEquivalent P R := by
  obtain ⟨e₁, L₁, w₁, hL₁, hw₁, hPQ⟩ := h₁; obtain ⟨e₂, L₂, w₂, hL₂, hw₂, hQR⟩ := h₂
  refine ⟨e₁.trans e₂, L₁.trans L₂, L₂ w₁ + w₂, fun z ↦ ?_, ?_,
    by rw [← hQR, ← hPQ, ← Set.image_comp]; rfl⟩
  · change e₂.linear (e₁.linear (fun i ↦ (z i : ℝ))) = fun k ↦ (L₂ (L₁ z) k : ℝ)
    rw [hL₁ z, hL₂ (L₁ z)]
  · change e₂ (e₁ 0) = fun k ↦ ((L₂ w₁ + w₂) k : ℝ)
    have h0 : e₂ (e₁ 0) = e₂.linear (e₁ 0) + e₂ 0 := by
      simpa [vadd_eq_add] using e₂.map_vadd (0 : ι₂ → ℝ) (e₁ 0)
    rw [h0, hw₁, hL₂ w₁, hw₂]; ext k; simp

/-- Unimodularly equivalent sets have equal `k`-face counts. -/
theorem UnimodularlyEquivalent.faceCount_eq {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {P : Set (ι₁ → ℝ)} {Q : Set (ι₂ → ℝ)} (h : UnimodularlyEquivalent P Q) (k : ℕ) :
    faceCount P k = faceCount Q k := by
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  obtain ⟨e, -, -, -, -, rfl⟩ := h; exact (faceCount_image_affineEquiv e P k).symm

/-- Unimodularly equivalent sets have the same face polynomial. -/
theorem UnimodularlyEquivalent.facePoly_eq {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {P : Set (ι₁ → ℝ)} {Q : Set (ι₂ → ℝ)} (h : UnimodularlyEquivalent P Q) :
    facePoly P = facePoly Q := by
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  obtain ⟨e, -, -, -, -, rfl⟩ := h; exact (facePoly_image_affineEquiv e P).symm

/-- Matrix characterization of unimodular equivalence on `ι → ℝ`: `P` and `Q` are unimodularly
equivalent iff `Q` is the image of `P` under `x ↦ M.map Int.cast *ᵥ x + w` with `M ∈ GL_ι(ℤ)`
(`IsUnit M.det`) and `w : ι → ℤ`. -/
theorem unimodularlyEquivalent_iff_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Set (ι → ℝ)} :
    UnimodularlyEquivalent P Q ↔
      ∃ (M : Matrix ι ι ℤ) (w : ι → ℤ), IsUnit M.det ∧
        Q = (fun x ↦ M.map Int.cast *ᵥ x + fun i ↦ (w i : ℝ)) '' P := by
  constructor
  · rintro ⟨e, L, w, hL, hw, hPQ⟩
    let M : Matrix ι ι ℤ := LinearMap.toMatrix' L.toIntLinearEquiv.toLinearMap
    let N : Matrix ι ι ℤ := LinearMap.toMatrix' L.toIntLinearEquiv.symm.toLinearMap
    have hMN : M * N = 1 := by
      dsimp [M, N]; rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe,
        LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    have hagree : e.linear.toLinearMap = Matrix.mulVecLin (M.map Int.cast) := by
      refine (Pi.basisFun ℝ ι).ext fun j ↦ ?_
      simp only [Pi.basisFun_apply, LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply]
      have hsing : Pi.single j (1 : ℝ) = fun i ↦ (((Pi.single j (1 : ℤ) : ι → ℤ) i) : ℝ) := by
        ext i; by_cases hij : i = j <;> simp [hij]
      conv_lhs => rw [hsing, hL (Pi.single j 1)]
      ext i; simp [M, Matrix.mulVec_single, LinearMap.toMatrix'_apply]
    refine ⟨M, w, isUnit_iff_exists_inv.mpr ⟨N.det, by rw [← Matrix.det_mul, hMN, Matrix.det_one]⟩,
      ?_⟩
    rw [← hPQ]; congr 1; funext x
    have h0 : e x = e.linear x + e 0 := by simpa [vadd_eq_add] using e.map_vadd (0 : ι → ℝ) x
    have hlin : e.linear x = M.map Int.cast *ᵥ x := LinearMap.congr_fun hagree x
    rw [h0, hlin, hw]
  · rintro ⟨M, w, hunit, hQ⟩
    have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
    have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
    let L : (ι → ℤ) ≃+ (ι → ℤ) :=
      { toFun := fun z ↦ M *ᵥ z, invFun := fun z ↦ M⁻¹ *ᵥ z
        left_inv := fun z ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
        right_inv := fun z ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
        map_add' := fun z₁ z₂ ↦ Matrix.mulVec_add M z₁ z₂ }
    let MR : Matrix ι ι ℝ := M.map Int.cast; let NR : Matrix ι ι ℝ := M⁻¹.map Int.cast
    have hcm (A B : Matrix ι ι ℤ) :
        A.map (Int.cast : ℤ → ℝ) * B.map Int.cast = (A * B).map Int.cast := by
      ext i j; simp [Matrix.mul_apply]
    have hc1 : (1 : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hMRNR : MR * NR = 1 := by rw [hcm, hMN, hc1]
    have hNRMR : NR * MR = 1 := by rw [hcm, hNM, hc1]
    let le : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
      { toFun := fun x ↦ MR *ᵥ x, invFun := fun x ↦ NR *ᵥ x
        left_inv := fun x ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hNRMR, Matrix.one_mulVec]
        right_inv := fun x ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hMRNR, Matrix.one_mulVec]
        map_add' := fun x₁ x₂ ↦ Matrix.mulVec_add MR x₁ x₂
        map_smul' := fun c x ↦ Matrix.mulVec_smul MR c x }
    let e : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ) :=
      le.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (ι → ℝ) (fun i ↦ (w i : ℝ)))
    refine ⟨e, L, w, fun z ↦ ?_, by change (fun i ↦ (w i : ℝ)) + MR *ᵥ 0 = _; simp, ?_⟩
    · change MR *ᵥ (fun i ↦ (z i : ℝ)) = fun j ↦ ((M *ᵥ z) j : ℝ)
      ext j; simp [MR, Matrix.mulVec, dotProduct]
    · rw [hQ]; congr 1; funext x
      change (fun i ↦ (w i : ℝ)) + MR *ᵥ x = MR *ᵥ x + fun i ↦ (w i : ℝ); exact add_comm _ _

end Unimodular

/-! ### Pyramids and the pyramid face-polynomial formula -/

section PyramidAlg

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **pyramid** over a base set `Q` with apex `o`: `convexHull ℝ (insert o Q)`. -/
def pyramid (Q : Set E) (o : E) : Set E := convexHull ℝ (insert o Q)

theorem pyramid_def (Q : Set E) (o : E) : pyramid Q o = convexHull ℝ (insert o Q) := rfl

theorem subset_pyramid (Q : Set E) (o : E) : Q ⊆ pyramid Q o :=
  (subset_insert o Q).trans (subset_convexHull ℝ _)

theorem apex_mem_pyramid (Q : Set E) (o : E) : o ∈ pyramid Q o :=
  subset_convexHull ℝ _ (mem_insert o Q)

theorem convex_pyramid (Q : Set E) (o : E) : Convex ℝ (pyramid Q o) := convex_convexHull ℝ _

@[simp] theorem pyramid_empty (o : E) : pyramid (∅ : Set E) o = {o} := by
  rw [pyramid_def, insert_empty_eq, convexHull_singleton]

/-- Explicit description of `pyramid Q o` for nonempty convex `Q`: every point is a convex
combination `(1 - t) • q + t • o` with `t ∈ [0, 1]` and `q ∈ Q`. -/
theorem mem_pyramid_iff {Q : Set E} (hQ : Convex ℝ Q) (hQne : Q.Nonempty) {o x : E} :
    x ∈ pyramid Q o ↔ ∃ t ∈ Icc (0 : ℝ) 1, ∃ q ∈ Q, x = (1 - t) • q + t • o := by
  refine ⟨fun hx ↦ ?_, fun ⟨t, ht, q, hq, hxeq⟩ ↦ hxeq ▸ (convex_pyramid Q o)
      (subset_pyramid Q o hq) (apex_mem_pyramid Q o) (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)⟩
  have hSconv : Convex ℝ {y | ∃ t ∈ Icc (0 : ℝ) 1, ∃ q ∈ Q, y = (1 - t) • q + t • o} := by
    rintro y₁ ⟨t₁, ht₁, q₁, hq₁, rfl⟩ y₂ ⟨t₂, ht₂, q₂, hq₂, rfl⟩ a b ha hb hab
    let t : ℝ := a * t₁ + b * t₂
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩
    by_cases ht1 : 1 - t = 0
    · have h1 : a * (1 - t₁) = 0 := by nlinarith [ht₁.2, ht₂.2]
      have h2 : b * (1 - t₂) = 0 := by nlinarith [ht₁.2, ht₂.2]
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, q₁, hq₁, ?_⟩
      rw [show a • ((1 - t₁) • q₁ + t₁ • o) + b • ((1 - t₂) • q₂ + t₂ • o) =
            (a * (1 - t₁)) • q₁ + (b * (1 - t₂)) • q₂ + t • o by
          simp only [t, smul_add, smul_smul, add_smul]; abel, h1, h2, show t = 1 by linarith]; simp
    · have h1t_pos : 0 < 1 - t := lt_of_le_of_ne (sub_nonneg.mpr ht_mem.2) (Ne.symm ht1)
      let u : ℝ := a * (1 - t₁) / (1 - t); let v : ℝ := b * (1 - t₂) / (1 - t)
      have huv : u + v = 1 := by
        dsimp [u, v, t]; rw [← add_div, div_eq_one_iff_eq h1t_pos.ne']; nlinarith
      refine ⟨t, ht_mem, u • q₁ + v • q₂,
        hQ hq₁ hq₂ (div_nonneg (mul_nonneg ha (sub_nonneg.mpr ht₁.2)) h1t_pos.le)
          (div_nonneg (mul_nonneg hb (sub_nonneg.mpr ht₂.2)) h1t_pos.le) huv, ?_⟩
      have hmu : (1 - t) * u = a * (1 - t₁) := mul_div_cancel₀ _ h1t_pos.ne'
      have hmv : (1 - t) * v = b * (1 - t₂) := mul_div_cancel₀ _ h1t_pos.ne'
      simp only [smul_add, smul_smul, hmu, hmv, t, add_smul]; abel
  refine convexHull_min ?_ hSconv hx
  rintro y (rfl | hyQ)
  · obtain ⟨q₀, hq₀⟩ := hQne; exact ⟨1, ⟨zero_le_one, le_rfl⟩, q₀, hq₀, by simp⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, y, hyQ, by simp⟩

/-- The pyramid over a convex polytope is again a convex polytope. -/
theorem isPolytope_pyramid {Q : Set E} (hQ : IsPolytope Q) (o : E) : IsPolytope (pyramid Q o) := by
  classical
  obtain ⟨S, rfl⟩ := hQ; refine ⟨insert o S, ?_⟩; rw [Finset.coe_insert, pyramid_def]
  exact Subset.antisymm (convexHull_mono (insert_subset_insert (subset_convexHull ℝ _)))
    (convexHull_min (insert_subset (subset_convexHull ℝ _ (mem_insert o _))
      (convexHull_mono (subset_insert o _))) (convex_convexHull ℝ _))

/-- If `Q` is nonempty and `o ∉ affineSpan ℝ Q`, then `affineDim (pyramid Q o) = affineDim Q + 1`.
-/
theorem affineDim_pyramid [FiniteDimensional ℝ E] {Q : Set E} (hQne : Q.Nonempty)
    {o : E} (ho : o ∉ affineSpan ℝ Q) : affineDim (pyramid Q o) = affineDim Q + 1 := by
  obtain ⟨q₀, hq₀⟩ := hQne
  have hvec_hull : vectorSpan ℝ (pyramid Q o) = vectorSpan ℝ (insert o Q) := by
    rw [pyramid_def, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  have hvec_eq : vectorSpan ℝ (insert o Q) = vectorSpan ℝ Q ⊔ Submodule.span ℝ {o - q₀} := by
    refine le_antisymm ?_
      (sup_le (vectorSpan_mono ℝ (subset_insert o Q)) (Submodule.span_le.mpr ?_))
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩; dsimp only
      rcases hx with hx_eq | hxQ <;> rcases hy with hy_eq | hyQ
      · simp [hx_eq, hy_eq]
      · rw [hx_eq, show o -ᵥ y = (q₀ - y) + (o - q₀) by simp [vsub_eq_sub]]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hq₀ hyQ))
          (Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _)))
      · rw [hy_eq, show x -ᵥ o = (x - q₀) + -(o - q₀) by simp [vsub_eq_sub]]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hxQ hq₀))
          (Submodule.mem_sup_right (Submodule.neg_mem _ (Submodule.subset_span (mem_singleton _))))
      · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hxQ hyQ)
    · rintro _ rfl; exact vsub_mem_vectorSpan ℝ (mem_insert o Q) (mem_insert_of_mem o hq₀)
  have hnot : o - q₀ ∉ vectorSpan ℝ Q := fun hmem ↦ ho <| by
    have h := AffineSubspace.vadd_mem_of_mem_direction
      (direction_affineSpan ℝ Q ▸ hmem) (subset_affineSpan ℝ Q hq₀)
    rwa [vadd_eq_add, sub_add_cancel] at h
  have hne0 : o - q₀ ≠ 0 := fun h ↦ hnot (h ▸ (vectorSpan ℝ Q).zero_mem)
  have hinf : vectorSpan ℝ Q ⊓ Submodule.span ℝ {o - q₀} = ⊥ := by
    rw [eq_bot_iff]; rintro v ⟨hvQ, hvsp⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvsp
    rw [Submodule.mem_bot]; by_contra hc; have hc0 : c ≠ 0 := fun h ↦ hc (by rw [h, zero_smul])
    exact hnot (by simpa [inv_smul_smul₀ hc0] using (vectorSpan ℝ Q).smul_mem c⁻¹ hvQ)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ Q) (Submodule.span ℝ {o - q₀})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne0] at hsum
  rw [affineDim_def, affineDim_def, hvec_hull, hvec_eq, hsum]

end PyramidAlg

section PyramidFaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_height_functional {Q : Set E} (hQne : Q.Nonempty)
    {o : E} (ho : o ∉ affineSpan ℝ Q) :
    ∃ (φ : StrongDual ℝ E) (d : ℝ), (∀ q ∈ Q, φ q = d) ∧ φ o = d + 1 := by
  obtain ⟨q₀, hq₀⟩ := hQne
  have hnot : o - q₀ ∉ vectorSpan ℝ Q := fun hmem ↦ ho <| by
    have h := AffineSubspace.vadd_mem_of_mem_direction
      (direction_affineSpan ℝ Q ▸ hmem) (subset_affineSpan ℝ Q hq₀)
    rwa [vadd_eq_add, sub_add_cancel] at h
  obtain ⟨f, hfv, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  let φ : StrongDual ℝ E := ((f (o - q₀))⁻¹ • f).toContinuousLinearMap
  refine ⟨φ, φ q₀, fun q hq ↦ ?_, ?_⟩
  · have hfq : f (q - q₀) = 0 := by
      simpa [vsub_eq_sub] using LinearMap.mem_ker.mp (hker (vsub_mem_vectorSpan ℝ hq hq₀))
    have h0 : φ (q - q₀) = 0 := by change (f (o - q₀))⁻¹ * f (q - q₀) = 0; rw [hfq, mul_zero]
    rw [map_sub, sub_eq_zero] at h0; exact h0
  · have h1 : φ (o - q₀) = 1 := by
      change (f (o - q₀))⁻¹ * f (o - q₀) = 1; exact inv_mul_cancel₀ hfv
    rw [map_sub] at h1; linarith

private lemma exists_shifted_exposing_functional {Q F : Set E} (hQne : Q.Nonempty)
    {o : E} (ho : o ∉ affineSpan ℝ Q) (hF : IsFace Q F) (hFne : F.Nonempty) (δ : ℝ) :
    ∃ (l' : StrongDual ℝ E) (M : ℝ),
      (∀ q ∈ Q, l' q ≤ M) ∧ (∀ q ∈ Q, l' q = M ↔ q ∈ F) ∧ l' o = M - δ := by
  obtain ⟨φ, d, hφQ, hφo⟩ := exists_height_functional hQne ho
  obtain ⟨l, hFl⟩ := hF hFne; have ⟨q₁, hq₁F⟩ := hFne
  have hq₁_pair : q₁ ∈ Q ∧ ∀ y ∈ Q, l y ≤ l q₁ := by rwa [hFl] at hq₁F
  let c : ℝ := l q₁; let l' : StrongDual ℝ E := l + (c - δ - l o) • φ
  let M : ℝ := c + (c - δ - l o) * d
  refine ⟨l', M, fun q hq ↦ ?_, fun q hq ↦ ?_, ?_⟩
  · change l q + (c - δ - l o) * φ q ≤ M; rw [hφQ q hq]; dsimp [M, c]; linarith [hq₁_pair.2 q hq]
  · change l q + (c - δ - l o) * φ q = M ↔ q ∈ F; rw [hφQ q hq, hFl]
    exact ⟨fun heq ↦ ⟨hq, fun y hy ↦ by dsimp [M, c] at heq; linarith [hq₁_pair.2 y hy]⟩,
      fun ⟨_, hmax⟩ ↦ by dsimp [M, c]; linarith [hq₁_pair.2 q hq, hmax q₁ hq₁_pair.1]⟩
  · change l o + (c - δ - l o) * φ o = M - δ; rw [hφo]; dsimp [M]; ring

/-- If `F` is a face of a nonempty convex set `Q` and `o ∉ affineSpan ℝ Q`, then `F` is also a
face of `pyramid Q o`. -/
theorem isFace_of_isFace_base_pyramid {Q F : Set E} (hQ : Convex ℝ Q) (hQne : Q.Nonempty)
    {o : E} (ho : o ∉ affineSpan ℝ Q) (hF : IsFace Q F) : IsFace (pyramid Q o) F := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact isFace_empty _
  obtain ⟨l', M, hl'Q, hl'Q_eq, hl'o⟩ := exists_shifted_exposing_functional hQne ho hF hFne 1
  have ⟨q₁, hq₁F⟩ := hFne; intro _; refine ⟨l', ?_⟩; ext x; simp only [mem_ofPred_eq]
  refine ⟨fun hxF ↦ ⟨subset_pyramid Q o (hF.subset hxF), fun y hy ↦ ?_⟩, fun ⟨hxP, hmax⟩ ↦ ?_⟩
  · obtain ⟨s, hs, r, hr, rfl⟩ := (mem_pyramid_iff hQ hQne).mp hy
    rw [(hl'Q_eq x (hF.subset hxF)).mpr hxF, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hl'o]; nlinarith [hl'Q r hr, hs.1, hs.2]
  · obtain ⟨t, ht, q, hq, rfl⟩ := (mem_pyramid_iff hQ hQne).mp hxP
    have hge : M ≤ l' ((1 - t) • q + t • o) :=
      ((hl'Q_eq q₁ (hF.subset hq₁F)).mpr hq₁F) ▸ hmax q₁ (subset_pyramid Q o (hF.subset hq₁F))
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hl'o] at hge
    have ht0 : t = 0 := le_antisymm (by nlinarith [hl'Q q hq, ht.1, ht.2]) ht.1
    rw [ht0] at hge ⊢; simp only [sub_zero, one_mul, zero_mul, add_zero] at hge
    simpa using (hl'Q_eq q hq).mp (le_antisymm (hl'Q q hq) hge)

/-- The base `Q` is a face of `pyramid Q o` whenever `Q` is convex and nonempty and
`o ∉ affineSpan ℝ Q`. -/
theorem isFace_base_pyramid {Q : Set E} (hQ : Convex ℝ Q) (hQne : Q.Nonempty)
    {o : E} (ho : o ∉ affineSpan ℝ Q) : IsFace (pyramid Q o) Q :=
  isFace_of_isFace_base_pyramid hQ hQne ho (isFace_self Q)

/-- The apex `{o}` is a face of `pyramid Q o` whenever `Q` is convex and nonempty and
`o ∉ affineSpan ℝ Q`. -/
theorem isFace_apex_pyramid {Q : Set E} (hQ : Convex ℝ Q) (hQne : Q.Nonempty)
    {o : E} (ho : o ∉ affineSpan ℝ Q) : IsFace (pyramid Q o) {o} := by
  obtain ⟨φ, d, hφQ, hφo⟩ := exists_height_functional hQne ho
  intro _; refine ⟨φ, ?_⟩; ext x; simp only [mem_singleton_iff, mem_ofPred_eq]
  refine ⟨fun hxeq ↦ ?_, fun ⟨hxP, hmax⟩ ↦ ?_⟩
  · subst hxeq; refine ⟨apex_mem_pyramid Q x, fun y hy ↦ ?_⟩
    obtain ⟨t, ht, q, hq, rfl⟩ := (mem_pyramid_iff hQ hQne).mp hy
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφQ q hq, hφo]; linarith [ht.2]
  · obtain ⟨t, ht, q, hq, rfl⟩ := (mem_pyramid_iff hQ hQne).mp hxP
    have hle := hmax o (apex_mem_pyramid Q o)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφQ q hq, hφo] at hle
    simp [le_antisymm ht.2 (by linarith : 1 ≤ t)]

/-- If `F` is a face of a nonempty convex set `Q` and `o ∉ affineSpan ℝ Q`, then `pyramid F o` is
a face of `pyramid Q o`. -/
theorem isFace_pyramid_of_isFace {Q F : Set E} (hQ : Convex ℝ Q) (hQne : Q.Nonempty)
    {o : E} (ho : o ∉ affineSpan ℝ Q) (hF : IsFace Q F) : IsFace (pyramid Q o) (pyramid F o) := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simpa using isFace_apex_pyramid hQ hQne ho
  obtain ⟨l', M, hl'Q, hl'Q_eq, hl'o⟩ := exists_shifted_exposing_functional hQne ho hF hFne 0
  rw [sub_zero] at hl'o; intro _; refine ⟨l', ?_⟩; ext x; simp only [mem_ofPred_eq]
  refine ⟨fun hxF ↦ ?_, fun ⟨hxP, hmax⟩ ↦ ?_⟩
  · obtain ⟨t, ht, q, hq, rfl⟩ := (mem_pyramid_iff (hF.convex hQ) hFne).mp hxF
    have hl'x : l' ((1 - t) • q + t • o) = M := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        (hl'Q_eq q (hF.subset hq)).mpr hq, hl'o]; ring
    refine ⟨(mem_pyramid_iff hQ hQne).mpr ⟨t, ht, q, hF.subset hq, rfl⟩, fun y hy ↦ ?_⟩
    obtain ⟨s, hs, r, hr, rfl⟩ := (mem_pyramid_iff hQ hQne).mp hy
    rw [hl'x, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hl'o]
    nlinarith [hl'Q r hr, hs.1, hs.2]
  · obtain ⟨t, ht, q, hq, rfl⟩ := (mem_pyramid_iff hQ hQne).mp hxP
    have hge : M ≤ l' ((1 - t) • q + t • o) := hl'o ▸ hmax o (apex_mem_pyramid Q o)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hl'o] at hge
    by_cases ht1 : t = 1
    · rw [ht1, sub_self, zero_smul, one_smul, zero_add]; exact apex_mem_pyramid F o
    · have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
      have hq_eq : l' q = M := le_antisymm (hl'Q q hq) (by nlinarith)
      exact (mem_pyramid_iff (hF.convex hQ) hFne).mpr ⟨t, ht, q, (hl'Q_eq q hq).mp hq_eq, rfl⟩

/-- Intersecting `pyramid F o` with the base `Q` recovers `F` for every convex subset `F ⊆ Q`
when `o ∉ affineSpan ℝ Q`. -/
theorem pyramid_inter_base_eq {Q F : Set E} (hQne : Q.Nonempty)
    {o : E} (ho : o ∉ affineSpan ℝ Q) (hFQ : F ⊆ Q) (hFconv : Convex ℝ F) :
    pyramid F o ∩ Q = F := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · rw [pyramid_empty]; ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false,
      iff_false, not_and]; rintro rfl hxQ; exact ho (subset_affineSpan ℝ Q hxQ)
  obtain ⟨φ, d, hφQ, hφo⟩ := exists_height_functional hQne ho
  refine Subset.antisymm (fun x ⟨hxP, hxQ⟩ ↦ ?_) (subset_inter (subset_pyramid F o) hFQ)
  obtain ⟨t, _, f, hf, rfl⟩ := (mem_pyramid_iff hFconv hFne).mp hxP
  have hval := hφQ _ hxQ
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφQ f (hFQ hf), hφo] at hval
  simpa [show t = 0 by linarith] using hf

/-- **Complete face classification of a pyramid**: when `Q` is convex and nonempty and
`o ∉ affineSpan ℝ Q`, the faces of `pyramid Q o` are precisely the faces of `Q` together with the
pyramids `pyramid F o` over faces `F` of `Q` (with `F = ∅` giving the apex `{o}`). -/
theorem isFace_pyramid_iff {Q G : Set E} (hQ : Convex ℝ Q) (hQne : Q.Nonempty)
    {o : E} (ho : o ∉ affineSpan ℝ Q) :
    IsFace (pyramid Q o) G ↔ IsFace Q G ∨ ∃ F, IsFace Q F ∧ G = pyramid F o := by
  refine ⟨fun hG ↦ ?_, fun h ↦ h.elim (isFace_of_isFace_base_pyramid hQ hQne ho)
    fun ⟨_, hF, hGeq⟩ ↦ hGeq ▸ isFace_pyramid_of_isFace hQ hQne ho hF⟩
  by_cases hoG : o ∈ G
  · refine Or.inr ⟨G ∩ Q, isFace_iff.mpr ((isFace_iff.mp hG).inter_of_subset (subset_pyramid Q o)),
      Subset.antisymm (fun x hxG ↦ ?_)
        (convexHull_min (insert_subset hoG inter_subset_left) (hG.convex (convex_pyramid Q o)))⟩
    obtain ⟨t, ht, q, hq, rfl⟩ := (mem_pyramid_iff hQ hQne).mp (hG.subset hxG)
    by_cases ht1 : t = 1
    · rw [ht1, sub_self, zero_smul, one_smul, zero_add]; exact apex_mem_pyramid _ o
    · have hqG := hG.mem_left_of_Ico_combo (subset_pyramid Q o hq) (apex_mem_pyramid Q o)
        ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩ hxG
      exact (convex_pyramid (G ∩ Q) o) (subset_pyramid (G ∩ Q) o ⟨hqG, hq⟩)
        (apex_mem_pyramid (G ∩ Q) o) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  · refine Or.inl (hG.mono (subset_pyramid Q o) fun x hxG ↦ ?_)
    obtain ⟨t, ht, q, hq, rfl⟩ := (mem_pyramid_iff hQ hQne).mp (hG.subset hxG)
    by_cases ht0 : t = 0
    · simpa [ht0] using hq
    · exact False.elim (hoG (hG.mem_right_of_Ioc_combo (subset_pyramid Q o hq)
        (apex_mem_pyramid Q o) ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩ hxG))

/-- Vertex count of a pyramid over a nonempty polytope `Q` with apex `o ∉ affineSpan ℝ Q`:
`f_0(pyr(Q, o)) = f_0(Q) + 1`. -/
theorem faceCount_pyramid_zero {Q : Set E} (hQ : IsPolytope Q) (hQne : Q.Nonempty)
    {o : E} (ho : o ∉ affineSpan ℝ Q) : faceCount (pyramid Q o) 0 = faceCount Q 0 + 1 := by
  classical
  have : Finite {F : Set E // IsKFace Q 0 F} :=
    (hQ.finite_faces.subset (t := {F | IsKFace Q 0 F}) fun _ h ↦ (isKFace_iff.mp h).1).to_subtype
  have hho : o ∉ Q := fun h ↦ ho (subset_affineSpan ℝ Q h)
  rw [faceCount_def, faceCount_def, ← Nat.card_unique (α := Unit), ← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun ⟨G, hG⟩ ↦ if hoG : o ∈ G then Sum.inr () else Sum.inl ⟨G, by
        rw [isKFace_iff] at hG ⊢
        rcases (isFace_pyramid_iff hQ.convex hQne ho).mp hG.1 with hGQ | ⟨F, _, rfl⟩
        · exact ⟨hGQ, hG.2⟩
        · exact False.elim (hoG (apex_mem_pyramid F o))⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨F, hF⟩ => ⟨F, isKFace_iff.mpr
            ⟨isFace_of_isFace_base_pyramid hQ.convex hQne ho (isKFace_iff.mp hF).1,
              (isKFace_iff.mp hF).2⟩⟩
        | Sum.inr () => ⟨{o}, isKFace_iff.mpr
            ⟨isFace_apex_pyramid hQ.convex hQne ho, singleton_nonempty o, affineDim_singleton o⟩⟩
      left_inv := fun ⟨G, hG⟩ ↦ by
        dsimp only; split_ifs with hoG
        · apply Subtype.ext; dsimp only
          have hsub := affineDim_eq_zero_iff_subsingleton.mp (isKFace_iff.mp hG).2.2
          exact Subset.antisymm (singleton_subset_iff.mpr hoG)
            (fun y hy ↦ mem_singleton_iff.mpr (hsub hy hoG))
        · rfl
      right_inv := fun s ↦ by
        rcases s with ⟨F, hF⟩ | ⟨⟩
        · have hoF : o ∉ F := fun h ↦ hho ((isKFace_iff.mp hF).1.subset h); simp [hoF]
        · simp }

/-- Positive-dimension face count of a pyramid over a nonempty polytope `Q` with apex
`o ∉ affineSpan ℝ Q`: `f_{k+1}(pyr(Q, o)) = f_{k+1}(Q) + f_k(Q)`. -/
theorem faceCount_pyramid_succ {Q : Set E} (hQ : IsPolytope Q) (hQne : Q.Nonempty)
    {o : E} (ho : o ∉ affineSpan ℝ Q) (k : ℕ) :
    faceCount (pyramid Q o) (k + 1) = faceCount Q (k + 1) + faceCount Q k := by
  classical
  have : Finite {F : Set E // IsKFace Q (k + 1) F} :=
    (hQ.finite_faces.subset (t := {F | IsKFace Q (k + 1) F})
      fun _ h ↦ (isKFace_iff.mp h).1).to_subtype
  have : Finite {F : Set E // IsKFace Q k F} :=
    (hQ.finite_faces.subset (t := {F | IsKFace Q k F}) fun _ h ↦ (isKFace_iff.mp h).1).to_subtype
  have hho : o ∉ Q := fun h ↦ ho (subset_affineSpan ℝ Q h)
  rw [faceCount_def, faceCount_def, faceCount_def, ← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun ⟨G, hG⟩ ↦ if hoG : o ∈ G then Sum.inr ⟨G ∩ Q, by
        have hG' := isKFace_iff.mp hG
        rcases (isFace_pyramid_iff hQ.convex hQne ho).mp hG'.1 with hGQ | ⟨F, hF, hGeq⟩
        · exact False.elim (hho (hGQ.subset hoG))
        · have hinter : G ∩ Q = F :=
            hGeq ▸ pyramid_inter_base_eq hQne ho hF.subset (hF.convex hQ.convex)
          have hFne : F.Nonempty := F.eq_empty_or_nonempty.elim
            (fun h ↦ by have := hG'.2.2; rw [hGeq, h, pyramid_empty, affineDim_singleton] at this
                        omega) id
          have hoF : o ∉ affineSpan ℝ F := fun h ↦ ho (affineSpan_mono ℝ hF.subset h)
          have hdimF : affineDim F = k := by
            have := hG'.2.2; rw [hGeq, affineDim_pyramid hFne hoF] at this; omega
          rw [hinter]; exact isKFace_iff.mpr ⟨hF, hFne, hdimF⟩⟩
        else Sum.inl ⟨G, by
          have hG' := isKFace_iff.mp hG
          rcases (isFace_pyramid_iff hQ.convex hQne ho).mp hG'.1 with hGQ | ⟨F, _, rfl⟩
          · exact isKFace_iff.mpr ⟨hGQ, hG'.2⟩
          · exact False.elim (hoG (apex_mem_pyramid F o))⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨F, hF⟩ => ⟨F, isKFace_iff.mpr
            ⟨isFace_of_isFace_base_pyramid hQ.convex hQne ho (isKFace_iff.mp hF).1,
              (isKFace_iff.mp hF).2⟩⟩
        | Sum.inr ⟨F, hF⟩ => ⟨pyramid F o, by
            have hF' := isKFace_iff.mp hF
            have hoF : o ∉ affineSpan ℝ F := fun h ↦ ho (affineSpan_mono ℝ hF'.1.subset h)
            exact isKFace_iff.mpr ⟨isFace_pyramid_of_isFace hQ.convex hQne ho hF'.1,
              ⟨o, apex_mem_pyramid F o⟩, by rw [affineDim_pyramid hF'.2.1 hoF, hF'.2.2]⟩⟩
      left_inv := fun ⟨G, hG⟩ ↦ by
        dsimp only; split_ifs with hoG
        · apply Subtype.ext; dsimp only
          rcases (isFace_pyramid_iff hQ.convex hQne ho).mp (isKFace_iff.mp hG).1 with
            hGQ | ⟨F, hF, hGeq⟩
          · exact False.elim (hho (hGQ.subset hoG))
          · rw [hGeq, pyramid_inter_base_eq hQne ho hF.subset (hF.convex hQ.convex)]
        · rfl
      right_inv := fun s ↦ by
        rcases s with ⟨F, hF⟩ | ⟨F, hF⟩
        · have hoF : o ∉ F := fun h ↦ hho ((isKFace_iff.mp hF).1.subset h); simp [hoF]
        · have hF' := isKFace_iff.mp hF
          simp [apex_mem_pyramid,
            pyramid_inter_base_eq hQne ho hF'.1.subset (hF'.1.convex hQ.convex)] }

/-- Unified `k`-face count recurrence for a pyramid over a nonempty polytope `Q` with apex
`o ∉ affineSpan ℝ Q`. -/
theorem faceCount_pyramid {Q : Set E} (hQ : IsPolytope Q) (hQne : Q.Nonempty)
    {o : E} (ho : o ∉ affineSpan ℝ Q) (k : ℕ) :
    faceCount (pyramid Q o) k = faceCount Q k + if k = 0 then 1 else faceCount Q (k - 1) := by
  cases k with
  | zero => simpa using faceCount_pyramid_zero hQ hQne ho
  | succ m => simpa using faceCount_pyramid_succ hQ hQne ho m

/-- **Pyramid face-polynomial recurrence**: for a nonempty convex polytope `Q` and an apex
`o ∉ affineSpan ℝ Q`, `facePoly (pyramid Q o) = 1 + (1 + X) * facePoly Q`. -/
theorem facePoly_pyramid {Q : Set E} (hQ : IsPolytope Q) (hQne : Q.Nonempty)
    {o : E} (ho : o ∉ affineSpan ℝ Q) :
    facePoly (pyramid Q o) = 1 + (1 + Polynomial.X) * facePoly Q := by
  ext k; rw [coeff_facePoly]
  cases k with
  | zero =>
    rw [faceCount_pyramid_zero hQ hQne ho, Polynomial.coeff_add, Polynomial.coeff_one,
      ite_eq_left rfl, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero,
      add_zero, coeff_facePoly, Nat.cast_add, Nat.cast_one]; ring
  | succ m =>
    rw [faceCount_pyramid_succ hQ hQne ho m, Polynomial.coeff_add,
      Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add,
      add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
      coeff_facePoly, coeff_facePoly, Nat.cast_add]

end PyramidFaces

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 → ℝ` -/

section Witnesses

private lemma notMem_affineSpan_singleton_zero {v : Fin 2 → ℝ} (hv : v 0 ≠ 0) :
    v ∉ affineSpan ℝ ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := fun hmem ↦ by
  have hle : affineSpan ℝ ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) ≤
      (⊥ : Submodule ℝ (Fin 2 → ℝ)).toAffineSubspace :=
    affineSpan_le.mpr (singleton_subset_iff.mpr (show (0 : Fin 2 → ℝ) ∈
      (⊥ : Submodule ℝ (Fin 2 → ℝ)) from Submodule.zero_mem _))
  exact hv (by simp [(Submodule.mem_bot ℝ).mp (hle hmem)])

private lemma unitY_notMem_affineSpan_unitSeg :
    (![0, 1] : Fin 2 → ℝ) ∉ affineSpan ℝ (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) := fun hmem ↦ by
  have hle : affineSpan ℝ (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ≤
      (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)).toAffineSubspace := by
    rw [pyramid_def, affineSpan_convexHull, affineSpan_le]
    rintro x (rfl | hx)
    · change (![1, 0] : Fin 2 → ℝ) 1 = 0; simp
    · rw [mem_singleton_iff] at hx; subst hx; change (0 : Fin 2 → ℝ) 1 = 0; simp
  have h0 : (![0, 1] : Fin 2 → ℝ) 1 = 0 := hle hmem; norm_num at h0

/-- Concrete face polynomial of the unit segment `[(0, 0), (1, 0)]` in `Fin 2 → ℝ`: `2 + X`. -/
theorem facePoly_unitSegment_fin_two :
    facePoly (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) = 2 + Polynomial.X := by
  rw [facePoly_pyramid ⟨{0}, (by simp)⟩ (singleton_nonempty _)
    (notMem_affineSpan_singleton_zero (by norm_num)), facePoly_singleton]; ring

/-- Concrete face polynomial of the standard triangle `conv{(0,0), (1,0), (0,1)}` in `Fin 2 → ℝ`
computed as a pyramid over the unit segment: `3 + 3 * X + X ^ 2`. -/
theorem facePoly_unitTriangle_fin_two :
    facePoly (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]) =
      3 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
  rw [facePoly_pyramid (isPolytope_pyramid ⟨{0}, (by simp)⟩ ![1, 0])
    ⟨0, subset_pyramid _ _ (mem_singleton _)⟩ unitY_notMem_affineSpan_unitSeg,
    facePoly_unitSegment_fin_two]; ring

/-- Positive witness for `UnimodularlyEquivalent`: the standard triangle in `Fin 2 → ℝ` is
unimodularly equivalent to a distinct unimodularly sheared and translated copy. -/
theorem exists_unimodularlyEquivalent_ne_fin_two :
    ∃ (P Q : Set (Fin 2 → ℝ)), P ≠ Q ∧ UnimodularlyEquivalent P Q := by
  let T : Set (Fin 2 → ℝ) := pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 1]]
  let w : Fin 2 → ℤ := ![1, 0]
  have hdet : IsUnit M.det := by
    rw [show M.det = 1 by simp [M, Matrix.det_fin_two]]; exact isUnit_one
  refine ⟨T, (fun x ↦ M.map Int.cast *ᵥ x + fun i ↦ (w i : ℝ)) '' T, fun heq ↦ ?_,
    unimodularlyEquivalent_iff_matrix.mpr ⟨M, w, hdet, rfl⟩⟩
  have h0 : (0 : Fin 2 → ℝ) ∈ T := subset_pyramid _ _ (subset_pyramid _ _ (mem_singleton _))
  rw [heq] at h0; obtain ⟨x, hx, hx0⟩ := h0
  have hconv : Convex ℝ {y : Fin 2 → ℝ | ∀ i, 0 ≤ y i} := fun a ha b hb u v hu hv _ i ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [ha i, hb i]
  have hseg_nn : pyramid {(0 : Fin 2 → ℝ)} ![1, 0] ⊆ {y : Fin 2 → ℝ | ∀ i, 0 ≤ y i} :=
    convexHull_min (by rintro z (rfl | hz) j; · fin_cases j <;> norm_num
                       · rw [mem_singleton_iff] at hz; subst hz; simp) hconv
  have hx_nn : ∀ i : Fin 2, 0 ≤ x i := (convexHull_min (by
    rintro y (rfl | hy) i; · fin_cases i <;> norm_num
    · exact hseg_nn hy i) hconv) hx
  have h0c := congrFun hx0 0
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, w, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
    one_mul, Pi.zero_apply] at h0c
  linarith [hx_nn 0, hx_nn 1]

/-- Negative witness for `UnimodularlyEquivalent` via face polynomials: the unit segment and
standard triangle in `Fin 2 → ℝ` are not unimodularly equivalent. -/
theorem not_unimodularlyEquivalent_segment_triangle_fin_two :
    ¬ UnimodularlyEquivalent (pyramid {(0 : Fin 2 → ℝ)} ![1, 0])
        (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]) := fun h ↦ by
  have hfp := h.facePoly_eq
  rw [facePoly_unitSegment_fin_two, facePoly_unitTriangle_fin_two] at hfp
  have h2 := congrArg (fun p : ℤ[X] ↦ p.coeff 2) hfp; simp [Polynomial.coeff_X] at h2

/-- Sharpness witness for `UnimodularlyEquivalent`: the segments `[(0, 0), (1, 0)]` and
`[(0, 0), (2, 0)]` in `Fin 2 → ℝ` have identical face polynomial `2 + X` and are affinely
equivalent, yet are not unimodularly equivalent. -/
theorem not_unimodularlyEquivalent_unit_double_segment_fin_two :
    facePoly (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) = facePoly (pyramid {(0 : Fin 2 → ℝ)} ![2, 0]) ∧
      ¬ UnimodularlyEquivalent (pyramid {(0 : Fin 2 → ℝ)} ![1, 0])
          (pyramid {(0 : Fin 2 → ℝ)} ![2, 0]) := by
  let S₁ : Set (Fin 2 → ℝ) := pyramid {(0 : Fin 2 → ℝ)} ![1, 0]
  let S₂ : Set (Fin 2 → ℝ) := pyramid {(0 : Fin 2 → ℝ)} ![2, 0]
  have hfp2 : facePoly S₂ = 2 + Polynomial.X := by
    rw [facePoly_pyramid ⟨{0}, (by simp)⟩ (singleton_nonempty _)
      (notMem_affineSpan_singleton_zero (by norm_num)), facePoly_singleton]; ring
  refine ⟨by rw [facePoly_unitSegment_fin_two, hfp2], fun ⟨e, L, _, hL, _, heq⟩ ↦ ?_⟩
  have hmem (a : ℝ) (ha : 0 ≤ a) (y : Fin 2 → ℝ) (hy : y ∈ pyramid {(0 : Fin 2 → ℝ)} ![a, 0]) :
      0 ≤ y 0 ∧ y 0 ≤ a ∧ y 1 = 0 := by
    obtain ⟨t, ht, q, hq, rfl⟩ :=
      (mem_pyramid_iff (convex_singleton 0) (singleton_nonempty 0)).mp hy
    rw [mem_singleton_iff] at hq; subst hq; refine ⟨?_, ?_, ?_⟩ <;> simp <;> nlinarith [ht.1, ht.2]
  have he0 := hmem 2 (by norm_num) (e 0) (heq ▸ ⟨0, subset_pyramid _ _ (mem_singleton _), rfl⟩)
  have he1 := hmem 2 (by norm_num) (e ![1, 0]) (heq ▸ ⟨![1, 0], apex_mem_pyramid _ _, rfl⟩)
  have hinv (y : Fin 2 → ℝ) (hy : y ∈ S₂) : e.symm y ∈ S₁ := by
    dsimp only [S₂] at hy; rw [← heq] at hy; obtain ⟨x, hx, rfl⟩ := hy; rwa [e.symm_apply_apply]
  have h0' := hmem 1 zero_le_one _ (hinv 0 (subset_pyramid _ _ (mem_singleton _)))
  have h2' := hmem 1 zero_le_one _ (hinv ![2, 0] (apex_mem_pyramid _ _))
  have hdiff_mem : e ![1, 0] - e 0 = e.linear ![1, 0] := by
    simpa [vadd_eq_add] using (eq_sub_of_add_eq (e.map_vadd (0 : Fin 2 → ℝ) ![1, 0]).symm).symm
  have hdiff_int : e ![1, 0] - e 0 = fun j ↦ (L ![1, 0] j : ℝ) := by
    rw [hdiff_mem, show (![1, 0] : Fin 2 → ℝ) = fun i ↦ ((![(1 : ℤ), 0] i) : ℝ) by
      ext i; fin_cases i <;> simp, hL ![1, 0]]
  have hpre : e.linear (e.symm ![2, 0] - e.symm 0) = ![2, 0] := by
    simpa [vsub_eq_sub, e.apply_symm_apply] using
      e.toAffineMap.linear_apply_vsub (e.symm ![2, 0]) (e.symm 0)
  let d : ℝ := (e.symm ![2, 0]) 0 - (e.symm 0) 0
  have hd_eq : e.symm ![2, 0] - e.symm 0 = d • (![1, 0] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp [d, h0'.2.2, h2'.2.2]
  have hscale : d * (L ![1, 0] 0 : ℝ) = 2 := by
    have h := congrFun hpre 0; rw [hd_eq, map_smul, ← hdiff_mem, hdiff_int] at h; simpa using h
  have hL0_le : |(L ![1, 0] 0 : ℝ)| ≤ 2 := by
    have h := congrFun hdiff_int 0; simp only [Pi.sub_apply] at h
    rw [← h, abs_le]; constructor <;> linarith [he0.1, he0.2.1, he1.1, he1.2.1]
  have hd_le : |d| ≤ 1 := by rw [abs_le]; dsimp [d]; constructor <;> linarith
  have hL0_abs : |(L ![1, 0] 0 : ℝ)| = 2 := by
    have h1 : (2 : ℝ) = |d| * |(L ![1, 0] 0 : ℝ)| := by rw [← abs_mul, hscale]; norm_num
    nlinarith [abs_nonneg d, abs_nonneg (L ![1, 0] 0 : ℝ)]
  have hL1_zero : L ![1, 0] 1 = 0 := by
    have h := congrFun hdiff_int 1; simp only [Pi.sub_apply, he0.2.2, he1.2.2, sub_self] at h
    exact_mod_cast h.symm
  have hL_even : ∀ j : Fin 2, (2 : ℤ) ∣ L ![1, 0] j := fun j ↦ by
    fin_cases j
    · have habs : |L ![1, 0] 0| = 2 := by exact_mod_cast hL0_abs
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 2)).mp habs with h | h
      · exact ⟨1, by simpa using h⟩
      · exact ⟨-1, by simpa using h⟩
    · exact ⟨0, by simpa using hL1_zero⟩
  choose c hc using hL_even
  have hprim : (![(1 : ℤ), 0] : Fin 2 → ℤ) = (2 : ℤ) • L.symm c := by
    apply L.injective; rw [map_zsmul, AddEquiv.apply_symm_apply]; ext j; simp [hc j]
  have h0c := congrFun hprim 0; simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h0c
  omega

end Witnesses

end Convex
