module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Geometry.Convex.MixedVolume.SimplePolytopeCone

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Simple Polytopes of Fixed Combinatorial Type: Gluing, Volume, and Variation

Continuing `PaperLib.Geometry.Convex.MixedVolume.SimplePolytopeCone`, this module establishes
the global combinatorial, metric, and variational properties of simple polytopes of fixed
combinatorial type in `EuclideanSpace ℝ (Fin n)` (Schneider, *Convex Bodies*, §2.4 & §7.3):

- **Vertex-facet translation gluing**: 1-skeleton connectedness (`reflTransGen_adjVertex`),
  ambient translation gluing for `3 ≤ n` (`mem_translationSubspace_of_forall_facetHeightMap`), and
  2D signed edge-length gluing (`edgeLengthLM`, `mem_translationSubspace_of_forall_edgeLengthLM`).
- **Pyramid volume formula & partial derivative**: `continuousAt_volume_real_halfspacePolytope`,
  `volume_real_halfspacePolytope_eq_sum_facet`, and
  `hasDerivAt_volume_real_halfspacePolytope_update`.
- **Concrete witness**: `Convex.squareSimplePolytopeType` for `[-1, 1]^2` in `ℝ^2`, with positive
  and negative cone membership witnesses.
-/

public section

noncomputable section

open Set Finset MeasureTheory Module
open scoped RealInnerProductSpace Pointwise Topology ENNReal

namespace Convex

namespace SimplePolytopeType

/-! ### Vertex-facet translation gluing (`3 ≤ n` and `n = 2`) -/

section TranslationGluing

variable {n N : ℕ} (T : SimplePolytopeType n N)

/-- Two vertices `I, J ∈ T.vertices` are adjacent in the 1-skeleton if they share `n - 1` facets. -/
@[expose] def AdjVertex (I J : Finset (Fin N)) : Prop :=
  I ∈ T.vertices ∧ J ∈ T.vertices ∧ (I ∩ J).card = n - 1

@[simp, grind =]
theorem adjVertex_iff {I J : Finset (Fin N)} :
    T.AdjVertex I J ↔ I ∈ T.vertices ∧ J ∈ T.vertices ∧ (I ∩ J).card = n - 1 := Iff.rfl

private lemma exists_forall_inner_ne_zero {m : ℕ} (S : Finset (EuclideanSpace ℝ (Fin m)))
    (h0 : ∀ v ∈ S, v ≠ 0) : ∃ c : EuclideanSpace ℝ (Fin m), ∀ v ∈ S, ⟪v, c⟫ ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert w s _ ih =>
    obtain ⟨c, hc⟩ := ih fun v hv ↦ h0 v (Finset.mem_insert_of_mem hv)
    by_cases hwc : ⟪w, c⟫ ≠ 0
    · exact ⟨c, fun v hv ↦ (Finset.mem_insert.mp hv).elim (fun h ↦ h ▸ hwc) (hc v)⟩
    · push Not at hwc
      have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.mpr (h0 w (Finset.mem_insert_self w s))
      let B : Finset ℝ := (s.filter fun v ↦ ⟪v, w⟫ ≠ 0).image fun v ↦ -⟪v, c⟫ / ⟪v, w⟫
      let t' : ℝ := if hB : B.Nonempty then max 0 (B.max' hB) + 1 else 1
      have ht'_ne : t' ≠ 0 := by
        by_cases hB : B.Nonempty
        · have := le_max_left 0 (B.max' hB); simp only [t', hB, ↓reduceDIte]; linarith
        · simp [t', hB]
      have ht'_not : t' ∉ B := by
        by_cases hB : B.Nonempty
        · intro hm; have h1 := Finset.le_max' B t' hm; have h2 := le_max_right 0 (B.max' hB)
          simp only [t', hB, ↓reduceDIte] at h1; linarith
        · exact fun hm ↦ hB ⟨t', hm⟩
      refine ⟨c + t' • w, fun v hv ↦ ?_⟩
      rw [inner_add_right, real_inner_smul_right]
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · rw [hwc, zero_add]; exact mul_ne_zero ht'_ne hww.ne'
      · by_cases hvw : ⟪v, w⟫ = 0
        · rw [hvw, mul_zero, add_zero]; exact hc v hvs
        · exact fun hsum ↦ ht'_not (Finset.mem_image.mpr
            ⟨v, Finset.mem_filter.mpr ⟨hvs, hvw⟩, by field_simp; linarith⟩)

private lemma exists_adjVertex_of_ridgeRay {h : Fin N → ℝ} (hh : h ∈ T.cone)
    {I : Finset (Fin N)} (hI : I ∈ T.vertices) {i : Fin N} (hi : i ∈ I) :
    let d := (T.vertexInnerEquiv hI).symm (Pi.single ⟨i, hi⟩ (-1))
    ∃ J ∈ T.vertices, T.AdjVertex I J ∧
      ∃ t : ℝ, 0 < t ∧ T.vertexPoint J h = T.vertexPoint I h + t • d := by
  intro d; have hd_in := (T.inner_dual_neg_basis hI hi 0).1
  have hn_pos : 0 < n := T.card_vertex I hI ▸ Finset.card_pos.mpr ⟨i, hi⟩
  have hd_ne : d ≠ 0 := fun h0 ↦ by
    have h1 : ⟪d, T.normals i⟫ = -1 := by simpa using hd_in i hi
    simp [h0] at h1
  classical
  let Pos : Finset (Fin N) := Finset.univ.filter fun j ↦ j ∉ I ∧ 0 < ⟪d, T.normals j⟫
  have hPos : Pos.Nonempty := by
    by_contra hEmpty; rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hray : ∀ t : ℝ, 0 ≤ t → T.vertexPoint I h + t • d ∈ halfspacePolytope T.normals h := by
      intro t ht j; rw [inner_add_left, real_inner_smul_left]
      by_cases hj : j ∈ I
      · rw [T.inner_vertexPoint_eq hI h hj, hd_in j hj]; split_ifs <;> linarith
      · have hle : ⟪d, T.normals j⟫ ≤ 0 := by
          by_contra hgt; push Not at hgt
          have hm : j ∈ Pos := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hgt⟩
          simp [hEmpty] at hm
        linarith [hh.1 I hI j hj, mul_nonpos_of_nonneg_of_nonpos ht hle]
    obtain ⟨R, hR⟩ := (T.isCompact_halfspacePolytope hh).isBounded.subset_closedBall
      (T.vertexPoint I h)
    have hR0 : 0 ≤ R := by simpa using hR (hray 0 le_rfl)
    have ht₀ : 0 ≤ (R + 1) / ‖d‖ := div_nonneg (by linarith) (norm_nonneg d)
    have hmem := hR (hray _ ht₀)
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht₀, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd_ne)] at hmem; linarith
  let ratio : Fin N → ℝ := fun j ↦ (h j - ⟪T.vertexPoint I h, T.normals j⟫) / ⟪d, T.normals j⟫
  obtain ⟨j₀, hj₀Pos, hj₀_min⟩ := Pos.exists_min_image ratio hPos
  obtain ⟨_, hj₀_notI, hj₀_pos⟩ := Finset.mem_filter.mp hj₀Pos
  let tStar : ℝ := ratio j₀; let xStar := T.vertexPoint I h + tStar • d
  have ht_pos : 0 < tStar := div_pos (sub_pos.mpr (hh.1 I hI j₀ hj₀_notI)) hj₀_pos
  have hx_mem : xStar ∈ halfspacePolytope T.normals h := fun j ↦ by
    change ⟪T.vertexPoint I h + tStar • d, T.normals j⟫ ≤ h j
    rw [inner_add_left, real_inner_smul_left]
    by_cases hj : j ∈ I
    · rw [T.inner_vertexPoint_eq hI h hj, hd_in j hj]; split_ifs <;> linarith
    · rcases lt_trichotomy ⟪d, T.normals j⟫ 0 with hlt | heq | hgt
      · linarith [hh.1 I hI j hj, mul_neg_of_pos_of_neg ht_pos hlt]
      · rw [heq, mul_zero]; linarith [hh.1 I hI j hj]
      · linarith [(le_div_iff₀ hgt).mp
          (hj₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hgt⟩))]
  have hx_eq : ∀ k ∈ I.erase i, ⟪xStar, T.normals k⟫ = h k := fun k hk ↦ by
    obtain ⟨hki, hkI⟩ := Finset.mem_erase.mp hk
    change ⟪T.vertexPoint I h + tStar • d, T.normals k⟫ = h k
    rw [inner_add_left, real_inner_smul_left, T.inner_vertexPoint_eq hI h hkI, hd_in k hkI]
    simp [hki]
  have hx_j₀ : ⟪xStar, T.normals j₀⟫ = h j₀ := by
    change ⟪T.vertexPoint I h + ratio j₀ • d, T.normals j₀⟫ = h j₀
    rw [inner_add_left, real_inner_smul_left]; dsimp only [ratio]
    rw [div_mul_cancel₀ _ hj₀_pos.ne']; ring
  have hx_comb := hh.2.1 ▸ hx_mem; rw [← Finset.coe_image, Finset.convexHull_eq] at hx_comb
  obtain ⟨w, hw0, hw1, hcm⟩ := hx_comb
  have hex_pos : ∃ y ∈ T.vertices.image fun J ↦ T.vertexPoint J h, 0 < w y := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_eq_zero fun y hy ↦ le_antisymm (hall y hy) (hw0 y hy)]
  obtain ⟨_, hyS, hwy⟩ := hex_pos; obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hyS
  have hsubJ : insert j₀ (I.erase i) ⊆ J := fun m hm ↦
    T.mem_vertex_of_centerMass_tight hh hw0 hw1 hJ hwy.ne' <| hcm.symm ▸
      (Finset.mem_insert.mp hm).elim (fun heq ↦ heq ▸ hx_j₀) (hx_eq m)
  have hJ_eq : J = insert j₀ (I.erase i) := (Finset.eq_of_subset_of_card_le hsubJ <| by
    rw [T.card_vertex J hJ, Finset.card_insert_of_notMem fun hm ↦ hj₀_notI (Finset.mem_of_mem_erase
      hm), Finset.card_erase_of_mem hi, T.card_vertex I hI]; omega).symm
  have hJI : J ≠ I := fun heq ↦ hj₀_notI (heq ▸ hJ_eq ▸ Finset.mem_insert_self _ _)
  have hadj : T.AdjVertex I J := by
    refine ⟨hI, hJ, ?_⟩
    have hlt_c : (I ∩ J).card < I.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq ↦ hJI <|
        (Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right)
          (by rw [T.card_vertex I hI, T.card_vertex J hJ])).symm⟩)
    have hge_c := Finset.card_le_card
      (Finset.subset_inter (Finset.erase_subset i I) (hJ_eq ▸ Finset.subset_insert _ _))
    rw [Finset.card_erase_of_mem hi, T.card_vertex I hI] at hge_c
    have := T.card_vertex I hI; omega
  exact ⟨J, hJ, hadj, tStar, ht_pos, (T.eq_vertexPoint_of_inner_eq hJ fun m hm ↦ by
    rw [hJ_eq] at hm; exact (Finset.mem_insert.mp hm).elim (fun heq ↦ heq ▸ hx_j₀) (hx_eq m)).symm⟩

/-- **1-skeleton connectedness of a simple polytope**: when `T.cone.Nonempty`, any two vertices
`I, J ∈ T.vertices` are connected by a chain of adjacent vertices. -/
theorem reflTransGen_adjVertex (hne : T.cone.Nonempty)
    {I J : Finset (Fin N)} (hI : I ∈ T.vertices) (hJ : J ∈ T.vertices) :
    Relation.ReflTransGen T.AdjVertex I J := by
  obtain ⟨h, hh⟩ := hne; classical
  have hv_inj : ∀ K₁ ∈ T.vertices, ∀ K₂ ∈ T.vertices,
      T.vertexPoint K₁ h = T.vertexPoint K₂ h → K₁ = K₂ := fun K₁ hK₁ K₂ hK₂ heq ↦
    Finset.eq_of_subset_of_card_le (fun m hm ↦ by
      by_contra hm2; have hlt := hh.1 K₂ hK₂ m hm2
      rw [← heq, T.inner_vertexPoint_eq hK₁ h hm] at hlt; exact lt_irrefl _ hlt)
      (by rw [T.card_vertex K₁ hK₁, T.card_vertex K₂ hK₂])
  let diffs : Finset (EuclideanSpace ℝ (Fin n)) :=
    ((T.vertices ×ˢ T.vertices).filter fun p ↦ p.1 ≠ p.2).image
      fun p ↦ T.vertexPoint p.1 h - T.vertexPoint p.2 h
  obtain ⟨c, hc⟩ := exists_forall_inner_ne_zero diffs fun v hv ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv; obtain ⟨hp_prod, hneK⟩ := Finset.mem_filter.mp hp
    exact sub_ne_zero.mpr fun heq ↦
      hneK (hv_inj p.1 (Finset.mem_product.mp hp_prod).1 p.2 (Finset.mem_product.mp hp_prod).2 heq)
  obtain ⟨M, hM, hM_max⟩ := T.vertices.exists_max_image (fun K ↦ ⟪T.vertexPoint K h, c⟫)
    T.vertices_nonempty
  have hreach : ∀ k : ℕ, ∀ K ∈ T.vertices,
      (T.vertices.filter fun L ↦ ⟪T.vertexPoint K h, c⟫ < ⟪T.vertexPoint L h, c⟫).card = k →
      Relation.ReflTransGen T.AdjVertex K M := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro K hK hcard; by_cases hKM : K = M
      · subst hKM; exact Relation.ReflTransGen.refl
      have hne_c := hc _ (Finset.mem_image.mpr ⟨(K, M), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hK, hM⟩, hKM⟩, rfl⟩)
      rw [inner_sub_left] at hne_c
      have hlt_M := lt_of_le_of_ne (hM_max K hK) (sub_ne_zero.mp hne_c)
      let b := T.vertexBasis hK
      have hex_neg : ∃ i : K, b.repr c i < 0 := by
        by_contra hall; push Not at hall
        let w : Fin N → ℝ := fun m ↦ if hm : m ∈ K then b.repr c ⟨m, hm⟩ else 0
        have hc_sum : c = ∑ m ∈ K, w m • T.normals m := by
          rw [← b.sum_repr c, ← Finset.sum_coe_sort K (fun m ↦ w m • T.normals m)]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [w, j.property, b, vertexBasis_apply]
        linarith [T.inner_le_vertexPoint_of_normalCone hK
          (fun m ↦ by by_cases hm : m ∈ K <;> simp [w, hm, hall]) hc_sum
          (T.vertexPoint_mem_halfspacePolytope hh hM)]
      obtain ⟨⟨i, hi⟩, hi_neg⟩ := hex_neg
      obtain ⟨K', hK', hadj, t, ht_pos, hvK'⟩ := T.exists_adjVertex_of_ridgeRay hh hK hi
      have hdc : 0 < ⟪(T.vertexInnerEquiv hK).symm (Pi.single ⟨i, hi⟩ (-1)), c⟫ := by
        linarith [(T.inner_dual_neg_basis hK hi c).2]
      have hstrict_up : ⟪T.vertexPoint K h, c⟫ < ⟪T.vertexPoint K' h, c⟫ := by
        rw [hvK', inner_add_left, real_inner_smul_left]; linarith [mul_pos ht_pos hdc]
      have hcard_lt : (T.vertices.filter fun L ↦
          ⟪T.vertexPoint K' h, c⟫ < ⟪T.vertexPoint L h, c⟫).card < k := by
        rw [← hcard]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun L hL ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hL).1,
            lt_trans hstrict_up (Finset.mem_filter.mp hL).2⟩, fun heq ↦ ?_⟩)
        have hm' : K' ∈ T.vertices.filter fun L ↦
            ⟪T.vertexPoint K h, c⟫ < ⟪T.vertexPoint L h, c⟫ :=
          Finset.mem_filter.mpr ⟨hK', hstrict_up⟩
        rw [← heq] at hm'; exact lt_irrefl _ (Finset.mem_filter.mp hm').2
      exact Relation.ReflTransGen.head hadj (ih _ hcard_lt K' hK' rfl)
  have hsymm_path : ∀ {A B}, Relation.ReflTransGen T.AdjVertex A B →
      Relation.ReflTransGen T.AdjVertex B A := by
    intro A B hp; induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.head
        ⟨hstep.2.1, hstep.1, by rw [Finset.inter_comm]; exact hstep.2.2⟩ ih
  exact (hreach _ I hI rfl).trans (hsymm_path (hreach _ J hJ rfl))

theorem exists_ambient_of_facetHeightMap_mem_translationSubspace (hn : 2 ≤ n) (i : Fin N)
    {h : Fin N → ℝ}
    (hmem : T.facetHeightMap hn i h ∈ translationSubspace (T.facetType hn i).normals) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      ⟪x, T.normals i⟫ = h i ∧ ∀ j ∈ T.neighborFinset i, ⟪x, T.normals j⟫ = h j := by
  obtain ⟨y, hy⟩ := mem_translationSubspace_iff.mp hmem
  refine ⟨T.facetEmbed hn i h y, T.inner_facetEmbed_self hn i h y, fun j hj ↦ ?_⟩
  let k := (T.neighborEquiv i).symm ⟨j, hj⟩
  have hkj : T.neighborIdx i k = j := T.neighborIdx_symm_apply i ⟨j, hj⟩
  have hdiff := T.inner_facetEmbed_neighborIdx hn i h y k
  rw [hy k, sub_self, mul_zero, hkj] at hdiff; linarith

/-- Core gluing lemma (`2 ≤ n`): if every facet height vector lies in its facet translation
subspace and `T.cone.Nonempty`, then `h ∈ translationSubspace T.normals`. -/
theorem mem_translationSubspace_of_forall_facetHeightMap_ge_two (hn2 : 2 ≤ n)
    (hne : T.cone.Nonempty) {h : Fin N → ℝ}
    (hfacet : ∀ i : Fin N,
      T.facetHeightMap hn2 i h ∈ translationSubspace (T.facetType hn2 i).normals) :
    h ∈ translationSubspace T.normals := by
  have hv_adj : ∀ {I J}, T.AdjVertex I J → T.vertexPoint I h = T.vertexPoint J h := by
    rintro I J ⟨hI, hJ, hcard⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (I ∩ J).card)
    obtain ⟨hiI, hiJ⟩ := Finset.mem_inter.mp hi
    obtain ⟨x, hxi, hxnb⟩ :=
      T.exists_ambient_of_facetHeightMap_mem_translationSubspace hn2 i (hfacet i)
    have hsolve : ∀ {K}, K ∈ T.vertices → i ∈ K → x = T.vertexPoint K h := fun hK hiK ↦
      T.eq_vertexPoint_of_inner_eq hK fun j hj ↦ by
        by_cases hji : j = i; · rwa [hji]
        · exact hxnb j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, _, hK, hiK, hj⟩)
    exact (hsolve hI hiI).symm.trans (hsolve hJ hiJ)
  have hconst_path : ∀ {A B}, Relation.ReflTransGen T.AdjVertex A B →
      T.vertexPoint A h = T.vertexPoint B h := by
    intro A B hp; induction hp with | refl => rfl | tail _ hstep ih => exact ih.trans (hv_adj hstep)
  obtain ⟨I₀, hI₀⟩ := T.vertices_nonempty
  refine mem_translationSubspace_iff.mpr ⟨T.vertexPoint I₀ h, fun i ↦ ?_⟩
  obtain ⟨I, hI, hiI⟩ := T.incident_facet i
  rw [← hconst_path (T.reflTransGen_adjVertex hne hI hI₀),
    T.inner_vertexPoint_eq hI h hiI]

/-- **Vertex-facet translation gluing (`3 ≤ n`)**: if `T.cone.Nonempty` and every facet height
vector lies in the facet translation subspace, then `h ∈ translationSubspace T.normals`. -/
theorem mem_translationSubspace_of_forall_facetHeightMap (hn3 : 3 ≤ n) (hne : T.cone.Nonempty)
    {h : Fin N → ℝ}
    (hfacet : ∀ i : Fin N,
      T.facetHeightMap (by omega : 2 ≤ n) i h ∈
        translationSubspace (T.facetType (by omega : 2 ≤ n) i).normals) :
    h ∈ translationSubspace T.normals :=
  T.mem_translationSubspace_of_forall_facetHeightMap_ge_two (by omega) hne hfacet

/-- The linear signed edge-length functional for edge `i` of `T : SimplePolytopeType 2 N`. -/
@[expose] def edgeLengthLM (T : SimplePolytopeType 2 N) (i : Fin N) : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
  ({ toFun := fun g : Fin (T.neighborCount i) → ℝ ↦ ∑ k : Fin (T.neighborCount i), g k
     map_add' := fun _ _ ↦ Finset.sum_add_distrib
     map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] } :
      (Fin (T.neighborCount i) → ℝ) →ₗ[ℝ] ℝ).comp (T.facetHeightMap (le_refl 2) i)

@[simp, grind =]
theorem edgeLengthLM_apply (T : SimplePolytopeType 2 N) (i : Fin N) (h : Fin N → ℝ) :
    T.edgeLengthLM i h = ∑ k : Fin (T.neighborCount i), T.facetHeightMap (le_refl 2) i h k := rfl

private lemma inner_euclideanSpace_one (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫ = x 0 * y 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

private lemma oneDim_cone_structure {M : ℕ} (S : SimplePolytopeType 1 M) (hne : S.cone.Nonempty) :
    ∃ kPos kNeg : Fin M, kPos ≠ kNeg ∧ S.normals kPos 0 = 1 ∧ S.normals kNeg 0 = -1 ∧
      (∀ g : Fin M → ℝ, ∑ k : Fin M, g k = g kPos + g kNeg) ∧
      (∀ g ∈ S.cone, volume.real (halfspacePolytope S.normals g) = ∑ k : Fin M, g k) ∧
      (∀ g : Fin M → ℝ, ∑ k : Fin M, g k = 0 → g ∈ translationSubspace S.normals) := by
  have hunit : ∀ k : Fin M, S.normals k 0 = 1 ∨ S.normals k 0 = -1 := fun k ↦ by
    have hsq : ‖S.normals k‖ ^ 2 = (S.normals k 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [S.norm_normals k, one_pow] at hsq; exact sq_eq_one_iff.mp hsq.symm
  have hsing : ∀ k : Fin M, ({k} : Finset (Fin M)) ∈ S.vertices := fun k ↦ by
    obtain ⟨I, hI, hkI⟩ := S.incident_facet k
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (S.card_vertex I hI)
    rwa [Finset.mem_singleton.mp hkI]
  have hfan := S.normalFan_complete hne
  have hex_sign : ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ k : Fin M, S.normals k 0 = s := fun s hs ↦ by
    obtain ⟨I, hI, w, hw, _, hsum⟩ := hfan (WithLp.toLp 2 fun _ ↦ s)
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (S.card_vertex I hI)
    have h0 := congr_fun (congrArg WithLp.ofLp hsum) 0
    simp only [Finset.sum_singleton, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h0
    rcases hs with rfl | rfl <;> rcases hunit k with hk | hk <;>
      first | exact ⟨k, hk⟩ | (exfalso; have := hw k; nlinarith)
  obtain ⟨kPos, hkPos⟩ := hex_sign 1 (Or.inl rfl)
  obtain ⟨kNeg, hkNeg⟩ := hex_sign (-1) (Or.inr rfl)
  have hne_pn : kPos ≠ kNeg := fun heq ↦ by rw [heq, hkNeg] at hkPos; norm_num at hkPos
  have hcover : ∀ k : Fin M, k = kPos ∨ k = kNeg := fun k ↦
    (hunit k).elim
      (fun h1 ↦ Or.inl (S.normals_injective hne (by ext j; fin_cases j; exact h1.trans hkPos.symm)))
      (fun h2 ↦ Or.inr (S.normals_injective hne (by ext j; fin_cases j; exact h2.trans hkNeg.symm)))
  have hsum_eq : ∀ g : Fin M → ℝ, ∑ k : Fin M, g k = g kPos + g kNeg := fun g ↦ by
    rw [show (Finset.univ : Finset (Fin M)) = {kPos, kNeg} by ext k; simp [hcover k],
      Finset.sum_pair hne_pn]
  refine ⟨kPos, kNeg, hne_pn, hkPos, hkNeg, hsum_eq, fun g hg ↦ ?_, fun g hg0 ↦ ?_⟩
  · have hvNeg : S.vertexPoint {kNeg} g 0 = -g kNeg := by
      have heq := S.inner_vertexPoint_eq (hsing kNeg) g (Finset.mem_singleton_self kNeg)
      rw [inner_euclideanSpace_one, hkNeg] at heq; linarith
    have hlt_ab : -g kNeg < g kPos := by
      have hlt := hg.1 {kNeg} (hsing kNeg) kPos (by simp [hne_pn])
      rw [inner_euclideanSpace_one, hvNeg, hkPos, mul_one] at hlt; exact hlt
    let φ : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
      { toFun := fun x ↦ x 0, invFun := fun t ↦ WithLp.toLp 2 fun _ ↦ t
        left_inv := fun x ↦ by ext j; fin_cases j; rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        norm_map' := fun x ↦ by
          have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
          change ‖x 0‖ = ‖x‖
          rw [Real.norm_eq_abs, (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg _)).mp hsq] }
    have hpre : φ.symm ⁻¹' (halfspacePolytope S.normals g) = Set.Icc (-g kNeg) (g kPos) := by
      ext t; simp only [Set.mem_preimage, mem_halfspacePolytope_iff, Set.mem_Icc]
      refine ⟨fun ht ↦ ?_, fun ⟨h1, h2⟩ k ↦ ?_⟩
      · have h1 := ht kNeg; have h2 := ht kPos
        rw [inner_euclideanSpace_one, hkNeg] at h1; rw [inner_euclideanSpace_one, hkPos] at h2
        exact ⟨by change t * -1 ≤ g kNeg at h1; linarith, by change t * 1 ≤ g kPos at h2; linarith⟩
      · rw [inner_euclideanSpace_one]
        rcases hcover k with hkp | hkn
        · rw [hkp, hkPos]; change t * 1 ≤ g kPos; linarith
        · rw [hkn, hkNeg]; change t * -1 ≤ g kNeg; linarith
    have hvol : volume (halfspacePolytope S.normals g) = volume (Set.Icc (-g kNeg) (g kPos)) := by
      rw [← hpre]; exact (φ.symm.measurePreserving.measure_preimage
        (isClosed_halfspacePolytope _ _).measurableSet.nullMeasurableSet).symm
    rw [Measure.real_def, hvol, ← Measure.real_def, Real.volume_real_Icc_of_le hlt_ab.le, hsum_eq]
    ring
  · rw [hsum_eq] at hg0
    refine mem_translationSubspace_iff.mpr ⟨WithLp.toLp 2 (fun _ ↦ g kPos), fun k ↦ ?_⟩
    rw [inner_euclideanSpace_one]
    rcases hcover k with hkp | hkn
    · rw [hkp, hkPos]; simp
    · rw [hkn, hkNeg]; change g kPos * -1 = g kNeg; linarith

/-- On `T.cone` (`n = 2`), `T.edgeLengthLM i h` equals the 1-dimensional volume of the reduced
facet polytope. -/
theorem edgeLengthLM_eq_volume_real (T : SimplePolytopeType 2 N) (i : Fin N)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) :
    T.edgeLengthLM i h =
      volume.real (halfspacePolytope (T.facetType (le_refl 2) i).normals
        (T.facetHeightMap (le_refl 2) i h)) := by
  have hmem := T.facetHeightMap_mem_cone (le_refl 2) i hh
  obtain ⟨_, _, _, _, _, _, hvol, _⟩ :=
    oneDim_cone_structure (T.facetType (le_refl 2) i) ⟨_, hmem⟩
  exact (hvol _ hmem).symm

/-- `T.edgeLengthLM i` vanishes on `translationSubspace T.normals`. -/
theorem edgeLengthLM_translationVecLM (T : SimplePolytopeType 2 N) (hne : T.cone.Nonempty)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin 2)) :
    T.edgeLengthLM i (translationVecLM T.normals x) = 0 := by
  obtain ⟨h₀, hh₀⟩ := hne
  obtain ⟨kPos, kNeg, _, hkPos, hkNeg, hsum_eq, _, _⟩ :=
    oneDim_cone_structure (T.facetType (le_refl 2) i)
      ⟨_, T.facetHeightMap_mem_cone (le_refl 2) i hh₀⟩
  obtain ⟨y, hy⟩ :=
    mem_translationSubspace_iff.mp (T.facetHeightMap_translationVecLM_mem (le_refl 2) i x)
  rw [edgeLengthLM_apply, hsum_eq, ← hy kPos, ← hy kNeg, inner_euclideanSpace_one,
    inner_euclideanSpace_one, hkPos, hkNeg]; ring

/-- **2D vertex-edge translation gluing**: for `T : SimplePolytopeType 2 N` with `T.cone.Nonempty`,
if `T.edgeLengthLM i h = 0` for every edge `i : Fin N`, then `h ∈ translationSubspace T.normals`. -/
theorem mem_translationSubspace_of_forall_edgeLengthLM (T : SimplePolytopeType 2 N)
    (hne : T.cone.Nonempty) {h : Fin N → ℝ} (hzero : ∀ i : Fin N, T.edgeLengthLM i h = 0) :
    h ∈ translationSubspace T.normals := by
  obtain ⟨h₀, hh₀⟩ := hne
  refine T.mem_translationSubspace_of_forall_facetHeightMap_ge_two (le_refl 2) ⟨h₀, hh₀⟩ fun i ↦ ?_
  obtain ⟨_, _, _, _, _, _, _, hker⟩ :=
    oneDim_cone_structure (T.facetType (le_refl 2) i)
      ⟨_, T.facetHeightMap_mem_cone (le_refl 2) i hh₀⟩
  exact hker _ (hzero i)

end TranslationGluing

/-! ### Volume continuity, pyramid formula, and partial derivative -/

section VolumeAndDeriv

variable {n N : ℕ} (T : SimplePolytopeType n N)

private lemma univ_fin_nonempty {m M : ℕ} (S : SimplePolytopeType m M) (hm1 : 1 ≤ m) :
    (Finset.univ : Finset (Fin M)).Nonempty := by
  obtain ⟨I, hI⟩ := S.vertices_nonempty
  obtain ⟨i, _⟩ := Finset.card_pos.mp (by rw [S.card_vertex I hI]; omega : 0 < I.card)
  exact ⟨i, Finset.mem_univ i⟩

/-- Volume `h ↦ volume.real (halfspacePolytope T.normals h)` is continuous at every point of
`T.cone` (for `1 ≤ n`). -/
theorem continuousAt_volume_real_halfspacePolytope (hn1 : 1 ≤ n) {h₀ : Fin N → ℝ}
    (hh₀ : h₀ ∈ T.cone) :
    ContinuousAt (fun h : Fin N → ℝ ↦ volume.real (halfspacePolytope T.normals h)) h₀ := by
  obtain ⟨x₀, hx₀⟩ := hh₀.2.2
  let h₁ := h₀ + translationVecLM T.normals (-x₀)
  have hh₁ : h₁ ∈ T.cone := T.add_translationVecLM_mem_cone hh₀ (-x₀)
  have hh₁_pos : ∀ i : Fin N, 0 < h₁ i := fun i ↦ by
    have hlt := (T.mem_interior_halfspacePolytope_iff.mp hx₀) i
    change 0 < h₀ i + ⟪-x₀, T.normals i⟫; rw [inner_neg_left]; linarith
  have hN := univ_fin_nonempty T hn1
  let r : ℝ := Finset.univ.inf' hN h₁
  have hr : 0 < r := (Finset.lt_inf'_iff hN).mpr fun i _ ↦ hh₁_pos i
  let V : (Fin N → ℝ) → ℝ := fun h ↦ volume.real (halfspacePolytope T.normals h)
  have hshift : ∀ h, V (h + translationVecLM T.normals (-x₀)) = V h := fun h ↦ by
    dsimp only [V]
    rw [halfspacePolytope_add_translationVecLM, Measure.real_def, measure_vadd, ← Measure.real_def]
  have hbound : ∀ {h : Fin N → ℝ} {ε : ℝ}, 0 < ε → ε < 1 → ‖h - h₀‖ < ε * r →
      (1 - ε) ^ n * V h₀ ≤ V h ∧ V h ≤ (1 + ε) ^ n * V h₀ := by
    intro h ε hε hε1 hdist; let h' := h + translationVecLM T.normals (-x₀)
    have hpi : ∀ i, (1 - ε) * h₁ i ≤ h' i ∧ h' i ≤ (1 + ε) * h₁ i := fun i ↦ by
      have hi : |h i - h₀ i| ≤ ‖h - h₀‖ := norm_le_pi_norm (h - h₀) i
      have hri : r ≤ h₁ i := Finset.inf'_le h₁ (Finset.mem_univ i)
      have hdiff : h' i - h₁ i = h i - h₀ i := by simp [h', h₁]
      exact ⟨by nlinarith [(abs_le.mp (hi.trans hdist.le)).1],
        by nlinarith [(abs_le.mp (hi.trans hdist.le)).2]⟩
    have hsub1 : (1 - ε) • halfspacePolytope T.normals h₁ ⊆ halfspacePolytope T.normals h' := by
      rw [← halfspacePolytope_smul T.normals h₁ (by linarith : 0 < 1 - ε)]
      exact fun x hx i ↦ (hx i).trans (hpi i).1
    have hsub2 : halfspacePolytope T.normals h' ⊆ (1 + ε) • halfspacePolytope T.normals h₁ := by
      rw [← halfspacePolytope_smul T.normals h₁ (by linarith : 0 < 1 + ε)]
      exact fun x hx i ↦ (hx i).trans (hpi i).2
    have hfin2 : volume ((1 + ε) • halfspacePolytope T.normals h₁) ≠ ∞ := by
      rw [← halfspacePolytope_smul T.normals h₁ (by linarith)]
      exact (T.isCompact_halfspacePolytope (T.smul_mem_cone hh₁ (by linarith))).measure_lt_top.ne
    have hsmul : ∀ {c : ℝ}, 0 ≤ c →
        volume.real (c • halfspacePolytope T.normals h₁) = c ^ n * V h₀ := fun {c} hc ↦ by
      rw [Measure.real_def, Measure.addHaar_smul_of_nonneg volume hc, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc n), ← Measure.real_def]
      exact congrArg (c ^ n * ·) (hshift h₀)
    rw [← hshift h]
    exact ⟨(hsmul (by linarith)).symm.trans_le
        (measureReal_mono hsub1 (ne_top_of_le_ne_top hfin2 (measure_mono hsub2))),
      (measureReal_mono hsub2 hfin2).trans_eq (hsmul (by linarith))⟩
  rw [Metric.continuousAt_iff]; intro η hη
  have h1 : Filter.Tendsto (fun ε : ℝ ↦ (1 - ε) ^ n * V h₀) (𝓝 0) (𝓝 (V h₀)) := by
    simpa using (by fun_prop : Continuous fun ε : ℝ ↦ (1 - ε) ^ n * V h₀).tendsto 0
  have h2 : Filter.Tendsto (fun ε : ℝ ↦ (1 + ε) ^ n * V h₀) (𝓝 0) (𝓝 (V h₀)) := by
    simpa using (by fun_prop : Continuous fun ε : ℝ ↦ (1 + ε) ^ n * V h₀).tendsto 0
  obtain ⟨δ₁, hδ₁, hε₁⟩ := Metric.tendsto_nhds_nhds.mp h1 η hη
  obtain ⟨δ₂, hδ₂, hε₂⟩ := Metric.tendsto_nhds_nhds.mp h2 η hη
  let ε := min (1 / 2) (min (δ₁ / 2) (δ₂ / 2))
  have hε_pos : 0 < ε := by positivity
  refine ⟨ε * r, mul_pos hε_pos hr, fun h hh ↦ ?_⟩
  have ⟨hl, hu⟩ := hbound (h := h) hε_pos
    (by linarith [min_le_left (1 / 2) (min (δ₁ / 2) (δ₂ / 2))])
    (by simpa [dist_eq_norm] using hh)
  have hd1 := hε₁ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    linarith [min_le_right (1 / 2) (min (δ₁ / 2) (δ₂ / 2)), min_le_left (δ₁ / 2) (δ₂ / 2)])
  have hd2 := hε₂ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    linarith [min_le_right (1 / 2) (min (δ₁ / 2) (δ₂ / 2)), min_le_right (δ₁ / 2) (δ₂ / 2)])
  rw [Real.dist_eq] at hd1 hd2 ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hd1).1], by linarith [(abs_lt.mp hd2).2]⟩

private lemma volume_real_halfspacePolytope_eq_sum_facet_pos (hn : 2 ≤ n) {h : Fin N → ℝ}
    (hh : h ∈ T.cone) (hpos : ∀ i : Fin N, 0 < h i) :
    volume.real (halfspacePolytope T.normals h) =
      (1 / (n : ℝ)) * ∑ i : Fin N, h i *
        volume.real (halfspacePolytope (T.facetType hn i).normals (T.facetHeightMap hn i h)) := by
  let sec : Fin N → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    {x ∈ halfspacePolytope T.normals h | ∀ j, h i * ⟪x, T.normals j⟫ ≤ h j * ⟪x, T.normals i⟫}
  have hsec_eq : ∀ i, sec i = halfspacePolytope T.normals h ∩
      ⋂ j, {x | ⟪x, h i • T.normals j - h j • T.normals i⟫ ≤ 0} := fun i ↦ by
    ext x; simp only [sec, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      inner_sub_right, real_inner_smul_right, sub_nonpos]
  have hsec_conv : ∀ i, Convex ℝ (sec i) := fun i ↦
    hsec_eq i ▸ (convex_halfspacePolytope _ _).inter (convex_iInter fun j ↦ convex_inner_le _ 0)
  have hsec_closed : ∀ i, IsClosed (sec i) := fun i ↦
    hsec_eq i ▸ (isClosed_halfspacePolytope _ _).inter (isClosed_iInter fun _ ↦
      isClosed_le (continuous_id.inner continuous_const) continuous_const)
  have hunion : (⋃ i, sec i) = halfspacePolytope T.normals h := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun _ _ hx ↦ hx.1) fun x hx ↦ ?_
    obtain ⟨i, _, himax⟩ := Finset.univ.exists_max_image (fun j ↦ ⟪x, T.normals j⟫ / h j)
      (univ_fin_nonempty T (by omega))
    refine Set.mem_iUnion.mpr ⟨i, hx, fun j ↦ ?_⟩
    have hle := himax j (Finset.mem_univ j)
    rw [div_le_div_iff₀ (hpos j) (hpos i)] at hle; linarith
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin N ↦ interior (sec i)) := by
    intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    let v := h i • T.normals j - h j • T.normals i
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have heq : h i • T.normals j = h j • T.normals i := sub_eq_zero.mp h0
      have hnorm : h i = h j := by
        simpa [norm_smul, T.norm_normals, Real.norm_of_nonneg (hpos _).le] using congrArg norm heq
      exact hij
        (T.normals_injective ⟨h, hh⟩ (smul_right_injective _ (hpos j).ne' (hnorm ▸ heq))).symm
    have hxv : ∀ z, ⟪z, v⟫ = h i * ⟪z, T.normals j⟫ - h j * ⟪z, T.normals i⟫ := fun z ↦ by
      simp [v, inner_sub_right, real_inner_smul_right]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxi)
    have hmem : x + (r / (2 * ‖v‖)) • v ∈ sec i := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hv_ne)]; linarith
    have hle : ⟪x + (r / (2 * ‖v‖)) • v, v⟫ ≤ 0 := by
      linarith [hmem.2 j, hxv (x + (r / (2 * ‖v‖)) • v)]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
    have : 0 < (r / (2 * ‖v‖)) * ‖v‖ ^ 2 := by positivity
    linarith [(interior_subset hxj).2 i, hxv x]
  have hfan := T.normalFan_complete ⟨h, hh⟩
  have hsec_vol : ∀ i : Fin N, volume (sec i) = ENNReal.ofReal (h i / (n : ℝ)) *
      volume {y : (ℝ ∙ T.normals i)ᗮ |
        (y : EuclideanSpace ℝ (Fin n)) + h i • T.normals i ∈ halfspacePolytope T.normals h} := by
    intro i
    let F := {y : (ℝ ∙ T.normals i)ᗮ |
      (y : EuclideanSpace ℝ (Fin n)) + h i • T.normals i ∈ halfspacePolytope T.normals h}
    have hdim : finrank ℝ (ℝ ∙ T.normals i)ᗮ = n - 1 := by
      have hne : T.normals i ≠ 0 := fun h0 ↦ by have := T.norm_normals i; simp [h0] at this
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ T.normals i)
      rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at h1; omega
    have hinner_t : ∀ (y : (ℝ ∙ T.normals i)ᗮ) (t : ℝ),
        ⟪(y : EuclideanSpace ℝ (Fin n)) + t • T.normals i, T.normals i⟫ = t := fun y t ↦ by
      rw [inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property, zero_add,
        real_inner_smul_left, real_inner_self_eq_norm_sq, T.norm_normals i]; ring
    have hslice_empty : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) (h i) →
        {y : (ℝ ∙ T.normals i)ᗮ |
          (y : EuclideanSpace ℝ (Fin n)) + t • T.normals i ∈ sec i} = ∅ := by
      intro t ht; ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hy; apply ht; refine ⟨?_, hinner_t y t ▸ hy.1 i⟩
      let x := (y : EuclideanSpace ℝ (Fin n)) + t • T.normals i
      by_cases hx0 : x = 0
      · rw [← hinner_t y t, show (y : EuclideanSpace ℝ (Fin n)) + t • T.normals i = x from rfl,
          hx0, inner_zero_left]
      · obtain ⟨I, _, w, hw, _, hx_sum⟩ := hfan x
        have hpos_x : 0 < h i * ‖x‖ ^ 2 := mul_pos (hpos i) (sq_pos_of_pos (norm_pos_iff.mpr hx0))
        have hsum_le : h i * ‖x‖ ^ 2 ≤ (∑ k ∈ I, w k * h k) * t := by
          rw [← real_inner_self_eq_norm_sq]; conv_lhs => rhs; rhs; rw [hx_sum]
          rw [inner_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [real_inner_smul_right, ← mul_assoc, mul_comm (h i) (w k), mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hinner_t y t ▸ hy.2 k) (hw k)
        have hsum_nn : 0 ≤ ∑ k ∈ I, w k * h k :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (hpos k).le
        by_contra ht_neg; push Not at ht_neg
        linarith [mul_nonpos_of_nonneg_of_nonpos hsum_nn ht_neg.le]
    have hslice_pos : ∀ t ∈ Set.Ioc (0 : ℝ) (h i),
        {y : (ℝ ∙ T.normals i)ᗮ | (y : EuclideanSpace ℝ (Fin n)) + t • T.normals i ∈ sec i} =
          (t / h i) • F := by
      intro t ⟨ht0, htle⟩; let s := t / h i
      have hs0 : 0 < s := div_pos ht0 (hpos i)
      have hs1 : s ≤ 1 := (div_le_one (hpos i)).mpr htle
      have hst : s * h i = t := div_mul_cancel₀ t (hpos i).ne'
      ext y; rw [show t / h i = s from rfl]
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem₀ hs0.ne', F]
      have hx_eq : (y : EuclideanSpace ℝ (Fin n)) + t • T.normals i =
          s • (((s⁻¹ • y : (ℝ ∙ T.normals i)ᗮ) : EuclideanSpace ℝ (Fin n)) +
            h i • T.normals i) := by
        rw [smul_add, Submodule.coe_smul_of_tower, smul_inv_smul₀ hs0.ne', smul_smul, hst]
      refine ⟨fun hy j ↦ ?_, fun hz ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
      · have hle := hy.2 j
        rw [hinner_t y t, hx_eq, real_inner_smul_left, ← mul_assoc, mul_comm (h i) s, hst] at hle
        exact le_of_mul_le_mul_left (by linarith) ht0
      · rw [hx_eq, real_inner_smul_left]
        exact (mul_le_mul_of_nonneg_left (hz j) hs0.le).trans (by nlinarith [hpos j])
      · rw [hinner_t y t, hx_eq, real_inner_smul_left, ← mul_assoc, mul_comm (h i) s, hst]
        linarith [mul_le_mul_of_nonneg_left (hz j) ht0.le]
    rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection (T.normals i) (T.norm_normals i)
      (hsec_closed i).measurableSet.nullMeasurableSet,
      ← setLIntegral_eq_of_support_subset (s := Set.Icc 0 (h i)) (fun t ht ↦ by
        simp only [Function.mem_support, ne_eq] at ht
        by_contra hnot; exact ht (by rw [hslice_empty t hnot, measure_empty])),
      ← restrict_Ioc_eq_restrict_Icc,
      setLIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ by
        rw [hslice_pos t ht, Measure.addHaar_smul_of_nonneg volume (div_nonneg ht.1.le (hpos i).le),
          hdim]),
      lintegral_mul_const _ (by fun_prop)]
    congr 1
    have hint : IntegrableOn (fun t : ℝ ↦ (t / h i) ^ (n - 1)) (Set.Ioc 0 (h i)) volume :=
      ((continuous_id.div_const (h i)).pow (n - 1)).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc
        fun t ht ↦ pow_nonneg (div_nonneg ht.1.le (hpos i).le) _),
      ← intervalIntegral.integral_of_le (hpos i).le]
    simp_rw [div_pow]
    have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
    rw [intervalIntegral.integral_div, integral_pow, zero_pow (by omega), sub_zero,
      show n - 1 + 1 = n by omega, hn_cast, div_div, show h i ^ n = h i * h i ^ (n - 1) by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]]
    congr 1; field_simp [(hpos i).ne', (show (n : ℝ) ≠ 0 by positivity)]
  rw [Measure.real_def, ← hunion, TauCeti.addHaar_iUnion_of_convex hsec_conv hdisj, tsum_fintype,
    ENNReal.toReal_sum fun i _ ↦ by
      rw [hsec_vol i]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((T.isCompact_halfspacePolytope hh).isBounded.volume_hyperplaneSection_lt_top _ _).ne,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsec_vol i, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (hpos i).le (by positivity)),
    ← Measure.real_def, T.volume_real_facetSection_eq hn i hh]; ring

/-- **Pyramid volume formula** (Schneider, §7.3): for `2 ≤ n` and `h ∈ T.cone`,
`vol_n(P(h)) = (1 / n) * ∑ i, h i * vol_{n-1}(F_i(h))`. -/
theorem volume_real_halfspacePolytope_eq_sum_facet (hn : 2 ≤ n) {h : Fin N → ℝ}
    (hh : h ∈ T.cone) :
    volume.real (halfspacePolytope T.normals h) =
      (1 / (n : ℝ)) * ∑ i : Fin N, h i *
        volume.real (halfspacePolytope (T.facetType hn i).normals (T.facetHeightMap hn i h)) := by
  let A : Fin N → ℝ := fun i ↦
    volume.real (halfspacePolytope (T.facetType hn i).normals (T.facetHeightMap hn i h))
  have hAt : ∀ x ∈ interior (halfspacePolytope T.normals h),
      volume.real (halfspacePolytope T.normals h) =
        (1 / (n : ℝ)) * ∑ i : Fin N, (h i - ⟪x, T.normals i⟫) * A i := fun x hx ↦ by
    have hvol := T.volume_real_halfspacePolytope_eq_sum_facet_pos hn
      (T.add_translationVecLM_mem_cone hh (-x)) fun i ↦ by
        have hlt := (T.mem_interior_halfspacePolytope_iff.mp hx) i
        change 0 < h i + ⟪-x, T.normals i⟫; rw [inner_neg_left]; linarith
    rw [halfspacePolytope_add_translationVecLM, Measure.real_def, measure_vadd,
      ← Measure.real_def] at hvol
    rw [hvol]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [T.volume_real_facetHeightMap_add_translationVecLM hn i h (-x)]
    change (h i + ⟪-x, T.normals i⟫) * A i = _; rw [inner_neg_left]; ring
  obtain ⟨x₀, hx₀⟩ := hh.2.2; have h1 := hAt x₀ hx₀
  by_cases hx0 : x₀ = 0
  · simpa [hx0] using h1
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    let c : ℝ := r / (2 * ‖x₀‖)
    have hc : 0 < c := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hx0))
    have hx₁ : x₀ + c • x₀ ∈ interior (halfspacePolytope T.normals h) := interior_mono hball (by
      rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hc.le, div_mul_eq_mul_div,
        mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hx0)]; linarith)
    have h2 := hAt (x₀ + c • x₀) hx₁
    have hdiff : (1 / (n : ℝ)) * c * ∑ i, ⟪x₀, T.normals i⟫ * A i = 0 := by
      have hsub : (1 / (n : ℝ)) * ∑ i, ((h i - ⟪x₀, T.normals i⟫) * A i -
          (h i - ⟪x₀ + c • x₀, T.normals i⟫) * A i) = 0 := by
        rw [Finset.sum_sub_distrib, mul_sub]; linarith
      simp_rw [show ∀ i, (h i - ⟪x₀, T.normals i⟫) * A i -
          (h i - ⟪x₀ + c • x₀, T.normals i⟫) * A i = c * (⟪x₀, T.normals i⟫ * A i) from
        fun i ↦ by rw [inner_add_left, real_inner_smul_left]; ring, ← Finset.mul_sum] at hsub
      linarith
    have hsum0 : ∑ i, ⟪x₀, T.normals i⟫ * A i = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (by positivity)
    rw [h1]; congr 1; simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith

/-- **First variation of polytope volume** (Schneider, §7.3): for `2 ≤ n`, `h ∈ T.cone`, and
facet `i`, `∂/∂t|_{t=0} vol_n(P(h + t e_i)) = vol_{n-1}(F_i(h))`. -/
theorem hasDerivAt_volume_real_halfspacePolytope_update (hn : 2 ≤ n) {h : Fin N → ℝ}
    (hh : h ∈ T.cone) (i : Fin N) :
    HasDerivAt
      (fun t : ℝ ↦ volume.real (halfspacePolytope T.normals (h + t • Pi.single i (1 : ℝ))))
      (volume.real (halfspacePolytope (T.facetType hn i).normals (T.facetHeightMap hn i h))) 0 := by
  let ht : ℝ → Fin N → ℝ := fun t ↦ h + t • Pi.single i (1 : ℝ)
  let A₀ := volume.real (halfspacePolytope (T.facetType hn i).normals (T.facetHeightMap hn i h))
  let sec : ℝ → Set (ℝ ∙ T.normals i)ᗮ := fun s ↦
    {y | (y : EuclideanSpace ℝ (Fin n)) + s • T.normals i ∈
      halfspacePolytope T.normals (ht (s - h i))}
  have hht_i : ∀ t, ht t i = h i + t := fun t ↦ by simp [ht]
  have hht_ne : ∀ (t : ℝ) {j}, j ≠ i → ht t j = h j := fun t j hji ↦ by
    simp [ht, Pi.single_eq_of_ne hji]
  have hslice_eq : ∀ {t s : ℝ}, s ≤ h i + t →
      {y : (ℝ ∙ T.normals i)ᗮ |
        (y : EuclideanSpace ℝ (Fin n)) + s • T.normals i ∈ halfspacePolytope T.normals (ht t)} =
      sec s := by
    intro t s hs; ext y; simp only [sec, Set.mem_ofPred_eq, mem_halfspacePolytope_iff]
    have hself : ⟪(y : EuclideanSpace ℝ (Fin n)) + s • T.normals i, T.normals i⟫ = s := by
      rw [inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property, zero_add,
        real_inner_smul_left, real_inner_self_eq_norm_sq, T.norm_normals i]; ring
    refine ⟨fun hx j ↦ ?_, fun hx j ↦ ?_⟩ <;> by_cases hji : j = i
    · rw [hji, hself, hht_i]; ring_nf; exact le_rfl
    · simpa [hht_ne _ hji] using hx j
    · rw [hji, hself, hht_i]; exact hs
    · simpa [hht_ne _ hji] using hx j
  have hcont_ht : Continuous ht := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨δ, hδ, hδ_cone⟩ := Metric.isOpen_iff.mp (T.isOpen_cone.preimage hcont_ht) 0
    (by simpa [ht] using hh)
  have hsec_eq_A : ∀ s, |s - h i| < δ → volume (sec s) = ENNReal.ofReal (volume.real
      (halfspacePolytope (T.facetType hn i).normals (T.facetHeightMap hn i (ht (s - h i))))) :=
    fun s hs ↦ by
      have hcone : ht (s - h i) ∈ T.cone := hδ_cone (by simpa [Real.dist_eq] using hs)
      have hfin : volume (sec s) ≠ ∞ :=
        ((T.isCompact_halfspacePolytope hcone).isBounded.volume_hyperplaneSection_lt_top _ _).ne
      have hvol_eq := T.volume_real_facetSection_eq hn i hcone
      rw [hht_i, add_sub_cancel] at hvol_eq
      rw [← ENNReal.ofReal_toReal hfin, ← Measure.real_def, hvol_eq]
  have hcont_sec : ContinuousAt (fun s ↦ volume.real (halfspacePolytope (T.facetType hn i).normals
      (T.facetHeightMap hn i (ht (s - h i))))) (h i) := by
    have hf : ContinuousAt (fun s ↦ T.facetHeightMap hn i (ht (s - h i))) (h i) :=
      ((T.facetHeightMap hn i).continuous_of_finiteDimensional.comp
        (hcont_ht.comp (continuous_id.sub continuous_const))).continuousAt
    have h0 : T.facetHeightMap hn i (ht (h i - h i)) = T.facetHeightMap hn i h := by simp [ht]
    exact ContinuousAt.comp
      (g := fun g ↦ volume.real (halfspacePolytope (T.facetType hn i).normals g))
      (h0.symm ▸ (T.facetType hn i).continuousAt_volume_real_halfspacePolytope (by omega)
        (T.facetHeightMap_mem_cone hn i hh)) hf
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]; intro η hη
  obtain ⟨δ₁, hδ₁, hη₁⟩ := Metric.continuousAt_iff.mp hcont_sec (η / 2) (half_pos hη)
  refine ⟨min δ δ₁, lt_min hδ hδ₁, fun t ht_ne ht_lt ↦ ?_⟩
  have htabs : |t| < min δ δ₁ := by simpa [Real.dist_eq] using ht_lt
  have htd : |t| < δ := lt_of_lt_of_le htabs (min_le_left _ _)
  have htd₁ : |t| < δ₁ := lt_of_lt_of_le htabs (min_le_right _ _)
  have hbounds : ∀ s, |s - h i| ≤ |t| →
      ENNReal.ofReal (A₀ - η / 2) ≤ volume (sec s) ∧ volume (sec s) ≤ ENNReal.ofReal (A₀ + η / 2) :=
    fun s hs ↦ by
      rw [hsec_eq_A s (lt_of_le_of_lt hs htd)]
      have hclose := hη₁ (by simpa [Real.dist_eq] using lt_of_le_of_lt hs htd₁)
      rw [show ht (h i - h i) = h by simp [ht], Real.dist_eq] at hclose
      exact ⟨ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp hclose).1]),
        ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp hclose).2])⟩
  have hslab : ∀ {a b : ℝ}, a < b → a ∈ Set.Icc (h i - |t|) (h i + |t|) →
      b ∈ Set.Icc (h i - |t|) (h i + |t|) →
      |(∫⁻ s in Set.Ioc a b, volume (sec s)).toReal / (b - a) - A₀| < η := by
    intro a b hab ha hb
    have hlo : ENNReal.ofReal (A₀ - η / 2) * ENNReal.ofReal (b - a) ≤
        ∫⁻ s in Set.Ioc a b, volume (sec s) :=
      (by rw [setLIntegral_const, Real.volume_Ioc] : _ = _).trans_le <|
        setLIntegral_mono' measurableSet_Ioc fun s hs ↦
          (hbounds s (abs_le.mpr ⟨by linarith [ha.1, hs.1], by linarith [hb.2, hs.2]⟩)).1
    have hhi : ∫⁻ s in Set.Ioc a b, volume (sec s) ≤
        ENNReal.ofReal (A₀ + η / 2) * ENNReal.ofReal (b - a) :=
      (setLIntegral_mono' measurableSet_Ioc fun s hs ↦
        (hbounds s (abs_le.mpr ⟨by linarith [ha.1, hs.1], by linarith [hb.2, hs.2]⟩)).2).trans_eq <|
        by rw [setLIntegral_const, Real.volume_Ioc]
    have hhi_ne : ENNReal.ofReal (A₀ + η / 2) * ENNReal.ofReal (b - a) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hA0_nn : 0 ≤ A₀ := measureReal_nonneg
    have hba : 0 < b - a := by linarith
    have hlo' : (A₀ - η / 2) * (b - a) ≤ (∫⁻ s in Set.Ioc a b, volume (sec s)).toReal := by
      by_cases hneg : A₀ - η / 2 ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg hneg hba.le).trans ENNReal.toReal_nonneg
      · push Not at hneg; have := ENNReal.toReal_mono (ne_top_of_le_ne_top hhi_ne hhi) hlo
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hneg.le,
          ENNReal.toReal_ofReal hba.le] at this
    have hhi' : (∫⁻ s in Set.Ioc a b, volume (sec s)).toReal ≤ (A₀ + η / 2) * (b - a) := by
      have := ENNReal.toReal_mono hhi_ne hhi
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal hba.le] at this
    rw [abs_lt]; constructor <;> [rw [lt_sub_iff_add_lt, lt_div_iff₀ hba];
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hba]] <;> nlinarith
  have hdiff_eq : ∀ {t₁ t₂ : ℝ}, t₁ < t₂ → ht t₂ ∈ T.cone →
      volume.real (halfspacePolytope T.normals (ht t₂)) -
        volume.real (halfspacePolytope T.normals (ht t₁)) =
      (∫⁻ s in Set.Ioc (h i + t₁) (h i + t₂), volume (sec s)).toReal := by
    intro t₁ t₂ hlt hcone₂
    have hsub : halfspacePolytope T.normals (ht t₁) ⊆ halfspacePolytope T.normals (ht t₂) := by
      intro x hx j; by_cases hji : j = i
      · rw [hji, hht_i]; have := hx i; rw [hht_i] at this; linarith
      · rw [hht_ne t₂ hji]; simpa [hht_ne t₁ hji] using hx j
    have hsdiff : halfspacePolytope T.normals (ht t₂) \ halfspacePolytope T.normals (ht t₁) =
        {x ∈ halfspacePolytope T.normals (ht t₂) |
          ⟪T.normals i, x⟫ ∈ Set.Ioc (h i + t₁) (h i + t₂)} := by
      ext x; simp only [Set.mem_sdiff, mem_halfspacePolytope_iff, Set.mem_Ioc, Set.mem_ofPred_eq]
      rw [real_inner_comm x (T.normals i)]
      refine ⟨fun ⟨hx, hnx⟩ ↦ ⟨hx, ?_, by simpa [hht_i] using hx i⟩,
        fun ⟨hx, hgt, _⟩ ↦ ⟨hx, fun hx1 ↦ by linarith [hx1 i, hht_i t₁]⟩⟩
      by_contra hle; push Not at hle; apply hnx; intro j
      by_cases hji : j = i; · rw [hji, hht_i]; exact hle
      · rw [hht_ne t₁ hji]; simpa [hht_ne t₂ hji] using hx j
    rw [← measureReal_sdiff (μ := volume) hsub (isClosed_halfspacePolytope _ _).measurableSet
      (T.isCompact_halfspacePolytope hcone₂).measure_lt_top.ne, hsdiff, Measure.real_def,
      TauCeti.volume_sep_inner_mem_eq_setLIntegral (T.normals i) (T.norm_normals i)
        (isClosed_halfspacePolytope _ _).measurableSet.nullMeasurableSet measurableSet_Ioc]
    congr 1
    exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg volume (hslice_eq hs.2)
  have hht0 : ht 0 = h := by simp [ht]
  rw [Real.dist_eq, smul_eq_mul, zero_add]
  simp only [show h + (0 : ℝ) • Pi.single i (1 : ℝ) = h from by simp]
  rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
  · have hd := hdiff_eq ht_neg (hht0.symm ▸ hh); rw [hht0, add_zero] at hd
    have hmul : t⁻¹ * (volume.real (halfspacePolytope T.normals (ht t)) -
        volume.real (halfspacePolytope T.normals h)) =
        (volume.real (halfspacePolytope T.normals h) -
          volume.real (halfspacePolytope T.normals (ht t))) / (h i - (h i + t)) := by
      rw [sub_add_cancel_left]; field_simp [ht_ne]; ring
    rw [show h + t • Pi.single i (1 : ℝ) = ht t from rfl, hmul, hd]
    exact hslab (a := h i + t) (b := h i) (by linarith)
      ⟨by rw [abs_of_neg ht_neg]; linarith, by rw [abs_of_neg ht_neg]; linarith⟩
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
  · have hd := hdiff_eq ht_pos (hδ_cone (by simpa [Real.dist_eq] using htd))
    rw [hht0, add_zero] at hd
    rw [show h + t • Pi.single i (1 : ℝ) = ht t from rfl, hd, inv_mul_eq_div]
    simpa [add_sub_cancel_left] using hslab (a := h i) (b := h i + t) (by linarith)
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      ⟨by rw [abs_of_pos ht_pos]; linarith, by rw [abs_of_pos ht_pos]⟩

end VolumeAndDeriv

end SimplePolytopeType

/-! ### Concrete witness: standard square `[-1, 1]^2` in `ℝ^2` -/

section SquareWitness

/-- The four unit outer normals `±e_0, ±e_1` of the square `[-1, 1]^2 ⊂ ℝ^2`. -/
@[expose] def squareNormals : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1
  | 1 => -EuclideanSpace.single 0 1
  | 2 => EuclideanSpace.single 1 1
  | 3 => -EuclideanSpace.single 1 1

private lemma squareNormals_linIndep {a b : Fin 4} (hab : a ≠ b) (ha : a = 0 ∨ a = 1)
    (hb : b = 2 ∨ b = 3) :
    LinearIndependent ℝ (fun i : ({a, b} : Finset (Fin 4)) ↦ squareNormals i.val) := by
  rw [Fintype.linearIndependent_iff]; intro g hsum
  have hpair : g ⟨a, by simp⟩ • squareNormals a + g ⟨b, by simp⟩ • squareNormals b = 0 := by
    rw [Finset.univ_eq_attach, show ({a, b} : Finset (Fin 4)).attach = {⟨a, by simp⟩, ⟨b, by simp⟩}
      by ext ⟨x, hx⟩; simp [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
      Finset.sum_pair (fun h ↦ hab (congrArg Subtype.val h))] at hsum; exact hsum
  have hi : ∀ k : Fin 2, ⟪g ⟨a, by simp⟩ • squareNormals a + g ⟨b, by simp⟩ • squareNormals b,
      EuclideanSpace.single k 1⟫ = 0 := fun k ↦ by rw [hpair, inner_zero_left]
  have hga : g ⟨a, by simp⟩ = 0 := by
    have h0 := hi 0; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [squareNormals, inner_add_left, EuclideanSpace.inner_single_right] at h0 <;> linarith
  have hgb : g ⟨b, by simp⟩ = 0 := by
    have h1 := hi 1; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [squareNormals, inner_add_left, EuclideanSpace.inner_single_right] at h1 <;> linarith
  rintro ⟨x, hx⟩
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact hga
  · rcases Finset.mem_singleton.mp hx' with rfl; exact hgb

/-- The standard square `[-1, 1]^2 ⊂ EuclideanSpace ℝ (Fin 2)` as a `SimplePolytopeType 2 4`. -/
@[expose] def squareSimplePolytopeType : SimplePolytopeType 2 4 where
  normals := squareNormals
  norm_normals i := by fin_cases i <;> simp [squareNormals]
  vertices := {{0, 2}, {0, 3}, {1, 2}, {1, 3}}
  vertices_nonempty := ⟨{0, 2}, by simp⟩
  card_vertex I hI := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> decide
  linIndep_vertex I hI := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact squareNormals_linIndep (by decide) (Or.inl rfl) (Or.inl rfl)
    · exact squareNormals_linIndep (by decide) (Or.inl rfl) (Or.inr rfl)
    · exact squareNormals_linIndep (by decide) (Or.inr rfl) (Or.inl rfl)
    · exact squareNormals_linIndep (by decide) (Or.inr rfl) (Or.inr rfl)
  incident_facet i := by
    fin_cases i
    · exact ⟨{0, 2}, by simp, by simp⟩
    · exact ⟨{1, 2}, by simp, by simp⟩
    · exact ⟨{0, 2}, by simp, by simp⟩
    · exact ⟨{0, 3}, by simp, by simp⟩

/-- The support vector `h = (1, 1, 1, 1)` lies in `squareSimplePolytopeType.cone`, witnessing
that `squareSimplePolytopeType.cone` is nonempty. -/
theorem ones_mem_squareSimplePolytopeType_cone :
    (fun _ : Fin 4 ↦ (1 : ℝ)) ∈ squareSimplePolytopeType.cone := by
  have hfan : squareSimplePolytopeType.IsCompleteNormalFan := by
    intro c
    have hc : c = c 0 • EuclideanSpace.single (0 : Fin 2) 1 +
        c 1 • EuclideanSpace.single (1 : Fin 2) 1 := by ext k; fin_cases k <;> simp
    have hmk : ∀ (a b : Fin 4) (wa wb : ℝ),
        ({a, b} : Finset (Fin 4)) ∈ squareSimplePolytopeType.vertices → a ≠ b → 0 ≤ wa → 0 ≤ wb →
        c = wa • squareNormals a + wb • squareNormals b →
        ∃ I ∈ squareSimplePolytopeType.vertices, ∃ w : Fin 4 → ℝ,
          (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ I → w i = 0) ∧
            c = ∑ i ∈ I, w i • squareSimplePolytopeType.normals i :=
      fun a b wa wb hmem hab hwa hwb heq ↦
        ⟨{a, b}, hmem, fun i ↦ if i = a then wa else if i = b then wb else 0,
          fun i ↦ by dsimp only; split_ifs <;> linarith,
          fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                        simp [hi.1, hi.2],
          by rw [Finset.sum_pair hab]; simp [hab.symm, squareSimplePolytopeType, heq]⟩
    by_cases h0 : 0 ≤ c 0 <;> by_cases h1 : 0 ≤ c 1
    · exact hmk 0 2 (c 0) (c 1) (by decide) (by decide) h0 h1 (by simpa [squareNormals] using hc)
    · exact hmk 0 3 (c 0) (-c 1) (by decide) (by decide) h0 (by linarith)
        (by simpa [squareNormals, neg_smul, smul_neg] using hc)
    · exact hmk 1 2 (-c 0) (c 1) (by decide) (by decide) (by linarith) h1
        (by simpa [squareNormals, neg_smul, smul_neg] using hc)
    · exact hmk 1 3 (-c 0) (-c 1) (by decide) (by decide) (by linarith) (by linarith)
        (by simpa [squareNormals, neg_smul, smul_neg] using hc)
  refine squareSimplePolytopeType.isInCone_of_strictSlack hfan fun I hI j hj ↦ ?_
  have hchk : ∀ (a b : Fin 4) (s₀ s₁ : ℝ),
      ({a, b} : Finset (Fin 4)) ∈ squareSimplePolytopeType.vertices →
      ⟪WithLp.toLp 2 ![s₀, s₁], squareNormals a⟫ = 1 →
      ⟪WithLp.toLp 2 ![s₀, s₁], squareNormals b⟫ = 1 →
      (∀ k : Fin 4, k ∉ ({a, b} : Finset (Fin 4)) →
        ⟪WithLp.toLp 2 ![s₀, s₁], squareNormals k⟫ < 1) →
      ∀ k : Fin 4, k ∉ ({a, b} : Finset (Fin 4)) →
        ⟪squareSimplePolytopeType.vertexPoint {a, b} (fun _ ↦ 1),
          squareSimplePolytopeType.normals k⟫ < 1 := fun a b s₀ s₁ hmem ha hb hlt k hk ↦ by
    have hv : squareSimplePolytopeType.vertexPoint {a, b} (fun _ ↦ 1) = WithLp.toLp 2 ![s₀, s₁] :=
      (squareSimplePolytopeType.eq_vertexPoint_of_inner_eq hmem fun m hm ↦ by
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact ha
        · rw [Finset.mem_singleton.mp hm']; exact hb).symm
    rw [hv]; exact hlt k hk
  simp only [squareSimplePolytopeType, Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl | rfl | rfl
  · exact hchk 0 2 1 1 (by decide)
      (by simp [squareNormals, EuclideanSpace.inner_single_right])
      (by simp [squareNormals, EuclideanSpace.inner_single_right])
      (fun k hk ↦ by fin_cases k <;> simp_all [squareNormals, EuclideanSpace.inner_single_right])
      j hj
  · exact hchk 0 3 1 (-1) (by decide)
      (by simp [squareNormals, EuclideanSpace.inner_single_right])
      (by simp [squareNormals, EuclideanSpace.inner_single_right])
      (fun k hk ↦ by fin_cases k <;> simp_all [squareNormals, EuclideanSpace.inner_single_right])
      j hj
  · exact hchk 1 2 (-1) 1 (by decide)
      (by simp [squareNormals, EuclideanSpace.inner_single_right])
      (by simp [squareNormals, EuclideanSpace.inner_single_right])
      (fun k hk ↦ by fin_cases k <;> simp_all [squareNormals, EuclideanSpace.inner_single_right])
      j hj
  · exact hchk 1 3 (-1) (-1) (by decide)
      (by simp [squareNormals, EuclideanSpace.inner_single_right])
      (by simp [squareNormals, EuclideanSpace.inner_single_right])
      (fun k hk ↦ by fin_cases k <;> simp_all [squareNormals, EuclideanSpace.inner_single_right])
      j hj

/-- Non-vacuity negative witness: `h = (-1, -1, -1, -1)` does not lie in
`squareSimplePolytopeType.cone`. -/
theorem neg_ones_notMem_squareSimplePolytopeType_cone :
    (fun _ : Fin 4 ↦ (-1 : ℝ)) ∉ squareSimplePolytopeType.cone := by
  intro hmem
  obtain ⟨x, hx⟩ := squareSimplePolytopeType.nonempty_halfspacePolytope hmem
  have h0 := hx 0; have h1 := hx 1
  simp only [squareSimplePolytopeType, squareNormals, inner_neg_right] at h0 h1; linarith

end SquareWitness

end Convex
