module

public import PaperLib.Topology.JordanCurve.PlanarGraph.Subdivision

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import PaperLib.Topology.Path.Arc

/-!
# Pendant and Parallel Path Extensions of Straight-Line Planar Graphs

This module establishes straight-line planarity permanence on finite simple graphs under single
pendant leaf attachment, `r`-leaf star attachment, length-`r` pendant path attachment, and parallel
length-`2` path additions alongside an edge under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.attachPendantLeafGraph`, `PaperLib.SimpleGraph.attachPendantLeavesGraph`,
  `PaperLib.SimpleGraph.attachPendantPathGraph`: single-leaf, `r`-leaf star, and length-`r` pendant
  path extensions.
* `PaperLib.SimpleGraph.addParallelTwoPathGraph`,
  `PaperLib.SimpleGraph.addParallelTwoPathsGraph`: parallel length-`2` path extensions alongside an
  edge `{u, v}`.

## Main results

* `PaperLib.SimpleGraph.isStraightLinePlanar_attachPendantLeaf`,
  `PaperLib.SimpleGraph.isStraightLinePlanar_attachPendantLeaves`,
  `PaperLib.SimpleGraph.isStraightLinePlanar_attachPendantPath`: straight-line planarity permanence
  under pendant leaf, star, and path attachments.
* `PaperLib.SimpleGraph.isStraightLinePlanar_addParallelTwoPath`,
  `PaperLib.SimpleGraph.isStraightLinePlanar_addParallelTwoPaths`: straight-line planarity
  permanence under parallel length-`2` path additions.

## References

* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017, Chapter 4.
* B. Mohar and C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001.
* Tuomas Laakkonen, Konstantinos Meichanetzidis, John van de Wetering, *Picturing Counting
  Reductions with the ZH-Calculus*, arXiv:2304.02524 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph Complex Function Set Topology

/-! ### 1. Private 2D Cross-Product and Segment-Perturbation Helpers -/

section PrivateGeometry

private def cross2D (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma cross2D_self (u : ℂ) : cross2D u u = 0 := by simp [cross2D]; ring

private lemma cross2D_zero_right (u : ℂ) : cross2D u 0 = 0 := by simp [cross2D]

private lemma cross2D_skew (u v : ℂ) : cross2D u v = -cross2D v u := by simp [cross2D]; ring

private lemma cross2D_add_right (u v w : ℂ) :
    cross2D u (v + w) = cross2D u v + cross2D u w := by simp [cross2D]; ring

private lemma cross2D_sub_left (u v w : ℂ) :
    cross2D (u - v) w = cross2D u w - cross2D v w := by simp [cross2D]; ring

private lemma cross2D_sub_right (u v w : ℂ) :
    cross2D u (v - w) = cross2D u v - cross2D u w := by simp [cross2D]; ring

private lemma cross2D_smul_left (r : ℝ) (u v : ℂ) :
    cross2D (r • u) v = r * cross2D u v := by simp [cross2D]; ring

private lemma cross2D_smul_right (r : ℝ) (u v : ℂ) :
    cross2D u (r • v) = r * cross2D u v := by simp [cross2D]; ring

private lemma cross2D_I_mul_right (u : ℂ) :
    cross2D u (Complex.I * u) = Complex.normSq u := by
  simp [cross2D, Complex.normSq_apply]

private lemma exists_ray_cross2D_ne_zero (S : Finset ℂ) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ w ∈ S, w ≠ 0 → cross2D u w ≠ 0 := by
  let t : ℝ := if h : S.Nonempty then 1 + S.sup' h fun w ↦ |w.im / w.re| else 1
  refine ⟨1 + (t : ℂ) * Complex.I, fun h0 ↦ ?_, fun w hw hw0 hcr ↦ ?_⟩
  · have hre := congrArg Complex.re h0
    simp at hre
  · have hcr' : w.im - t * w.re = 0 := by
      simpa [cross2D] using hcr
    by_cases hre0 : w.re = 0
    · rw [hre0, mul_zero, sub_zero] at hcr'
      exact hw0 (Complex.ext hre0 hcr')
    · have ht_eq : t = w.im / w.re := by
        rw [eq_div_iff hre0]; linarith
      have hne : S.Nonempty := ⟨w, hw⟩
      have hle : |w.im / w.re| ≤ S.sup' hne fun z ↦ |z.im / z.re| :=
        Finset.le_sup' (fun z : ℂ ↦ |z.im / z.re|) hw
      have ht_gt : |w.im / w.re| < t := by
        dsimp only [t]; simp only [hne, ↓reduceDIte]; linarith
      linarith [le_abs_self (w.im / w.re)]

private lemma exists_pos_forall_finset {α : Type*} (s : Finset α) (P : α → ℝ → Prop)
    (hP : ∀ a ∈ s, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → P a ε) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ a ∈ s, P a ε := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, zero_lt_one, fun _ _ _ _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
  | @insert a t _ ih =>
    obtain ⟨ε₁, hε₁, h1⟩ := hP a (Finset.mem_insert_self a t)
    obtain ⟨ε₂, hε₂, h2⟩ := ih (fun b hb ↦ hP b (Finset.mem_insert_of_mem hb))
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε0 hε b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbt
    · exact h1 ε hε0 (lt_of_lt_of_le hε (min_le_left _ _))
    · exact h2 ε hε0 (lt_of_lt_of_le hε (min_le_right _ _)) b hbt

private lemma eventually_pos_and {P Q : ℝ → Prop}
    (hP : ∃ ε₁ > 0, ∀ ε, 0 < ε → ε < ε₁ → P ε)
    (hQ : ∃ ε₂ > 0, ∀ ε, 0 < ε → ε < ε₂ → Q ε) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → P ε ∧ Q ε := by
  rcases hP with ⟨ε₁, h₁, hp⟩
  rcases hQ with ⟨ε₂, h₂, hq⟩
  exact ⟨min ε₁ ε₂, lt_min h₁ h₂, fun ε h0 hlt ↦
    ⟨hp ε h0 (lt_of_lt_of_le hlt (min_le_left _ _)),
     hq ε h0 (lt_of_lt_of_le hlt (min_le_right _ _))⟩⟩

private lemma segment_range_eq_segment (a b : ℂ) :
    Set.range (_root_.Path.segment a b) = segment ℝ a b :=
  _root_.Path.range_segment a b

private lemma segment_image_Ioo_eq_openSegment (a b : ℂ) :
    _root_.Path.segment a b '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ a b := by
  ext z
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨1 - (t : ℝ), (t : ℝ), sub_pos.mpr ht1, ht0, sub_add_cancel _ _, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  · rintro ⟨r1, r2, hr1, hr2, hr12, rfl⟩
    have hr2_lt : r2 < 1 := by linarith
    refine ⟨⟨r2, hr2.le, hr2_lt.le⟩, ⟨hr2, hr2_lt⟩, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    have hr1_eq : 1 - r2 = r1 := by linarith
    simp only [hr1_eq]

private lemma isCompact_segment_complex (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [← segment_range_eq_segment]
  exact isCompact_range (_root_.Path.segment a b).continuous

private lemma left_notMem_openSegment_of_ne {a b : ℂ} (hab : a ≠ b) :
    a ∉ openSegment ℝ a b := by
  rintro ⟨r1, r2, _, hr2, hr12, hcomb⟩
  have h1 : r2 • (b - a) = 0 := by
    have : r1 • a + r2 • b - a = r2 • (b - a) := by
      rw [show r1 = 1 - r2 by linarith, sub_smul, one_smul, smul_sub]; abel
    rw [← this, hcomb, sub_self]
  rcases smul_eq_zero.mp h1 with h2 | hba
  · linarith
  · exact hab (sub_eq_zero.mp hba).symm

private lemma right_notMem_openSegment_of_ne {a b : ℂ} (hab : a ≠ b) :
    b ∉ openSegment ℝ a b := by
  rw [openSegment_symm]
  exact left_notMem_openSegment_of_ne hab.symm

private lemma isStraightLinePlanar_of_openSegment {W : Type*} {G : _root_.SimpleGraph W}
    (ν : W → ℂ) (hinj : Injective ν)
    (havoid : ∀ ⦃a b : W⦄, G.Adj a b → ∀ w : W, w ≠ a → w ≠ b →
      ν w ∉ openSegment ℝ (ν a) (ν b))
    (hdisj : ∀ ⦃a b c d : W⦄, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      Disjoint (openSegment ℝ (ν a) (ν b)) (openSegment ℝ (ν c) (ν d))) :
    HasStraightLineDrawing G := by
  refine ⟨ν, isPlanarDrawing_iff.mpr ⟨hinj,
    fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hinj.ne h.ne), ?_, ?_, ?_⟩⟩
  · intro a b _; rw [segment_range_eq_segment, segment_range_eq_segment, segment_symm]
  · intro a b hab w; rw [segment_image_Ioo_eq_openSegment]
    by_cases hwa : w = a
    · rw [hwa]; exact left_notMem_openSegment_of_ne (hinj.ne hab.ne)
    · by_cases hwb : w = b
      · rw [hwb]; exact right_notMem_openSegment_of_ne (hinj.ne hab.ne)
      · exact havoid hab w hwa hwb
  · intro a b c d hab hcd hne
    rw [segment_image_Ioo_eq_openSegment, segment_image_Ioo_eq_openSegment]
    exact hdisj hab hcd hne

private lemma eventually_disjoint_closed_segments_perturb_left {a b c d u : ℂ}
    (hdisj : Disjoint (segment ℝ a b) (segment ℝ c d)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Disjoint (segment ℝ (a + ε • u) b) (segment ℝ c d) := by
  by_cases hu : u = 0
  · exact ⟨1, zero_lt_one, fun ε _ _ ↦ by simpa [hu] using hdisj⟩
  · let K : Set (ℂ × ℂ) := segment ℝ a b ×ˢ segment ℝ c d
    have hKcpt : IsCompact K :=
      (isCompact_segment_complex a b).prod (isCompact_segment_complex c d)
    have hKne : K.Nonempty := ⟨(a, c), left_mem_segment ℝ a b, left_mem_segment ℝ c d⟩
    have hcont : ContinuousOn (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖) K :=
      (continuous_fst.sub continuous_snd).norm.continuousOn
    obtain ⟨p₀, hp₀K, hmin⟩ := hKcpt.exists_isMinOn hKne hcont
    have hm_pos : 0 < ‖p₀.1 - p₀.2‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ Set.disjoint_left.mp hdisj hp₀K.1 (h ▸ hp₀K.2))
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    refine ⟨‖p₀.1 - p₀.2‖ / ‖u‖, div_pos hm_pos hunorm, fun ε hε0 hε ↦ ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨r1, r2, hr1, hr2, hr12, hcomb⟩ hz2
    let p : ℂ := r1 • a + r2 • b
    have hp_mem : p ∈ segment ℝ a b := ⟨r1, r2, hr1, hr2, hr12, rfl⟩
    have hdiff : p - z = -(r1 • (ε • u)) := by dsimp only [p]; rw [← hcomb, smul_add]; abel
    have hnorm : ‖p - z‖ ≤ ε * ‖u‖ := by
      rw [hdiff, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hr1,
        Real.norm_of_nonneg hε0.le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg u)
    have hle : ‖p₀.1 - p₀.2‖ ≤ ‖p - z‖ := hmin (show (p, z) ∈ K from ⟨hp_mem, hz2⟩)
    have hlt : ε * ‖u‖ < ‖p₀.1 - p₀.2‖ := (lt_div_iff₀ hunorm).mp hε
    linarith

private lemma eventually_disjoint_new_edge_segment {a c d u : ℂ} (ha : a ∉ segment ℝ c d) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Disjoint (segment ℝ a (a + ε • u)) (segment ℝ c d) := by
  have hclosed : IsClosed (segment ℝ c d) := (isCompact_segment_complex c d).isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds ha)
  by_cases hu : u = 0
  · refine ⟨1, zero_lt_one, fun ε _ _ ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_⟩
    rcases hz1 with ⟨r1, r2, _, _, hr12, hcomb⟩
    have hz_eq : z = a := by rw [← hcomb, hu, smul_zero, add_zero, ← add_smul, hr12, one_smul]
    exact ha (hz_eq ▸ hz2)
  · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    refine ⟨δ / ‖u‖, div_pos hδ hunorm, fun ε hε0 hε ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_⟩
    rcases hz1 with ⟨r1, r2, hr1, hr2, hr12, hcomb⟩
    have hdiff : z - a = (r2 * ε) • u := by
      rw [← hcomb, smul_add, ← add_assoc, ← add_smul, hr12, one_smul, add_sub_cancel_left,
        smul_smul]
    have hdist : ‖z - a‖ < δ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (mul_nonneg hr2 hε0.le)]
      have hle : r2 * ε * ‖u‖ ≤ ε * ‖u‖ :=
        mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg u)
      have hlt : ε * ‖u‖ < δ := (lt_div_iff₀ hunorm).mp hε
      linarith
    exact hball (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hdist)) hz2

private lemma unit_ne_of_disjoint_openSegment {c a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hdisj : Disjoint (openSegment ℝ c (c + a)) (openSegment ℝ c (c + b))) :
    ‖a‖⁻¹ • a ≠ ‖b‖⁻¹ • b := by
  intro heq
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hb_eq : b = (‖b‖ / ‖a‖) • a := by
    have h1 := congrArg (fun z : ℂ ↦ ‖b‖ • z) heq
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hbn.ne', one_smul] at h1
    rw [div_eq_mul_inv]; exact h1.symm
  let t₁ : ℝ := min (1 / 2) (‖b‖ / (2 * ‖a‖))
  let t₂ : ℝ := (‖a‖ / ‖b‖) * t₁
  have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (div_pos hbn (by positivity))
  have ht₁_lt : t₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht₂_pos : 0 < t₂ := mul_pos (div_pos han hbn) ht₁_pos
  have ht₂_lt : t₂ < 1 := by
    have h1 : t₁ ≤ ‖b‖ / (2 * ‖a‖) := min_le_right _ _
    have h2 : t₂ ≤ (‖a‖ / ‖b‖) * (‖b‖ / (2 * ‖a‖)) :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg han.le hbn.le)
    have h3 : (‖a‖ / ‖b‖) * (‖b‖ / (2 * ‖a‖)) = 1 / 2 := by field_simp [han.ne', hbn.ne']
    linarith
  have hpt_eq : c + t₁ • a = c + t₂ • b := by
    rw [hb_eq, smul_smul]; congr 1; congr 1; dsimp only [t₂]; field_simp [han.ne', hbn.ne']
  have h1 : c + t₁ • a ∈ openSegment ℝ c (c + a) :=
    ⟨1 - t₁, t₁, sub_pos.mpr ht₁_lt, ht₁_pos, sub_add_cancel _ _,
      by rw [sub_smul, one_smul, smul_add]; abel⟩
  have h2 : c + t₁ • a ∈ openSegment ℝ c (c + b) := by
    rw [hpt_eq]
    exact ⟨1 - t₂, t₂, sub_pos.mpr ht₂_lt, ht₂_pos, sub_add_cancel _ _,
      by rw [sub_smul, one_smul, smul_add]; abel⟩
  exact Set.disjoint_left.mp hdisj h1 h2

private lemma disjoint_openSegment_of_unit_ne {c a b : ℂ} (hne : ‖a‖⁻¹ • a ≠ ‖b‖⁻¹ • b) :
    Disjoint (openSegment ℝ c (c + a)) (openSegment ℝ c (c + b)) := by
  rw [Set.disjoint_left]
  rintro p ⟨r1, r2, _, hr2, hr12, h1⟩ ⟨s1, s2, _, hs2, hs12, h2⟩
  have heq1 : p - c = r2 • a := by
    rw [← h1, smul_add, ← add_assoc, ← add_smul, hr12, one_smul, add_sub_cancel_left]
  have heq2 : p - c = s2 • b := by
    rw [← h2, smul_add, ← add_assoc, ← add_smul, hs12, one_smul, add_sub_cancel_left]
  have hr2a : r2 • a = s2 • b := heq1.symm.trans heq2
  have hnorm : r2 * ‖a‖ = s2 * ‖b‖ := by
    have := congrArg norm hr2a
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg hr2.le, Real.norm_of_nonneg hs2.le] at this
  have ha_eq : ‖a‖⁻¹ • a = (r2 * ‖a‖)⁻¹ • (r2 • a) := by
    rw [smul_smul, mul_inv, mul_comm r2⁻¹, mul_assoc, inv_mul_cancel₀ hr2.ne', mul_one]
  have hb_eq : ‖b‖⁻¹ • b = (s2 * ‖b‖)⁻¹ • (s2 • b) := by
    rw [smul_smul, mul_inv, mul_comm s2⁻¹, mul_assoc, inv_mul_cancel₀ hs2.ne', mul_one]
  exact hne (by rw [ha_eq, hb_eq, hnorm, hr2a])

private lemma eventually_disjoint_openSegment_shared_origin {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) (hunit : ‖f 0‖⁻¹ • f 0 ≠ ‖g 0‖⁻¹ • g 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ c : ℂ, Disjoint (openSegment ℝ c (c + f ε)) (openSegment ℝ c (c + g ε)) := by
  have hcf : ContinuousAt (fun ε ↦ ‖f ε‖⁻¹ • f ε) 0 :=
    ((hf.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hf0)).smul hf.continuousAt)
  have hcg : ContinuousAt (fun ε ↦ ‖g ε‖⁻¹ • g ε) 0 :=
    ((hg.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hg0)).smul hg.continuousAt)
  have hnhds : {ε : ℝ | ‖f ε‖⁻¹ • f ε - ‖g ε‖⁻¹ • g ε ≠ 0} ∈ 𝓝 (0 : ℝ) :=
    (hcf.sub hcg).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr hunit))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ, hδ, fun ε hε0 hεδ c ↦ ?_⟩
  have hmem := hball (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hεδ))
  exact disjoint_openSegment_of_unit_ne (sub_ne_zero.mp hmem)

private lemma disjoint_openSegment_of_cross2D_ne_zero {c a b : ℂ} (h : cross2D a b ≠ 0) :
    Disjoint (openSegment ℝ c (c + a)) (openSegment ℝ c (c + b)) := by
  rw [Set.disjoint_left]
  rintro p ⟨r1, r2, _, hr2, hr12, h1⟩ ⟨s1, s2, _, hs2, hs12, h2⟩
  have heq1 : p - c = r2 • a := by
    rw [← h1, smul_add, ← add_assoc, ← add_smul, hr12, one_smul, add_sub_cancel_left]
  have heq2 : p - c = s2 • b := by
    rw [← h2, smul_add, ← add_assoc, ← add_smul, hs12, one_smul, add_sub_cancel_left]
  have hcr : cross2D (r2 • a) (s2 • b) = 0 := by rw [← heq1, ← heq2, cross2D_self]
  rw [cross2D_smul_left, cross2D_smul_right] at hcr
  rcases mul_eq_zero.mp hcr with hr2_0 | hrest
  · linarith
  · rcases mul_eq_zero.mp hrest with hs2_0 | hab
    · linarith
    · exact h hab

end PrivateGeometry

/-! ### 2. Attaching Pendant Leaves and Pendant Paths -/

section PendantExtensions

variable {V : Type*}

/-- Graph obtained from `G` by attaching a single pendant leaf `none : Option V` adjacent solely to
`some v`. -/
def attachPendantLeafGraph (G : _root_.SimpleGraph V) (v : V) : _root_.SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | none, some y => y = v
    | some x, none => x = v
    | none, none => False
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact G.loopless.irrefl x h⟩

/-- Adjacency between original vertices in `PaperLib.SimpleGraph.attachPendantLeafGraph`. -/
@[simp, grind =]
theorem attachPendantLeafGraph_adj_some_some (G : _root_.SimpleGraph V) (v x y : V) :
    (attachPendantLeafGraph G v).Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

/-- Adjacency from `none` to `some y` in `PaperLib.SimpleGraph.attachPendantLeafGraph`. -/
@[simp, grind =]
theorem attachPendantLeafGraph_adj_none_some (G : _root_.SimpleGraph V) (v y : V) :
    (attachPendantLeafGraph G v).Adj none (some y) ↔ y = v := Iff.rfl

/-- Adjacency from `some x` to `none` in `PaperLib.SimpleGraph.attachPendantLeafGraph`. -/
@[simp, grind =]
theorem attachPendantLeafGraph_adj_some_none (G : _root_.SimpleGraph V) (v x : V) :
    (attachPendantLeafGraph G v).Adj (some x) none ↔ x = v := Iff.rfl

/-- No loop at `none` in `PaperLib.SimpleGraph.attachPendantLeafGraph`. -/
@[grind =]
theorem attachPendantLeafGraph_adj_none_none (G : _root_.SimpleGraph V) (v : V) :
    (attachPendantLeafGraph G v).Adj none none ↔ False := Iff.rfl

private lemma notMem_openSegment_ray_of_cross2D_ne_zero {c u d : ℂ} {ε : ℝ}
    (hcross : cross2D u d ≠ 0) : c + ε • u ∉ openSegment ℝ c (c + d) := by
  rintro ⟨r₁, r₂, _, hr₂, hr12, hcomb⟩
  have heq : ε • u = r₂ • d := by
    have : r₁ • c + r₂ • (c + d) - c = r₂ • d := by
      rw [show r₁ = 1 - r₂ by linarith, sub_smul, one_smul, smul_add]; abel
    rw [← this, hcomb, add_sub_cancel_left]
  have hcr := congrArg (cross2D u) heq
  rw [cross2D_smul_right, cross2D_self, mul_zero, cross2D_smul_right] at hcr
  exact hcross ((mul_eq_zero.mp hcr.symm).resolve_left hr₂.ne')

/-- Attaching a pendant leaf to any vertex of a finite straight-line planar graph preserves
straight-line planarity. -/
theorem isStraightLinePlanar_attachPendantLeaf [Finite V] {G : _root_.SimpleGraph V}
    (hG : HasStraightLineDrawing G) (v : V) :
    HasStraightLineDrawing (attachPendantLeafGraph G v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨ν, hD⟩ := hG
  let S : Finset ℂ := Finset.univ.image fun w : V ↦ ν w - ν v
  obtain ⟨u, hu0, hθ⟩ := exists_ray_cross2D_ne_zero S
  have hcross : ∀ w : V, w ≠ v → cross2D u (ν w - ν v) ≠ 0 := fun w hwv ↦
    hθ (ν w - ν v) (Finset.mem_image_of_mem _ (Finset.mem_univ w))
      (sub_ne_zero.mpr (hD.injective_vertex.ne hwv))
  have hverts_ev : ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∀ w : V, w ≠ v → Disjoint (segment ℝ (ν v) (ν v + ε • u)) (segment ℝ (ν w) (ν w)) := by
    let S₁ : Finset V := Finset.univ.filter fun w ↦ w ≠ v
    have hper : ∀ w ∈ S₁, ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
        Disjoint (segment ℝ (ν v) (ν v + ε • u)) (segment ℝ (ν w) (ν w)) := by
      intro w hw
      refine eventually_disjoint_new_edge_segment ?_
      rw [segment_same, Set.mem_singleton_iff]
      exact hD.injective_vertex.ne (Finset.mem_filter.mp hw).2.symm
    obtain ⟨ε₁, hε₁, hall⟩ := exists_pos_forall_finset S₁ _ hper
    exact ⟨ε₁, hε₁, fun ε h0 hlt w hwv ↦
      hall ε h0 hlt w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv⟩)⟩
  have hedges_ev : ∃ ε₂ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₂ →
      ∀ a b : V, G.Adj a b → a ≠ v → b ≠ v →
        Disjoint (segment ℝ (ν v) (ν v + ε • u)) (segment ℝ (ν a) (ν b)) := by
    let S₂ : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v
    have hper : ∀ p ∈ S₂, ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
        Disjoint (segment ℝ (ν v) (ν v + ε • u)) (segment ℝ (ν p.1) (ν p.2)) := fun p hp ↦ by
      have h := (Finset.mem_filter.mp hp).2
      refine eventually_disjoint_new_edge_segment ?_
      rw [← segment_range_eq_segment]
      exact hD.vertex_notMem_range h.1 h.2.1.symm h.2.2.symm
    obtain ⟨ε₂, hε₂, hall⟩ := exists_pos_forall_finset S₂ _ hper
    exact ⟨ε₂, hε₂, fun ε h0 hlt a b hab hav hbv ↦
      hall ε h0 hlt (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hav, hbv⟩)⟩
  obtain ⟨ε₀, hε₀, hall⟩ := eventually_pos_and hverts_ev hedges_ev
  let ε : ℝ := ε₀ / 2; have hε_pos : 0 < ε := half_pos hε₀
  obtain ⟨hverts, hedges⟩ := hall ε hε_pos (half_lt_self hε₀)
  let p : ℂ := ν v + ε • u; let ν' : Option V → ℂ := Option.elim' p ν
  have hp_ne_v : p ≠ ν v := fun h ↦
    (smul_ne_zero hε_pos.ne' hu0) (add_left_cancel (h.trans (add_zero (ν v)).symm))
  have hp_ne : ∀ w : V, p ≠ ν w := fun w ↦ by
    by_cases hwv : w = v
    · exact hwv ▸ hp_ne_v
    · exact fun heq ↦ Set.disjoint_left.mp (hverts w hwv) (right_mem_segment ℝ _ _)
        (heq ▸ left_mem_segment ℝ _ _)
  have hedge_eq : ∀ {a b : Option V} (h : (attachPendantLeafGraph G v).Adj a b),
      (s(a, b) = s(none, some v) ∧ openSegment ℝ (ν' a) (ν' b) = openSegment ℝ p (ν v)) ∨
      (∃ x y : V, G.Adj x y ∧ s(a, b) = s(some x, some y) ∧
        openSegment ℝ (ν' a) (ν' b) = openSegment ℝ (ν x) (ν y)) := by
    rintro (_ | a) (_ | b) h
    · exact absurd h id
    · rw [attachPendantLeafGraph_adj_none_some] at h; subst h; exact Or.inl ⟨rfl, rfl⟩
    · rw [attachPendantLeafGraph_adj_some_none] at h; subst h
      exact Or.inl ⟨Sym2.eq_swap, openSegment_symm ℝ (ν a) p⟩
    · exact Or.inr ⟨a, b, h, rfl, rfl⟩
  have hleaf_disj : ∀ a b : V, G.Adj a b →
      Disjoint (openSegment ℝ p (ν v)) (openSegment ℝ (ν a) (ν b)) := by
    intro a b hab; rw [openSegment_symm ℝ p (ν v)]
    by_cases hav : a = v
    · subst hav
      rw [show openSegment ℝ (ν a) (ν b) = openSegment ℝ (ν a) (ν a + (ν b - ν a)) by
        congr 1; abel]
      refine disjoint_openSegment_of_cross2D_ne_zero ?_
      rw [cross2D_smul_left]; exact mul_ne_zero hε_pos.ne' (hcross b hab.ne.symm)
    · by_cases hbv : b = v
      · subst hbv
        rw [openSegment_symm ℝ (ν a) (ν b),
          show openSegment ℝ (ν b) (ν a) = openSegment ℝ (ν b) (ν b + (ν a - ν b)) by
            congr 1; abel]
        refine disjoint_openSegment_of_cross2D_ne_zero ?_
        rw [cross2D_smul_left]; exact mul_ne_zero hε_pos.ne' (hcross a hab.ne)
      · exact (hedges a b hab hav hbv).mono (openSegment_subset_segment ℝ _ _)
          (openSegment_subset_segment ℝ _ _)
  refine isStraightLinePlanar_of_openSegment ν' ?_ ?_ ?_
  · rintro (_ | x) (_ | y) heq
    exacts [rfl, (hp_ne y heq).elim, (hp_ne x heq.symm).elim,
      congrArg some (hD.injective_vertex heq)]
  · intro a b hab w _ _ hmem
    rcases hedge_eq hab with ⟨_, hseg⟩ | ⟨x, y, hxy, _, hseg⟩
    · rw [hseg] at hmem
      rcases w with _ | w
      · exact left_notMem_openSegment_of_ne hp_ne_v hmem
      · by_cases hwv : w = v
        · subst hwv; exact right_notMem_openSegment_of_ne hp_ne_v hmem
        · rw [openSegment_symm] at hmem
          exact Set.disjoint_left.mp (hverts w hwv) (openSegment_subset_segment ℝ _ _ hmem)
            (left_mem_segment ℝ _ _)
    · rw [hseg] at hmem
      rcases w with _ | w
      · by_cases hxv : x = v
        · subst hxv
          rw [show openSegment ℝ (ν x) (ν y) = openSegment ℝ (ν x) (ν x + (ν y - ν x)) by
            congr 1; abel] at hmem
          exact notMem_openSegment_ray_of_cross2D_ne_zero (hcross y hxy.ne.symm) hmem
        · by_cases hyv : y = v
          · subst hyv
            rw [openSegment_symm,
              show openSegment ℝ (ν y) (ν x) = openSegment ℝ (ν y) (ν y + (ν x - ν y)) by
                congr 1; abel] at hmem
            exact notMem_openSegment_ray_of_cross2D_ne_zero (hcross x hxy.ne) hmem
          · exact Set.disjoint_left.mp (hedges x y hxy hxv hyv) (right_mem_segment ℝ _ _)
              (openSegment_subset_segment ℝ _ _ hmem)
      · exact hD.vertex_notMem_image_Ioo hxy w
          ((segment_image_Ioo_eq_openSegment _ _).symm ▸ hmem)
  · intro a b c d hab hcd hne
    rcases hedge_eq hab with ⟨hs1, hseg1⟩ | ⟨x, y, hxy, hs1, hseg1⟩ <;>
      rcases hedge_eq hcd with ⟨hs2, hseg2⟩ | ⟨x', y', hxy', hs2, hseg2⟩
    · exact (hne (hs1.trans hs2.symm)).elim
    · rw [hseg1, hseg2]; exact hleaf_disj x' y' hxy'
    · rw [hseg1, hseg2]; exact (hleaf_disj x y hxy).symm
    · rw [hseg1, hseg2]
      refine (hD.disjoint_image_Ioo hxy hxy' fun heq ↦ hne ?_).mono
        (fun z hz ↦ (segment_image_Ioo_eq_openSegment _ _).symm ▸ hz)
        (fun z hz ↦ (segment_image_Ioo_eq_openSegment _ _).symm ▸ hz)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs1.trans hs2.symm
      · exact hs1.trans (Sym2.eq_swap.trans hs2.symm)

/-- Graph obtained from `G` by attaching `r` independent pendant leaves `Sum.inr i` (`i : Fin r`)
adjacent solely to `Sum.inl v`. -/
def attachPendantLeavesGraph (G : _root_.SimpleGraph V) (v : V) (r : ℕ) :
    _root_.SimpleGraph (V ⊕ Fin r) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr _ => x = v
    | Sum.inr _, Sum.inl y => y = v
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (x | i) (y | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (x | i) h
    · exact G.loopless.irrefl x h
    · exact h⟩

/-- Adjacency between original vertices in `PaperLib.SimpleGraph.attachPendantLeavesGraph`. -/
@[simp, grind =]
theorem attachPendantLeavesGraph_adj_inl_inl (G : _root_.SimpleGraph V) (v : V) (r : ℕ)
    (x y : V) :
    (attachPendantLeavesGraph G v r).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y := Iff.rfl

/-- Adjacency from `Sum.inl x` to `Sum.inr j` in `PaperLib.SimpleGraph.attachPendantLeavesGraph`. -/
@[simp, grind =]
theorem attachPendantLeavesGraph_adj_inl_inr (G : _root_.SimpleGraph V) (v : V) (r : ℕ)
    (x : V) (j : Fin r) :
    (attachPendantLeavesGraph G v r).Adj (Sum.inl x) (Sum.inr j) ↔ x = v := Iff.rfl

/-- Adjacency from `Sum.inr i` to `Sum.inl y` in `PaperLib.SimpleGraph.attachPendantLeavesGraph`. -/
@[simp, grind =]
theorem attachPendantLeavesGraph_adj_inr_inl (G : _root_.SimpleGraph V) (v : V) (r : ℕ)
    (i : Fin r) (y : V) :
    (attachPendantLeavesGraph G v r).Adj (Sum.inr i) (Sum.inl y) ↔ y = v := Iff.rfl

/-- No adjacency between pendant leaves in `PaperLib.SimpleGraph.attachPendantLeavesGraph`. -/
@[simp, grind =]
theorem attachPendantLeavesGraph_adj_inr_inr (G : _root_.SimpleGraph V) (v : V) (r : ℕ)
    (i j : Fin r) :
    (attachPendantLeavesGraph G v r).Adj (Sum.inr i) (Sum.inr j) ↔ False := Iff.rfl

private def attachPendantLeavesGraphZeroIso (G : _root_.SimpleGraph V) (v : V) :
    G ≃g attachPendantLeavesGraph G v 0 where
  toFun := Sum.inl
  invFun := Sum.elim id Fin.elim0
  left_inv _ := rfl
  right_inv := by rintro (x | i); exacts [rfl, Fin.elim0 i]
  map_rel_iff' := Iff.rfl

private def attachPendantLeavesGraphSuccIso (G : _root_.SimpleGraph V) (v : V) (r : ℕ) :
    attachPendantLeafGraph (attachPendantLeavesGraph G v r) (Sum.inl v) ≃g
      attachPendantLeavesGraph G v (r + 1) where
  toFun
    | none => Sum.inr (Fin.last r)
    | some (Sum.inl x) => Sum.inl x
    | some (Sum.inr i) => Sum.inr i.castSucc
  invFun
    | Sum.inl x => some (Sum.inl x)
    | Sum.inr j => Fin.lastCases none (fun i ↦ some (Sum.inr i)) j
  left_inv := by rintro (_ | (x | i)) <;> simp
  right_inv := by rintro (x | j); exacts [rfl, Fin.lastCases (by simp) (fun i ↦ by simp) j]
  map_rel_iff' := by rintro (_ | (x | i)) (_ | (y | j)) <;> simp

/-- Attaching `r` pendant leaves to any vertex of a finite straight-line planar graph preserves
straight-line planarity. -/
theorem isStraightLinePlanar_attachPendantLeaves [Finite V] {G : _root_.SimpleGraph V}
    (hG : HasStraightLineDrawing G) (v : V) (r : ℕ) :
    HasStraightLineDrawing (attachPendantLeavesGraph G v r) := by
  induction r with
  | zero => exact (isStraightLinePlanar_iff_of_iso (attachPendantLeavesGraphZeroIso G v)).mp hG
  | succ k ih =>
    exact (isStraightLinePlanar_iff_of_iso (attachPendantLeavesGraphSuccIso G v k)).mp
      (isStraightLinePlanar_attachPendantLeaf ih (Sum.inl v))

/-- Graph obtained from `G` by attaching a pendant path
`Sum.inl v — Sum.inr 0 — ⋯ — Sum.inr (r - 1)` of length `r` at `v`. -/
def attachPendantPathGraph (G : _root_.SimpleGraph V) (v : V) (r : ℕ) :
    _root_.SimpleGraph (V ⊕ Fin r) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr j => x = v ∧ j.val = 0
    | Sum.inr i, Sum.inl y => y = v ∧ i.val = 0
    | Sum.inr i, Sum.inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨by
    rintro (x | i) (y | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | i) h
    · exact G.loopless.irrefl x h
    · omega⟩

/-- Adjacency between original vertices in `PaperLib.SimpleGraph.attachPendantPathGraph`. -/
@[simp, grind =]
theorem attachPendantPathGraph_adj_inl_inl (G : _root_.SimpleGraph V) (v : V) (r : ℕ)
    (x y : V) :
    (attachPendantPathGraph G v r).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y := Iff.rfl

/-- Adjacency from `Sum.inl x` to `Sum.inr j` in `PaperLib.SimpleGraph.attachPendantPathGraph`. -/
@[simp, grind =]
theorem attachPendantPathGraph_adj_inl_inr (G : _root_.SimpleGraph V) (v : V) (r : ℕ)
    (x : V) (j : Fin r) :
    (attachPendantPathGraph G v r).Adj (Sum.inl x) (Sum.inr j) ↔ x = v ∧ j.val = 0 := Iff.rfl

/-- Adjacency from `Sum.inr i` to `Sum.inl y` in `PaperLib.SimpleGraph.attachPendantPathGraph`. -/
@[simp, grind =]
theorem attachPendantPathGraph_adj_inr_inl (G : _root_.SimpleGraph V) (v : V) (r : ℕ)
    (i : Fin r) (y : V) :
    (attachPendantPathGraph G v r).Adj (Sum.inr i) (Sum.inl y) ↔ y = v ∧ i.val = 0 := Iff.rfl

/-- Adjacency along the pendant path in `PaperLib.SimpleGraph.attachPendantPathGraph`. -/
@[simp, grind =]
theorem attachPendantPathGraph_adj_inr_inr (G : _root_.SimpleGraph V) (v : V) (r : ℕ)
    (i j : Fin r) :
    (attachPendantPathGraph G v r).Adj (Sum.inr i) (Sum.inr j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

private def attachPendantPathGraphZeroIso (G : _root_.SimpleGraph V) (v : V) :
    G ≃g attachPendantPathGraph G v 0 where
  toFun := Sum.inl
  invFun := Sum.elim id Fin.elim0
  left_inv _ := rfl
  right_inv := by rintro (x | i); exacts [rfl, Fin.elim0 i]
  map_rel_iff' := Iff.rfl

private def pendantPathTip (v : V) : (r : ℕ) → V ⊕ Fin r
  | 0 => Sum.inl v
  | m + 1 => Sum.inr (Fin.last m)

private def attachPendantPathGraphSuccIso (G : _root_.SimpleGraph V) (v : V) (r : ℕ) :
    attachPendantLeafGraph (attachPendantPathGraph G v r) (pendantPathTip v r) ≃g
      attachPendantPathGraph G v (r + 1) where
  toFun
    | none => Sum.inr (Fin.last r)
    | some (Sum.inl x) => Sum.inl x
    | some (Sum.inr i) => Sum.inr i.castSucc
  invFun
    | Sum.inl x => some (Sum.inl x)
    | Sum.inr j => Fin.lastCases none (fun i ↦ some (Sum.inr i)) j
  left_inv := by rintro (_ | (x | i)) <;> simp
  right_inv := by rintro (x | j); exacts [rfl, Fin.lastCases (by simp) (fun i ↦ by simp) j]
  map_rel_iff' := by
    rintro (_ | (x | i)) (_ | (y | j))
    · simp [pendantPathTip]
    · cases r <;> simp [pendantPathTip]
    · cases r with
      | zero => exact Fin.elim0 j
      | succ m => simp [pendantPathTip, Fin.ext_iff]; have := j.isLt; omega
    · cases r <;> simp [pendantPathTip]
    · simp
    · simp
    · cases r with
      | zero => exact Fin.elim0 i
      | succ m => simp [pendantPathTip, Fin.ext_iff]; have := i.isLt; omega
    · simp
    · simp

/-- Attaching a pendant path of length `r` to any vertex of a finite straight-line planar graph
preserves straight-line planarity. -/
theorem isStraightLinePlanar_attachPendantPath [Finite V] {G : _root_.SimpleGraph V}
    (hG : HasStraightLineDrawing G) (v : V) (r : ℕ) :
    HasStraightLineDrawing (attachPendantPathGraph G v r) := by
  induction r with
  | zero => exact (isStraightLinePlanar_iff_of_iso (attachPendantPathGraphZeroIso G v)).mp hG
  | succ k ih =>
    exact (isStraightLinePlanar_iff_of_iso (attachPendantPathGraphSuccIso G v k)).mp
      (isStraightLinePlanar_attachPendantLeaf ih (pendantPathTip v k))

end PendantExtensions

/-! ### 3. Parallel Length-Two Path Extensions -/

section ParallelTwoPaths

variable {V : Type*}

private lemma midpoint_mem_openSegment (a b : ℂ) : (a + b) / 2 ∈ openSegment ℝ a b := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [Complex.real_smul]; push_cast; ring

/-- Graph obtained from `G` by adding a vertex `none : Option V` adjacent solely to `some u` and
`some v` (forming a parallel length-`2` path `some u — none — some v`), while keeping all existing
edges of `G`. -/
def addParallelTwoPathGraph (G : _root_.SimpleGraph V) (u v : V) :
    _root_.SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | none, some y => y = u ∨ y = v
    | some x, none => x = u ∨ x = v
    | none, none => False
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact G.loopless.irrefl x h⟩

/-- Adjacency between original vertices in `PaperLib.SimpleGraph.addParallelTwoPathGraph`. -/
@[simp, grind =]
theorem addParallelTwoPathGraph_adj_some_some (G : _root_.SimpleGraph V) (u v x y : V) :
    (addParallelTwoPathGraph G u v).Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

/-- Adjacency from `none` to `some y` in `PaperLib.SimpleGraph.addParallelTwoPathGraph`. -/
@[simp, grind =]
theorem addParallelTwoPathGraph_adj_none_some (G : _root_.SimpleGraph V) (u v y : V) :
    (addParallelTwoPathGraph G u v).Adj none (some y) ↔ y = u ∨ y = v := Iff.rfl

/-- Adjacency from `some x` to `none` in `PaperLib.SimpleGraph.addParallelTwoPathGraph`. -/
@[simp, grind =]
theorem addParallelTwoPathGraph_adj_some_none (G : _root_.SimpleGraph V) (u v x : V) :
    (addParallelTwoPathGraph G u v).Adj (some x) none ↔ x = u ∨ x = v := Iff.rfl

/-- No loop at `none` in `PaperLib.SimpleGraph.addParallelTwoPathGraph`. -/
@[grind =]
theorem addParallelTwoPathGraph_adj_none_none (G : _root_.SimpleGraph V) (u v : V) :
    (addParallelTwoPathGraph G u v).Adj none none ↔ False := Iff.rfl

private lemma eventually_disjoint_parallel_leg [Finite V] {G : _root_.SimpleGraph V} {ν : V → ℂ}
    (hD : G.IsPlanarDrawing ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)))
    {x y : V} (hxy : G.Adj x y) (nVec : ℂ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ a b : V, G.Adj a b → s(a, b) ≠ s(x, y) →
        Disjoint (openSegment ℝ ((ν x + ν y) / 2 + ε • nVec) (ν x))
          (openSegment ℝ (ν a) (ν b)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let m : ℂ := (ν x + ν y) / 2
  have hm_eq : m = (1 / 2 : ℝ) • ν x + (1 / 2 : ℝ) • ν y := by
    simp only [m, Complex.real_smul]; push_cast; ring
  have hm_seg : m ∈ segment ℝ (ν x) (ν y) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hm_eq.symm⟩
  have hsub_seg : segment ℝ m (ν x) ⊆ segment ℝ (ν x) (ν y) :=
    (convex_segment (ν x) (ν y)).segment_subset hm_seg (left_mem_segment ℝ _ _)
  have hy_notMem : ν y ∉ segment ℝ m (ν x) := by
    rintro ⟨r₁, r₂, _, _, hr12, hcomb⟩
    have hdiff : (r₁ / 2 + r₂ : ℝ) • (ν y - ν x) = 0 := by
      have h1 : r₁ • ((1 / 2 : ℝ) • ν x + (1 / 2 : ℝ) • ν y) + r₂ • ν x - ν y =
          -((r₁ / 2 + r₂ : ℝ) • (ν y - ν x)) := by
        rw [show r₁ = 1 - r₂ by linarith]
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
          Complex.ofReal_add, Complex.ofReal_ofNat]; ring
      rw [← hm_eq, hcomb, sub_self, eq_comm, neg_eq_zero] at h1; exact h1
    rcases smul_eq_zero.mp hdiff with hzero | hxy_eq
    · linarith
    · exact hD.injective_vertex.ne hxy.ne.symm (sub_eq_zero.mp hxy_eq)
  have hm_sub : m - ν x = (1 / 2 : ℝ) • (ν y - ν x) := by
    rw [hm_eq]; simp only [Complex.real_smul]; push_cast; ring
  have hm_ne0 : m - ν x ≠ 0 := by
    rw [hm_sub]; exact smul_ne_zero (by norm_num)
      (sub_ne_zero.mpr (hD.injective_vertex.ne hxy.ne.symm))
  have hleg_incident : ∀ {z : V}, z ≠ y → G.Adj x z →
      ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
        Disjoint (openSegment ℝ (m + ε • nVec) (ν x)) (openSegment ℝ (ν x) (ν z)) := by
    intro z hzy hxz
    have hsne : s(x, y) ≠ s(x, z) := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun e ↦ hzy e.2.symm) (fun e ↦ hxz.ne e.1)
    have hdisj0 : Disjoint (openSegment ℝ (ν x) (ν x + (ν y - ν x)))
        (openSegment ℝ (ν x) (ν x + (ν z - ν x))) := by
      simpa only [add_sub_cancel, ← segment_image_Ioo_eq_openSegment] using
        hD.disjoint_image_Ioo hxy hxz hsne
    have hunit := unit_ne_of_disjoint_openSegment (c := ν x)
      (sub_ne_zero.mpr (hD.injective_vertex.ne hxy.ne.symm))
      (sub_ne_zero.mpr (hD.injective_vertex.ne hxz.ne.symm)) hdisj0
    have hunit_m : ‖m - ν x‖⁻¹ • (m - ν x) ≠ ‖ν z - ν x‖⁻¹ • (ν z - ν x) := by
      have h1 : ‖m - ν x‖⁻¹ • (m - ν x) = ‖ν y - ν x‖⁻¹ • (ν y - ν x) := by
        rw [hm_sub, norm_smul, Real.norm_of_nonneg (by norm_num), smul_smul, mul_inv,
          mul_comm ((1 / 2 : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]
      rwa [h1]
    obtain ⟨δ, hδ, hprop⟩ := eventually_disjoint_openSegment_shared_origin
      (f := fun ε ↦ m + ε • nVec - ν x) (g := fun _ ↦ ν z - ν x)
      (by fun_prop) continuous_const (by simpa using hm_ne0)
      (sub_ne_zero.mpr (hD.injective_vertex.ne hxz.ne.symm)) (by simpa using hunit_m)
    refine ⟨δ, hδ, fun ε h0 hlt ↦ ?_⟩
    rw [openSegment_symm ℝ (m + ε • nVec) (ν x)]
    simpa only [add_sub_cancel] using hprop ε h0 hlt (ν x)
  let S : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2 ∧ s(p.1, p.2) ≠ s(x, y)
  have hper : ∀ q ∈ S, ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      Disjoint (openSegment ℝ (m + ε • nVec) (ν x)) (openSegment ℝ (ν q.1) (ν q.2)) := by
    intro q hq
    obtain ⟨hab, hne⟩ := (Finset.mem_filter.mp hq).2
    rcases q with ⟨a, b⟩; dsimp only at hab hne ⊢
    by_cases hxa : x = a
    · subst hxa; exact hleg_incident (fun h ↦ hne (by rw [h])) hab
    · by_cases hxb : x = b
      · subst hxb
        have hay : a ≠ y := fun h ↦ hne (by rw [h, Sym2.eq_swap])
        obtain ⟨δ, hδ, hprop⟩ := hleg_incident hay hab.symm
        exact ⟨δ, hδ, fun ε h0 hlt ↦ by rw [openSegment_symm ℝ (ν a) (ν x)]; exact hprop ε h0 hlt⟩
      · have hdisj_seg : Disjoint (segment ℝ m (ν x)) (segment ℝ (ν a) (ν b)) := by
          rw [Set.disjoint_left]; intro z hz1 hz2
          obtain ⟨hx_or_y, ha_or_b⟩ := hD.endpoints_of_mem_inter_range hxy hab hne.symm
            ((segment_range_eq_segment (ν x) (ν y)).symm ▸ hsub_seg hz1)
            ((segment_range_eq_segment (ν a) (ν b)).symm ▸ hz2)
          rcases hx_or_y with rfl | rfl
          · rcases ha_or_b with h | h
            exacts [hxa (hD.injective_vertex h), hxb (hD.injective_vertex h)]
          · exact hy_notMem hz1
        obtain ⟨δ, hδ, hprop⟩ := eventually_disjoint_closed_segments_perturb_left
          (u := nVec) hdisj_seg
        exact ⟨δ, hδ, fun ε h0 hlt ↦
          (hprop ε h0 hlt).mono (openSegment_subset_segment ℝ _ _)
            (openSegment_subset_segment ℝ _ _)⟩
  obtain ⟨ε₀, hε₀, hall⟩ := exists_pos_forall_finset S _ hper
  exact ⟨ε₀, hε₀, fun ε h0 hlt a b hab hne ↦
    hall ε h0 hlt (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hne⟩)⟩

/-- Adding a parallel length-`2` path `u — none — v` alongside an edge `u ~ v` of a finite
straight-line planar graph preserves straight-line planarity, placing `none` at
`(ν u + ν v) / 2 + ε • (Complex.I * (ν v - ν u))` for sufficiently small `ε > 0`. -/
theorem isStraightLinePlanar_addParallelTwoPath [Finite V] {G : _root_.SimpleGraph V}
    (hG : HasStraightLineDrawing G) {u v : V} (huv : G.Adj u v) :
    HasStraightLineDrawing (addParallelTwoPathGraph G u v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨ν, hD⟩ := hG
  let m : ℂ := (ν u + ν v) / 2; let nVec : ℂ := Complex.I * (ν v - ν u)
  let p : ℝ → ℂ := fun ε ↦ m + ε • nVec
  have hm_eq : m = (1 / 2 : ℝ) • ν u + (1 / 2 : ℝ) • ν v := by
    simp only [m, Complex.real_smul]; push_cast; ring
  have hm_ioo : m ∈ openSegment ℝ (ν u) (ν v) := midpoint_mem_openSegment (ν u) (ν v)
  have hm_seg : m ∈ segment ℝ (ν u) (ν v) := openSegment_subset_segment ℝ _ _ hm_ioo
  have huv_ne : ν v - ν u ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne huv.ne.symm)
  have hnsq : 0 < Complex.normSq (ν v - ν u) := Complex.normSq_pos.mpr huv_ne
  have hcross_uv_p : ∀ ε : ℝ, 0 < ε → cross2D (ν v - ν u) (p ε - ν u) =
      ε * Complex.normSq (ν v - ν u) := fun ε _ ↦ by
    have hsub : p ε - ν u = (1 / 2 : ℝ) • (ν v - ν u) + ε • nVec := by
      dsimp only [p]; rw [hm_eq]; simp only [Complex.real_smul]; push_cast; ring
    rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_self, mul_zero, zero_add,
      cross2D_smul_right, cross2D_I_mul_right]
  have hcross_legs : ∀ ε : ℝ, 0 < ε →
      cross2D (ν u - p ε) (ν v - p ε) = ε * Complex.normSq (ν v - ν u) := fun ε _ ↦ by
    have hu_sub : ν u - p ε = (-(1 / 2 : ℝ)) • (ν v - ν u) - ε • nVec := by
      dsimp only [p]; rw [hm_eq]; simp only [Complex.real_smul]; push_cast; ring
    have hv_sub : ν v - p ε = (1 / 2 : ℝ) • (ν v - ν u) - ε • nVec := by
      dsimp only [p]; rw [hm_eq]; simp only [Complex.real_smul]; push_cast; ring
    rw [hu_sub, hv_sub, cross2D_sub_left, cross2D_sub_right, cross2D_sub_right,
      cross2D_smul_left, cross2D_smul_right, cross2D_self, mul_zero, mul_zero,
      cross2D_smul_left, cross2D_smul_right, cross2D_I_mul_right,
      cross2D_smul_left, cross2D_smul_right, cross2D_skew nVec (ν v - ν u),
      cross2D_I_mul_right, cross2D_smul_left, cross2D_smul_right, cross2D_self]
    ring
  have hverts_ev : ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∀ w : V, w ≠ u → w ≠ v →
        Disjoint (segment ℝ (p ε) (ν u)) (segment ℝ (ν w) (ν w)) ∧
          Disjoint (segment ℝ (p ε) (ν v)) (segment ℝ (ν w) (ν w)) := by
    let S₁ : Finset V := Finset.univ.filter fun w ↦ w ≠ u ∧ w ≠ v
    have hper : ∀ w ∈ S₁, ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
        Disjoint (segment ℝ (p ε) (ν u)) (segment ℝ (ν w) (ν w)) ∧
          Disjoint (segment ℝ (p ε) (ν v)) (segment ℝ (ν w) (ν w)) := by
      intro w hw
      obtain ⟨hwu, hwv⟩ := (Finset.mem_filter.mp hw).2
      have hw_not : ν w ∉ segment ℝ (ν u) (ν v) := by
        rw [← segment_range_eq_segment]; exact hD.vertex_notMem_range huv hwu hwv
      refine eventually_pos_and
        (eventually_disjoint_closed_segments_perturb_left ?_)
        (eventually_disjoint_closed_segments_perturb_left ?_)
      · rw [segment_same, Set.disjoint_singleton_right]
        exact fun h ↦ hw_not ((convex_segment (ν u) (ν v)).segment_subset hm_seg
          (left_mem_segment ℝ _ _) h)
      · rw [segment_same, Set.disjoint_singleton_right]
        exact fun h ↦ hw_not ((convex_segment (ν u) (ν v)).segment_subset hm_seg
          (right_mem_segment ℝ _ _) h)
    obtain ⟨ε₁, hε₁, hall⟩ := exists_pos_forall_finset S₁ _ hper
    exact ⟨ε₁, hε₁, fun ε h0 hlt w hwu hwv ↦
      hall ε h0 hlt w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, hwv⟩)⟩
  have hm_edges_ev : ∃ ε₂ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₂ →
      ∀ a b : V, G.Adj a b → s(a, b) ≠ s(u, v) →
        Disjoint (segment ℝ m (p ε)) (segment ℝ (ν a) (ν b)) := by
    let S₂ : Finset (V × V) := Finset.univ.filter fun q ↦ G.Adj q.1 q.2 ∧ s(q.1, q.2) ≠ s(u, v)
    have hper : ∀ q ∈ S₂, ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
        Disjoint (segment ℝ m (p ε)) (segment ℝ (ν q.1) (ν q.2)) := fun q hq ↦ by
      obtain ⟨hab, hne⟩ := (Finset.mem_filter.mp hq).2
      refine eventually_disjoint_new_edge_segment ?_
      rw [← segment_range_eq_segment]
      exact Set.disjoint_left.mp (hD.disjoint_image_Ioo_range_of_ne huv hab hne.symm)
        ((segment_image_Ioo_eq_openSegment _ _).symm ▸ hm_ioo)
    obtain ⟨ε₂, hε₂, hall⟩ := exists_pos_forall_finset S₂ _ hper
    exact ⟨ε₂, hε₂, fun ε h0 hlt a b hab hne ↦
      hall ε h0 hlt (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hne⟩)⟩
  obtain ⟨ε₀, hε₀, hall⟩ := eventually_pos_and hverts_ev
    (eventually_pos_and hm_edges_ev (eventually_pos_and
      (eventually_disjoint_parallel_leg hD huv nVec)
      (eventually_disjoint_parallel_leg hD huv.symm nVec)))
  let ε : ℝ := ε₀ / 2; have hε : 0 < ε := half_pos hε₀
  obtain ⟨hverts, hm_edges, hleg_u, hleg_v⟩ := hall ε hε (half_lt_self hε₀)
  have hleg_v' : ∀ a b : V, G.Adj a b → s(a, b) ≠ s(u, v) →
      Disjoint (openSegment ℝ (p ε) (ν v)) (openSegment ℝ (ν a) (ν b)) := fun a b hab hne ↦ by
    have hcomm : (ν v + ν u) / 2 = (ν u + ν v) / 2 := by rw [add_comm]
    have hne' : s(a, b) ≠ s(v, u) := by rwa [Sym2.eq_swap (a := v)]
    simpa only [p, m, hcomm] using hleg_v a b hab hne'
  have hnot_seg_uv : ∀ z ∈ segment ℝ (ν u) (ν v), cross2D (ν v - ν u) (z - ν u) = 0 := by
    rintro z ⟨r₁, r₂, _, _, hr12, rfl⟩
    rw [show r₁ • ν u + r₂ • ν v - ν u = r₂ • (ν v - ν u) by
      rw [show r₁ = 1 - r₂ by linarith, sub_smul, one_smul, smul_sub]; abel,
      cross2D_smul_right, cross2D_self, mul_zero]
  have hp_notMem_seg_uv : p ε ∉ segment ℝ (ν u) (ν v) := fun hmem ↦ by
    have h1 := hnot_seg_uv (p ε) hmem; rw [hcross_uv_p ε hε] at h1
    exact (mul_pos hε hnsq).ne' h1
  have hleg_disj_uv : ∀ {x : V}, (x = u ∨ x = v) →
      Disjoint (openSegment ℝ (p ε) (ν x)) (segment ℝ (ν u) (ν v)) := by
    intro x hx; rw [Set.disjoint_left]
    rintro z ⟨r₁, r₂, hr₁, _, hr12, rfl⟩ hz2
    have hsub : (r₁ • p ε + r₂ • ν x) - ν u = r₁ • (p ε - ν u) + r₂ • (ν x - ν u) := by
      rw [show r₁ = 1 - r₂ by linarith]
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    have hcr_x : cross2D (ν v - ν u) (ν x - ν u) = 0 := by
      rcases hx with rfl | rfl
      · rw [sub_self, cross2D_zero_right]
      · exact cross2D_self _
    have h1 := hnot_seg_uv _ hz2
    rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right, hcr_x,
      mul_zero, add_zero, hcross_uv_p ε hε] at h1
    exact (mul_pos hr₁ (mul_pos hε hnsq)).ne' h1
  have hlegs_disj : Disjoint (openSegment ℝ (p ε) (ν u)) (openSegment ℝ (p ε) (ν v)) := by
    rw [show openSegment ℝ (p ε) (ν u) = openSegment ℝ (p ε) (p ε + (ν u - p ε)) by
      congr 1; abel,
      show openSegment ℝ (p ε) (ν v) = openSegment ℝ (p ε) (p ε + (ν v - p ε)) by
      congr 1; abel]
    exact disjoint_openSegment_of_cross2D_ne_zero
      (by rw [hcross_legs ε hε]; exact (mul_pos hε hnsq).ne')
  have hp_ne : ∀ w : V, p ε ≠ ν w := fun w ↦ by
    by_cases hwu : w = u
    · subst hwu; exact fun h ↦ hp_notMem_seg_uv (h ▸ left_mem_segment ℝ _ _)
    · by_cases hwv : w = v
      · subst hwv; exact fun h ↦ hp_notMem_seg_uv (h ▸ right_mem_segment ℝ _ _)
      · exact fun h ↦ Set.disjoint_left.mp (hverts w hwu hwv).1
          (left_mem_segment ℝ _ _) (h ▸ left_mem_segment ℝ _ _)
  let ν' : Option V → ℂ := Option.elim' (p ε) ν
  have hedge_eq : ∀ {a b : Option V} (h : (addParallelTwoPathGraph G u v).Adj a b),
      (∃ x : V, (x = u ∨ x = v) ∧ s(a, b) = s(none, some x) ∧
        openSegment ℝ (ν' a) (ν' b) = openSegment ℝ (p ε) (ν x)) ∨
      (∃ x y : V, G.Adj x y ∧ s(a, b) = s(some x, some y) ∧
        openSegment ℝ (ν' a) (ν' b) = openSegment ℝ (ν x) (ν y)) := by
    rintro (_ | a) (_ | b) h
    · exact absurd h id
    · exact Or.inl ⟨b, h, rfl, rfl⟩
    · exact Or.inl ⟨a, h, Sym2.eq_swap, openSegment_symm ℝ (ν a) (p ε)⟩
    · exact Or.inr ⟨a, b, h, rfl, rfl⟩
  have hleg_disj_all : ∀ {x a b : V}, (x = u ∨ x = v) → G.Adj a b →
      Disjoint (openSegment ℝ (p ε) (ν x)) (openSegment ℝ (ν a) (ν b)) := by
    intro x a b hx hab
    by_cases heq : s(a, b) = s(u, v)
    · have hsub : openSegment ℝ (ν a) (ν b) ⊆ segment ℝ (ν u) (ν v) := by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact openSegment_subset_segment ℝ _ _
        · rw [openSegment_symm]; exact openSegment_subset_segment ℝ _ _
      exact (hleg_disj_uv hx).mono_right hsub
    · rcases hx with rfl | rfl
      · exact hleg_u a b hab heq
      · exact hleg_v' a b hab heq
  refine isStraightLinePlanar_of_openSegment ν' ?_ ?_ ?_
  · rintro (_ | x) (_ | y) heq
    exacts [rfl, (hp_ne y heq).elim, (hp_ne x heq.symm).elim,
      congrArg some (hD.injective_vertex heq)]
  · intro a b hab w _ _ hmem
    rcases hedge_eq hab with ⟨x, hxu, _, hseg⟩ | ⟨x, y, hxy, _, hseg⟩
    · rw [hseg] at hmem
      rcases w with _ | w
      · exact left_notMem_openSegment_of_ne (hp_ne x) hmem
      · by_cases hwu : w = u
        · subst hwu; exact Set.disjoint_left.mp (hleg_disj_uv hxu) hmem (left_mem_segment ℝ _ _)
        · by_cases hwv : w = v
          · subst hwv; exact Set.disjoint_left.mp (hleg_disj_uv hxu) hmem (right_mem_segment ℝ _ _)
          · rcases hxu with rfl | rfl
            · exact Set.disjoint_left.mp (hverts w hwu hwv).1
                (openSegment_subset_segment ℝ _ _ hmem) (left_mem_segment ℝ _ _)
            · exact Set.disjoint_left.mp (hverts w hwu hwv).2
                (openSegment_subset_segment ℝ _ _ hmem) (left_mem_segment ℝ _ _)
    · rw [hseg] at hmem
      rcases w with _ | w
      · by_cases heq : s(x, y) = s(u, v)
        · have hseg' : openSegment ℝ (ν x) (ν y) ⊆ segment ℝ (ν u) (ν v) := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact openSegment_subset_segment ℝ _ _
            · rw [openSegment_symm]; exact openSegment_subset_segment ℝ _ _
          exact hp_notMem_seg_uv (hseg' hmem)
        · exact Set.disjoint_left.mp (hm_edges x y hxy heq) (right_mem_segment ℝ _ _)
            (openSegment_subset_segment ℝ _ _ hmem)
      · exact hD.vertex_notMem_image_Ioo hxy w
          ((segment_image_Ioo_eq_openSegment _ _).symm ▸ hmem)
  · intro a b c d hab hcd hne
    rcases hedge_eq hab with ⟨x, hxu, hs1, hseg1⟩ | ⟨x, y, hxy, hs1, hseg1⟩ <;>
      rcases hedge_eq hcd with ⟨x', hx'u, hs2, hseg2⟩ | ⟨x', y', hxy', hs2, hseg2⟩
    · rw [hseg1, hseg2]
      rcases hxu with rfl | rfl <;> rcases hx'u with rfl | rfl
      · exact (hne (hs1.trans hs2.symm)).elim
      · exact hlegs_disj
      · exact hlegs_disj.symm
      · exact (hne (hs1.trans hs2.symm)).elim
    · rw [hseg1, hseg2]; exact hleg_disj_all hxu hxy'
    · rw [hseg1, hseg2]; exact (hleg_disj_all hx'u hxy).symm
    · rw [hseg1, hseg2]
      refine (hD.disjoint_image_Ioo hxy hxy' fun heq ↦ hne ?_).mono
        (fun z hz ↦ (segment_image_Ioo_eq_openSegment _ _).symm ▸ hz)
        (fun z hz ↦ (segment_image_Ioo_eq_openSegment _ _).symm ▸ hz)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs1.trans hs2.symm
      · exact hs1.trans (Sym2.eq_swap.trans hs2.symm)

/-- Graph obtained from `G` by adding `r` parallel length-`2` paths
`Sum.inl u — Sum.inr i — Sum.inl v` (`i : Fin r`) between `u` and `v`, keeping all existing edges
of `G`. -/
def addParallelTwoPathsGraph (G : _root_.SimpleGraph V) (u v : V) (r : ℕ) :
    _root_.SimpleGraph (V ⊕ Fin r) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr _ => x = u ∨ x = v
    | Sum.inr _, Sum.inl y => y = u ∨ y = v
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (x | i) (y | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (x | i) h
    · exact G.loopless.irrefl x h
    · exact h⟩

/-- Adjacency between original vertices in `PaperLib.SimpleGraph.addParallelTwoPathsGraph`. -/
@[simp, grind =]
theorem addParallelTwoPathsGraph_adj_inl_inl (G : _root_.SimpleGraph V) (u v : V) (r : ℕ)
    (x y : V) :
    (addParallelTwoPathsGraph G u v r).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y := Iff.rfl

/-- Adjacency from `Sum.inl x` to `Sum.inr j` in `PaperLib.SimpleGraph.addParallelTwoPathsGraph`. -/
@[simp, grind =]
theorem addParallelTwoPathsGraph_adj_inl_inr (G : _root_.SimpleGraph V) (u v : V) (r : ℕ)
    (x : V) (j : Fin r) :
    (addParallelTwoPathsGraph G u v r).Adj (Sum.inl x) (Sum.inr j) ↔ x = u ∨ x = v := Iff.rfl

/-- Adjacency from `Sum.inr i` to `Sum.inl y` in `PaperLib.SimpleGraph.addParallelTwoPathsGraph`. -/
@[simp, grind =]
theorem addParallelTwoPathsGraph_adj_inr_inl (G : _root_.SimpleGraph V) (u v : V) (r : ℕ)
    (i : Fin r) (y : V) :
    (addParallelTwoPathsGraph G u v r).Adj (Sum.inr i) (Sum.inl y) ↔ y = u ∨ y = v := Iff.rfl

/-- No adjacency between parallel midpoint vertices in
`PaperLib.SimpleGraph.addParallelTwoPathsGraph`. -/
@[simp, grind =]
theorem addParallelTwoPathsGraph_adj_inr_inr (G : _root_.SimpleGraph V) (u v : V) (r : ℕ)
    (i j : Fin r) :
    (addParallelTwoPathsGraph G u v r).Adj (Sum.inr i) (Sum.inr j) ↔ False := Iff.rfl

private def addParallelTwoPathsGraphZeroIso (G : _root_.SimpleGraph V) (u v : V) :
    G ≃g addParallelTwoPathsGraph G u v 0 where
  toFun := Sum.inl
  invFun := Sum.elim id Fin.elim0
  left_inv _ := rfl
  right_inv := by rintro (x | i); exacts [rfl, Fin.elim0 i]
  map_rel_iff' := Iff.rfl

private def addParallelTwoPathsGraphSuccIso (G : _root_.SimpleGraph V) (u v : V) (r : ℕ) :
    addParallelTwoPathGraph (addParallelTwoPathsGraph G u v r) (Sum.inl u) (Sum.inl v) ≃g
      addParallelTwoPathsGraph G u v (r + 1) where
  toFun
    | none => Sum.inr (Fin.last r)
    | some (Sum.inl x) => Sum.inl x
    | some (Sum.inr i) => Sum.inr i.castSucc
  invFun
    | Sum.inl x => some (Sum.inl x)
    | Sum.inr j => Fin.lastCases none (fun i ↦ some (Sum.inr i)) j
  left_inv := by rintro (_ | (x | i)) <;> simp
  right_inv := by rintro (x | j); exacts [rfl, Fin.lastCases (by simp) (fun i ↦ by simp) j]
  map_rel_iff' := by rintro (_ | (x | i)) (_ | (y | j)) <;> simp

/-- Adding `r` parallel length-`2` paths alongside an edge `u ~ v` of a finite straight-line
planar graph preserves straight-line planarity. -/
theorem isStraightLinePlanar_addParallelTwoPaths [Finite V] {G : _root_.SimpleGraph V}
    (hG : HasStraightLineDrawing G) {u v : V} (huv : G.Adj u v) (r : ℕ) :
    HasStraightLineDrawing (addParallelTwoPathsGraph G u v r) := by
  induction r with
  | zero => exact (isStraightLinePlanar_iff_of_iso (addParallelTwoPathsGraphZeroIso G u v)).mp hG
  | succ k ih =>
    exact (isStraightLinePlanar_iff_of_iso (addParallelTwoPathsGraphSuccIso G u v k)).mp
      (isStraightLinePlanar_addParallelTwoPath ih
        ((addParallelTwoPathsGraph_adj_inl_inl G u v k u v).mpr huv))

end ParallelTwoPaths

/-! ### 4. Internal Non-Vacuity Witness -/

section Witnesses

private def k4Pos : Fin 4 → ℚ × ℚ
  | 0 => (0, 0)
  | 1 => (3, 0)
  | 2 => (0, 3)
  | 3 => (1, 1)

private theorem isRatPlanar_k4Pos :
    isRationalStraightLinePlanar 4
      (fun i j ↦ decide ((completeGraph (Fin 4)).Adj i j)) k4Pos = true := by
  decide

example : HasStraightLineDrawing
    (addParallelTwoPathsGraph (attachPendantPathGraph (completeGraph (Fin 4)) 0 2)
      (Sum.inl 0) (Sum.inl 1) 2) := by
  have hk4 : HasStraightLineDrawing (completeGraph (Fin 4)) :=
    isStraightLinePlanar_of_isRationalStraightLinePlanar (completeGraph (Fin 4)) k4Pos
      isRatPlanar_k4Pos
  have hadj : (attachPendantPathGraph (completeGraph (Fin 4)) 0 2).Adj
      (Sum.inl 0) (Sum.inl 1) := by
    rw [attachPendantPathGraph_adj_inl_inl]; decide
  exact isStraightLinePlanar_addParallelTwoPaths
    (isStraightLinePlanar_attachPendantPath hk4 0 2) hadj 2

end Witnesses

end SimpleGraph

end PaperLib

end
