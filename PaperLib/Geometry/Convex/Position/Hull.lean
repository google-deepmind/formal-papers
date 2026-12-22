/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.Position.Slopes

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith

/-!
# Upper-Lower Hull Decomposition of Planar Convex-Position Sets

This module proves in Lean with standard axioms the secant separation property, gluing theorem,
and upper-lower hull decomposition theorem for planar sets in convex position:

1. **Secant separation**:
   `EuclideanSpace.IsPlanarCap.planarSecant_lt_of_mem` and
   `EuclideanSpace.IsPlanarCup.lt_planarSecant_of_mem` show that any point of a planar cap or cup
   whose first coordinate lies strictly between those of two points of the set lies strictly above
   or below the secant line joining them.
2. **Gluing a cap and a cup**:
   `EuclideanSpace.isInConvexPositionSet_union_of_cap_cup` proves that gluing a planar `a`-cap and
   a planar `b`-cup with common `x`-extreme endpoints `p_min, p_max` yields intersection
   `{p_min, p_max}`, cardinality `a + b - 2`, and a set in convex position.
3. **Upper-lower hull decomposition**:
   `EuclideanSpace.isInConvexPositionSet_iff_exists_cap_cup_of_two_le` (and its `3 ≤ Q.card`
   specialization `EuclideanSpace.isInConvexPositionSet_iff_exists_cap_cup`) proves that a planar
   set of cardinality at least `2` with injective first coordinate is in convex position if and
   only if it decomposes as the union of a planar cap and a planar cup sharing its leftmost and
   rightmost points.
4. **Concrete benchmarks**:
   `EuclideanSpace.planarHexagonExample`,
   `EuclideanSpace.isInConvexPositionSet_planarHexagonExample`,
   `EuclideanSpace.planarCollinearThreeExample`, and
   `EuclideanSpace.not_isInConvexPositionSet_planarCollinearThreeExample`.

## Main declarations

* `EuclideanSpace.IsPlanarCap.planarSecant_lt_of_mem`,
  `EuclideanSpace.IsPlanarCup.lt_planarSecant_of_mem`
* `EuclideanSpace.isInConvexPositionSet_union_of_cap_cup`
* `EuclideanSpace.isInConvexPositionSet_iff_exists_cap_cup_of_two_le`,
  `EuclideanSpace.isInConvexPositionSet_iff_exists_cap_cup`
* `EuclideanSpace.planarHexagonExample`,
  `EuclideanSpace.isInConvexPositionSet_planarHexagonExample`,
  `EuclideanSpace.planarCollinearThreeExample`,
  `EuclideanSpace.not_isInConvexPositionSet_planarCollinearThreeExample`

## References

* Jineon Baek, *On the Erd\H{o}s-Tuza-Valtr Conjecture*, arXiv:2206.04260 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace EuclideanSpace

open Finset

section HullDecomposition

/-- Every point `p` of a planar cap `C` whose first coordinate lies strictly between those of any
two points `p_min, p_max ∈ C` lies strictly above the secant line `planarSecant p_min p_max`. -/
theorem IsPlanarCap.planarSecant_lt_of_mem {a : ℕ} {C : Finset (EuclideanSpace ℝ (Fin 2))}
    {p_min p_max p : EuclideanSpace ℝ (Fin 2)} (hC : IsPlanarCap a C)
    (hmin : p_min ∈ C) (hmax : p_max ∈ C) (hp : p ∈ C)
    (hmin_lt : p_min 0 < p 0) (hlt_max : p 0 < p_max 0) :
    planarSecant p_min p_max (p 0) < p 1 := by
  have hsl := (isPlanarCap_iff_planarSlope.mp hC).2.2 hmin hp hmax hmin_lt hlt_max
  have h1 : 0 < p 0 - p_min 0 := sub_pos.mpr hmin_lt
  have h2 : 0 < p_max 0 - p 0 := sub_pos.mpr hlt_max
  have h3 : 0 < p_max 0 - p_min 0 := sub_pos.mpr (hmin_lt.trans hlt_max)
  rw [planarSecant_def, planarSlope_def]
  rw [planarSlope_def, planarSlope_def, div_lt_div_iff₀ h2 h1] at hsl
  have hmul : (p_max 1 - p_min 1) * (p 0 - p_min 0) < (p 1 - p_min 1) * (p_max 0 - p_min 0) := by
    nlinarith
  have hdiv := (div_lt_iff₀ h3).mpr hmul
  have hrew : (p_max 1 - p_min 1) / (p_max 0 - p_min 0) * (p 0 - p_min 0) =
      (p_max 1 - p_min 1) * (p 0 - p_min 0) / (p_max 0 - p_min 0) :=
    div_mul_eq_mul_div _ _ _
  linarith

/-- Every point `p` of a planar cup `C` whose first coordinate lies strictly between those of any
two points `p_min, p_max ∈ C` lies strictly below the secant line `planarSecant p_min p_max`. -/
theorem IsPlanarCup.lt_planarSecant_of_mem {b : ℕ} {C : Finset (EuclideanSpace ℝ (Fin 2))}
    {p_min p_max p : EuclideanSpace ℝ (Fin 2)} (hC : IsPlanarCup b C)
    (hmin : p_min ∈ C) (hmax : p_max ∈ C) (hp : p ∈ C)
    (hmin_lt : p_min 0 < p 0) (hlt_max : p 0 < p_max 0) :
    p 1 < planarSecant p_min p_max (p 0) := by
  have hcap := isPlanarCup_iff_isPlanarCap_planarReflectY.mp hC
  have h := hcap.planarSecant_lt_of_mem
    (Finset.mem_map.mpr ⟨p_min, hmin, rfl⟩)
    (Finset.mem_map.mpr ⟨p_max, hmax, rfl⟩)
    (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
    hmin_lt hlt_max
  change planarSecant (planarReflectY p_min) (planarReflectY p_max) ((planarReflectY p) 0) <
    (planarReflectY p) 1 at h
  rw [planarSecant_planarReflectY, planarReflectY_apply_zero, planarReflectY_apply_one,
    neg_lt_neg_iff] at h
  exact h

private lemma planarSecant_le_of_concaveOn {p_min p_max : EuclideanSpace ℝ (Fin 2)}
    (hminmax : p_min 0 < p_max 0) {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hfmin : f (p_min 0) = p_min 1) (hfmax : f (p_max 0) = p_max 1)
    {t : ℝ} (ht1 : p_min 0 ≤ t) (ht2 : t ≤ p_max 0) :
    planarSecant p_min p_max t ≤ f t := by
  have hden : 0 < p_max 0 - p_min 0 := sub_pos.mpr hminmax
  let u := (p_max 0 - t) / (p_max 0 - p_min 0)
  let v := (t - p_min 0) / (p_max 0 - p_min 0)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht2) hden.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ht1) hden.le
  have huv : u + v = 1 := by
    dsimp [u, v]
    field_simp [hden.ne']
    ring
  have ht_eq : u • p_min 0 + v • p_max 0 = t := by
    simp only [smul_eq_mul, u, v]
    field_simp [hden.ne']
    ring
  have hconc := hf.2 (Set.mem_univ (p_min 0)) (Set.mem_univ (p_max 0)) hu hv huv
  rw [ht_eq, hfmin, hfmax] at hconc
  simp only [smul_eq_mul] at hconc
  have hsec : u * p_min 1 + v * p_max 1 = planarSecant p_min p_max t := by
    simp only [u, v, planarSecant_def, planarSlope_def]
    field_simp [hden.ne']
    ring
  linarith

private lemma notMem_convexHull_union_cap_cup_of_mem_cap
    {D₁ D₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hD₁ : IsPlanarCap D₁.card D₁) (hD₂ : IsPlanarCup D₂.card D₂)
    {q_min q_max : EuclideanSpace ℝ (Fin 2)}
    (hdmin₁ : q_min ∈ D₁) (hdmax₁ : q_max ∈ D₁)
    (hdmin₂ : q_min ∈ D₂) (hdmax₂ : q_max ∈ D₂)
    (hdminmax : q_min 0 < q_max 0)
    (hdle₂ : ∀ z ∈ D₂, q_min 0 ≤ z 0 ∧ z 0 ≤ q_max 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hqD₁ : q ∈ D₁) :
    q ∉ convexHull ℝ (((D₁ ∪ D₂).erase q : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  intro hmem
  rcases Finset.mem_convexHull'.mp hmem with ⟨w, hw0, hwsum, hwvec⟩
  rcases hD₁ with ⟨hcardD₁, f, hf, hgraph⟩
  have hD₁' : IsPlanarCap D₁.card D₁ := ⟨hcardD₁, f, hf, hgraph⟩
  have hd_inj₂ := hD₂.injOn_coord_zero
  have hq0 : ∑ z ∈ (D₁ ∪ D₂).erase q, w z * z 0 = q 0 := by
    have h0 := congr_fun (congr_arg WithLp.ofLp hwvec) 0
    simpa [Finset.sum_apply] using h0
  have hq1 : ∑ z ∈ (D₁ ∪ D₂).erase q, w z * z 1 = q 1 := by
    have h1 := congr_fun (congr_arg WithLp.ofLp hwvec) 1
    simpa [Finset.sum_apply] using h1
  have hle_f : ∀ z ∈ (D₁ ∪ D₂).erase q, z 1 ≤ f (z 0) := by
    intro z hz
    rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hz) with hz1 | hz2
    · exact (hgraph z hz1).le
    · by_cases hzmin : z = q_min
      · rw [hzmin]; exact (hgraph q_min hdmin₁).le
      by_cases hzmax : z = q_max
      · rw [hzmax]; exact (hgraph q_max hdmax₁).le
      have hlt_sec : z 1 < planarSecant q_min q_max (z 0) :=
        hD₂.lt_planarSecant_of_mem hdmin₂ hdmax₂ hz2
          (lt_of_le_of_ne (hdle₂ z hz2).1 fun heq ↦ hzmin (hd_inj₂ hdmin₂ hz2 heq).symm)
          (lt_of_le_of_ne (hdle₂ z hz2).2 fun heq ↦ hzmax (hd_inj₂ hz2 hdmax₂ heq))
      have hsec_f := planarSecant_le_of_concaveOn hdminmax hf.concaveOn
        (hgraph q_min hdmin₁).symm (hgraph q_max hdmax₁).symm
        (hdle₂ z hz2).1 (hdle₂ z hz2).2
      exact (hlt_sec.trans_le hsec_f).le
  have hlt_f_outside : ∀ z ∈ (D₁ ∪ D₂).erase q, z ∉ D₁ → z 1 < f (z 0) := by
    intro z hz hz_notD₁
    have hz2 : z ∈ D₂ := by
      rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hz) with hz1 | hz2
      · exact False.elim (hz_notD₁ hz1)
      · exact hz2
    have hzmin : z ≠ q_min := fun h ↦ hz_notD₁ (h ▸ hdmin₁)
    have hzmax : z ≠ q_max := fun h ↦ hz_notD₁ (h ▸ hdmax₁)
    have hlt_sec : z 1 < planarSecant q_min q_max (z 0) :=
      hD₂.lt_planarSecant_of_mem hdmin₂ hdmax₂ hz2
        (lt_of_le_of_ne (hdle₂ z hz2).1 fun heq ↦ hzmin (hd_inj₂ hdmin₂ hz2 heq).symm)
        (lt_of_le_of_ne (hdle₂ z hz2).2 fun heq ↦ hzmax (hd_inj₂ hz2 hdmax₂ heq))
    have hsec_f := planarSecant_le_of_concaveOn hdminmax hf.concaveOn
      (hgraph q_min hdmin₁).symm (hgraph q_max hdmax₁).symm
      (hdle₂ z hz2).1 (hdle₂ z hz2).2
    exact hlt_sec.trans_le hsec_f
  have hjensen : ∑ z ∈ (D₁ ∪ D₂).erase q, w z * f (z 0) ≤ f (q 0) := by
    have hj := ConvexOn.map_sum_le hf.neg.convexOn hw0 hwsum
      (fun z _ ↦ Set.mem_univ (z 0))
    simp only [Pi.neg_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hj
    simpa [hq0] using hj
  have hw_outside_zero : ∀ z ∈ (D₁ ∪ D₂).erase q, z ∉ D₁ → w z = 0 := by
    intro z₀ hz₀ hz₀_not
    by_contra hwz₀
    have hwz₀_pos : 0 < w z₀ := lt_of_le_of_ne (hw0 z₀ hz₀) (Ne.symm hwz₀)
    have hstrict : ∑ z ∈ (D₁ ∪ D₂).erase q, w z * z 1 <
        ∑ z ∈ (D₁ ∪ D₂).erase q, w z * f (z 0) :=
      Finset.sum_lt_sum (fun z hz ↦ mul_le_mul_of_nonneg_left (hle_f z hz) (hw0 z hz))
        ⟨z₀, hz₀, mul_lt_mul_of_pos_left (hlt_f_outside z₀ hz₀ hz₀_not) hwz₀_pos⟩
    have hfq : q 1 = f (q 0) := hgraph q hqD₁
    linarith
  have hsub_erase : D₁.erase q ⊆ (D₁ ∪ D₂).erase q :=
    Finset.erase_subset_erase q Finset.subset_union_left
  refine (isInConvexPositionSet_iff_notMem_convexHull_erase D₁).mp
    hD₁'.isInConvexPositionSet q hqD₁ (Finset.mem_convexHull'.mpr
    ⟨w, fun z hz ↦ hw0 z (hsub_erase hz), ?_, ?_⟩)
  · rw [← hwsum]
    exact Finset.sum_subset hsub_erase fun z hz hz_not ↦
      hw_outside_zero z hz fun hzD₁ ↦
        hz_not (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, hzD₁⟩)
  · have hvec_sub : ∑ z ∈ D₁.erase q, w z • z = ∑ z ∈ (D₁ ∪ D₂).erase q, w z • z :=
      Finset.sum_subset hsub_erase fun z hz hz_not ↦ by
        rw [hw_outside_zero z hz fun hzD₁ ↦
          hz_not (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, hzD₁⟩), zero_smul]
    exact hvec_sub.trans hwvec

/-- **Gluing a planar cap and a planar cup sharing leftmost and rightmost endpoints**:
if `C₁` is a planar `a`-cap and `C₂` is a planar `b`-cup sharing common leftmost and rightmost
points `p_min, p_max` with `p_min 0 < p_max 0`, then `C₁ ∩ C₂ = {p_min, p_max}`,
`(C₁ ∪ C₂).card = a + b - 2`, and `C₁ ∪ C₂` is in convex position. -/
theorem isInConvexPositionSet_union_of_cap_cup {a b : ℕ}
    {C₁ C₂ : Finset (EuclideanSpace ℝ (Fin 2))} {p_min p_max : EuclideanSpace ℝ (Fin 2)}
    (hC₁ : IsPlanarCap a C₁) (hC₂ : IsPlanarCup b C₂)
    (hmin₁ : p_min ∈ C₁) (hmax₁ : p_max ∈ C₁)
    (hmin₂ : p_min ∈ C₂) (hmax₂ : p_max ∈ C₂)
    (hminmax : p_min 0 < p_max 0)
    (hle₁ : ∀ p ∈ C₁, p_min 0 ≤ p 0 ∧ p 0 ≤ p_max 0)
    (hle₂ : ∀ p ∈ C₂, p_min 0 ≤ p 0 ∧ p 0 ≤ p_max 0) :
    C₁ ∩ C₂ = {p_min, p_max} ∧
    (C₁ ∪ C₂).card = a + b - 2 ∧
    IsInConvexPositionSet (C₁ ∪ C₂) := by
  classical
  have hinj₁ := hC₁.injOn_coord_zero
  have hinj₂ := hC₂.injOn_coord_zero
  have hne_minmax : p_min ≠ p_max := fun h ↦ hminmax.ne (congr_arg (fun z ↦ z 0) h)
  have hint₁ : ∀ p ∈ C₁, p ≠ p_min → p ≠ p_max → planarSecant p_min p_max (p 0) < p 1 := by
    intro p hp hne1 hne2
    have h1 : p_min 0 < p 0 :=
      lt_of_le_of_ne (hle₁ p hp).1 fun heq ↦ hne1 (hinj₁ hmin₁ hp heq).symm
    have h2 : p 0 < p_max 0 :=
      lt_of_le_of_ne (hle₁ p hp).2 fun heq ↦ hne2 (hinj₁ hp hmax₁ heq)
    exact hC₁.planarSecant_lt_of_mem hmin₁ hmax₁ hp h1 h2
  have hint₂ : ∀ p ∈ C₂, p ≠ p_min → p ≠ p_max → p 1 < planarSecant p_min p_max (p 0) := by
    intro p hp hne1 hne2
    have h1 : p_min 0 < p 0 :=
      lt_of_le_of_ne (hle₂ p hp).1 fun heq ↦ hne1 (hinj₂ hmin₂ hp heq).symm
    have h2 : p 0 < p_max 0 :=
      lt_of_le_of_ne (hle₂ p hp).2 fun heq ↦ hne2 (hinj₂ hp hmax₂ heq)
    exact hC₂.lt_planarSecant_of_mem hmin₂ hmax₂ hp h1 h2
  have hinter : C₁ ∩ C₂ = {p_min, p_max} := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp1, hp2⟩
      by_contra hnot
      push Not at hnot
      exact lt_asymm (hint₁ p hp1 hnot.1 hnot.2) (hint₂ p hp2 hnot.1 hnot.2)
    · rintro (rfl | rfl)
      · exact ⟨hmin₁, hmin₂⟩
      · exact ⟨hmax₁, hmax₂⟩
  have hcard_union : (C₁ ∪ C₂).card = a + b - 2 := by
    have hiu := Finset.card_union_add_card_inter C₁ C₂
    rw [hinter, Finset.card_pair hne_minmax, hC₁.1, hC₂.1] at hiu
    omega
  refine ⟨hinter, hcard_union,
    (isInConvexPositionSet_iff_notMem_convexHull_erase (C₁ ∪ C₂)).mpr fun q hq ↦ ?_⟩
  rcases Finset.mem_union.mp hq with hq1 | hq2
  · exact notMem_convexHull_union_cap_cup_of_mem_cap (hC₁.1 ▸ hC₁) (hC₂.1 ▸ hC₂)
      hmin₁ hmax₁ hmin₂ hmax₂ hminmax hle₂ hq1
  · let C₂' := C₂.map planarReflectY.toEquiv.toEmbedding
    let C₁' := C₁.map planarReflectY.toEquiv.toEmbedding
    have hC₂'_cap : IsPlanarCap C₂'.card C₂' := by
      rw [Finset.card_map]
      exact isPlanarCup_iff_isPlanarCap_planarReflectY.mp (hC₂.1 ▸ hC₂)
    have hC₁'_cup : IsPlanarCup C₁'.card C₁' := by
      rw [Finset.card_map]
      exact isPlanarCap_iff_isPlanarCup_planarReflectY.mp (hC₁.1 ▸ hC₁)
    have hunion_map : C₂' ∪ C₁' = (C₁ ∪ C₂).map planarReflectY.toEquiv.toEmbedding := by
      rw [Finset.union_comm, Finset.map_union]
    have himage_erase : (((C₂' ∪ C₁').erase (planarReflectY q) : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2))) =
        planarReflectY.toAffineEquiv.toAffineMap '' (((C₁ ∪ C₂).erase q : Finset _) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [hunion_map]
      ext y
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_map, Equiv.toEmbedding_apply,
        LinearEquiv.coe_toEquiv, AffineEquiv.coe_toAffineMap,
        LinearEquiv.coe_toAffineEquiv, Set.mem_image]
      constructor
      · rintro ⟨hne, x, hx, rfl⟩
        exact ⟨x, ⟨fun hxq ↦ hne (congr_arg planarReflectY hxq), hx⟩, rfl⟩
      · rintro ⟨x, ⟨hxq, hx⟩, rfl⟩
        exact ⟨fun hRy ↦ hxq (planarReflectY.injective hRy), x, hx, rfl⟩
    intro hmem
    have hmem' : planarReflectY q ∈ convexHull ℝ (((C₂' ∪ C₁').erase (planarReflectY q) :
        Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [himage_erase, ← planarReflectY.toAffineEquiv.toAffineMap.image_convexHull]
      exact ⟨q, hmem, rfl⟩
    exact notMem_convexHull_union_cap_cup_of_mem_cap hC₂'_cap hC₁'_cup
      (Finset.mem_map.mpr ⟨p_min, hmin₂, rfl⟩)
      (Finset.mem_map.mpr ⟨p_max, hmax₂, rfl⟩)
      (Finset.mem_map.mpr ⟨p_min, hmin₁, rfl⟩)
      (Finset.mem_map.mpr ⟨p_max, hmax₁, rfl⟩)
      hminmax
      (by
        intro z hz
        rcases Finset.mem_map.mp hz with ⟨w, hw, rfl⟩
        exact hle₁ w hw)
      (Finset.mem_map.mpr ⟨q, hq2, rfl⟩) hmem'

private lemma isPlanarCap_upperFilter {R : Finset (EuclideanSpace ℝ (Fin 2))}
    (hR : IsInConvexPositionSet R)
    (hRinj : Set.InjOn (fun p ↦ p 0) (R : Set (EuclideanSpace ℝ (Fin 2))))
    {q_min q_max : EuclideanSpace ℝ (Fin 2)}
    (hqmin : q_min ∈ R) (hqmax : q_max ∈ R)
    (hqbounds : ∀ p ∈ R, q_min 0 ≤ p 0 ∧ p 0 ≤ q_max 0) :
    let U := R.filter fun p ↦ planarSecant q_min q_max (p 0) ≤ p 1
    IsPlanarCap U.card U := by
  classical
  intro U
  rw [isPlanarCap_iff_planarSlope]
  refine ⟨rfl, hRinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ R)),
    fun p hp q hq r hr hpq hqr ↦ ?_⟩
  by_contra hnot_lt
  have hsl_le : planarSlope p q ≤ planarSlope q r := not_lt.mp hnot_lt
  have hpR : p ∈ R := (Finset.mem_filter.mp hp).1
  have hqR : q ∈ R := (Finset.mem_filter.mp hq).1
  have hrR : r ∈ R := (Finset.mem_filter.mp hr).1
  have hq_ge_sec : planarSecant q_min q_max (q 0) ≤ q 1 := (Finset.mem_filter.mp hq).2
  have hq_le_pr : q 1 ≤ planarSecant p r (q 0) := by
    have h1 : 0 < q 0 - p 0 := sub_pos.mpr hpq
    have h2 : 0 < r 0 - q 0 := sub_pos.mpr hqr
    have h3 : 0 < r 0 - p 0 := sub_pos.mpr (hpq.trans hqr)
    rw [planarSlope_def, planarSlope_def, div_le_div_iff₀ h1 h2] at hsl_le
    rw [planarSecant_def, planarSlope_def]
    have hmul : (q 1 - p 1) * (r 0 - p 0) ≤ (r 1 - p 1) * (q 0 - p 0) := by nlinarith
    have hdiv := (le_div_iff₀ h3).mpr hmul
    have hrew : (r 1 - p 1) / (r 0 - p 0) * (q 0 - p 0) =
        (r 1 - p 1) * (q 0 - p 0) / (r 0 - p 0) := div_mul_eq_mul_div _ _ _
    linarith
  have hpt_on_seg : ∀ {a b : EuclideanSpace ℝ (Fin 2)},
      a ∈ R.erase q → b ∈ R.erase q → a 0 < q 0 → q 0 < b 0 →
      WithLp.toLp 2 ![q 0, planarSecant a b (q 0)] ∈
        convexHull ℝ ((R.erase q : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro a b ha hb haq hqb
    have hab : 0 < b 0 - a 0 := sub_pos.mpr (haq.trans hqb)
    let α := (b 0 - q 0) / (b 0 - a 0)
    let β := (q 0 - a 0) / (b 0 - a 0)
    have hα : 0 ≤ α := div_nonneg (sub_pos.mpr hqb).le hab.le
    have hβ : 0 ≤ β := div_nonneg (sub_pos.mpr haq).le hab.le
    have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [hab.ne']; ring
    have hpt_eq : α • a + β • b = WithLp.toLp 2 ![q 0, planarSecant a b (q 0)] := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, α, β]
        field_simp [hab.ne']; ring
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, planarSecant_def, planarSlope_def, α, β]
        field_simp [hab.ne']; ring
    have hseg : WithLp.toLp 2 ![q 0, planarSecant a b (q 0)] ∈ segment ℝ a b :=
      ⟨α, β, hα, hβ, hαβ, hpt_eq⟩
    rw [← convexHull_pair] at hseg
    refine convexHull_mono ?_ hseg
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · exact ha
    · rw [Set.mem_singleton_iff.mp hz']; exact hb
  have hp_er : p ∈ R.erase q :=
    Finset.mem_erase.mpr ⟨fun h ↦ hpq.ne (congr_arg (fun z ↦ z 0) h), hpR⟩
  have hr_er : r ∈ R.erase q :=
    Finset.mem_erase.mpr ⟨fun h ↦ hqr.ne' (congr_arg (fun z ↦ z 0) h), hrR⟩
  have hqmin_lt : q_min 0 < q 0 := lt_of_le_of_lt (hqbounds p hpR).1 hpq
  have hqmax_gt : q 0 < q_max 0 := lt_of_lt_of_le hqr (hqbounds r hrR).2
  have hqmin_er : q_min ∈ R.erase q :=
    Finset.mem_erase.mpr ⟨fun h ↦ hqmin_lt.ne (congr_arg (fun z ↦ z 0) h), hqmin⟩
  have hqmax_er : q_max ∈ R.erase q :=
    Finset.mem_erase.mpr ⟨fun h ↦ hqmax_gt.ne' (congr_arg (fun z ↦ z 0) h), hqmax⟩
  let uPt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![q 0, planarSecant p r (q 0)]
  let vPt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![q 0, planarSecant q_min q_max (q 0)]
  have hu_mem : uPt ∈ convexHull ℝ ((R.erase q : Finset _) : Set _) :=
    hpt_on_seg hp_er hr_er hpq hqr
  have hv_mem : vPt ∈ convexHull ℝ ((R.erase q : Finset _) : Set _) :=
    hpt_on_seg hqmin_er hqmax_er hqmin_lt hqmax_gt
  have hq_seg : q ∈ segment ℝ vPt uPt := by
    by_cases huv_eq : planarSecant q_min q_max (q 0) = planarSecant p r (q 0)
    · have hq1_eq : q 1 = planarSecant p r (q 0) := le_antisymm hq_le_pr (huv_eq ▸ hq_ge_sec)
      refine ⟨0, 1, le_rfl, zero_le_one, zero_add 1, ?_⟩
      ext i
      fin_cases i <;> simp [uPt, hq1_eq]
    · have hlt_uv : planarSecant q_min q_max (q 0) < planarSecant p r (q 0) :=
        lt_of_le_of_ne (hq_ge_sec.trans hq_le_pr) huv_eq
      have hden : 0 < planarSecant p r (q 0) - planarSecant q_min q_max (q 0) :=
        sub_pos.mpr hlt_uv
      let t1 := (planarSecant p r (q 0) - q 1) /
        (planarSecant p r (q 0) - planarSecant q_min q_max (q 0))
      let t2 := (q 1 - planarSecant q_min q_max (q 0)) /
        (planarSecant p r (q 0) - planarSecant q_min q_max (q 0))
      refine ⟨t1, t2, div_nonneg (sub_nonneg.mpr hq_le_pr) hden.le,
        div_nonneg (sub_nonneg.mpr hq_ge_sec) hden.le,
        by dsimp [t1, t2]; field_simp [hden.ne']; ring, ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          vPt, uPt, Matrix.cons_val_zero, t1, t2]
        field_simp [hden.ne']; ring
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          vPt, uPt, Matrix.cons_val_one, Matrix.cons_val_fin_one, t1, t2]
        field_simp [hden.ne']; ring
  exact (isInConvexPositionSet_iff_notMem_convexHull_erase R).mp hR q hqR
    ((convex_convexHull ℝ _).segment_subset hv_mem hu_mem hq_seg)

/-- **Upper-Lower Hull Decomposition Theorem**:
for any finite planar set `Q` with injective first coordinate and `2 ≤ Q.card`, `Q` is in convex
position if and only if `Q = C₁ ∪ C₂` for a planar `a`-cap `C₁` and a planar `b`-cup `C₂`
(`2 ≤ a`, `2 ≤ b`, `a + b = Q.card + 2`) sharing the leftmost and rightmost points `p_min, p_max`
of `Q` (with `C₁ ∩ C₂ = {p_min, p_max}`). -/
theorem isInConvexPositionSet_iff_exists_cap_cup_of_two_le
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hinj : Set.InjOn (fun p ↦ p 0) (Q : Set (EuclideanSpace ℝ (Fin 2))))
    (hcard : 2 ≤ Q.card) :
    IsInConvexPositionSet Q ↔
      ∃ (a b : ℕ) (C₁ C₂ : Finset (EuclideanSpace ℝ (Fin 2)))
        (p_min p_max : EuclideanSpace ℝ (Fin 2)),
        2 ≤ a ∧ 2 ≤ b ∧ a + b = Q.card + 2 ∧
        IsPlanarCap a C₁ ∧ IsPlanarCup b C₂ ∧
        C₁ ∪ C₂ = Q ∧ C₁ ∩ C₂ = {p_min, p_max} ∧
        p_min ∈ Q ∧ p_max ∈ Q ∧ p_min 0 < p_max 0 ∧
        ∀ p ∈ Q, p_min 0 ≤ p 0 ∧ p 0 ≤ p_max 0 := by
  classical
  constructor
  · intro hQ
    have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
    let X := Q.image (fun p ↦ p 0)
    have hXne : X.Nonempty := hQne.image _
    obtain ⟨p_min, hp_minQ, hp_min_eq⟩ := Finset.mem_image.mp (Finset.min'_mem X hXne)
    obtain ⟨p_max, hp_maxQ, hp_max_eq⟩ := Finset.mem_image.mp (Finset.max'_mem X hXne)
    have hbounds : ∀ p ∈ Q, p_min 0 ≤ p 0 ∧ p 0 ≤ p_max 0 := by
      intro p hp
      rw [hp_min_eq, hp_max_eq]
      exact ⟨Finset.min'_le X (p 0) (Finset.mem_image.mpr ⟨p, hp, rfl⟩),
        Finset.le_max' X (p 0) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩
    have hminmax : p_min 0 < p_max 0 := by
      refine lt_of_le_of_ne (hbounds p_max hp_maxQ).1 fun heq ↦ ?_
      have hall_eq : ∀ p ∈ Q, p = p_min := fun p hp ↦
        hinj hp hp_minQ (le_antisymm ((hbounds p hp).2.trans heq.symm.le) (hbounds p hp).1)
      have hsub : Q ⊆ {p_min} := fun p hp ↦ Finset.mem_singleton.mpr (hall_eq p hp)
      have hle1 := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle1
      omega
    have hne_minmax : p_min ≠ p_max := fun h ↦ hminmax.ne (congr_arg (fun z ↦ z 0) h)
    let C₁ := Q.filter fun p ↦ planarSecant p_min p_max (p 0) ≤ p 1
    let C₂ := Q.filter fun p ↦ p 1 ≤ planarSecant p_min p_max (p 0)
    have hmin_C₁ : p_min ∈ C₁ := Finset.mem_filter.mpr ⟨hp_minQ, by simp⟩
    have hmax_C₁ : p_max ∈ C₁ :=
      Finset.mem_filter.mpr ⟨hp_maxQ, (planarSecant_right hminmax.ne).le⟩
    have hmin_C₂ : p_min ∈ C₂ := Finset.mem_filter.mpr ⟨hp_minQ, by simp⟩
    have hmax_C₂ : p_max ∈ C₂ :=
      Finset.mem_filter.mpr ⟨hp_maxQ, (planarSecant_right hminmax.ne).ge⟩
    have hunion : C₁ ∪ C₂ = Q := by
      ext p
      simp only [C₁, C₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hp ↦ (le_total (planarSecant p_min p_max (p 0)) (p 1)).imp
          (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩)⟩
    have hinter : C₁ ∩ C₂ = {p_min, p_max} := by
      ext p
      simp only [C₁, C₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hpQ, h1⟩, ⟨-, h2⟩⟩
        by_contra hnot
        push Not at hnot
        have hp_eq : p 1 = planarSecant p_min p_max (p 0) := le_antisymm h2 h1
        have hlt1 : p_min 0 < p 0 :=
          lt_of_le_of_ne (hbounds p hpQ).1 fun heq ↦ hnot.1 (hinj hp_minQ hpQ heq).symm
        have hlt2 : p 0 < p_max 0 :=
          lt_of_le_of_ne (hbounds p hpQ).2 fun heq ↦ hnot.2 (hinj hpQ hp_maxQ heq)
        have hden : 0 < p_max 0 - p_min 0 := sub_pos.mpr hminmax
        let u := (p_max 0 - p 0) / (p_max 0 - p_min 0)
        let v := (p 0 - p_min 0) / (p_max 0 - p_min 0)
        have hu : 0 ≤ u := div_nonneg (sub_pos.mpr hlt2).le hden.le
        have hv : 0 ≤ v := div_nonneg (sub_pos.mpr hlt1).le hden.le
        have huv : u + v = 1 := by dsimp [u, v]; field_simp [hden.ne']; ring
        have hcomb : u • p_min + v • p_max = p := by
          ext i
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, u, v]
            field_simp [hden.ne']
            ring
          · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, u, v]
            rw [hp_eq, planarSecant_def, planarSlope_def]
            field_simp [hden.ne']
            ring
        have hseg : p ∈ segment ℝ p_min p_max := ⟨u, v, hu, hv, huv, hcomb⟩
        have hsub_seg : ({p_min, p_max} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
            (Q.erase p : Set (EuclideanSpace ℝ (Fin 2))) := by
          intro z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hz'
          · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hnot.1.symm, hp_minQ⟩)
          · rw [Set.mem_singleton_iff.mp hz']
            exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hnot.2.symm, hp_maxQ⟩)
        rw [← convexHull_pair] at hseg
        exact (isInConvexPositionSet_iff_notMem_convexHull_erase Q).mp hQ p hpQ
          (convexHull_mono hsub_seg hseg)
      · rintro (h | h)
        · rw [h]
          exact ⟨⟨hp_minQ, (planarSecant_left p_min p_max).le⟩,
            ⟨hp_minQ, (planarSecant_left p_min p_max).ge⟩⟩
        · rw [h]
          exact ⟨⟨hp_maxQ, (planarSecant_right hminmax.ne).le⟩,
            ⟨hp_maxQ, (planarSecant_right hminmax.ne).ge⟩⟩
    have hC₁_cap : IsPlanarCap C₁.card C₁ :=
      isPlanarCap_upperFilter hQ hinj hp_minQ hp_maxQ hbounds
    have hC₂_cup : IsPlanarCup C₂.card C₂ := by
      let Q' := Q.map planarReflectY.toEquiv.toEmbedding
      have hQ' : IsInConvexPositionSet Q' :=
        (isInConvexPositionSet_map_affineEquiv_iff planarReflectY.toAffineEquiv Q).mpr hQ
      have hinj' : Set.InjOn (fun p ↦ p 0) (Q' : Set (EuclideanSpace ℝ (Fin 2))) := by
        rintro _ hp _ hq hpq0
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hp) with ⟨p, hpQ, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hq) with ⟨q, hqQ, rfl⟩
        congr 1
        exact hinj hpQ hqQ hpq0
      have hcap' := isPlanarCap_upperFilter hQ' hinj'
        (Finset.mem_map.mpr ⟨p_min, hp_minQ, rfl⟩)
        (Finset.mem_map.mpr ⟨p_max, hp_maxQ, rfl⟩)
        (by
          intro z hz
          rcases Finset.mem_map.mp hz with ⟨p, hpQ, rfl⟩
          exact hbounds p hpQ)
      have hfilter_eq : (Q'.filter fun p ↦
          planarSecant (planarReflectY p_min) (planarReflectY p_max) (p 0) ≤ p 1) =
          C₂.map planarReflectY.toEquiv.toEmbedding := by
        ext y
        simp only [Q', C₂, Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply,
          LinearEquiv.coe_toEquiv]
        constructor
        · rintro ⟨⟨p, hpQ, rfl⟩, hsec⟩
          simp only [planarSecant_planarReflectY, planarReflectY_apply_zero,
            planarReflectY_apply_one, neg_le_neg_iff] at hsec
          exact ⟨p, ⟨hpQ, hsec⟩, rfl⟩
        · rintro ⟨p, ⟨hpQ, hsec⟩, rfl⟩
          refine ⟨⟨p, hpQ, rfl⟩, ?_⟩
          simp only [planarSecant_planarReflectY, planarReflectY_apply_zero,
            planarReflectY_apply_one, neg_le_neg_iff]
          exact hsec
      change IsPlanarCap
        (Q'.filter fun p ↦
          planarSecant (planarReflectY p_min) (planarReflectY p_max) (p 0) ≤ p 1).card
        (Q'.filter fun p ↦
          planarSecant (planarReflectY p_min) (planarReflectY p_max) (p 0) ≤ p 1) at hcap'
      rw [hfilter_eq, Finset.card_map] at hcap'
      exact isPlanarCup_iff_isPlanarCap_planarReflectY.mpr hcap'
    have h2_C₁ : 2 ≤ C₁.card := by
      have hsub : ({p_min, p_max} : Finset _) ⊆ C₁ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      simpa [Finset.card_pair hne_minmax] using Finset.card_le_card hsub
    have h2_C₂ : 2 ≤ C₂.card := by
      have hsub : ({p_min, p_max} : Finset _) ⊆ C₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      simpa [Finset.card_pair hne_minmax] using Finset.card_le_card hsub
    have hsum_card : C₁.card + C₂.card = Q.card + 2 := by
      have hiu := Finset.card_union_add_card_inter C₁ C₂
      rw [hunion, hinter, Finset.card_pair hne_minmax] at hiu
      omega
    exact ⟨C₁.card, C₂.card, C₁, C₂, p_min, p_max, h2_C₁, h2_C₂, hsum_card, hC₁_cap, hC₂_cup,
      hunion, hinter, hp_minQ, hp_maxQ, hminmax, hbounds⟩
  · rintro ⟨a, b, C₁, C₂, p_min, p_max, -, -, -, hC₁, hC₂, hunion, hinter,
      -, -, hminmax, hbounds⟩
    have hmin_inter : p_min ∈ C₁ ∩ C₂ := by simp [hinter]
    have hmax_inter : p_max ∈ C₁ ∩ C₂ := by simp [hinter]
    have hglued := isInConvexPositionSet_union_of_cap_cup hC₁ hC₂
      (Finset.mem_inter.mp hmin_inter).1 (Finset.mem_inter.mp hmax_inter).1
      (Finset.mem_inter.mp hmin_inter).2 (Finset.mem_inter.mp hmax_inter).2
      hminmax
      (fun p hp ↦ hbounds p (hunion ▸ Finset.mem_union_left C₂ hp))
      (fun p hp ↦ hbounds p (hunion ▸ Finset.mem_union_right C₁ hp))
    rw [hunion] at hglued
    exact hglued.2.2

/-- **Upper-Lower Hull Decomposition Theorem** (specialized to `3 ≤ Q.card`):
for any finite planar set `Q` with injective first coordinate and `3 ≤ Q.card`, `Q` is in convex
position if and only if `Q = C₁ ∪ C₂` for a planar `a`-cap `C₁` and a planar `b`-cup `C₂`
(`2 ≤ a`, `2 ≤ b`, `a + b = Q.card + 2`) sharing the leftmost and rightmost points `p_min, p_max`
of `Q` (with `C₁ ∩ C₂ = {p_min, p_max}`). -/
theorem isInConvexPositionSet_iff_exists_cap_cup
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hinj : Set.InjOn (fun p ↦ p 0) (Q : Set (EuclideanSpace ℝ (Fin 2))))
    (hcard : 3 ≤ Q.card) :
    IsInConvexPositionSet Q ↔
      ∃ (a b : ℕ) (C₁ C₂ : Finset (EuclideanSpace ℝ (Fin 2)))
        (p_min p_max : EuclideanSpace ℝ (Fin 2)),
        2 ≤ a ∧ 2 ≤ b ∧ a + b = Q.card + 2 ∧
        IsPlanarCap a C₁ ∧ IsPlanarCup b C₂ ∧
        C₁ ∪ C₂ = Q ∧ C₁ ∩ C₂ = {p_min, p_max} ∧
        p_min ∈ Q ∧ p_max ∈ Q ∧ p_min 0 < p_max 0 ∧
        ∀ p ∈ Q, p_min 0 ≤ p 0 ∧ p 0 ≤ p_max 0 :=
  isInConvexPositionSet_iff_exists_cap_cup_of_two_le hinj (by omega)

end HullDecomposition

section HullBenchmarks

private lemma toLp2_ne_of_ne_zero {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂) :
    (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![x₂, y₂] :=
  fun heq ↦ h (congr_fun (congr_arg WithLp.ofLp heq) 0)

/-- Concrete `6`-element planar convex polygon
`{(-1, 1), (0, 3), (2, 4), (4, 2), (3, -1), (1, -2)}`. -/
noncomputable def planarHexagonExample : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![0, 3], WithLp.toLp 2 ![2, 4],
    WithLp.toLp 2 ![4, 2], WithLp.toLp 2 ![3, -1], WithLp.toLp 2 ![1, -2]}

/-- `EuclideanSpace.planarHexagonExample` has cardinality `6` and is in convex position. -/
theorem isInConvexPositionSet_planarHexagonExample :
    planarHexagonExample.card = 6 ∧ IsInConvexPositionSet planarHexagonExample := by
  classical
  let C₁ : Finset (EuclideanSpace ℝ (Fin 2)) :=
    {WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![0, 3], WithLp.toLp 2 ![2, 4], WithLp.toLp 2 ![4, 2]}
  let C₂ : Finset (EuclideanSpace ℝ (Fin 2)) :=
    {WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![1, -2], WithLp.toLp 2 ![3, -1], WithLp.toLp 2 ![4, 2]}
  have hC₁ : IsPlanarCap 4 C₁ := by
    have hc : C₁.card = 4 := by
      dsimp [C₁]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact Finset.notMem_singleton.mpr (toLp2_ne_of_ne_zero (by norm_num))
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> exact toLp2_ne_of_ne_zero (by norm_num) h
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h) <;> exact toLp2_ne_of_ne_zero (by norm_num) h
    rw [isPlanarCap_iff_planarSlope]
    refine ⟨hc, ?_, ?_⟩
    · intro p hp q hq hpq0
      dsimp only at hpq0
      simp only [C₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; norm_num at hpq0)
    · intro p hp q hq r hr hpq hqr
      simp only [C₁, Finset.mem_insert, Finset.mem_singleton] at hp hq hr
      change (p.ofLp 0 < q.ofLp 0) at hpq
      change (q.ofLp 0 < r.ofLp 0) at hqr
      rcases hp with rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl <;>
        rcases hr with rfl | rfl | rfl | rfl
      all_goals
        simp only [Matrix.cons_val_zero] at hpq hqr
        first
        | (exfalso; linarith)
        | norm_num [planarSlope_def]
  have hC₂ : IsPlanarCup 4 C₂ := by
    have hc : C₂.card = 4 := by
      dsimp [C₂]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact Finset.notMem_singleton.mpr (toLp2_ne_of_ne_zero (by norm_num))
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> exact toLp2_ne_of_ne_zero (by norm_num) h
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h) <;> exact toLp2_ne_of_ne_zero (by norm_num) h
    rw [isPlanarCup_iff_planarSlope]
    refine ⟨hc, ?_, ?_⟩
    · intro p hp q hq hpq0
      dsimp only at hpq0
      simp only [C₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; norm_num at hpq0)
    · intro p hp q hq r hr hpq hqr
      simp only [C₂, Finset.mem_insert, Finset.mem_singleton] at hp hq hr
      change (p.ofLp 0 < q.ofLp 0) at hpq
      change (q.ofLp 0 < r.ofLp 0) at hqr
      rcases hp with rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl <;>
        rcases hr with rfl | rfl | rfl | rfl
      all_goals
        simp only [Matrix.cons_val_zero] at hpq hqr
        first
        | (exfalso; linarith)
        | norm_num [planarSlope_def]
  have hunion : C₁ ∪ C₂ = planarHexagonExample := by
    ext p
    simp only [C₁, C₂, planarHexagonExample, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hglued := isInConvexPositionSet_union_of_cap_cup hC₁ hC₂
    (by simp [C₁]) (by simp [C₁]) (by simp [C₂]) (by simp [C₂])
    (by norm_num : (WithLp.toLp 2 ![-1, 1] : EuclideanSpace ℝ (Fin 2)) 0 <
      (WithLp.toLp 2 ![4, 2] : EuclideanSpace ℝ (Fin 2)) 0)
    (by
      intro p hp
      simp only [C₁, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num)
    (by
      intro p hp
      simp only [C₂, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num)
  rw [hunion] at hglued
  exact ⟨hglued.2.1, hglued.2.2⟩

/-- Concrete `3`-element collinear set `{(0, 0), (1, 1), (2, 2)}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCollinearThreeExample : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![2, 2]}

/-- `EuclideanSpace.planarCollinearThreeExample` has cardinality `3` and injective first coordinate
but is not in convex position. -/
theorem not_isInConvexPositionSet_planarCollinearThreeExample :
    planarCollinearThreeExample.card = 3 ∧
    Set.InjOn (fun p ↦ p 0)
      (planarCollinearThreeExample : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ IsInConvexPositionSet planarCollinearThreeExample := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · dsimp [planarCollinearThreeExample]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr (toLp2_ne_of_ne_zero (by norm_num))
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> exact toLp2_ne_of_ne_zero (by norm_num) h
  · intro p hp q hq hpq0
    dsimp only at hpq0
    simp only [planarCollinearThreeExample, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl <;>
      first | rfl | (exfalso; norm_num at hpq0)
  · intro hconv
    refine (isInConvexPositionSet_iff_notMem_convexHull_erase planarCollinearThreeExample).mp hconv
      (WithLp.toLp 2 ![1, 1]) (by simp [planarCollinearThreeExample]) ?_
    have hseg : (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) ∈
        segment ℝ (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![2, 2]) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i
      fin_cases i <;> norm_num
    rw [← convexHull_pair] at hseg
    refine convexHull_mono ?_ hseg
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨toLp2_ne_of_ne_zero (by norm_num), by simp [planarCollinearThreeExample]⟩)
    · rw [Set.mem_singleton_iff.mp hz']
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨toLp2_ne_of_ne_zero (by norm_num), by simp [planarCollinearThreeExample]⟩)

end HullBenchmarks

end EuclideanSpace
