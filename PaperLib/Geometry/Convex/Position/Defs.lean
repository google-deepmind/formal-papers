/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.ConvexPosition.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Linarith

/-!
# Planar Convex Position, General Position, and Cap/Cup Foundations

This module develops in Lean with standard axioms planar convex-position characterizations, planar
`x`-distinct general position, horizontal shear perturbation, slopes, secant lines, and planar caps
and cups in `EuclideanSpace ℝ (Fin 2)`, building directly on `EuclideanSpace.IsInConvexPositionSet`
from `PaperLib.Geometry.Convex.ConvexPosition.Basic`:

1. **Convex-position characterizations in `EuclideanSpace ℝ (Fin d)` and `Fin 2`**:
   equivalence with extreme points of the convex hull
   `EuclideanSpace.isInConvexPositionSet_iff_extremePoints`, affine-independence sufficiency
   `EuclideanSpace.isInConvexPositionSet_of_affineIndependent`, pair convex position
   `EuclideanSpace.isInConvexPositionSet_pair`, and equivalence with general position for planar
   sets of cardinality at most `3`.
2. **Planar `x`-distinct general position and horizontal shear perturbation**:
   `EuclideanSpace.IsPlanarGeneralPosition`, `EuclideanSpace.planarShearLinearEquiv`, and existence
   of a horizontal shear `EuclideanSpace.exists_linearEquiv_isPlanarGeneralPosition` turning any
   planar general-position set into a planar `x`-distinct general-position set while preserving
   cardinality and convex position on all subsets.
3. **Planar slopes, secant lines, and orientation determinants**:
   `EuclideanSpace.planarSlope`, `EuclideanSpace.planarSecant`, symmetry, the exact planar
   orientation-determinant identity `EuclideanSpace.orientationDet_eq_planarSlope`, and the
   non-collinearity criterion `EuclideanSpace.affineIndependent_three_iff_planarSlope_ne`.
4. **Planar caps, cups, and reflection duality**:
   `EuclideanSpace.IsPlanarCap`, `EuclideanSpace.IsPlanarCup`, `EuclideanSpace.HasPlanarNGon`,
   `EuclideanSpace.HasPlanarCap`, `EuclideanSpace.HasPlanarCup`, vertical reflection duality
   `EuclideanSpace.planarReflectY`, subset heredity, and injectivity of the first coordinate.

## Main declarations

* `EuclideanSpace.isInConvexPositionSet_iff_extremePoints`,
  `EuclideanSpace.isInConvexPositionSet_of_affineIndependent`,
  `EuclideanSpace.isInConvexPositionSet_pair`,
  `EuclideanSpace.IsInConvexPositionSet.isInGeneralPositionSet`,
  `EuclideanSpace.IsInGeneralPositionSet.isInConvexPositionSet_of_card_le_three`
* `EuclideanSpace.IsPlanarGeneralPosition`, `EuclideanSpace.planarShearLinearEquiv`,
  `EuclideanSpace.exists_linearEquiv_isPlanarGeneralPosition`
* `EuclideanSpace.planarSlope`, `EuclideanSpace.planarSlope_comm`, `EuclideanSpace.planarSecant`,
  `EuclideanSpace.orientationDet_eq_planarSlope`,
  `EuclideanSpace.affineIndependent_three_iff_planarSlope_ne`
* `EuclideanSpace.IsPlanarCap`, `EuclideanSpace.IsPlanarCup`, `EuclideanSpace.HasPlanarNGon`,
  `EuclideanSpace.HasPlanarCap`, `EuclideanSpace.HasPlanarCup`, `EuclideanSpace.planarReflectY`,
  `EuclideanSpace.isPlanarCup_iff_isPlanarCap_planarReflectY`,
  `EuclideanSpace.IsPlanarCap.injOn_coord_zero`, `EuclideanSpace.IsPlanarCup.injOn_coord_zero`

## References

* Jineon Baek, *On the Erd\H{o}s-Tuza-Valtr Conjecture*, arXiv:2206.04260 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace EuclideanSpace

open Finset PaperLib.EuclideanSpace

section ConvexPosition

variable {d : ℕ}

/-- Characterization of convex position via extreme points of the convex hull: `Q` is in convex
position if and only if `(convexHull ℝ Q).extremePoints ℝ = Q`. -/
@[grind =]
theorem isInConvexPositionSet_iff_extremePoints
    {Q : Finset (EuclideanSpace ℝ (Fin d))} :
    IsInConvexPositionSet Q ↔
      (convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ =
        (Q : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  constructor
  · intro hQ
    have hQ' := (isInConvexPositionSet_iff_notMem_convexHull_erase Q).mp hQ
    refine Set.Subset.antisymm extremePoints_convexHull_subset fun q hq ↦ ?_
    have hq_mem : (q : EuclideanSpace ℝ (Fin d)) ∈ Q := hq
    rw [mem_extremePoints_iff_forall_segment]
    refine ⟨subset_convexHull ℝ _ hq, fun x hx y hy hseg ↦ ?_⟩
    rcases Finset.mem_convexHull'.mp hx with ⟨u, hu0, husum, rfl⟩
    rcases Finset.mem_convexHull'.mp hy with ⟨v, hv0, hvsum, rfl⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_smul, one_smul, zero_add] at hcomb
      exact Or.inr hcomb
    by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      simp only [zero_smul, one_smul, add_zero] at hcomb
      exact Or.inl hcomb
    have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ a * u z + b * v z
    have hw0 : ∀ z ∈ Q, 0 ≤ w z := fun z hz ↦
      add_nonneg (mul_nonneg ha (hu0 z hz)) (mul_nonneg hb (hv0 z hz))
    have hwsum : ∑ z ∈ Q, w z = 1 := by
      calc ∑ z ∈ Q, (a * u z + b * v z)
          = a * (∑ z ∈ Q, u z) + b * (∑ z ∈ Q, v z) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 1 := by rw [husum, hvsum, mul_one, mul_one, hab]
    have hwq : ∑ z ∈ Q, w z • z = q := by
      calc ∑ z ∈ Q, (a * u z + b * v z) • z
          = a • (∑ z ∈ Q, u z • z) + b • (∑ z ∈ Q, v z • z) := by
            simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
        _ = q := hcomb
    have hw_erase_sum : ∑ z ∈ Q.erase q, w z = 1 - w q := by
      have hsplit := Finset.add_sum_erase Q w hq_mem
      linarith
    have hw_q_eq : w q = 1 := by
      by_contra hw_ne
      have hw_lt : w q < 1 := by
        have hnonneg : 0 ≤ ∑ z ∈ Q.erase q, w z :=
          Finset.sum_nonneg fun z hz ↦ hw0 z (Finset.mem_of_mem_erase hz)
        exact lt_of_le_of_ne (by linarith) hw_ne
      have hden : 0 < 1 - w q := sub_pos.mpr hw_lt
      refine hQ' q hq_mem (Finset.mem_convexHull'.mpr ⟨fun z ↦ w z / (1 - w q), ?_, ?_, ?_⟩)
      · intro z hz
        exact div_nonneg (hw0 z (Finset.mem_of_mem_erase hz)) hden.le
      · rw [← Finset.sum_div, hw_erase_sum, div_self hden.ne']
      · have hvec_split := Finset.add_sum_erase Q (fun z ↦ w z • z) hq_mem
        have hvec_erase : ∑ z ∈ Q.erase q, w z • z = (1 - w q) • q := by
          rw [hwq] at hvec_split
          calc ∑ z ∈ Q.erase q, w z • z = q - w q • q := eq_sub_of_add_eq' hvec_split
            _ = (1 - w q) • q := by rw [sub_smul, one_smul]
        calc ∑ z ∈ Q.erase q, (w z / (1 - w q)) • z
            = (1 - w q)⁻¹ • ∑ z ∈ Q.erase q, w z • z := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [div_eq_inv_mul, mul_smul]
          _ = q := by rw [hvec_erase, inv_smul_smul₀ hden.ne']
    have huq_le : u q ≤ 1 := by
      have hsplit := Finset.add_sum_erase Q u hq_mem
      have hnonneg : 0 ≤ ∑ z ∈ Q.erase q, u z :=
        Finset.sum_nonneg fun z hz ↦ hu0 z (Finset.mem_of_mem_erase hz)
      linarith
    have hvq_le : v q ≤ 1 := by
      have hsplit := Finset.add_sum_erase Q v hq_mem
      have hnonneg : 0 ≤ ∑ z ∈ Q.erase q, v z :=
        Finset.sum_nonneg fun z hz ↦ hv0 z (Finset.mem_of_mem_erase hz)
      linarith
    have huq1 : u q = 1 := by
      dsimp [w] at hw_q_eq
      nlinarith [hu0 q hq_mem, hv0 q hq_mem]
    have hu_erase : ∀ z ∈ Q.erase q, u z = 0 := by
      have hsplit := Finset.add_sum_erase Q u hq_mem
      have hsum0 : ∑ z ∈ Q.erase q, u z = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
        hu0 z (Finset.mem_of_mem_erase hz)).mp hsum0
    left
    rw [← Finset.add_sum_erase Q (fun z ↦ u z • z) hq_mem, huq1, one_smul,
      Finset.sum_eq_zero (fun z hz ↦ by simp [hu_erase z hz]), add_zero]
  · intro hext
    have hcvx := convex_convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin d)))
    have hci := hcvx.convexIndependent_extremePoints
    rw [hext] at hci
    rw [isInConvexPositionSet_def]
    exact hci

/-- Every affinely independent finite point set in `EuclideanSpace ℝ (Fin d)` is in convex
position. -/
theorem isInConvexPositionSet_of_affineIndependent
    {Q : Finset (EuclideanSpace ℝ (Fin d))}
    (haf : AffineIndependent ℝ ((↑) : Q → EuclideanSpace ℝ (Fin d))) :
    IsInConvexPositionSet Q := by
  classical
  rw [isInConvexPositionSet_iff_notMem_convexHull_erase]
  intro q hq hmem
  rcases Finset.mem_convexHull'.mp hmem with ⟨w, -, hwsum, hwvec⟩
  rw [affineIndependent_iff_of_fintype] at haf
  let c : Q → ℝ := fun x ↦ if x.val = q then -1 else w x.val
  have hcsum : ∑ x : Q, c x = 0 := by
    have hmem' : (⟨q, hq⟩ : Q) ∈ (Finset.univ : Finset Q) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hmem']
    have herase : ∑ x ∈ (Finset.univ : Finset Q).erase ⟨q, hq⟩, c x = ∑ z ∈ Q.erase q, w z := by
      refine Finset.sum_bij (fun x _ ↦ x.val) ?_ ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hx).1
            (Subtype.ext heq), x.property⟩
      · intro x₁ _ x₂ _ h12; exact Subtype.ext h12
      · intro z hz
        exact ⟨⟨z, Finset.mem_of_mem_erase hz⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hz).1 (congr_arg Subtype.val h),
            Finset.mem_univ _⟩, rfl⟩
      · intro x hx
        have hne : x.val ≠ q := fun heq ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext heq)
        simp [c, hne]
    rw [herase, hwsum]
    simp [c]
  have hcvec : Finset.univ.weightedVSub ((↑) : Q → EuclideanSpace ℝ (Fin d)) c = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hcsum 0,
      Finset.weightedVSubOfPoint_apply]
    have hmem' : (⟨q, hq⟩ : Q) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hmem']
    have herase : ∑ x ∈ Finset.univ.erase (⟨q, hq⟩ : Q), c x • (x.val -ᵥ 0) =
        ∑ z ∈ Q.erase q, w z • z := by
      refine Finset.sum_bij (fun x _ ↦ x.val) ?_ ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hx).1
            (Subtype.ext heq), x.property⟩
      · intro x₁ _ x₂ _ h12; exact Subtype.ext h12
      · intro z hz
        exact ⟨⟨z, Finset.mem_of_mem_erase hz⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hz).1 (congr_arg Subtype.val h),
            Finset.mem_univ _⟩, rfl⟩
      · intro x hx
        have hne : x.val ≠ q := fun heq ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext heq)
        simp [c, hne]
    rw [herase, hwvec]
    simp [c]
  have h0 := haf c hcsum hcvec ⟨q, hq⟩
  norm_num [c] at h0

/-- Every pair `{p, q}` in `EuclideanSpace ℝ (Fin d)` is in convex position. -/
theorem isInConvexPositionSet_pair (p q : EuclideanSpace ℝ (Fin d)) :
    IsInConvexPositionSet ({p, q} : Finset (EuclideanSpace ℝ (Fin d))) := by
  classical
  by_cases hpq : p = q
  · subst hpq
    exact isInConvexPositionSet_of_card_le_one (by simp)
  · rw [isInConvexPositionSet_iff_notMem_convexHull_erase]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxq
    · have herase : ({x, q} : Finset (EuclideanSpace ℝ (Fin d))).erase x = {q} := by
        rw [Finset.erase_insert (Finset.notMem_singleton.mpr hpq)]
      rw [herase, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
      exact hpq
    · rw [Finset.mem_singleton.mp hxq]
      have hcomm : ({p, q} : Finset (EuclideanSpace ℝ (Fin d))) = {q, p} := Finset.pair_comm p q
      rw [hcomm, Finset.erase_insert (Finset.notMem_singleton.mpr (Ne.symm hpq)),
        Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
      exact Ne.symm hpq

/-- Every convex-position finite point set in the plane `EuclideanSpace ℝ (Fin 2)` is in general
position (no three distinct points are collinear). -/
theorem IsInConvexPositionSet.isInGeneralPositionSet
    {Q : Finset (EuclideanSpace ℝ (Fin 2))} (hQ : IsInConvexPositionSet Q) :
    IsInGeneralPositionSet Q := by
  classical
  have hQ' := (isInConvexPositionSet_iff_notMem_convexHull_erase Q).mp hQ
  rw [isInGeneralPositionSet_iff]
  intro s hsQ hscard
  by_contra hdep
  rw [affineIndependent_iff_of_fintype] at hdep
  push Not at hdep
  rcases hdep with ⟨w, hwsum, hwvec, i₀, hwi₀⟩
  let Spos : Finset s := Finset.univ.filter fun x : s ↦ 0 < w x
  let Sneg : Finset s := Finset.univ.filter fun x : s ↦ w x < 0
  have hdisj : Disjoint Spos Sneg :=
    Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ lt_asymm h1 h2
  have hcard_le : Spos.card + Sneg.card ≤ 3 := by
    calc Spos.card + Sneg.card = (Spos ∪ Sneg).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset s).card := Finset.card_le_card (Finset.subset_univ _)
      _ = s.card := Fintype.card_coe s
      _ ≤ 3 := hscard
  have hpos_ne : Spos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall_le : ∀ x : s, w x ≤ 0 := fun x ↦ by
      by_contra hlt
      exact Finset.notMem_empty x
        (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, not_le.mp hlt⟩)
    have hall_zero : ∀ x ∈ (Finset.univ : Finset s), -w x = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ neg_nonneg.mpr (hall_le x)).mp ?_
      rw [Finset.sum_neg_distrib, neg_eq_zero]
      exact hwsum
    exact hwi₀ (neg_eq_zero.mp (hall_zero i₀ (Finset.mem_univ i₀)))
  have hneg_ne : Sneg.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall_ge : ∀ x : s, 0 ≤ w x := fun x ↦ by
      by_contra hlt
      exact Finset.notMem_empty x
        (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, not_le.mp hlt⟩)
    have hall_zero : ∀ x ∈ (Finset.univ : Finset s), w x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hall_ge x).mp hwsum
    exact hwi₀ (hall_zero i₀ (Finset.mem_univ i₀))
  have hpos_card : 1 ≤ Spos.card := Finset.card_pos.mpr hpos_ne
  have hneg_card : 1 ≤ Sneg.card := Finset.card_pos.mpr hneg_ne
  have hex_unique_neg : ∃ (c : s → ℝ) (q : s), ∑ x : s, c x = 0 ∧
      Finset.univ.weightedVSub ((↑) : s → EuclideanSpace ℝ (Fin 2)) c = 0 ∧
      c q < 0 ∧ ∀ x : s, x ≠ q → 0 ≤ c x := by
    by_cases h1 : Sneg.card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨q, hSneg_eq⟩
      have hq_mem : q ∈ Sneg := by simp [hSneg_eq]
      refine ⟨w, q, hwsum, hwvec, (Finset.mem_filter.mp hq_mem).2, fun x hxq ↦ ?_⟩
      by_contra hlt
      have hx_mem : x ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ x, not_le.mp hlt⟩
      rw [hSneg_eq, Finset.mem_singleton] at hx_mem
      exact hxq hx_mem
    · have h1pos : Spos.card = 1 := by omega
      rcases Finset.card_eq_one.mp h1pos with ⟨q, hSpos_eq⟩
      have hq_mem : q ∈ Spos := by simp [hSpos_eq]
      refine ⟨fun x ↦ -w x, q, ?_, ?_, neg_lt_zero.mpr (Finset.mem_filter.mp hq_mem).2,
        fun x hxq ↦ ?_⟩
      · rw [Finset.sum_neg_distrib, neg_eq_zero]
        exact hwsum
      · change Finset.univ.weightedVSub ((↑) : s → EuclideanSpace ℝ (Fin 2)) (-w) = 0
        rw [map_neg, hwvec, neg_zero]
      · by_contra hlt
        have hx_pos : 0 < w x := by linarith
        have hx_mem : x ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_pos⟩
        rw [hSpos_eq, Finset.mem_singleton] at hx_mem
        exact hxq hx_mem
  rcases hex_unique_neg with ⟨c, q, hcsum, hcvec, hcq_neg, hc_nonneg⟩
  have hden : 0 < -c q := neg_pos.mpr hcq_neg
  have hqQ : q.val ∈ Q := hsQ q.property
  refine hQ' q.val hqQ ?_
  have hsub : (s.erase q.val : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (Q.erase q.val : Set (EuclideanSpace ℝ (Fin 2))) :=
    Finset.coe_subset.mpr (Finset.erase_subset_erase q.val hsQ)
  refine convexHull_mono hsub (Finset.mem_convexHull'.mpr
    ⟨fun z ↦ if hz : z ∈ s then c ⟨z, hz⟩ / (-c q) else 0, ?_, ?_, ?_⟩)
  · intro z hz
    have hzs : z ∈ s := Finset.mem_of_mem_erase hz
    have hzq : (⟨z, hzs⟩ : s) ≠ q :=
      fun heq ↦ (Finset.mem_erase.mp hz).1 (congr_arg Subtype.val heq)
    dsimp only
    rw [dite_eq_left hzs]
    exact div_nonneg (hc_nonneg ⟨z, hzs⟩ hzq) hden.le
  · have hsum_erase : ∑ z ∈ s.erase q.val,
        (if hz : z ∈ s then c ⟨z, hz⟩ / (-c q) else 0) =
        (∑ x ∈ Finset.univ.erase q, c x) / (-c q) := by
      rw [Finset.sum_div]
      refine Finset.sum_bij (fun z hz ↦ ⟨z, Finset.mem_of_mem_erase hz⟩) ?_ ?_ ?_ ?_
      · intro z hz
        exact Finset.mem_erase.mpr
          ⟨fun heq ↦ (Finset.mem_erase.mp hz).1 (congr_arg Subtype.val heq), Finset.mem_univ _⟩
      · intro z₁ _ z₂ _ h12; exact congr_arg Subtype.val h12
      · intro x hx
        exact ⟨x.val, Finset.mem_erase.mpr
          ⟨fun heq ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext heq), x.property⟩, rfl⟩
      · intro z hz
        simp [Finset.mem_of_mem_erase hz]
    have hcsplit := Finset.add_sum_erase (Finset.univ : Finset s) c (Finset.mem_univ q)
    have hnum : ∑ x ∈ Finset.univ.erase q, c x = -c q := by linarith
    rw [hsum_erase, hnum, div_self hden.ne']
  · rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hcsum 0,
      Finset.weightedVSubOfPoint_apply] at hcvec
    have hvsplit := Finset.add_sum_erase (Finset.univ : Finset s)
      (fun x : s ↦ c x • (x.val -ᵥ (0 : EuclideanSpace ℝ (Fin 2)))) (Finset.mem_univ q)
    rw [hcvec] at hvsplit
    simp only [vsub_eq_sub, sub_zero] at hvsplit
    have hverase_vec : ∑ z ∈ s.erase q.val,
        (if hz : z ∈ s then c ⟨z, hz⟩ / (-c q) else 0) • z =
        (-c q)⁻¹ • ∑ x ∈ Finset.univ.erase q, c x • x.val := by
      rw [Finset.smul_sum]
      refine Finset.sum_bij (fun z hz ↦ ⟨z, Finset.mem_of_mem_erase hz⟩) ?_ ?_ ?_ ?_
      · intro z hz
        exact Finset.mem_erase.mpr
          ⟨fun heq ↦ (Finset.mem_erase.mp hz).1 (congr_arg Subtype.val heq), Finset.mem_univ _⟩
      · intro z₁ _ z₂ _ h12; exact congr_arg Subtype.val h12
      · intro x hx
        exact ⟨x.val, Finset.mem_erase.mpr
          ⟨fun heq ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext heq), x.property⟩, rfl⟩
      · intro z hz
        have hzs : z ∈ s := Finset.mem_of_mem_erase hz
        simp [hzs, div_eq_inv_mul, mul_smul]
    have hsum_eq : ∑ x ∈ Finset.univ.erase q, c x • x.val = (-c q) • q.val := by
      calc ∑ x ∈ Finset.univ.erase q, c x • x.val
          = -(c q • q.val) := eq_neg_of_add_eq_zero_right hvsplit
        _ = (-c q) • q.val := (neg_smul (c q) q.val).symm
    rw [hverase_vec, hsum_eq, inv_smul_smul₀ hden.ne']

/-- Every planar general-position finite point set of cardinality at most `3` is in convex
position. -/
theorem IsInGeneralPositionSet.isInConvexPositionSet_of_card_le_three
    {Q : Finset (EuclideanSpace ℝ (Fin 2))} (hQ : IsInGeneralPositionSet Q)
    (hcard : Q.card ≤ 3) :
    IsInConvexPositionSet Q :=
  isInConvexPositionSet_of_affineIndependent
    (isInGeneralPositionSet_iff.mp hQ Q (Finset.Subset.refl Q) hcard)

end ConvexPosition


section PlanarGeneralPositionAndSlopes

/-- A finite planar point set `P : Finset (EuclideanSpace ℝ (Fin 2))` is in planar `x`-distinct
general position if it is in general position (no three points collinear) and its first-coordinate
projection `p ↦ p 0` is injective on `P`. -/
def IsPlanarGeneralPosition (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsInGeneralPositionSet P ∧ Set.InjOn (fun p ↦ p 0) (P : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `EuclideanSpace.IsPlanarGeneralPosition`. -/
lemma isPlanarGeneralPosition_def (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarGeneralPosition P =
      (IsInGeneralPositionSet P ∧ Set.InjOn (fun p ↦ p 0) (P : Set (EuclideanSpace ℝ (Fin 2)))) :=
  rfl

/-- Characterization of `EuclideanSpace.IsPlanarGeneralPosition`. -/
@[simp, grind =]
theorem isPlanarGeneralPosition_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsPlanarGeneralPosition P ↔
      IsInGeneralPositionSet P ∧
        ∀ ⦃p⦄, p ∈ P → ∀ ⦃q⦄, q ∈ P → p 0 = q 0 → p = q :=
  Iff.rfl

/-- Subset heredity of `EuclideanSpace.IsPlanarGeneralPosition`. -/
theorem IsPlanarGeneralPosition.subset {P₁ P₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : P₁ ⊆ P₂) (hP₂ : IsPlanarGeneralPosition P₂) :
    IsPlanarGeneralPosition P₁ :=
  ⟨hP₂.1.subset hsub, hP₂.2.mono (Finset.coe_subset.mpr hsub)⟩

/-- The horizontal linear shear `(p 0, p 1) ↦ (p 0 + t * p 1, p 1)` on `EuclideanSpace ℝ (Fin 2)`
as a linear equivalence with inverse parameter `-t`. -/
noncomputable def planarShearLinearEquiv (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p 0 + t * p 1, p 1]
  map_add' p q := by
    ext i
    fin_cases i <;> simp ; ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp ; ring
  invFun p := WithLp.toLp 2 ![p 0 - t * p 1, p 1]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp

/-- Zeroth coordinate of `EuclideanSpace.planarShearLinearEquiv t p`. -/
@[simp, grind =]
lemma planarShearLinearEquiv_apply_zero (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarShearLinearEquiv t p 0 = p 0 + t * p 1 :=
  rfl

/-- First coordinate of `EuclideanSpace.planarShearLinearEquiv t p`. -/
@[simp, grind =]
lemma planarShearLinearEquiv_apply_one (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarShearLinearEquiv t p 1 = p 1 :=
  rfl

/-- Every finite general-position set `P` in `EuclideanSpace ℝ (Fin 2)` admits a linear equivalence
`L` (given by a horizontal shear) such that `P.map L.toEquiv.toEmbedding` is in planar `x`-distinct
general position and `L` preserves cardinality and convex position on all subsets. -/
theorem exists_linearEquiv_isPlanarGeneralPosition
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPositionSet P) :
    ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      IsPlanarGeneralPosition (P.map L.toEquiv.toEmbedding) ∧
      (P.map L.toEquiv.toEmbedding).card = P.card ∧
      ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)),
        IsInConvexPositionSet (Q.map L.toEquiv.toEmbedding) ↔ IsInConvexPositionSet Q := by
  classical
  let bad : Finset ℝ := (P ×ˢ P).image fun pq ↦ (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  let L := planarShearLinearEquiv t
  refine ⟨L, ⟨?_, ?_⟩, Finset.card_map _, fun Q ↦ ?_⟩
  · exact (isInGeneralPositionSet_map_affineEquiv_iff L.toAffineEquiv P).mpr hP
  · intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨q, hq, rfl⟩
    change (L p) 0 = (L q) 0 at hxy
    simp only [L, planarShearLinearEquiv_apply_zero] at hxy
    change L p = L q
    congr 1
    by_cases hpq1 : p 1 = q 1
    · have hpq0 : p 0 = q 0 := by
        have hmul : t * p 1 = t * q 1 := congr_arg (t * ·) hpq1
        linarith
      ext i
      fin_cases i
      · exact hpq0
      · exact hpq1
    · exfalso
      have hden : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hpq1
      have ht_eq : t = (q 0 - p 0) / (p 1 - q 1) := by
        rw [eq_div_iff hden]
        linarith
      exact ht (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ht_eq.symm⟩)
  · exact isInConvexPositionSet_map_affineEquiv_iff L.toAffineEquiv Q

/-- The planar slope `(q 1 - p 1) / (q 0 - p 0)` between two points `p, q` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarSlope (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (q 1 - p 1) / (q 0 - p 0)

/-- Definitional unfolding of `EuclideanSpace.planarSlope`. -/
lemma planarSlope_def (p q : EuclideanSpace ℝ (Fin 2)) :
    planarSlope p q = (q 1 - p 1) / (q 0 - p 0) :=
  rfl

/-- Symmetry of `EuclideanSpace.planarSlope`. -/
theorem planarSlope_comm (p q : EuclideanSpace ℝ (Fin 2)) :
    planarSlope p q = planarSlope q p := by
  rw [planarSlope_def, planarSlope_def, ← neg_sub (p 1) (q 1), ← neg_sub (p 0) (q 0),
    neg_div_neg_eq]

/-- The secant affine function `t ↦ p 1 + planarSlope p q * (t - p 0)` through `p` and `q` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarSecant (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  p 1 + planarSlope p q * (t - p 0)

/-- Definitional unfolding of `EuclideanSpace.planarSecant`. -/
lemma planarSecant_def (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarSecant p q t = p 1 + planarSlope p q * (t - p 0) :=
  rfl

/-- Evaluation of `EuclideanSpace.planarSecant p q` at `p 0`. -/
@[simp, grind =]
lemma planarSecant_left (p q : EuclideanSpace ℝ (Fin 2)) :
    planarSecant p q (p 0) = p 1 := by
  simp [planarSecant_def]

/-- Evaluation of `EuclideanSpace.planarSecant p q` at `q 0` when `p 0 ≠ q 0`. -/
lemma planarSecant_right {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 ≠ q 0) :
    planarSecant p q (q 0) = q 1 := by
  rw [planarSecant_def, planarSlope_def, div_mul_cancel₀ _ (sub_ne_zero.mpr hpq.symm)]
  ring

/-- Planar orientation determinant in terms of consecutive slopes when `p 0 ≠ q 0` and
`q 0 ≠ r 0`. -/
theorem orientationDet_eq_planarSlope {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 ≠ q 0) (hqr : q 0 ≠ r 0) :
    orientationDet ![p, q, r] =
      (q 0 - p 0) * (r 0 - q 0) * (planarSlope q r - planarSlope p q) := by
  have h1 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.symm
  have h2 : r 0 - q 0 ≠ 0 := sub_ne_zero.mpr hqr.symm
  rw [orientationDet_eq_det_sub, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, planarSlope_def]
  have h10 : ((![p, q, r] 1) : EuclideanSpace ℝ (Fin 2)) = q := rfl
  have h20 : ((![p, q, r] 2) : EuclideanSpace ℝ (Fin 2)) = r := rfl
  have h21 : (![q, r] 1 : EuclideanSpace ℝ (Fin 2)) = r := rfl
  rw [h21]
  field_simp [h1, h2]
  ring

/-- For planar points `p, q, r` with `p 0 < q 0` and `q 0 < r 0`, `![p, q, r]` is affinely
independent over `ℝ` if and only if `planarSlope p q ≠ planarSlope q r`. -/
theorem affineIndependent_three_iff_planarSlope_ne {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    AffineIndependent ℝ ![p, q, r] ↔ planarSlope p q ≠ planarSlope q r := by
  rw [← orientationDet_ne_zero_iff_affineIndependent,
    orientationDet_eq_planarSlope hpq.ne hqr.ne]
  have hpos : (q 0 - p 0) * (r 0 - q 0) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hpq.ne') (sub_ne_zero.mpr hqr.ne')
  rw [mul_ne_zero_iff, sub_ne_zero]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨hpos, h.symm⟩⟩

end PlanarGeneralPositionAndSlopes


section PlanarCapsAndCups

/-- A finite planar point set `A` is a planar `a`-cap if `A.card = a` and `A` lies on the graph
`p 1 = f (p 0)` of a globally strictly concave function `f : ℝ → ℝ`. -/
def IsPlanarCap (a : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  A.card = a ∧ ∃ f : ℝ → ℝ, StrictConcaveOn ℝ Set.univ f ∧ ∀ p ∈ A, p 1 = f (p 0)

/-- Definitional unfolding of `EuclideanSpace.IsPlanarCap`. -/
lemma isPlanarCap_def (a : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarCap a A =
      (A.card = a ∧ ∃ f : ℝ → ℝ, StrictConcaveOn ℝ Set.univ f ∧ ∀ p ∈ A, p 1 = f (p 0)) :=
  rfl

/-- A finite planar point set `B` is a planar `b`-cup if `B.card = b` and `B` lies on the graph
`p 1 = f (p 0)` of a globally strictly convex function `f : ℝ → ℝ`. -/
def IsPlanarCup (b : ℕ) (B : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  B.card = b ∧ ∃ f : ℝ → ℝ, StrictConvexOn ℝ Set.univ f ∧ ∀ p ∈ B, p 1 = f (p 0)

/-- Definitional unfolding of `EuclideanSpace.IsPlanarCup`. -/
lemma isPlanarCup_def (b : ℕ) (B : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarCup b B =
      (B.card = b ∧ ∃ f : ℝ → ℝ, StrictConvexOn ℝ Set.univ f ∧ ∀ p ∈ B, p 1 = f (p 0)) :=
  rfl

/-- `P` contains a convex `n`-gon if some `n`-element subset `Q ⊆ P` is in convex position. -/
def HasPlanarNGon (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ Q ⊆ P, Q.card = n ∧ IsInConvexPositionSet Q

/-- Definitional unfolding of `EuclideanSpace.HasPlanarNGon`. -/
lemma hasPlanarNGon_def (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    HasPlanarNGon n P = ∃ Q ⊆ P, Q.card = n ∧ IsInConvexPositionSet Q :=
  rfl

/-- `P` contains a planar `a`-cap if some subset `A ⊆ P` is a planar `a`-cap. -/
def HasPlanarCap (a : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ A ⊆ P, IsPlanarCap a A

/-- Definitional unfolding of `EuclideanSpace.HasPlanarCap`. -/
lemma hasPlanarCap_def (a : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    HasPlanarCap a P = ∃ A ⊆ P, IsPlanarCap a A :=
  rfl

/-- `P` contains a planar `b`-cup if some subset `B ⊆ P` is a planar `b`-cup. -/
def HasPlanarCup (b : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ B ⊆ P, IsPlanarCup b B

/-- Definitional unfolding of `EuclideanSpace.HasPlanarCup`. -/
lemma hasPlanarCup_def (b : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    HasPlanarCup b P = ∃ B ⊆ P, IsPlanarCup b B :=
  rfl

/-- Vertical reflection `(p 0, p 1) ↦ (p 0, -p 1)` on `EuclideanSpace ℝ (Fin 2)` as an involutive
linear equivalence. -/
noncomputable def planarReflectY :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p 0, -p 1]
  map_add' p q := by
    ext i
    fin_cases i <;> simp ; ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp
  invFun p := WithLp.toLp 2 ![p 0, -p 1]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp

/-- Zeroth coordinate of `EuclideanSpace.planarReflectY p`. -/
@[simp, grind =]
lemma planarReflectY_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY p 0 = p 0 :=
  rfl

/-- First coordinate of `EuclideanSpace.planarReflectY p`. -/
@[simp, grind =]
lemma planarReflectY_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY p 1 = -p 1 :=
  rfl

/-- `EuclideanSpace.planarReflectY` is an involution. -/
@[simp, grind =]
lemma planarReflectY_involutive (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY (planarReflectY p) = p := by
  ext i
  fin_cases i <;> simp

/-- Mapping a finset twice by `EuclideanSpace.planarReflectY` returns the original finset. -/
@[simp, grind =]
lemma map_planarReflectY_map_planarReflectY (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (S.map planarReflectY.toEquiv.toEmbedding).map planarReflectY.toEquiv.toEmbedding = S := by
  ext p
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, LinearEquiv.coe_toEquiv]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    simpa using hq
  · intro hp
    exact ⟨planarReflectY p, ⟨p, hp, rfl⟩, planarReflectY_involutive p⟩

/-- `EuclideanSpace.planarReflectY` negates `EuclideanSpace.planarSlope`. -/
@[simp, grind =]
lemma planarSlope_planarReflectY (p q : EuclideanSpace ℝ (Fin 2)) :
    planarSlope (planarReflectY p) (planarReflectY q) = -planarSlope p q := by
  simp only [planarSlope_def, planarReflectY_apply_zero, planarReflectY_apply_one]
  ring

/-- `EuclideanSpace.planarReflectY` negates `EuclideanSpace.planarSecant`. -/
@[simp, grind =]
lemma planarSecant_planarReflectY (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarSecant (planarReflectY p) (planarReflectY q) t = -planarSecant p q t := by
  simp only [planarSecant_def, planarSlope_planarReflectY, planarReflectY_apply_zero,
    planarReflectY_apply_one]
  ring

/-- Vertical reflection duality between planar cups and planar caps. -/
@[grind =]
theorem isPlanarCup_iff_isPlanarCap_planarReflectY {b : ℕ}
    {B : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsPlanarCup b B ↔ IsPlanarCap b (B.map planarReflectY.toEquiv.toEmbedding) := by
  simp only [isPlanarCup_def, isPlanarCap_def, Finset.card_map, Finset.mem_map,
    Equiv.toEmbedding_apply, LinearEquiv.coe_toEquiv]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨f, hf, hgraph⟩
    refine ⟨-f, hf.neg, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    simp [hgraph p hp]
  · rintro ⟨f, hf, hgraph⟩
    refine ⟨-f, hf.neg, fun p hp ↦ ?_⟩
    have h := hgraph (planarReflectY p) ⟨p, hp, rfl⟩
    simp only [planarReflectY_apply_zero, planarReflectY_apply_one] at h
    simp [← h]

/-- Symmetric form of vertical reflection duality: `A` is a planar `a`-cap iff its reflection is a
planar `a`-cup. -/
@[grind =]
theorem isPlanarCap_iff_isPlanarCup_planarReflectY {a : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsPlanarCap a A ↔ IsPlanarCup a (A.map planarReflectY.toEquiv.toEmbedding) := by
  rw [isPlanarCup_iff_isPlanarCap_planarReflectY, map_planarReflectY_map_planarReflectY]

/-- Subset heredity for planar caps. -/
theorem IsPlanarCap.subset {a : ℕ} {A₁ A₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : A₁ ⊆ A₂) (hA₂ : IsPlanarCap a A₂) :
    IsPlanarCap A₁.card A₁ := by
  rcases hA₂ with ⟨-, f, hf, hgraph⟩
  exact ⟨rfl, f, hf, fun p hp ↦ hgraph p (hsub hp)⟩

/-- Subset heredity for planar cups. -/
theorem IsPlanarCup.subset {b : ℕ} {B₁ B₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : B₁ ⊆ B₂) (hB₂ : IsPlanarCup b B₂) :
    IsPlanarCup B₁.card B₁ := by
  rcases hB₂ with ⟨-, f, hf, hgraph⟩
  exact ⟨rfl, f, hf, fun p hp ↦ hgraph p (hsub hp)⟩

/-- Every planar cap has injective first coordinate `p ↦ p 0`. -/
theorem IsPlanarCap.injOn_coord_zero {a : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : IsPlanarCap a A) :
    Set.InjOn (fun p ↦ p 0) (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  rcases hA with ⟨-, f, -, hgraph⟩
  intro p hp q hq hpq0
  dsimp only at hpq0
  ext i
  fin_cases i
  · exact hpq0
  · change p 1 = q 1
    rw [hgraph p hp, hgraph q hq, hpq0]

/-- Every planar cup has injective first coordinate `p ↦ p 0`. -/
theorem IsPlanarCup.injOn_coord_zero {b : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hB : IsPlanarCup b B) :
    Set.InjOn (fun p ↦ p 0) (B : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hcap := (isPlanarCup_iff_isPlanarCap_planarReflectY.mp hB).injOn_coord_zero
  intro p hp q hq hpq0
  have heq := hcap (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨p, hp, rfl⟩))
    (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨q, hq, rfl⟩)) hpq0
  exact planarReflectY.injective heq

end PlanarCapsAndCups

end EuclideanSpace
