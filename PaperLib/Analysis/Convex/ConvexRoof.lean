/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.NonconvexEnvelope
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Extreme

/-!
# Convex Roof Extensions from Extreme Points and Minimizer Characterization

Coordinate-free theory of the convex roof extension `convexEnvelopeOf (K.extremePoints ℝ) s` of
a function `s : E → ℝ` from the extreme points of a convex set `K` to
`K = convexHull ℝ (K.extremePoints ℝ)`: finite convex-combination infimum representation,
extreme-point exactness, maximality among convex extensions, Carathéodory attainment, exact
minimizer characterizations, uniform-gap closure localization, and Euclidean unit-disk witnesses.

## Main declarations

* `Convex.isConvexMinorantOf_sInf_convexComb`, `Convex.convexEnvelopeOf_eq_sInf_convexComb`:
  infimum-over-convex-combinations characterization of `convexEnvelopeOf`.
* `Convex.convexEnvelopeOf_extremePoints_eq_self`,
  `Convex.isGreatest_convexExtension_extremePoints`,
  `Convex.isGreatest_convexExtension_extremePoints_eqOn`: extreme-point exactness and greatest
  convex extension property.
* `Convex.exists_optimal_convexComb_convexEnvelopeOf`,
  `Convex.exists_optimal_convexComb_convexEnvelopeOf_continuousOn`,
  `Convex.exists_optimal_convexComb_convexEnvelopeOf_of_isCompact`,
  `Convex.sInf_le_convexEnvelopeOf`, `Convex.sInf_convexEnvelopeOf_extremePoints_eq`:
  Carathéodory attainment and global infimum preservation.
* `Convex.minimizerSet` (`_def`, `mem_minimizerSet`, `_empty`, `_subset`, `_eq_of_isLeast`),
  `Convex.convexHull_minimizers_subset_minimizers_convexEnvelopeOf`,
  `Convex.convexHull_minimizerSet_subset_minimizerSet_convexEnvelopeOf`,
  `Convex.minimizers_convexEnvelopeOf_eq_convexHull`,
  `Convex.minimizerSet_convexEnvelopeOf_eq_convexHull`,
  `Convex.minimizers_convexEnvelopeOf_eq_convexHull_continuousOn`,
  `Convex.minimizers_convexEnvelopeOf_eq_convexHull_of_isCompact`: minimizer characterizations.
* `Convex.minimizers_convexEnvelopeOf_subset_closure_convexHull`,
  `Convex.minimizers_convexEnvelopeOf_subset_closure_convexHull_of_sInf`,
  `Convex.minimizers_convexEnvelopeOf_eq_convexHull_of_isClosed_convexHull`,
  `Convex.minimizers_convexEnvelopeOf_eq_convexHull_of_isClosed`: positive-gap closure
  localization and closed-minimizer equality without lower semicontinuity.
* `Convex.unitDisk_step_minimizers_extremePoints`,
  `Convex.convexEnvelopeOf_unitDisk_step_eq_zero_iff`,
  `Convex.unitDisk_step_convexEnvelopeOf_minimizers`,
  `Convex.unitDisk_step_closure_boundary_ne_zero`,
  `Convex.unitDisk_zeroGap_closed_minimizers_ne_convexHull`: non-vacuity and sharpness witnesses.

## References

* Christopher Langrenez, Stephan De Bièvre, David R. M. Arvidsson-Shukur, *Convex roofs
  witnessing Kirkwood-Dirac nonpositivity*, arXiv:2407.04558 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Set Filter Topology

namespace Convex

/-! ### 1. Convex-Combination Representation and Extreme-Point Exactness -/

section RepresentationAndExtreme

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma nonempty_convexComb_values {S : Set E} (f : E → ℝ) {x : E}
    (hx : x ∈ convexHull ℝ S) :
    {y : ℝ | ∃ (n : ℕ) (w : Fin (n + 1) → ℝ) (p : Fin (n + 1) → E),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, p i ∈ S) ∧
        ∑ i, w i • p i = x ∧ ∑ i, w i * f (p i) = y}.Nonempty := by
  classical
  rw [convexHull_eq_union_convexHull_finite_subsets] at hx
  obtain ⟨t, hts, hxt⟩ := by simpa only [mem_iUnion, exists_prop] using hx
  obtain ⟨v, hv0, hv1, rfl⟩ := Finset.mem_convexHull'.mp hxt
  have ht_ne : t.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦ by simp [h] at hv1
  let n : ℕ := t.card - 1
  have hcard : t.card = n + 1 := (Nat.succ_pred_eq_of_pos ht_ne.card_pos).symm
  let e : Fin (n + 1) ≃ t :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let w : Fin (n + 1) → ℝ := fun i ↦ v (e i).val
  let p : Fin (n + 1) → E := fun i ↦ (e i).val
  refine ⟨∑ i, w i * f (p i), n, w, p, fun i ↦ hv0 _ (e i).property, ?_,
    fun i ↦ hts (Finset.mem_coe.mpr (e i).property), ?_, rfl⟩
  · rw [Fintype.sum_equiv e w (fun x : t ↦ v x.val) (fun _ ↦ rfl), Finset.sum_coe_sort t v, hv1]
  · rw [Fintype.sum_equiv e (fun i ↦ w i • p i) (fun x : t ↦ v x.val • x.val) (fun _ ↦ rfl),
      Finset.sum_coe_sort t fun y ↦ v y • y]

private lemma bddBelow_convexComb_values {S : Set E} {f : E → ℝ} (hb : BddBelow (f '' S))
    (x : E) :
    BddBelow {y : ℝ | ∃ (n : ℕ) (w : Fin (n + 1) → ℝ) (p : Fin (n + 1) → E),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, p i ∈ S) ∧
        ∑ i, w i • p i = x ∧ ∑ i, w i * f (p i) = y} := by
  obtain ⟨m, hm⟩ := hb
  refine ⟨m, ?_⟩
  rintro y ⟨n, w, p, hw0, hw1, hpS, -, rfl⟩
  calc
    m = (∑ i, w i) * m := by rw [hw1, one_mul]
    _ = ∑ i, w i * m := Finset.sum_mul _ _ _
    _ ≤ ∑ i, w i * f (p i) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hm ⟨p i, hpS i, rfl⟩) (hw0 i)

/-- The pointwise infimum over finite nonempty convex combinations from `S` is a convex minorant
of `f` over `S` whenever `f` is bounded below on `S`. -/
theorem isConvexMinorantOf_sInf_convexComb {S : Set E} {f : E → ℝ} (hb : BddBelow (f '' S)) :
    IsConvexMinorantOf S f (fun x ↦ sInf {y : ℝ | ∃ (n : ℕ) (w : Fin (n + 1) → ℝ)
      (p : Fin (n + 1) → E), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, p i ∈ S) ∧
        ∑ i, w i • p i = x ∧ ∑ i, w i * f (p i) = y}) := by
  let g : E → ℝ := fun x ↦ sInf {y : ℝ | ∃ (n : ℕ) (w : Fin (n + 1) → ℝ)
    (p : Fin (n + 1) → E), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, p i ∈ S) ∧
      ∑ i, w i • p i = x ∧ ∑ i, w i * f (p i) = y}
  refine ⟨⟨convex_convexHull ℝ S, fun x₁ hx₁ x₂ hx₂ a b ha hb_nn hab ↦ ?_⟩, fun z hz ↦ ?_⟩
  · simp only [smul_eq_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y₁, ⟨n₁, w₁, p₁, hw₁0, hw₁1, hp₁S, hx₁eq, hy₁eq⟩, hy₁_lt⟩ :=
      exists_lt_of_csInf_lt (nonempty_convexComb_values f hx₁) (lt_add_of_pos_right (g x₁) hε)
    obtain ⟨y₂, ⟨n₂, w₂, p₂, hw₂0, hw₂1, hp₂S, hx₂eq, hy₂eq⟩, hy₂_lt⟩ :=
      exists_lt_of_csInf_lt (nonempty_convexComb_values f hx₂) (lt_add_of_pos_right (g x₂) hε)
    let e : Fin (n₁ + 1) ⊕ Fin (n₂ + 1) ≃ Fin ((n₁ + n₂ + 1) + 1) :=
      finSumFinEquiv.trans (finCongr (by omega))
    let w : Fin ((n₁ + n₂ + 1) + 1) → ℝ :=
      Sum.elim (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j) ∘ e.symm
    let p : Fin ((n₁ + n₂ + 1) + 1) → E := Sum.elim p₁ p₂ ∘ e.symm
    have hw0 : ∀ k, 0 ≤ w k := fun k ↦ by
      dsimp only [w, Function.comp_apply]
      rcases e.symm k with i | j
      · exact mul_nonneg ha (hw₁0 i)
      · exact mul_nonneg hb_nn (hw₂0 j)
    have hw1 : ∑ k, w k = 1 := by
      rw [Fintype.sum_equiv e.symm w (Sum.elim (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j))
        (fun _ ↦ rfl), Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hab]
    have hpS : ∀ k, p k ∈ S := fun k ↦ by
      dsimp only [p, Function.comp_apply]
      rcases e.symm k with i | j
      · exact hp₁S i
      · exact hp₂S j
    have hxcomb : ∑ k, w k • p k = a • x₁ + b • x₂ := by
      rw [Fintype.sum_equiv e.symm (fun k ↦ w k • p k)
        (fun s ↦ Sum.elim (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j) s • Sum.elim p₁ p₂ s)
        (fun _ ↦ rfl), Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_smul, ← Finset.smul_sum, hx₁eq, hx₂eq]
    have hycomb : ∑ k, w k * f (p k) = a * y₁ + b * y₂ := by
      rw [Fintype.sum_equiv e.symm (fun k ↦ w k * f (p k))
        (fun s ↦ Sum.elim (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j) s * f (Sum.elim p₁ p₂ s))
        (fun _ ↦ rfl), Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum, hy₁eq, hy₂eq]
    have hle := csInf_le (bddBelow_convexComb_values hb (a • x₁ + b • x₂))
      ⟨n₁ + n₂ + 1, w, p, hw0, hw1, hpS, hxcomb, hycomb⟩
    have hbound := add_le_add (mul_le_mul_of_nonneg_left hy₁_lt.le ha)
      (mul_le_mul_of_nonneg_left hy₂_lt.le hb_nn)
    have hlin : a * (g x₁ + ε) + b * (g x₂ + ε) = a * g x₁ + b * g x₂ + ε := by
      linear_combination ε * hab
    exact hle.trans (hbound.trans_eq hlin)
  · exact csInf_le (bddBelow_convexComb_values hb z)
      ⟨0, fun _ ↦ 1, fun _ ↦ z, fun _ ↦ zero_le_one, by simp, fun _ ↦ hz, by simp, by simp⟩

/-- **Convex-combination representation of `convexEnvelopeOf`**: when `f` is bounded below on `S`
and `x ∈ convexHull ℝ S`, `convexEnvelopeOf S f x` equals the infimum of `∑ i, w i * f (p i)` over
all finite nonempty convex combinations of points of `S` representing `x`. -/
theorem convexEnvelopeOf_eq_sInf_convexComb {S : Set E} {f : E → ℝ} (hb : BddBelow (f '' S))
    {x : E} (hx : x ∈ convexHull ℝ S) :
    convexEnvelopeOf S f x = sInf {y : ℝ | ∃ (n : ℕ) (w : Fin (n + 1) → ℝ)
      (p : Fin (n + 1) → E), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, p i ∈ S) ∧
        ∑ i, w i • p i = x ∧ ∑ i, w i * f (p i) = y} := by
  refine le_antisymm ?_ (le_convexEnvelopeOf_of_mem (isConvexMinorantOf_sInf_convexComb hb) hx)
  refine le_csInf (nonempty_convexComb_values f hx) ?_
  rintro y ⟨n, w, p, hw0, hw1, hpS, rfl, rfl⟩
  exact convexEnvelopeOf_le_sum_of_convexComb hb (fun i _ ↦ hw0 i) hw1 (fun i _ ↦ hpS i)

/-- **Extreme-point exactness**: if `K` is convex and `s` is bounded below on `K.extremePoints ℝ`,
then `convexEnvelopeOf (K.extremePoints ℝ) s` agrees with `s` at every extreme point of `K`. -/
theorem convexEnvelopeOf_extremePoints_eq_self {K : Set E} (hK : Convex ℝ K) {s : E → ℝ}
    (hb : BddBelow (s '' K.extremePoints ℝ)) {x : E} (hx : x ∈ K.extremePoints ℝ) :
    convexEnvelopeOf (K.extremePoints ℝ) s x = s x := by
  classical
  refine le_antisymm (convexEnvelopeOf_le_of_mem hb hx) ?_
  rw [convexEnvelopeOf_eq_sInf_convexComb hb (subset_convexHull ℝ _ hx)]
  refine le_csInf (nonempty_convexComb_values s (subset_convexHull ℝ _ hx)) ?_
  rintro y ⟨n, w, p, hw0, hw1, hpext, hcomb, rfl⟩
  let t : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ w i ≠ 0
  have hcm : t.centerMass w p = x := by
    dsimp only [t]
    rw [Finset.centerMass_filter_ne_zero, Finset.centerMass_eq_of_sum_1 Finset.univ p hw1, hcomb]
  have hzK : convexHull ℝ (p '' (t : Set (Fin (n + 1)))) ⊆ K :=
    convexHull_min (by rintro _ ⟨i, _, rfl⟩; exact extremePoints_subset (hpext i)) hK
  have hpi : ∀ i, w i ≠ 0 → p i = x := fun i hwi ↦
    (isExtreme_singleton.mpr hx).mem_of_centerMass_mem (fun j _ ↦ hw0 j) hzK
      (hcm.symm ▸ mem_singleton x) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩)
      ((hw0 i).lt_of_ne' hwi)
  have hsum : ∑ i, w i * s (p i) = ∑ i, w i * s x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · rw [hpi i hwi]
  rw [hsum, ← Finset.sum_mul, hw1, one_mul]

/-- **Greatest convex extension from extreme points**: on
`K = convexHull ℝ (K.extremePoints ℝ)`, `convexEnvelopeOf (K.extremePoints ℝ) s` is convex on `K`,
agrees with `s` on `K.extremePoints ℝ`, and dominates on `K` every convex function `g` on `K`
bounded above by `s` on `K.extremePoints ℝ`. -/
theorem isGreatest_convexExtension_extremePoints {K : Set E}
    (hK : convexHull ℝ (K.extremePoints ℝ) = K) {s : E → ℝ}
    (hb : BddBelow (s '' K.extremePoints ℝ)) :
    ConvexOn ℝ K (convexEnvelopeOf (K.extremePoints ℝ) s) ∧
      Set.EqOn (convexEnvelopeOf (K.extremePoints ℝ) s) s (K.extremePoints ℝ) ∧
      ∀ g : E → ℝ, ConvexOn ℝ K g → (∀ x ∈ K.extremePoints ℝ, g x ≤ s x) →
        ∀ x ∈ K, g x ≤ convexEnvelopeOf (K.extremePoints ℝ) s x := by
  have hconv : ConvexOn ℝ K (convexEnvelopeOf (K.extremePoints ℝ) s) := by
    have h := convexOn_convexEnvelopeOf hb
    rwa [hK] at h
  have hK_conv : Convex ℝ K := by
    rw [← hK]; exact convex_convexHull ℝ _
  refine ⟨hconv, fun _ hx ↦ convexEnvelopeOf_extremePoints_eq_self hK_conv hb hx, ?_⟩
  intro g hg hgs x hx
  exact le_convexEnvelopeOf_of_mem ⟨by rwa [hK], hgs⟩ (by rwa [hK])

/-- At every `x ∈ K = convexHull ℝ (K.extremePoints ℝ)`, `convexEnvelopeOf (K.extremePoints ℝ) s x`
is the greatest value among all convex extensions of `s` from `K.extremePoints ℝ` to `K`. -/
theorem isGreatest_convexExtension_extremePoints_eqOn {K : Set E}
    (hK : convexHull ℝ (K.extremePoints ℝ) = K) {s : E → ℝ}
    (hb : BddBelow (s '' K.extremePoints ℝ)) {x : E} (hx : x ∈ K) :
    IsGreatest {y : ℝ | ∃ g : E → ℝ, ConvexOn ℝ K g ∧
        Set.EqOn g s (K.extremePoints ℝ) ∧ g x = y}
      (convexEnvelopeOf (K.extremePoints ℝ) s x) :=
  have h := isGreatest_convexExtension_extremePoints hK hb
  ⟨⟨convexEnvelopeOf (K.extremePoints ℝ) s, h.1, h.2.1, rfl⟩,
    fun _ ⟨_, hg, heq, hy⟩ ↦ hy ▸ h.2.2 _ hg (fun _ hz ↦ (heq hz).le) x hx⟩

end RepresentationAndExtreme

/-! ### 2. Carathéodory Attainment and Global Infimum Lower Bound -/

section CaratheodoryAndLowerBound

/-- **Carathéodory attainment for the convex roof**: in a finite-dimensional real normed space,
when `K = convexHull ℝ (K.extremePoints ℝ)`, `K.extremePoints ℝ` is compact, and `s` is lower
semicontinuous on `K.extremePoints ℝ`, every `x ∈ K` admits an optimal convex combination of
`Module.finrank ℝ E + 1` extreme points attaining `convexEnvelopeOf (K.extremePoints ℝ) s x`. -/
theorem exists_optimal_convexComb_convexEnvelopeOf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : convexHull ℝ (K.extremePoints ℝ) = K)
    (hext : IsCompact (K.extremePoints ℝ)) {s : E → ℝ}
    (hs : LowerSemicontinuousOn s (K.extremePoints ℝ)) {x : E} (hx : x ∈ K) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (p : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, p i ∈ K.extremePoints ℝ) ∧
        (∑ i, w i • p i = x) ∧
        (∑ i, w i * s (p i) = convexEnvelopeOf (K.extremePoints ℝ) s x) :=
  exists_caratheodory_convexEnvelopeOf hext hs (by rwa [hK])

/-- Continuous corollary of `Convex.exists_optimal_convexComb_convexEnvelopeOf`. -/
theorem exists_optimal_convexComb_convexEnvelopeOf_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : convexHull ℝ (K.extremePoints ℝ) = K)
    (hext : IsCompact (K.extremePoints ℝ)) {s : E → ℝ}
    (hs : ContinuousOn s (K.extremePoints ℝ)) {x : E} (hx : x ∈ K) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (p : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, p i ∈ K.extremePoints ℝ) ∧
        (∑ i, w i • p i = x) ∧
        (∑ i, w i * s (p i) = convexEnvelopeOf (K.extremePoints ℝ) s x) :=
  exists_optimal_convexComb_convexEnvelopeOf hK hext hs.lowerSemicontinuousOn hx

/-- Compact-convex specialization of `Convex.exists_optimal_convexComb_convexEnvelopeOf` when
`K.extremePoints ℝ` is closed. -/
theorem exists_optimal_convexComb_convexEnvelopeOf_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hext_closed : IsClosed (K.extremePoints ℝ)) {s : E → ℝ}
    (hs : LowerSemicontinuousOn s (K.extremePoints ℝ)) {x : E} (hx : x ∈ K) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (p : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, p i ∈ K.extremePoints ℝ) ∧
        (∑ i, w i • p i = x) ∧
        (∑ i, w i * s (p i) = convexEnvelopeOf (K.extremePoints ℝ) s x) :=
  exists_optimal_convexComb_convexEnvelopeOf (convexHull_extremePoints hK_comp hK_conv)
    (hK_comp.of_isClosed_subset hext_closed extremePoints_subset) hs hx

/-- Global infimum lower bound: when `s` is bounded below on `S` and `x ∈ convexHull ℝ S`,
`sInf (s '' S) ≤ convexEnvelopeOf S s x`. -/
theorem sInf_le_convexEnvelopeOf {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {s : E → ℝ} (hb : BddBelow (s '' S)) {x : E} (hx : x ∈ convexHull ℝ S) :
    sInf (s '' S) ≤ convexEnvelopeOf S s x :=
  le_convexEnvelopeOf_of_mem (IsConvexMinorantOf.const fun _ hy ↦ csInf_le hb ⟨_, hy, rfl⟩) hx

/-- The infimum of `convexEnvelopeOf (K.extremePoints ℝ) s` over `K = convexHull ℝ
(K.extremePoints ℝ)` equals the infimum of `s` over `K.extremePoints ℝ`. -/
theorem sInf_convexEnvelopeOf_extremePoints_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : convexHull ℝ (K.extremePoints ℝ) = K) {s : E → ℝ}
    (hb : BddBelow (s '' K.extremePoints ℝ)) :
    sInf (convexEnvelopeOf (K.extremePoints ℝ) s '' K) = sInf (s '' K.extremePoints ℝ) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [convexHull_eq_empty.mp hK]
  · have hext_ne : (K.extremePoints ℝ).Nonempty := by
      rw [← convexHull_nonempty_iff (𝕜 := ℝ), hK]; exact hKne
    have hK_conv : Convex ℝ K := by rw [← hK]; exact convex_convexHull ℝ _
    refine le_antisymm ?_ ?_
    · refine le_csInf (hext_ne.image s) ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [← convexEnvelopeOf_extremePoints_eq_self hK_conv hb hy]
      refine csInf_le ⟨sInf (s '' K.extremePoints ℝ), ?_⟩
        ⟨y, extremePoints_subset hy, rfl⟩
      rintro _ ⟨x, hx, rfl⟩
      exact sInf_le_convexEnvelopeOf hb (by rwa [hK])
    · refine le_csInf (hKne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact sInf_le_convexEnvelopeOf hb (by rwa [hK])

end CaratheodoryAndLowerBound

/-! ### 3. Minimizer Sets and Positive-Gap Characterization -/

section MinimizerSets

/-- The set of global minimizers of a real-valued function `f` on a domain `S`, defined as
`{x ∈ S | f x = sInf (f '' S)}`. -/
@[expose] noncomputable def minimizerSet {E : Type*} (S : Set E) (f : E → ℝ) : Set E :=
  {x ∈ S | f x = sInf (f '' S)}

/-- Definitional expansion of `Convex.minimizerSet`. -/
theorem minimizerSet_def {E : Type*} (S : Set E) (f : E → ℝ) :
    minimizerSet S f = {x ∈ S | f x = sInf (f '' S)} := rfl

@[simp, grind =]
theorem mem_minimizerSet {E : Type*} {S : Set E} {f : E → ℝ} {x : E} :
    x ∈ minimizerSet S f ↔ x ∈ S ∧ f x = sInf (f '' S) := Iff.rfl

@[simp]
theorem minimizerSet_empty {E : Type*} (f : E → ℝ) : minimizerSet (∅ : Set E) f = ∅ := by
  ext x; simp

/-- Every minimizer lies in the underlying domain `S`. -/
theorem minimizerSet_subset {E : Type*} (S : Set E) (f : E → ℝ) : minimizerSet S f ⊆ S :=
  fun _ hx ↦ hx.1

/-- When `m` is the least value of `f '' S`, `minimizerSet S f` consists of all `x ∈ S` with
`f x = m`. -/
theorem minimizerSet_eq_of_isLeast {E : Type*} {S : Set E} {f : E → ℝ} {m : ℝ}
    (hm : IsLeast (f '' S) m) : minimizerSet S f = {x ∈ S | f x = m} := by
  rw [minimizerSet_def, hm.csInf_eq]

/-- **Convex hull of extreme-point minimizers lies in envelope minimizers**: if `K` is convex and
`m ≤ s x` for all `x ∈ K.extremePoints ℝ`, then every point in `convexHull ℝ
{y ∈ K.extremePoints ℝ | s y = m}` belongs to `K` and attains value `m` under
`convexEnvelopeOf (K.extremePoints ℝ) s`. -/
theorem convexHull_minimizers_subset_minimizers_convexEnvelopeOf
    {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} (hK : Convex ℝ K) {s : E → ℝ}
    {m : ℝ} (hm : ∀ x ∈ K.extremePoints ℝ, m ≤ s x) :
    convexHull ℝ {y ∈ K.extremePoints ℝ | s y = m} ⊆
      {x ∈ K | convexEnvelopeOf (K.extremePoints ℝ) s x = m} := by
  classical
  have hb : BddBelow (s '' K.extremePoints ℝ) := ⟨m, by rintro _ ⟨y, hy, rfl⟩; exact hm y hy⟩
  intro x hx
  have hx_ext_hull : x ∈ convexHull ℝ (K.extremePoints ℝ) :=
    convexHull_mono (Set.sep_subset _ _) hx
  refine ⟨convexHull_min extremePoints_subset hK hx_ext_hull, le_antisymm ?_ ?_⟩
  · rw [convexHull_eq_union_convexHull_finite_subsets] at hx
    obtain ⟨t, hts, hxt⟩ := by simpa only [mem_iUnion, exists_prop] using hx
    obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hxt
    calc
      convexEnvelopeOf (K.extremePoints ℝ) s (∑ y ∈ t, w y • y)
          ≤ ∑ y ∈ t, w y * s y :=
          convexEnvelopeOf_le_sum_of_convexComb hb hw0 hw1 fun y hy ↦
            (hts (Finset.mem_coe.mpr hy)).1
      _ = ∑ y ∈ t, w y * m := Finset.sum_congr rfl fun y hy ↦ by
          rw [(hts (Finset.mem_coe.mpr hy)).2]
      _ = (∑ y ∈ t, w y) * m := (Finset.sum_mul t w m).symm
      _ = m := by rw [hw1, one_mul]
  · exact le_convexEnvelopeOf_of_mem (IsConvexMinorantOf.const hm) hx_ext_hull

/-- `minimizerSet` counterpart of `Convex.convexHull_minimizers_subset_minimizers_convexEnvelopeOf`.
-/
theorem convexHull_minimizerSet_subset_minimizerSet_convexEnvelopeOf
    {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (hK : convexHull ℝ (K.extremePoints ℝ) = K) {s : E → ℝ}
    (hb : BddBelow (s '' K.extremePoints ℝ)) :
    convexHull ℝ (minimizerSet (K.extremePoints ℝ) s) ⊆
      minimizerSet K (convexEnvelopeOf (K.extremePoints ℝ) s) := by
  rw [minimizerSet_def, minimizerSet_def, sInf_convexEnvelopeOf_extremePoints_eq hK hb]
  have hK_conv : Convex ℝ K := by rw [← hK]; exact convex_convexHull ℝ _
  exact convexHull_minimizers_subset_minimizers_convexEnvelopeOf hK_conv
    fun _ hx ↦ csInf_le hb ⟨_, hx, rfl⟩

/-- **Exact minimizer characterization under compactness and lower semicontinuity**: in a
finite-dimensional real normed space, if `K = convexHull ℝ (K.extremePoints ℝ)`,
`K.extremePoints ℝ` is compact, `s` is lower semicontinuous on `K.extremePoints ℝ`, and `m` is a
lower bound of `s` on `K.extremePoints ℝ`, then the `m`-minimizer set of the convex roof on `K`
equals `convexHull ℝ {y ∈ K.extremePoints ℝ | s y = m}`. -/
theorem minimizers_convexEnvelopeOf_eq_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : convexHull ℝ (K.extremePoints ℝ) = K)
    (hext : IsCompact (K.extremePoints ℝ)) {s : E → ℝ}
    (hs : LowerSemicontinuousOn s (K.extremePoints ℝ)) {m : ℝ}
    (hm : ∀ x ∈ K.extremePoints ℝ, m ≤ s x) :
    {x ∈ K | convexEnvelopeOf (K.extremePoints ℝ) s x = m} =
      convexHull ℝ {y ∈ K.extremePoints ℝ | s y = m} := by
  classical
  have hK_conv : Convex ℝ K := by rw [← hK]; exact convex_convexHull ℝ _
  refine subset_antisymm ?_
    (convexHull_minimizers_subset_minimizers_convexEnvelopeOf hK_conv hm)
  rintro x ⟨hxK, hxval⟩
  obtain ⟨w, p, hw0, hw1, hpext, hcomb, hval⟩ :=
    exists_optimal_convexComb_convexEnvelopeOf hK hext hs hxK
  rw [hxval] at hval
  have hsum_zero : ∑ i, w i * (s (p i) - m) = 0 := by
    calc
      ∑ i, w i * (s (p i) - m) = ∑ i, (w i * s (p i) - w i * m) :=
        Finset.sum_congr rfl fun i _ ↦ mul_sub (w i) (s (p i)) m
      _ = (∑ i, w i * s (p i)) - (∑ i, w i) * m := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 0 := by rw [hval, hw1, one_mul, sub_self]
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hw0 i) (sub_nonneg.mpr (hm (p i) (hpext i)))).mp hsum_zero
  let t : Finset (Fin (Module.finrank ℝ E + 1)) := Finset.univ.filter fun i ↦ w i ≠ 0
  have hp_mem : ∀ i ∈ t, p i ∈ {y ∈ K.extremePoints ℝ | s y = m} := fun i hi ↦
    ⟨hpext i, sub_eq_zero.mp <|
      (mul_eq_zero.mp (hterm_zero i (Finset.mem_univ i))).resolve_left (Finset.mem_filter.mp hi).2⟩
  have hwt1 : ∑ i ∈ t, w i = 1 := by
    rw [Finset.sum_filter_ne_zero]; exact hw1
  have hcomb_t : ∑ i ∈ t, w i • p i = x := by
    rw [← hcomb]; exact Finset.sum_filter_of_ne fun i _ hi h0 ↦ hi (by simp [h0])
  rw [← hcomb_t]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw0 i) hwt1
    fun i hi ↦ subset_convexHull ℝ _ (hp_mem i hi)

/-- `minimizerSet` version of `Convex.minimizers_convexEnvelopeOf_eq_convexHull`. -/
theorem minimizerSet_convexEnvelopeOf_eq_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : convexHull ℝ (K.extremePoints ℝ) = K)
    (hext : IsCompact (K.extremePoints ℝ)) {s : E → ℝ}
    (hs : LowerSemicontinuousOn s (K.extremePoints ℝ)) :
    minimizerSet K (convexEnvelopeOf (K.extremePoints ℝ) s) =
      convexHull ℝ (minimizerSet (K.extremePoints ℝ) s) := by
  have hb : BddBelow (s '' K.extremePoints ℝ) := hs.bddBelow_of_isCompact hext
  rw [minimizerSet_def, minimizerSet_def, sInf_convexEnvelopeOf_extremePoints_eq hK hb]
  exact minimizers_convexEnvelopeOf_eq_convexHull hK hext hs fun _ hx ↦ csInf_le hb ⟨_, hx, rfl⟩

/-- Continuous-function corollary of `Convex.minimizers_convexEnvelopeOf_eq_convexHull`. -/
theorem minimizers_convexEnvelopeOf_eq_convexHull_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : convexHull ℝ (K.extremePoints ℝ) = K)
    (hext : IsCompact (K.extremePoints ℝ)) {s : E → ℝ}
    (hs : ContinuousOn s (K.extremePoints ℝ)) {m : ℝ}
    (hm : ∀ x ∈ K.extremePoints ℝ, m ≤ s x) :
    {x ∈ K | convexEnvelopeOf (K.extremePoints ℝ) s x = m} =
      convexHull ℝ {y ∈ K.extremePoints ℝ | s y = m} :=
  minimizers_convexEnvelopeOf_eq_convexHull hK hext hs.lowerSemicontinuousOn hm

/-- Compact-convex specialization of `Convex.minimizers_convexEnvelopeOf_eq_convexHull` when
`K.extremePoints ℝ` is closed. -/
theorem minimizers_convexEnvelopeOf_eq_convexHull_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hext_closed : IsClosed (K.extremePoints ℝ)) {s : E → ℝ}
    (hs : LowerSemicontinuousOn s (K.extremePoints ℝ)) {m : ℝ}
    (hm : ∀ x ∈ K.extremePoints ℝ, m ≤ s x) :
    {x ∈ K | convexEnvelopeOf (K.extremePoints ℝ) s x = m} =
      convexHull ℝ {y ∈ K.extremePoints ℝ | s y = m} :=
  minimizers_convexEnvelopeOf_eq_convexHull (convexHull_extremePoints hK_comp hK_conv)
    (hK_comp.of_isClosed_subset hext_closed extremePoints_subset) hs hm

/-- **Positive-gap closure containment**: in any real normed space, if
`K = convexHull ℝ (K.extremePoints ℝ)`, `K.extremePoints ℝ` is bounded, `m ≤ s x` on
`K.extremePoints ℝ`, and `s` stays uniformly bounded away from `m` off `{y ∈ K.extremePoints ℝ |
s y = m}`, then every `m`-minimizer of the convex roof on `K` lies in
`closure (convexHull ℝ {y ∈ K.extremePoints ℝ | s y = m})`. -/
theorem minimizers_convexEnvelopeOf_subset_closure_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : convexHull ℝ (K.extremePoints ℝ) = K)
    (hbdd : Bornology.IsBounded (K.extremePoints ℝ)) {s : E → ℝ} {m : ℝ}
    (hm : ∀ x ∈ K.extremePoints ℝ, m ≤ s x)
    (hgap : ∃ δ > 0, ∀ x ∈ K.extremePoints ℝ, s x ≠ m → m + δ ≤ s x) :
    {x ∈ K | convexEnvelopeOf (K.extremePoints ℝ) s x = m} ⊆
      closure (convexHull ℝ {y ∈ K.extremePoints ℝ | s y = m}) := by
  classical
  have hb : BddBelow (s '' K.extremePoints ℝ) := ⟨m, by rintro _ ⟨y, hy, rfl⟩; exact hm y hy⟩
  obtain ⟨δ, hδ, hgap_le⟩ := hgap
  obtain ⟨R, hR_pos, hR_bdd⟩ := hbdd.exists_pos_norm_le
  rintro x ⟨hxK, hxval⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let η : ℝ := min (δ / 2) (ε * δ / (4 * R))
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by positivity)
  have hxc : convexEnvelopeOf (K.extremePoints ℝ) s x < m + η := by
    rw [hxval]; exact lt_add_of_pos_right m hη_pos
  rw [convexEnvelopeOf_eq_sInf_convexComb hb (by rwa [hK])] at hxc
  obtain ⟨y, ⟨n, w, p, hw0, hw1, hpext, hcomb, hy_eq⟩, hy_lt⟩ :=
    exists_lt_of_csInf_lt (nonempty_convexComb_values s (by rwa [hK])) hxc
  let Ieq : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ s (p i) = m
  let Ine : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ s (p i) ≠ m
  let α : ℝ := ∑ i ∈ Ieq, w i
  let β : ℝ := ∑ i ∈ Ine, w i
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun i _ ↦ hw0 i
  have hαβ : α + β = 1 := by
    dsimp only [α, β, Ieq, Ine]
    rw [Finset.sum_filter_add_sum_filter_not, hw1]
  have hβδ_lt : β * δ < η := by
    have hsplit : ∑ i, w i * s (p i) =
        (∑ i ∈ Ieq, w i * s (p i)) + ∑ i ∈ Ine, w i * s (p i) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ s (p i) = m)
        (fun i ↦ w i * s (p i))).symm
    have h1 : ∑ i ∈ Ieq, w i * s (p i) = α * m := by
      rw [show α * m = ∑ i ∈ Ieq, w i * m from Finset.sum_mul Ieq w m]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    have h2 : β * (m + δ) ≤ ∑ i ∈ Ine, w i * s (p i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (hgap_le (p i) (hpext i) (Finset.mem_filter.mp hi).2) (hw0 i)
    have h_alg : α * m + β * (m + δ) = m + β * δ := by linear_combination m * hαβ
    linarith
  have hβ_lt_half : β < 1 / 2 := by
    have : β * δ < δ / 2 := hβδ_lt.trans_le (min_le_left _ _)
    nlinarith
  have hα_pos : 0 < α := by linarith
  let z : E := ∑ i ∈ Ieq, (w i / α) • p i
  have hz_mem : z ∈ convexHull ℝ {y ∈ K.extremePoints ℝ | s y = m} :=
    (convex_convexHull ℝ _).sum_mem (fun i _ ↦ div_nonneg (hw0 i) hα_nn)
      (by rw [← Finset.sum_div, div_self hα_pos.ne'])
      fun i hi ↦ subset_convexHull ℝ _ ⟨hpext i, (Finset.mem_filter.mp hi).2⟩
  have hz_norm : ‖z‖ ≤ R := by
    have hsub : {y ∈ K.extremePoints ℝ | s y = m} ⊆ Metric.closedBall (0 : E) R := fun u hu ↦
      mem_closedBall_zero_iff.mpr (hR_bdd u hu.1)
    exact mem_closedBall_zero_iff.mp (convexHull_min hsub (convex_closedBall 0 R) hz_mem)
  have hdiff : x - z = ∑ i ∈ Ine, w i • (p i - z) := by
    have hsplit_x : x = (∑ i ∈ Ieq, w i • p i) + ∑ i ∈ Ine, w i • p i := by
      rw [← hcomb]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ s (p i) = m)
        (fun i ↦ w i • p i)).symm
    have hαz : α • z = ∑ i ∈ Ieq, w i • p i := by
      simp only [z, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_cancel₀ _ hα_pos.ne']
    have hβz : β • z = ∑ i ∈ Ine, w i • z := Finset.sum_smul
    have h1z : z = α • z + β • z := by rw [← add_smul, hαβ, one_smul]
    have hxz_sum : x - z = (∑ i ∈ Ine, w i • p i) - ∑ i ∈ Ine, w i • z := by
      rw [← hβz]; rw [hsplit_x, ← hαz]; nth_rw 2 [h1z]; abel
    rw [hxz_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (smul_sub (w i) (p i) z).symm
  have hdist_le : dist x z ≤ β * (2 * R) := by
    rw [dist_eq_norm, hdiff]
    calc
      ‖∑ i ∈ Ine, w i • (p i - z)‖ ≤ ∑ i ∈ Ine, ‖w i • (p i - z)‖ := norm_sum_le _ _
      _ = ∑ i ∈ Ine, w i * ‖p i - z‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw0 i)]
      _ ≤ ∑ i ∈ Ine, w i * (2 * R) := Finset.sum_le_sum fun i _ ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (hw0 i)
        exact (norm_sub_le _ _).trans (by linarith [hR_bdd (p i) (hpext i), hz_norm])
      _ = β * (2 * R) := (Finset.sum_mul Ine w (2 * R)).symm
  have hβ4R : β * (4 * R) < ε := by
    have h1 : β * δ < ε * δ / (4 * R) := hβδ_lt.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    exact lt_of_mul_lt_mul_right (by linarith : (β * (4 * R)) * δ < ε * δ) hδ.le
  exact ⟨z, hz_mem, hdist_le.trans_lt (by nlinarith)⟩

/-- Guarded infimum-gap corollary of `Convex.minimizers_convexEnvelopeOf_subset_closure_convexHull`:
conditioning positivity of `sInf` on nonemptiness of `K.extremePoints ℝ \ {y | s y = m}`
avoids the vacuous `sInf ∅ = 0` pathology when `s` is constant on `K.extremePoints ℝ`. -/
theorem minimizers_convexEnvelopeOf_subset_closure_convexHull_of_sInf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : convexHull ℝ (K.extremePoints ℝ) = K)
    (hbdd : Bornology.IsBounded (K.extremePoints ℝ)) {s : E → ℝ} {m : ℝ}
    (hm : ∀ x ∈ K.extremePoints ℝ, m ≤ s x)
    (hgap : (K.extremePoints ℝ \ {y | s y = m}).Nonempty →
      0 < sInf {r : ℝ | ∃ x ∈ K.extremePoints ℝ, s x ≠ m ∧ r = s x - m}) :
    {x ∈ K | convexEnvelopeOf (K.extremePoints ℝ) s x = m} ⊆
      closure (convexHull ℝ {y ∈ K.extremePoints ℝ | s y = m}) := by
  refine minimizers_convexEnvelopeOf_subset_closure_convexHull hK hbdd hm ?_
  by_cases hne : (K.extremePoints ℝ \ {y | s y = m}).Nonempty
  · refine ⟨sInf {r : ℝ | ∃ x ∈ K.extremePoints ℝ, s x ≠ m ∧ r = s x - m}, hgap hne, ?_⟩
    have hbb : BddBelow {r : ℝ | ∃ x ∈ K.extremePoints ℝ, s x ≠ m ∧ r = s x - m} :=
      ⟨0, by rintro _ ⟨x, hx, _, rfl⟩; exact sub_nonneg.mpr (hm x hx)⟩
    intro x hx hne_x
    have hle := csInf_le hbb ⟨x, hx, hne_x, rfl⟩
    linarith
  · refine ⟨1, zero_lt_one, fun x hx hne_x ↦ False.elim (hne ⟨x, hx, hne_x⟩)⟩

/-- **Exact minimizer equality under closed convex hull and uniform gap**: when
`convexHull ℝ {y ∈ K.extremePoints ℝ | s y = m}` is closed, no lower semicontinuity is needed
beyond a uniform positive gap. -/
theorem minimizers_convexEnvelopeOf_eq_convexHull_of_isClosed_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : convexHull ℝ (K.extremePoints ℝ) = K)
    (hbdd : Bornology.IsBounded (K.extremePoints ℝ)) {s : E → ℝ} {m : ℝ}
    (hm : ∀ x ∈ K.extremePoints ℝ, m ≤ s x)
    (hgap : ∃ δ > 0, ∀ x ∈ K.extremePoints ℝ, s x ≠ m → m + δ ≤ s x)
    (hclosed : IsClosed (convexHull ℝ {y ∈ K.extremePoints ℝ | s y = m})) :
    {x ∈ K | convexEnvelopeOf (K.extremePoints ℝ) s x = m} =
      convexHull ℝ {y ∈ K.extremePoints ℝ | s y = m} := by
  have hK_conv : Convex ℝ K := by rw [← hK]; exact convex_convexHull ℝ _
  refine subset_antisymm ?_
    (convexHull_minimizers_subset_minimizers_convexEnvelopeOf hK_conv hm)
  calc
    {x ∈ K | convexEnvelopeOf (K.extremePoints ℝ) s x = m}
        ⊆ closure (convexHull ℝ {y ∈ K.extremePoints ℝ | s y = m}) :=
          minimizers_convexEnvelopeOf_subset_closure_convexHull hK hbdd hm hgap
    _ = convexHull ℝ {y ∈ K.extremePoints ℝ | s y = m} := hclosed.closure_eq

/-- Finite-dimensional specialization of
`Convex.minimizers_convexEnvelopeOf_eq_convexHull_of_isClosed_convexHull` assuming only that
`{y ∈ K.extremePoints ℝ | s y = m}` is closed (no lower semicontinuity on all of
`K.extremePoints ℝ`). -/
theorem minimizers_convexEnvelopeOf_eq_convexHull_of_isClosed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : convexHull ℝ (K.extremePoints ℝ) = K)
    (hbdd : Bornology.IsBounded (K.extremePoints ℝ)) {s : E → ℝ} {m : ℝ}
    (hm : ∀ x ∈ K.extremePoints ℝ, m ≤ s x)
    (hgap : ∃ δ > 0, ∀ x ∈ K.extremePoints ℝ, s x ≠ m → m + δ ≤ s x)
    (hclosed : IsClosed {y ∈ K.extremePoints ℝ | s y = m}) :
    {x ∈ K | convexEnvelopeOf (K.extremePoints ℝ) s x = m} =
      convexHull ℝ {y ∈ K.extremePoints ℝ | s y = m} :=
  minimizers_convexEnvelopeOf_eq_convexHull_of_isClosed_convexHull hK hbdd hm hgap <|
    (Metric.isCompact_of_isClosed_isBounded hclosed
      (hbdd.subset fun _ hy ↦ hy.1)).convexHull.isClosed

end MinimizerSets

/-! ### 4. Concrete Euclidean Unit-Disk Witnesses -/

section Witnesses

private lemma norm_eq_one_of_sq_add_sq {p : EuclideanSpace ℝ (Fin 2)}
    (h : (p 0) ^ 2 + (p 1) ^ 2 = 1) : ‖p‖ = 1 := by
  have hsq : ‖p‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; exact h
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg p])

private lemma norm_le_one_of_sq_add_sq {p : EuclideanSpace ℝ (Fin 2)}
    (h : (p 0) ^ 2 + (p 1) ^ 2 ≤ 1) : ‖p‖ ≤ 1 := by
  have hsq : ‖p‖ ^ 2 ≤ 1 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; exact h
  nlinarith [norm_nonneg p]

private lemma sq_add_sq_le_one_of_norm_le {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ 1) :
    (p 0) ^ 2 + (p 1) ^ 2 ≤ 1 := by
  have h := EuclideanSpace.real_norm_sq_eq p
  rw [Fin.sum_univ_two] at h
  change ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 at h
  nlinarith [norm_nonneg p]

private lemma mem_sphere_sqrt_sub {σ t : ℝ} (hσ : σ ^ 2 = 1) (ht : t ^ 2 ≤ 1) :
    !₂[σ * Real.sqrt (1 - t ^ 2), -t] ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  refine norm_eq_one_of_sq_add_sq ?_
  change (σ * Real.sqrt (1 - t ^ 2)) ^ 2 + (-t) ^ 2 = 1
  rw [mul_pow, hσ, one_mul, Real.sq_sqrt (by linarith)]; ring

private lemma mem_convexHull_lower_unitCircle {p : EuclideanSpace ℝ (Fin 2)}
    (hp_norm : ‖p‖ ≤ 1) (hp1 : p 1 < 0) :
    p ∈ convexHull ℝ {q : EuclideanSpace ℝ (Fin 2) | ‖q‖ = 1 ∧ q 1 < 0} := by
  have hsq := sq_add_sq_le_one_of_norm_le hp_norm
  have hp1_ge : -1 ≤ p 1 := by nlinarith [sq_nonneg (p 0)]
  rcases eq_or_lt_of_le hp1_ge with hp1_eq | hp1_gt
  · have hp0_eq : p 0 = 0 := by nlinarith
    exact subset_convexHull ℝ _ ⟨norm_eq_one_of_sq_add_sq (by rw [hp0_eq, ← hp1_eq]; norm_num), hp1⟩
  · let r : ℝ := Real.sqrt (1 - (p 1) ^ 2)
    have hr_sq_pos : 0 < 1 - (p 1) ^ 2 := by nlinarith
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
    have hr_sq : r ^ 2 = 1 - (p 1) ^ 2 := Real.sq_sqrt hr_sq_pos.le
    obtain ⟨hp0_ge, hp0_le'⟩ := abs_le.mp <|
      show |p 0| ≤ r by rw [← abs_of_pos hr_pos, ← sq_le_sq, hr_sq]; nlinarith
    let q₁ : EuclideanSpace ℝ (Fin 2) := !₂[-r, p 1]
    let q₂ : EuclideanSpace ℝ (Fin 2) := !₂[r, p 1]
    have hq₁ : q₁ ∈ {q : EuclideanSpace ℝ (Fin 2) | ‖q‖ = 1 ∧ q 1 < 0} :=
      ⟨norm_eq_one_of_sq_add_sq (by change (-r) ^ 2 + (p 1) ^ 2 = 1; nlinarith), hp1⟩
    have hq₂ : q₂ ∈ {q : EuclideanSpace ℝ (Fin 2) | ‖q‖ = 1 ∧ q 1 < 0} :=
      ⟨norm_eq_one_of_sq_add_sq (by change r ^ 2 + (p 1) ^ 2 = 1; nlinarith), hp1⟩
    refine segment_subset_convexHull hq₁ hq₂
      ⟨(r - p 0) / (2 * r), (r + p 0) / (2 * r), div_nonneg (by linarith) (by positivity),
        div_nonneg (by linarith) (by positivity), by field_simp; ring, ?_⟩
    ext i; fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; change _ * (-r) + _ * r = p 0
      field_simp; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; change _ * p 1 + _ * p 1 = p 1
      field_simp; ring

/-- Exact extreme-point minimizer set for the upper-half indicator step function on the
Euclidean unit disk. -/
theorem unitDisk_step_minimizers_extremePoints :
    {p ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).extremePoints ℝ |
        (if 0 ≤ p 1 then (1 : ℝ) else 0) = 0} =
      {p : EuclideanSpace ℝ (Fin 2) | ‖p‖ = 1 ∧ p 1 < 0} := by
  rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere]
  ext p; simp only [mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨hp1, hite⟩
    exact ⟨hp1, by by_contra hge; simp [not_lt.mp hge] at hite⟩
  · rintro ⟨hp1, hlt⟩; exact ⟨hp1, by simp [not_le.mpr hlt]⟩

/-- Characterization of the zero-sublevel minimizers of the convex roof of the step function
`p ↦ if 0 ≤ p 1 then 1 else 0` on the Euclidean unit disk: the minimizer locus is the open
lower semidisk together with the open horizontal diameter `(-1, 1) × {0}`. -/
theorem convexEnvelopeOf_unitDisk_step_eq_zero_iff {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p‖ ≤ 1) :
    convexEnvelopeOf ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).extremePoints ℝ)
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ if 0 ≤ q 1 then (1 : ℝ) else 0) p = 0 ↔
      p 1 < 0 ∨ p 1 = 0 ∧ |p 0| < 1 := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let S : Set (EuclideanSpace ℝ (Fin 2)) := K.extremePoints ℝ
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ if 0 ≤ q 1 then 1 else 0
  have hS_eq : S = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    StrictConvexSpace.extremePoints_closedBall_eq_sphere
  have hK_eq : convexHull ℝ S = K := by rw [hS_eq]; exact convexHull_sphere_euclideanSpace_fin2
  have hpK : p ∈ convexHull ℝ S := by rw [hK_eq, Metric.mem_closedBall, dist_zero_right]; exact hp
  have hs_nn : ∀ q ∈ S, (0 : ℝ) ≤ s q := fun q _ ↦ by dsimp only [s]; split_ifs <;> norm_num
  have hb : BddBelow (s '' S) := ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact hs_nn q hq⟩
  have h0_le : ∀ z ∈ convexHull ℝ S, 0 ≤ convexEnvelopeOf S s z := fun z hz ↦
    le_convexEnvelopeOf_of_mem (IsConvexMinorantOf.const hs_nn) hz
  constructor
  · intro hp0
    have hcoord_min : IsConvexMinorantOf S s (fun q ↦ q 1) := by
      refine ⟨⟨convex_convexHull ℝ S, fun x _ y _ a b _ _ _ ↦ ?_⟩, fun q hq ↦ ?_⟩
      · simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]; rfl
      · rw [hS_eq, Metric.mem_sphere, dist_zero_right] at hq
        have hq1_le : q 1 ≤ 1 := by
          have := sq_add_sq_le_one_of_norm_le hq.le
          nlinarith [sq_nonneg (q 0)]
        dsimp only [s]; split_ifs with hge
        · exact hq1_le
        · exact (not_le.mp hge).le
    have hp1_le : p 1 ≤ 0 := (le_convexEnvelopeOf_of_mem hcoord_min hpK).trans_eq hp0
    rcases lt_or_eq_of_le hp1_le with hp1_lt | hp1_eq
    · exact Or.inl hp1_lt
    · refine Or.inr ⟨hp1_eq, ?_⟩
      have hsq := sq_add_sq_le_one_of_norm_le hp
      rw [hp1_eq] at hsq
      refine lt_of_le_of_ne (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) fun hp0_eq ↦ ?_
      have hpS : p ∈ S := by
        rw [hS_eq, Metric.mem_sphere, dist_zero_right]
        exact norm_eq_one_of_sq_add_sq (by rw [hp1_eq, ← sq_abs (p 0), hp0_eq]; norm_num)
      have hself := convexEnvelopeOf_extremePoints_eq_self (convex_closedBall 0 1) hb hpS
      have hsp1 : s p = 1 := by dsimp only [s]; simp [hp1_eq]
      linarith
  · rintro (hp1_lt | ⟨hp1_eq, hp0_lt⟩)
    · have hp_mem := mem_convexHull_lower_unitCircle hp hp1_lt
      rw [← unitDisk_step_minimizers_extremePoints] at hp_mem
      exact (convexHull_minimizers_subset_minimizers_convexEnvelopeOf (convex_closedBall 0 1)
        hs_nn hp_mem).2
    · refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (h0_le p hpK)
      rw [zero_add]
      have hx_sq_pos : 0 < 1 - (p 0) ^ 2 := by
        have : (p 0) ^ 2 < 1 := by rw [← sq_abs (p 0)]; nlinarith [abs_nonneg (p 0)]
        linarith
      let h : ℝ := Real.sqrt (1 - (p 0) ^ 2)
      have hh_pos : 0 < h := Real.sqrt_pos.mpr hx_sq_pos
      have hh_sq : h ^ 2 = 1 - (p 0) ^ 2 := Real.sq_sqrt hx_sq_pos.le
      let η : ℝ := min h (ε * h / 2)
      have hη_pos : 0 < η := lt_min hh_pos (by positivity)
      let u : EuclideanSpace ℝ (Fin 2) := !₂[p 0, -η]
      let v : EuclideanSpace ℝ (Fin 2) := !₂[p 0, h]
      have hu_norm : ‖u‖ ≤ 1 := norm_le_one_of_sq_add_sq <| by
        change (p 0) ^ 2 + (-η) ^ 2 ≤ 1
        nlinarith [min_le_left h (ε * h / 2), sq_nonneg h, hh_sq]
      have hu_env : convexEnvelopeOf S s u = 0 := by
        have hu_mem := mem_convexHull_lower_unitCircle hu_norm (show u 1 < 0 by simp [u, hη_pos])
        rw [← unitDisk_step_minimizers_extremePoints] at hu_mem
        exact (convexHull_minimizers_subset_minimizers_convexEnvelopeOf (convex_closedBall 0 1)
          hs_nn hu_mem).2
      have hv_S : v ∈ S := by
        rw [hS_eq, Metric.mem_sphere, dist_zero_right]
        exact norm_eq_one_of_sq_add_sq (by change (p 0) ^ 2 + h ^ 2 = 1; linarith)
      have hv_env : convexEnvelopeOf S s v ≤ 1 :=
        (convexEnvelopeOf_le_of_mem hb hv_S).trans (by dsimp only [s]; split_ifs <;> norm_num)
      let a : ℝ := h / (h + η); let b : ℝ := η / (h + η)
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp
      have hp_comb : a • u + b • v = p := by
        ext i; fin_cases i
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, v]
          change a * p 0 + b * p 0 = p 0; rw [← add_mul, hab, one_mul]
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, v]
          change a * (-η) + b * h = p 1; rw [hp1_eq]; dsimp only [a, b]; field_simp; ring
      have hconv := (convexOn_convexEnvelopeOf hb).2
        (by rw [hK_eq, mem_closedBall_zero_iff]; exact hu_norm)
        (subset_convexHull ℝ S hv_S) (by positivity) (by positivity) hab
      simp only [hp_comb, hu_env, smul_eq_mul, mul_zero, zero_add] at hconv
      have h_b_le : b ≤ ε := (div_le_iff₀ (by positivity)).mpr <| by
        nlinarith [min_le_right h (ε * h / 2)]
      exact hconv.trans ((mul_le_of_le_one_right (by positivity) hv_env).trans h_b_le)

/-- Set-level characterization of the zero-value minimizer set in
`Convex.convexEnvelopeOf_unitDisk_step_eq_zero_iff`. -/
theorem unitDisk_step_convexEnvelopeOf_minimizers :
    {p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        convexEnvelopeOf ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).extremePoints ℝ)
          (fun q : EuclideanSpace ℝ (Fin 2) ↦ if 0 ≤ q 1 then (1 : ℝ) else 0) p = 0} =
      {p : EuclideanSpace ℝ (Fin 2) | ‖p‖ ≤ 1 ∧ (p 1 < 0 ∨ p 1 = 0 ∧ |p 0| < 1)} := by
  ext p
  simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, and_congr_right_iff]
  exact convexEnvelopeOf_unitDisk_step_eq_zero_iff

/-- **Strict-inclusion boundary witness**: for the unit-disk step function, `(!₂[0, 0])` lies in
the convex-roof minimizer set without lying in `convexHull ℝ M_s`, while the endpoints
`(!₂[±1, 0])` lie in `closure (convexHull ℝ M_s)` yet have convex-roof value `1 ≠ 0`. -/
theorem unitDisk_step_closure_boundary_ne_zero :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let S := K.extremePoints ℝ
    let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ if 0 ≤ q 1 then 1 else 0
    (!₂[(0 : ℝ), 0]) ∈ {p ∈ K | convexEnvelopeOf S s p = 0} \
        convexHull ℝ {p ∈ S | s p = 0} ∧
      (!₂[(1 : ℝ), 0]) ∈ closure (convexHull ℝ {p ∈ S | s p = 0}) ∧
      (!₂[(-1 : ℝ), 0]) ∈ closure (convexHull ℝ {p ∈ S | s p = 0}) ∧
      convexEnvelopeOf S s (!₂[(1 : ℝ), 0]) = 1 ∧
      convexEnvelopeOf S s (!₂[(-1 : ℝ), 0]) = 1 := by
  intro K S s
  have hS_eq : S = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    StrictConvexSpace.extremePoints_closedBall_eq_sphere
  have hM_eq : {p ∈ S | s p = 0} = {p : EuclideanSpace ℝ (Fin 2) | ‖p‖ = 1 ∧ p 1 < 0} :=
    unitDisk_step_minimizers_extremePoints
  have hb : BddBelow (s '' S) :=
    ⟨0, by rintro _ ⟨q, _, rfl⟩; dsimp only [s]; split_ifs <;> norm_num⟩
  have h0_mem : (!₂[(0 : ℝ), 0]) ∈ {p ∈ K | convexEnvelopeOf S s p = 0} := by
    rw [unitDisk_step_convexEnvelopeOf_minimizers]
    exact ⟨norm_le_one_of_sq_add_sq (by norm_num), Or.inr ⟨rfl, by simp⟩⟩
  have h0_not : (!₂[(0 : ℝ), 0]) ∉ convexHull ℝ {p ∈ S | s p = 0} := by
    rw [hM_eq]
    intro hmem
    have hsub : convexHull ℝ {p : EuclideanSpace ℝ (Fin 2) | ‖p‖ = 1 ∧ p 1 < 0} ⊆
        {p : EuclideanSpace ℝ (Fin 2) | p 1 < 0} :=
      convexHull_min (fun _ h ↦ h.2) fun x hx y hy a b ha hb hab ↦ by
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy
        · nlinarith [mul_neg_of_pos_of_neg ha_pos hx, mul_nonpos_of_nonneg_of_nonpos hb hy.le]
    have hlt := hsub hmem
    change (!₂[(0 : ℝ), 0]) 1 < 0 at hlt; simp at hlt
  have hcl : ∀ σ : ℝ, |σ| = 1 →
      (!₂[σ, 0]) ∈ closure (convexHull ℝ {p ∈ S | s p = 0}) := fun σ hσ ↦ by
    rw [hM_eq, Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / 4)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    let z : EuclideanSpace ℝ (Fin 2) := !₂[σ * (1 - t), -t]
    have hz_norm : ‖z‖ ≤ 1 := norm_le_one_of_sq_add_sq <| by
      change (σ * (1 - t)) ^ 2 + (-t) ^ 2 ≤ 1
      rw [mul_pow, ← sq_abs σ, hσ, one_pow, one_mul]; nlinarith
    refine ⟨z, mem_convexHull_lower_unitCircle hz_norm (by simp [z, ht_pos]), ?_⟩
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    change (σ - σ * (1 - t)) ^ 2 + (0 - -t) ^ 2 < ε ^ 2
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs σ, hσ, one_pow]
    have hsq : (σ - σ * (1 - t)) ^ 2 + (0 - -t) ^ 2 = 2 * t ^ 2 := by
      linear_combination t ^ 2 * hσ2
    rw [hsq]; nlinarith [min_le_right (1 / 2 : ℝ) (ε / 4)]
  have hval : ∀ σ : ℝ, |σ| = 1 → convexEnvelopeOf S s (!₂[σ, 0]) = 1 := fun σ hσ ↦ by
    have hmem : (!₂[σ, 0]) ∈ S := by
      rw [hS_eq, Metric.mem_sphere, dist_zero_right]
      refine norm_eq_one_of_sq_add_sq ?_
      change σ ^ 2 + (0 : ℝ) ^ 2 = 1; rw [← sq_abs σ, hσ]; norm_num
    rw [convexEnvelopeOf_extremePoints_eq_self (convex_closedBall 0 1) hb hmem]
    dsimp only [s]; simp
  exact ⟨⟨h0_mem, h0_not⟩, hcl 1 (by norm_num), hcl (-1) (by norm_num),
    hval 1 (by norm_num), hval (-1) (by norm_num)⟩

/-- **Sharpness of the positive-gap condition**: on the closed unit disk `K`, the function `s` on
`S = K.extremePoints ℝ` taking `0` at `!₂[0, -1]`, `-p 1` on the open lower semicircle, and `1`
elsewhere has a closed singleton minimizer set `{!₂[0, -1]}` and zero gap (`m⁺ = 0`), yet its
convex roof attains `0` at `0 ∉ convexHull ℝ {p ∈ S | s p = 0}`. -/
theorem unitDisk_zeroGap_closed_minimizers_ne_convexHull :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let S := K.extremePoints ℝ
    let s : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p ↦ if p = !₂[0, -1] then 0 else if p 1 < 0 then -p 1 else 1
    IsClosed {p ∈ S | s p = 0} ∧
      (∀ p ∈ S, 0 ≤ s p) ∧
      sInf {r : ℝ | ∃ p ∈ S, s p ≠ 0 ∧ r = s p - 0} = 0 ∧
      convexEnvelopeOf S s 0 = 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ convexHull ℝ {p ∈ S | s p = 0} ∧
      {p ∈ K | convexEnvelopeOf S s p = 0} ≠ convexHull ℝ {p ∈ S | s p = 0} := by
  intro K S s
  have hS_eq : S = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    StrictConvexSpace.extremePoints_closedBall_eq_sphere
  have hK_eq : convexHull ℝ S = K := by rw [hS_eq]; exact convexHull_sphere_euclideanSpace_fin2
  have h_bot_mem : (!₂[(0 : ℝ), -1]) ∈ S := by
    rw [hS_eq, Metric.mem_sphere, dist_zero_right]; exact norm_eq_one_of_sq_add_sq (by norm_num)
  have h_top_mem : (!₂[(0 : ℝ), 1]) ∈ S := by
    rw [hS_eq, Metric.mem_sphere, dist_zero_right]; exact norm_eq_one_of_sq_add_sq (by norm_num)
  have hM_eq : {p ∈ S | s p = 0} = {(!₂[(0 : ℝ), -1])} := by
    ext p; refine ⟨fun ⟨_, hp0⟩ ↦ ?_, fun hp ↦ ?_⟩
    · rw [mem_singleton_iff]; by_contra hne
      dsimp only [s] at hp0
      split_ifs at hp0 with h1
      · linarith
      · exact one_ne_zero hp0
    · rw [mem_singleton_iff.mp hp]; exact ⟨h_bot_mem, by simp [s]⟩
  have hs_nn : ∀ p ∈ S, 0 ≤ s p := fun p _ ↦ by
    dsimp only [s]; split_ifs <;> linarith
  have hb : BddBelow (s '' S) := ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact hs_nn p hp⟩
  have hs_neg : ∀ {x t : ℝ}, 0 < t → t < 1 → s !₂[x, -t] = t := fun {x t} ht0 ht1 ↦ by
    dsimp only [s]
    split_ifs with h1 h2
    · have := congrArg (· 1) h1; change -t = -1 at this; linarith
    · simp
    · exfalso; exact h2 (by simp [ht0])
  have h_top_s : s !₂[0, 1] = 1 := by
    dsimp only [s]; split_ifs with h1 h2
    · have := congrArg (· 1) h1; norm_num at this
    · change (!₂[(0 : ℝ), 1]) 1 < 0 at h2; norm_num at h2
    · rfl
  have hgap_zero : sInf {r : ℝ | ∃ p ∈ S, s p ≠ 0 ∧ r = s p - 0} = 0 := by
    refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
      ⟨1, !₂[0, 1], h_top_mem, by simp [h_top_s], by simp [h_top_s]⟩
      (by rintro _ ⟨p, hp, _, rfl⟩; linarith [hs_nn p hp]) fun ε hε ↦ ?_
    let t : ℝ := min (1 / 2) (ε / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    have hq_S : (!₂[Real.sqrt (1 - t ^ 2), -t]) ∈ S := by
      rw [hS_eq]; simpa using mem_sphere_sqrt_sub (one_pow 2) (by nlinarith)
    have hqs : s !₂[Real.sqrt (1 - t ^ 2), -t] = t := hs_neg ht_pos (by linarith)
    refine ⟨t, ⟨_, hq_S, by rw [hqs]; exact ht_pos.ne', by rw [hqs, sub_zero]⟩, ?_⟩
    linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
  have henv0 : convexEnvelopeOf S s 0 = 0 := by
    have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := mem_closedBall_zero_iff.mpr (by norm_num)
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_convexEnvelopeOf_of_mem (IsConvexMinorantOf.const hs_nn) (by rwa [hK_eq]))
    rw [zero_add]
    let η : ℝ := min (1 / 2) (ε / 4)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_le : η ≤ 1 / 2 := min_le_left _ _
    let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun
      | 0 => !₂[Real.sqrt (1 - η ^ 2), -η] | 1 => !₂[-Real.sqrt (1 - η ^ 2), -η] | 2 => !₂[0, 1]
    let w : Fin 3 → ℝ := fun
      | 0 => 1 / (2 * (1 + η)) | 1 => 1 / (2 * (1 + η)) | 2 => η / (1 + η)
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ ↦ by
      fin_cases i <;> positivity
    have hw1 : ∑ i : Fin 3, w i = 1 := by
      rw [Fin.sum_univ_three]; dsimp only [w]; field_simp; ring
    have hpS : ∀ i ∈ (Finset.univ : Finset (Fin 3)), p i ∈ S := fun i _ ↦ by
      fin_cases i
      · rw [hS_eq]; simpa using mem_sphere_sqrt_sub (one_pow 2) (by nlinarith)
      · rw [hS_eq]
        simpa using mem_sphere_sqrt_sub (by norm_num : (-1 : ℝ) ^ 2 = 1) (by nlinarith)
      · exact h_top_mem
    have hcomb : ∑ i : Fin 3, w i • p i = 0 := by
      ext j; fin_cases j <;>
        simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply, w, p, Fin.zero_eta, Fin.mk_one]
      · change 1 / (2 * (1 + η)) * Real.sqrt (1 - η ^ 2) +
            1 / (2 * (1 + η)) * (-Real.sqrt (1 - η ^ 2)) + η / (1 + η) * 0 = 0
        ring
      · change 1 / (2 * (1 + η)) * (-η) + 1 / (2 * (1 + η)) * (-η) + η / (1 + η) * 1 = 0
        field_simp; ring
    have hsum_le : ∑ i : Fin 3, w i * s (p i) ≤ ε := by
      rw [Fin.sum_univ_three, show s (p 0) = η from hs_neg hη_pos (by linarith),
        show s (p 1) = η from hs_neg hη_pos (by linarith), show p 2 = !₂[0, 1] from rfl, h_top_s]
      dsimp only [w]
      rw [show 1 / (2 * (1 + η)) * η + 1 / (2 * (1 + η)) * η + η / (1 + η) * 1 =
          2 * η / (1 + η) by field_simp; ring, div_le_iff₀ (by positivity)]
      linarith [min_le_right (1 / 2 : ℝ) (ε / 4), mul_pos hε hη_pos]
    exact hsum_le.trans' <| by
      rw [← hcomb]; exact convexEnvelopeOf_le_sum_of_convexComb hb hw0 hw1 hpS
  have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ convexHull ℝ {p ∈ S | s p = 0} := by
    rw [hM_eq, convexHull_singleton, mem_singleton_iff]
    intro h; have := congrArg (· 1) h; norm_num at this
  refine ⟨hM_eq ▸ isClosed_singleton, hs_nn, hgap_zero, henv0, h0_not, fun h_eq ↦ ?_⟩
  exact h0_not (h_eq ▸ ⟨mem_closedBall_zero_iff.mpr (by norm_num), henv0⟩)

end Witnesses

end Convex
