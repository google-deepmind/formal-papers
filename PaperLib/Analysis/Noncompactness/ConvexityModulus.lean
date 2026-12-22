module

public import PaperLib.Analysis.Noncompactness.Kuratowski
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.Analysis.Convex.Uniform.Modulus

import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Classical Modulus and Characteristic of Noncompact Convexity

This module develops the classical Goebel–Sękowski / Banaś / Domínguez–López modulus of noncompact
convexity `Δ_{E,φ}(ε)` (`NormedSpace.noncompactConvexityModulus`) and its associated characteristic
of noncompact convexity `ε₀(E, φ)` (`NormedSpace.noncompactConvexityCharacteristic`) on real normed
spaces:

* `NormedSpace.noncompactConvexityModulus`, `NormedSpace.noncompactConvexityCharacteristic`:
  definitions, lower-bound characterization, monotonicity, and subsingleton boundary values.
* `NormedSpace.modulusOfConvexity_le_noncompactConvexityModulus_kuratowski`,
  `NormedSpace.noncompactConvexityModulus_kuratowski_le_istratescu`,
  `NormedSpace.noncompactConvexityModulus_istratescu_le_hausdorff`: classical comparison chain
  `δ_E(ε) ≤ Δ_{E,α}(ε) ≤ Δ_{E,β}(ε) ≤ Δ_{E,χ}(ε)` with `TauCeti.modulusOfConvexity`,
  `Metric.kuratowskiMeasure`, `Metric.istratescuNoncompactness`, and
  `Metric.hausdorffNoncompactness`.
* `NormedSpace.noncompactConvexityModulus_continuousOn_of_convexComb_ball`,
  `NormedSpace.noncompactConvexityModulus_hausdorff_continuousOn`: Banaś's continuity criterion
  under convex-combination ball addition and unconditional continuity of `Δ_{E,χ}` on `[0, 1)` in
  infinite-dimensional real normed spaces.

## Main declarations

* `NormedSpace.noncompactConvexityModulus`, `NormedSpace.noncompactConvexityCharacteristic`.
* `NormedSpace.noncompactConvexityModulus_def`,
  `NormedSpace.noncompactConvexityCharacteristic_def`,
  `NormedSpace.le_noncompactConvexityModulus_iff`,
  `NormedSpace.noncompactConvexityModulus_nonneg`,
  `NormedSpace.noncompactConvexityModulus_le_one`,
  `NormedSpace.noncompactConvexityModulus_le`,
  `NormedSpace.monotone_noncompactConvexityModulus`,
  `NormedSpace.noncompactConvexityCharacteristic_nonneg`,
  `NormedSpace.noncompactConvexityCharacteristic_le_closedBall`,
  `NormedSpace.noncompactConvexityModulus_of_subsingleton`,
  `NormedSpace.noncompactConvexityCharacteristic_of_subsingleton`.
* `NormedSpace.modulusOfConvexity_le_noncompactConvexityModulus_kuratowski`,
  `NormedSpace.noncompactConvexityModulus_kuratowski_le_istratescu`,
  `NormedSpace.noncompactConvexityModulus_istratescu_le_hausdorff`,
  `NormedSpace.noncompactConvexityModulus_continuousOn_of_convexComb_ball`,
  `NormedSpace.noncompactConvexityModulus_hausdorff_continuousOn`.

## References

* Amra Rekić-Vuković, Nermin Okičić, *Another look at the continuity of moduli of noncompact
  convexity*, arXiv:2111.12407 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NormedSpace

open Set Metric Bornology
open scoped Pointwise

section Definitions

/-- The Goebel–Sękowski modulus of noncompact convexity `Δ_{E,φ}(ε)` of a real normed space `E`
with respect to a functional `φ : Set E → ℝ`, defined as the infimal convex-hull distance deficit
`1 - infDist 0 (convexHull ℝ A)` over subsets `A ⊆ closedBall 0 1` with `ε < φ A` (capped at
`1`). -/
noncomputable def noncompactConvexityModulus (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) (ε : ℝ) : ℝ :=
  sInf (insert 1 {d : ℝ | ∃ A ⊆ Metric.closedBall (0 : E) 1,
    ε < φ A ∧ d = 1 - Metric.infDist 0 (convexHull ℝ A)})

/-- The characteristic of noncompact convexity `ε₀(E, φ)` associated with
`noncompactConvexityModulus` on `[0, φ (closedBall 0 1)]`. -/
noncomputable def noncompactConvexityCharacteristic (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) : ℝ :=
  sSup (insert 0 {ε : ℝ | ε ∈ Set.Icc 0 (φ (Metric.closedBall (0 : E) 1)) ∧
    noncompactConvexityModulus E φ ε = 0})

/-- Definitional unfolding of `NormedSpace.noncompactConvexityModulus`. -/
lemma noncompactConvexityModulus_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Set E → ℝ) (ε : ℝ) :
    noncompactConvexityModulus E φ ε =
      sInf (insert 1 {d : ℝ | ∃ A ⊆ Metric.closedBall (0 : E) 1,
        ε < φ A ∧ d = 1 - Metric.infDist 0 (convexHull ℝ A)}) :=
  rfl

/-- Definitional unfolding of `NormedSpace.noncompactConvexityCharacteristic`. -/
lemma noncompactConvexityCharacteristic_def (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) :
    noncompactConvexityCharacteristic E φ =
      sSup (insert 0 {ε : ℝ | ε ∈ Set.Icc 0 (φ (Metric.closedBall (0 : E) 1)) ∧
        noncompactConvexityModulus E φ ε = 0}) :=
  rfl

end Definitions

section BasicAPI

private lemma infDist_convexHull_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hA : A ⊆ Metric.closedBall (0 : E) 1) :
    Metric.infDist 0 (convexHull ℝ A) ≤ 1 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · exact (Metric.infDist_le_dist_of_mem (subset_convexHull ℝ A ha)).trans
      (by simpa [dist_zero_left] using hA ha)

private lemma noncompactConvexityModulus_bddBelow (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) (ε : ℝ) :
    BddBelow (insert 1 {d : ℝ | ∃ A ⊆ Metric.closedBall (0 : E) 1,
      ε < φ A ∧ d = 1 - Metric.infDist 0 (convexHull ℝ A)}) := by
  refine ⟨0, ?_⟩
  rintro d (rfl | ⟨A, hA, -, rfl⟩)
  · exact zero_le_one
  · exact sub_nonneg.mpr (infDist_convexHull_le_one hA)

/-- Characterization of lower bounds for `noncompactConvexityModulus`. -/
theorem le_noncompactConvexityModulus_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Set E → ℝ} {ε a : ℝ} :
    a ≤ noncompactConvexityModulus E φ ε ↔ a ≤ 1 ∧
      ∀ A ⊆ Metric.closedBall (0 : E) 1, ε < φ A →
        a ≤ 1 - Metric.infDist 0 (convexHull ℝ A) := by
  rw [noncompactConvexityModulus_def,
    le_csInf_iff (noncompactConvexityModulus_bddBelow E φ ε) (insert_nonempty _ _)]
  constructor
  · intro h
    exact ⟨h 1 (mem_insert _ _), fun A hA hφ ↦
      h _ (mem_insert_of_mem _ ⟨A, hA, hφ, rfl⟩)⟩
  · rintro ⟨ha, h⟩ d (rfl | ⟨A, hA, hφ, rfl⟩)
    exacts [ha, h A hA hφ]

/-- `noncompactConvexityModulus` is nonnegative. -/
theorem noncompactConvexityModulus_nonneg (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Set E → ℝ) (ε : ℝ) : 0 ≤ noncompactConvexityModulus E φ ε :=
  le_noncompactConvexityModulus_iff.mpr
    ⟨zero_le_one, fun _ hA _ ↦ sub_nonneg.mpr (infDist_convexHull_le_one hA)⟩

/-- `noncompactConvexityModulus` is at most `1`. -/
theorem noncompactConvexityModulus_le_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Set E → ℝ) (ε : ℝ) : noncompactConvexityModulus E φ ε ≤ 1 :=
  (le_noncompactConvexityModulus_iff.mp le_rfl).1

/-- Upper bound for `noncompactConvexityModulus` from any admissible subset of the closed unit
ball. -/
theorem noncompactConvexityModulus_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Set E → ℝ} {ε : ℝ} {A : Set E} (hA : A ⊆ Metric.closedBall (0 : E) 1)
    (hφ : ε < φ A) :
    noncompactConvexityModulus E φ ε ≤ 1 - Metric.infDist 0 (convexHull ℝ A) :=
  (le_noncompactConvexityModulus_iff.mp le_rfl).2 A hA hφ

/-- `noncompactConvexityModulus` is monotone in `ε`. -/
theorem monotone_noncompactConvexityModulus (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Set E → ℝ) : Monotone (noncompactConvexityModulus E φ) := fun ε₁ _ hε ↦
  le_noncompactConvexityModulus_iff.mpr
    ⟨noncompactConvexityModulus_le_one E φ ε₁,
      fun _ hA hφ ↦ noncompactConvexityModulus_le hA (hε.trans_lt hφ)⟩

/-- `noncompactConvexityCharacteristic` is nonnegative. -/
theorem noncompactConvexityCharacteristic_nonneg (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) :
    0 ≤ noncompactConvexityCharacteristic E φ := by
  refine Real.sSup_nonneg ?_
  rintro ε (rfl | ⟨hε, -⟩)
  exacts [le_rfl, hε.1]

/-- `noncompactConvexityCharacteristic` is bounded above by `max 0 (φ (closedBall 0 1))`. -/
theorem noncompactConvexityCharacteristic_le_closedBall (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Set E → ℝ) :
    noncompactConvexityCharacteristic E φ ≤ max 0 (φ (Metric.closedBall (0 : E) 1)) := by
  refine csSup_le (insert_nonempty 0 _) ?_
  rintro ε (rfl | ⟨hε, -⟩)
  exacts [le_max_left _ _, hε.2.trans (le_max_right _ _)]

/-- On a subsingleton normed space, `noncompactConvexityModulus` equals `1` for every `ε ≥ 0`. -/
@[simp]
theorem noncompactConvexityModulus_of_subsingleton (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] (φ : Set E → ℝ)
    [Metric.IsTopologicalMNC φ] {ε : ℝ} (hε : 0 ≤ ε) :
    noncompactConvexityModulus E φ ε = 1 := by
  refine le_antisymm (noncompactConvexityModulus_le_one E φ ε)
    (le_noncompactConvexityModulus_iff.mpr ⟨le_rfl, fun A hA hφ ↦ ?_⟩)
  have h0 : φ A = 0 :=
    (Metric.IsTopologicalMNC.eq_zero_iff (φ := φ) A
      (isBounded_closedBall.subset hA)).mpr
      (Set.subsingleton_of_subsingleton (s := A)).finite.isCompact.closure
  linarith

/-- On a subsingleton normed space, `noncompactConvexityCharacteristic` equals `0`. -/
@[simp]
theorem noncompactConvexityCharacteristic_of_subsingleton (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] (φ : Set E → ℝ)
    [Metric.IsTopologicalMNC φ] :
    noncompactConvexityCharacteristic E φ = 0 := by
  rw [noncompactConvexityCharacteristic_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (insert_nonempty 0 _) ?_
    fun y hy ↦ ⟨0, mem_insert 0 _, hy⟩
  rintro ε (rfl | ⟨hε, h0⟩)
  · exact le_rfl
  · have h1 := noncompactConvexityModulus_of_subsingleton E φ hε.1
    linarith

end BasicAPI

section ComparisonChain

/-- The classical Clarkson modulus of convexity is bounded above by the Kuratowski modulus of
noncompact convexity: `δ_E(ε) ≤ Δ_{E,α}(ε)`. -/
theorem modulusOfConvexity_le_noncompactConvexityModulus_kuratowski (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) :
    TauCeti.modulusOfConvexity E ε ≤
      noncompactConvexityModulus E Metric.kuratowskiMeasure ε := by
  refine le_noncompactConvexityModulus_iff.mpr
    ⟨TauCeti.modulusOfConvexity_le_one E ε, fun A hA hα ↦ ?_⟩
  rcases lt_or_ge ε 0 with hε | hε
  · rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [convexHull_empty, Metric.infDist_empty, sub_zero]
      exact TauCeti.modulusOfConvexity_le_one E ε
    · have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hA hx
      have hxx : ε ≤ ‖x - x‖ := by simpa using hε.le
      have hmod := TauCeti.modulusOfConvexity_le E hx1 hx1 hxx
      have hmid : 1 - ‖x + x‖ / 2 = 1 - ‖x‖ := by
        rw [← two_smul ℝ x, norm_smul, Real.norm_of_nonneg zero_le_two,
          mul_div_cancel_left₀ _ two_ne_zero]
      have hinf : Metric.infDist 0 (convexHull ℝ A) ≤ ‖x‖ := by
        simpa [dist_zero_left] using
          Metric.infDist_le_dist_of_mem (x := 0) (subset_convexHull ℝ A hx)
      linarith
  · have hnot : ¬ ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ ε := fun hdiam ↦
      hα.not_ge ((Metric.kuratowskiMeasure_le_diam A).trans
        (Metric.diam_le_of_forall_dist_le hε hdiam))
    push Not at hnot
    obtain ⟨x, hx, y, hy, hxy⟩ := hnot
    have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hA hx
    have hy1 : ‖y‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hA hy
    have hmod := TauCeti.modulusOfConvexity_le E hx1 hy1 (by simpa [dist_eq_norm] using hxy.le)
    have hmid_mem : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ convexHull ℝ A :=
      convex_convexHull ℝ A (subset_convexHull ℝ A hx) (subset_convexHull ℝ A hy)
        (by norm_num) (by norm_num) (by norm_num)
    have hmid_norm : dist (0 : E) ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = ‖x + y‖ / 2 := by
      rw [dist_zero_left, ← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num),
        one_div, inv_mul_eq_div]
    have hinf : Metric.infDist 0 (convexHull ℝ A) ≤ ‖x + y‖ / 2 :=
      hmid_norm ▸ Metric.infDist_le_dist_of_mem hmid_mem
    linarith

private lemma noncompactConvexityModulus_le_of_le (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ₁ φ₂ : Set E → ℝ}
    (hφ : ∀ A ⊆ Metric.closedBall (0 : E) 1, φ₁ A ≤ φ₂ A) (ε : ℝ) :
    noncompactConvexityModulus E φ₂ ε ≤ noncompactConvexityModulus E φ₁ ε :=
  le_noncompactConvexityModulus_iff.mpr
    ⟨noncompactConvexityModulus_le_one E φ₂ ε,
      fun A hA hε ↦ noncompactConvexityModulus_le hA (lt_of_lt_of_le hε (hφ A hA))⟩

/-- Comparison between the Goebel–Sękowski moduli for Kuratowski and Istrăţescu measures:
`Δ_{E,α}(ε) ≤ Δ_{E,β}(ε)`. -/
theorem noncompactConvexityModulus_kuratowski_le_istratescu (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) :
    noncompactConvexityModulus E Metric.kuratowskiMeasure ε ≤
      noncompactConvexityModulus E Metric.istratescuNoncompactness ε :=
  noncompactConvexityModulus_le_of_le E
    (fun _ hA ↦ Metric.istratescuNoncompactness_le_kuratowskiMeasure
      (isBounded_closedBall.subset hA)) ε

/-- Comparison between the Goebel–Sękowski moduli for Istrăţescu and Hausdorff measures:
`Δ_{E,β}(ε) ≤ Δ_{E,χ}(ε)`. -/
theorem noncompactConvexityModulus_istratescu_le_hausdorff (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) :
    noncompactConvexityModulus E Metric.istratescuNoncompactness ε ≤
      noncompactConvexityModulus E Metric.hausdorffNoncompactness ε :=
  noncompactConvexityModulus_le_of_le E
    (fun _ hA ↦ Metric.hausdorffNoncompactness_le_istratescuNoncompactness
      (isBounded_closedBall.subset hA)) ε

end ComparisonChain

section Continuity

private lemma exists_mem_closedBall_lt_of_noncompactConvexityModulus_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ} {ε r : ℝ}
    (hball : ε < φ (Metric.closedBall (0 : E) 1))
    (hr : noncompactConvexityModulus E φ ε < r) :
    ∃ A ⊆ Metric.closedBall (0 : E) 1, ε < φ A ∧
      1 - Metric.infDist 0 (convexHull ℝ A) < r := by
  rcases lt_or_ge 1 r with h1r | hr1
  · exact ⟨Metric.closedBall (0 : E) 1, Subset.rfl, hball,
      (sub_le_self 1 Metric.infDist_nonneg).trans_lt h1r⟩
  · obtain ⟨d, hd_mem, hdr⟩ := (csInf_lt_iff (noncompactConvexityModulus_bddBelow E φ ε)
      (insert_nonempty _ _)).mp hr
    rcases hd_mem with rfl | ⟨A, hA, hφA, rfl⟩
    · exact False.elim (hdr.not_ge hr1)
    · exact ⟨A, hA, hφA, hdr⟩

private lemma noncompactConvexityModulus_continuousWithinAt_Ici_of_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ}
    {ε₀ : ℝ} (hball : ε₀ < φ (Metric.closedBall (0 : E) 1)) :
    ContinuousWithinAt (noncompactConvexityModulus E φ) (Set.Ici ε₀) ε₀ := by
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  obtain ⟨A, hA, hφA, hlt⟩ :=
    exists_mem_closedBall_lt_of_noncompactConvexityModulus_lt hball (lt_add_of_pos_right _ hη)
  refine ⟨φ A - ε₀, sub_pos.mpr hφA, fun ε hε hdist ↦ ?_⟩
  have hε_lt : ε < φ A := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hε)] at hdist
    linarith
  have hmono : noncompactConvexityModulus E φ ε₀ ≤ noncompactConvexityModulus E φ ε :=
    monotone_noncompactConvexityModulus E φ hε
  have hupper : noncompactConvexityModulus E φ ε ≤ 1 - Metric.infDist 0 (convexHull ℝ A) :=
    noncompactConvexityModulus_le hA hε_lt
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmono)]
  linarith

private lemma infDist_convexHull_convexComb_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Set E} (hA : A ⊆ Metric.closedBall (0 : E) 1) (hAne : A.Nonempty)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Metric.infDist 0 (convexHull ℝ A) - 2 * t ≤
      Metric.infDist 0 (convexHull ℝ ((1 - t) • A + t • Metric.closedBall (0 : E) 1)) := by
  set Astar : Set E := (1 - t) • A + t • Metric.closedBall (0 : E) 1
  have hAstar_ne : (convexHull ℝ Astar).Nonempty :=
    ((hAne.smul_set).add (Metric.nonempty_closedBall.mpr zero_le_one).smul_set).convexHull
  refine (Metric.le_infDist hAstar_ne).mpr fun z hz ↦ ?_
  have hconv_sub : convexHull ℝ Astar ⊆
      (1 - t) • convexHull ℝ A + t • Metric.closedBall (0 : E) 1 := by
    refine convexHull_min ?_
      (((convex_convexHull ℝ A).smul (1 - t)).add
        ((convex_closedBall (0 : E) 1).smul t))
    exact Set.add_subset_add (Set.smul_set_mono (subset_convexHull ℝ A)) Subset.rfl
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩ := hconv_sub hz
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hx_norm : ‖x‖ ≤ 1 := by
    have hcx : convexHull ℝ A ⊆ Metric.closedBall (0 : E) 1 :=
      convexHull_min hA (convex_closedBall (0 : E) 1)
    simpa [mem_closedBall_zero_iff] using hcx hx
  have hv_norm : ‖v‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hv
  have hd_le_x : Metric.infDist 0 (convexHull ℝ A) ≤ ‖x‖ := by
    simpa [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := 0) hx
  have hd_le_one : Metric.infDist 0 (convexHull ℝ A) ≤ 1 := hd_le_x.trans hx_norm
  have hnorm_ge : ‖(1 - t) • x‖ - ‖t • v‖ ≤ ‖(1 - t) • x + t • v‖ := by
    have htri := norm_add_le ((1 - t) • x + t • v) (-(t • v))
    rw [add_neg_cancel_right, norm_neg] at htri
    linarith
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0] at hnorm_ge
  rw [dist_zero_left]
  nlinarith

private lemma noncompactConvexityModulus_continuousOn_of_empty_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ} (hφ0 : φ ∅ = 0)
    (hcomb : ∀ A ⊆ Metric.closedBall (0 : E) 1, A.Nonempty → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * φ A + t * φ (Metric.closedBall (0 : E) 1) ≤
        φ ((1 - t) • A + t • Metric.closedBall (0 : E) 1)) :
    ContinuousOn (noncompactConvexityModulus E φ)
      (Set.Ico 0 (φ (Metric.closedBall (0 : E) 1))) := by
  set M := φ (Metric.closedBall (0 : E) 1)
  intro ε₀ hε₀
  rcases eq_or_lt_of_le hε₀.1 with rfl | hε₀_pos
  · exact (noncompactConvexityModulus_continuousWithinAt_Ici_of_lt hε₀.2).mono
      Set.Ico_subset_Ici_self
  · rw [Metric.continuousWithinAt_iff]
    intro η hη
    obtain ⟨δ₁, hδ₁, hright⟩ := Metric.continuousWithinAt_iff.mp
      (noncompactConvexityModulus_continuousWithinAt_Ici_of_lt hε₀.2) η hη
    have hM_sub : 0 < M - ε₀ := sub_pos.mpr hε₀.2
    set δ₂ := min ε₀ ((η / 4) * (M - ε₀))
    have hδ₂ : 0 < δ₂ := lt_min hε₀_pos (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε hdist ↦ ?_⟩
    rcases le_or_gt ε₀ ε with hge | hlt
    · exact hright hge (hdist.trans_le (min_le_left δ₁ δ₂))
    · have hε_gt : ε₀ - δ₂ < ε := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub] at hdist
        linarith [min_le_right δ₁ δ₂]
      have hε_pos : 0 < ε := lt_of_le_of_lt (sub_nonneg.mpr (min_le_left _ _)) hε_gt
      obtain ⟨A, hA, hφA, hA_lt⟩ := exists_mem_closedBall_lt_of_noncompactConvexityModulus_lt
        hε.2 (lt_add_of_pos_right (noncompactConvexityModulus E φ ε) (half_pos hη))
      have hAne : A.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty.mp hempty, hφ0] at hφA
        linarith
      have hMε_pos : 0 < M - ε := by linarith
      set t := (ε₀ - ε) / (M - ε)
      have ht_pos : 0 < t := div_pos (sub_pos.mpr hlt) hMε_pos
      have ht_lt : t < 1 := (div_lt_one hMε_pos).mpr (by linarith)
      have ht_bound : 2 * t < η / 2 := by
        have h1 : 2 * (ε₀ - ε) < 2 * ((η / 4) * (M - ε₀)) := by
          linarith [min_le_right ε₀ ((η / 4) * (M - ε₀))]
        have h2 : 2 * t = (2 * (ε₀ - ε)) / (M - ε) := by dsimp [t]; ring
        have h3 : (2 * (ε₀ - ε)) / (M - ε) < (2 * ((η / 4) * (M - ε₀))) / (M - ε) :=
          div_lt_div_of_pos_right h1 hMε_pos
        have h4 : (2 * ((η / 4) * (M - ε₀))) / (M - ε) ≤
            (2 * ((η / 4) * (M - ε₀))) / (M - ε₀) :=
          div_le_div_of_nonneg_left (by positivity) hM_sub (by linarith)
        have h5 : (2 * ((η / 4) * (M - ε₀))) / (M - ε₀) = η / 2 := by
          field_simp [hM_sub.ne']
          ring
        linarith
      set Astar : Set E := (1 - t) • A + t • Metric.closedBall (0 : E) 1
      have hAstar_sub : Astar ⊆ Metric.closedBall (0 : E) 1 := by
        rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
        have ha1 : ‖a‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hA ha
        have hv1 : ‖v‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hv
        rw [mem_closedBall_zero_iff]
        calc ‖(1 - t) • a + t • v‖
            ≤ ‖(1 - t) • a‖ + ‖t • v‖ := norm_add_le _ _
          _ = (1 - t) * ‖a‖ + t * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_lt.le),
              Real.norm_of_nonneg ht_pos.le]
          _ ≤ (1 - t) * 1 + t * 1 := add_le_add
            (mul_le_mul_of_nonneg_left ha1 (sub_nonneg.mpr ht_lt.le))
            (mul_le_mul_of_nonneg_left hv1 ht_pos.le)
          _ = 1 := by ring
      have hAstar_φ : ε₀ < φ Astar := by
        have hcombA := hcomb A hA hAne t ⟨ht_pos.le, ht_lt.le⟩
        have hltA : (1 - t) * ε + t * M < (1 - t) * φ A + t * M := by
          have h1t : 0 < 1 - t := sub_pos.mpr ht_lt
          gcongr
        have heq : (1 - t) * ε + t * M = ε₀ := by
          dsimp [t]
          field_simp [hMε_pos.ne']
          ring
        linarith
      have hdist_star := infDist_convexHull_convexComb_ball hA hAne ht_pos.le ht_lt.le
      have hmod_le : noncompactConvexityModulus E φ ε₀ ≤
          1 - Metric.infDist 0 (convexHull ℝ Astar) :=
        noncompactConvexityModulus_le hAstar_sub hAstar_φ
      have hmono : noncompactConvexityModulus E φ ε ≤ noncompactConvexityModulus E φ ε₀ :=
        monotone_noncompactConvexityModulus E φ hlt.le
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)] at hdist
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono)]
      linarith

/-- Banaś's continuity criterion: `noncompactConvexityModulus E φ` is continuous on
`[0, φ(closedBall 0 1))` whenever `φ` satisfies the convex-combination ball-addition inequality. -/
theorem noncompactConvexityModulus_continuousOn_of_convexComb_ball (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ}
    [Metric.IsTopologicalMNC φ]
    (hcomb : ∀ A ⊆ Metric.closedBall (0 : E) 1, A.Nonempty → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * φ A + t * φ (Metric.closedBall (0 : E) 1) ≤
        φ ((1 - t) • A + t • Metric.closedBall (0 : E) 1)) :
    ContinuousOn (noncompactConvexityModulus E φ)
      (Set.Ico 0 (φ (Metric.closedBall (0 : E) 1))) :=
  noncompactConvexityModulus_continuousOn_of_empty_eq_zero
    ((Metric.IsTopologicalMNC.eq_zero_iff (φ := φ) ∅ isBounded_empty).mpr
      (by simp)) hcomb

/-- In an infinite-dimensional real normed space, `noncompactConvexityModulus` for the Hausdorff
measure of noncompactness is continuous on `[0, 1)`. -/
theorem noncompactConvexityModulus_hausdorff_continuousOn (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hinf : ¬ FiniteDimensional ℝ E) :
    ContinuousOn (noncompactConvexityModulus E Metric.hausdorffNoncompactness) (Set.Ico 0 1) := by
  have hball : Metric.hausdorffNoncompactness (Metric.closedBall (0 : E) 1) = 1 :=
    Metric.hausdorffNoncompactness_closedBall_eq_one_of_not_finiteDimensional
      (𝕜 := ℝ) hinf (0 : E)
  rw [← hball]
  refine noncompactConvexityModulus_continuousOn_of_empty_eq_zero
    Metric.hausdorffNoncompactness_empty fun A hA hAne t ⟨ht0, ht1⟩ ↦ ?_
  rw [hball, mul_one]
  have hAbdd : IsBounded A := isBounded_closedBall.subset hA
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simp only [sub_self, zero_mul, zero_add, one_smul, Set.zero_smul_set hAne, hball]
    simp
  · have h1t : 0 < 1 - t := sub_pos.mpr ht_lt
    have hsmul_ne : ((1 - t) • A).Nonempty := hAne.smul_set
    have hsmul_bdd : IsBounded ((1 - t) • A) := by
      have hf : LipschitzWith ‖1 - t‖₊ (fun x : E ↦ (1 - t) • x) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
      simpa only [Set.image_smul] using hf.isBounded_image hAbdd
    rw [Metric.hausdorffNoncompactness_add_closedBall hinf hsmul_ne hsmul_bdd ht0,
      Metric.hausdorffNoncompactness_smul (1 - t) hAbdd,
      Real.norm_of_nonneg h1t.le]

end Continuity

end NormedSpace
