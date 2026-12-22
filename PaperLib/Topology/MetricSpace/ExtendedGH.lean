/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.ScaleStabilizer

/-!
# Extended Gromov–Hausdorff Distance: Close Pairs, Closure Invariance, and Diameter Bounds

Building on `Metric.IsMetricRealization` and `Metric.realizationEGHDist` from
`PaperLib.Topology.MetricSpace.ScaleStabilizer`, this module develops fundamental properties of the
extended Gromov–Hausdorff distance on arbitrary—possibly empty, noncompact, or unbounded—metric
spaces, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- nonemptiness transfer lemmas for `Metric.IsMetricRealization`,
- the canonical $c$-close-pair relation `Metric.closePairs` between subsets at Hausdorff extended
  distance $< c$ and its $2c$ distortion bound,
- universe-free ambient isometric bounds (`Metric.realizationEGHDist_le_hausdorffEDist` and
  `Metric.realizationEGHDist_le_hausdorffEDist_subset`),
- surjective-isometry invariance, closure invariance, and bounded-space finiteness for
  `Metric.realizationEGHDist`,
- the Burago–Burago–Ivanov diameter lower bounds for `Metric.correspondenceEGHDist` and
  `Metric.realizationEGHDist`, and
- concrete zero, positive, infinite, and finite unbounded separation witnesses.

## Main definitions

- `Metric.closePairs`: the $c$-close-pair relation
  $\{(a, b) \in A \times B : \mathrm{dist}(a, b) < c\}$ between subsets $A, B \subseteq X$ of a
  pseudometric space.

## Main results

- **Realization nonemptiness**: `Metric.IsMetricRealization.nonempty_left_iff`,
  `Metric.IsMetricRealization.nonempty_right_iff`, `Metric.IsMetricRealization.nonempty_left`,
  `Metric.IsMetricRealization.nonempty_right`.
- **Close-pair correspondences and distortion**: `Metric.closePairs_def`,
  `Metric.mem_closePairs_iff`, `Metric.isCorrespondence_closePairs`,
  `Metric.edistortion_closePairs_le`, `Metric.distortion_closePairs_le`.
- **Ambient bounds, isometry/closure invariance, and bounded finiteness**:
  `Metric.realizationEGHDist_le_hausdorffEDist`,
  `Metric.realizationEGHDist_le_hausdorffEDist_subset`, `Metric.realizationEGHDist_congr`,
  `Metric.realizationEGHDist_self_closure`, `Metric.realizationEGHDist_closure_left`,
  `Metric.realizationEGHDist_closure_right`, `Metric.realizationEGHDist_closure`,
  `Metric.realizationEGHDist_ne_top_of_boundedSpace`.
- **Burago–Burago–Ivanov diameter lower bounds**:
  `Metric.ediam_sub_le_two_mul_correspondenceEGHDist`,
  `Metric.ediam_sub_le_two_mul_realizationEGHDist`,
  `Metric.half_abs_diam_sub_le_realizationEGHDist`,
  `Metric.half_abs_diam_sub_le_toReal_realizationEGHDist`.
- **Concrete witnesses**: `Metric.realizationEGHDist_Icc_zero_one_one_two`,
  `Metric.realizationEGHDist_Icc_zero_one_zero_two_pos`,
  `Metric.realizationEGHDist_real_Icc_zero_one_eq_top`,
  `Metric.realizationEGHDist_nat_even_le_one`.

## References

- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics **33**, American Mathematical Society, Providence, RI, 2001, Chapter 7,
  `doi:10.1090/gsm/033`.
* I. N. Mikhailov, A. A. Tuzhilin, *When the Gromov-Hausdorff distance between
  finite-dimensional space and its subset is finite?*, arXiv:2411.13539 (2024) (source licensed
  under CC0 1.0).

## Tags

Gromov–Hausdorff distance, metric realization, correspondence, distortion, Hausdorff distance,
diameter
-/

public section

open scoped ENNReal NNReal
open Set

universe u u' v v' w

namespace Metric

section RealizationAndClosePairs

/-- Under a metric realization `IsMetricRealization X Y Z X' Y'`, `X` is nonempty if and only if
`X'` is nonempty. -/
theorem IsMetricRealization.nonempty_left_iff {X : Type u} {Y : Type v} {Z : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] {X' Y' : Set Z}
    (h : IsMetricRealization X Y Z X' Y') :
    Nonempty X ↔ X'.Nonempty := by
  obtain ⟨⟨e⟩, -⟩ := h
  exact ⟨fun ⟨x⟩ ↦ ⟨(e x).val, (e x).property⟩, fun ⟨x', hx'⟩ ↦ ⟨e.symm ⟨x', hx'⟩⟩⟩

/-- Under a metric realization `IsMetricRealization X Y Z X' Y'`, `Y` is nonempty if and only if
`Y'` is nonempty. -/
theorem IsMetricRealization.nonempty_right_iff {X : Type u} {Y : Type v} {Z : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] {X' Y' : Set Z}
    (h : IsMetricRealization X Y Z X' Y') :
    Nonempty Y ↔ Y'.Nonempty :=
  h.symm.nonempty_left_iff

/-- Under a metric realization `IsMetricRealization X Y Z X' Y'` with `X` nonempty, `X'` is
nonempty. -/
theorem IsMetricRealization.nonempty_left {X : Type u} {Y : Type v} {Z : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] {X' Y' : Set Z}
    (h : IsMetricRealization X Y Z X' Y') [Nonempty X] :
    X'.Nonempty :=
  h.nonempty_left_iff.mp inferInstance

/-- Under a metric realization `IsMetricRealization X Y Z X' Y'` with `Y` nonempty, `Y'` is
nonempty. -/
theorem IsMetricRealization.nonempty_right {X : Type u} {Y : Type v} {Z : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] {X' Y' : Set Z}
    (h : IsMetricRealization X Y Z X' Y') [Nonempty Y] :
    Y'.Nonempty :=
  h.nonempty_right_iff.mp inferInstance

/-- Relation of $c$-close pairs $\{(a, b) \in A \times B : \mathrm{dist}(a, b) < c\}$ between two
subsets $A, B \subseteq X$ of a pseudometric space. -/
@[expose] def closePairs {X : Type*} [PseudoMetricSpace X] (A B : Set X) (c : ℝ) : Set (A × B) :=
  {p | dist (p.1 : X) (p.2 : X) < c}

/-- Equational unfolding of `Metric.closePairs`. -/
theorem closePairs_def {X : Type*} [PseudoMetricSpace X] (A B : Set X) (c : ℝ) :
    closePairs A B c = {p | dist (p.1 : X) (p.2 : X) < c} :=
  rfl

/-- Membership characterization for `Metric.closePairs`. -/
@[simp, grind =]
theorem mem_closePairs_iff {X : Type*} [PseudoMetricSpace X] {A B : Set X} {c : ℝ}
    {p : A × B} :
    p ∈ closePairs A B c ↔ dist (p.1 : X) (p.2 : X) < c :=
  Iff.rfl

/-- If $A, B \subseteq X$ satisfy `hausdorffEDist A B < ENNReal.ofReal c`, then $0 < c$ and
`closePairs A B c` is a metric correspondence between the subspaces $A$ and $B$. -/
theorem isCorrespondence_closePairs {X : Type*} [PseudoMetricSpace X] {A B : Set X} {c : ℝ}
    (h : hausdorffEDist A B < ENNReal.ofReal c) :
    IsCorrespondence (closePairs A B c) := by
  have hc : 0 < c := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
  refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨y, hy, hdy⟩ := exists_edist_lt_of_hausdorffEDist_lt a.property h
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hc] at hdy
    exact ⟨⟨y, hy⟩, hdy⟩
  · have h' : hausdorffEDist B A < ENNReal.ofReal c := by rwa [hausdorffEDist_comm]
    obtain ⟨x, hx, hdx⟩ := exists_edist_lt_of_hausdorffEDist_lt b.property h'
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hc, dist_comm] at hdx
    exact ⟨⟨x, hx⟩, hdx⟩

/-- The extended distortion of `closePairs A B c` is at most `ENNReal.ofReal (2 * c)`. -/
theorem edistortion_closePairs_le {X : Type*} [PseudoMetricSpace X] (A B : Set X) (c : ℝ) :
    edistortion (closePairs A B c) ≤ ENNReal.ofReal (2 * c) := by
  rw [edistortion_le_iff]
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂
  rw [mem_closePairs_iff] at h₁ h₂
  have habs : |dist a₁ a₂ - dist b₁ b₂| ≤ 2 * c := by
    rw [Subtype.dist_eq, Subtype.dist_eq, abs_sub_le_iff]
    constructor
    · linarith [dist_triangle4 (a₁ : X) (b₁ : X) (b₂ : X) (a₂ : X), dist_comm (b₂ : X) (a₂ : X)]
    · linarith [dist_triangle4 (b₁ : X) (a₁ : X) (a₂ : X) (b₂ : X), dist_comm (b₁ : X) (a₁ : X)]
  calc
    edist (dist a₁ a₂) (dist b₁ b₂) = ENNReal.ofReal |dist a₁ a₂ - dist b₁ b₂| := by
      rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (2 * c) := ENNReal.ofReal_le_ofReal habs

/-- When $0 \le c$, the real distortion of `closePairs A B c` is at most `2 * c`. -/
theorem distortion_closePairs_le {X : Type*} [PseudoMetricSpace X] (A B : Set X) {c : ℝ}
    (hc : 0 ≤ c) :
    distortion (closePairs A B c) ≤ 2 * c := by
  rw [distortion_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (edistortion_closePairs_le A B c)

end RealizationAndClosePairs

section AmbientAndClosureProperties

/-- Ambient isometric coupling bound: for any isometries $f : X \to Z$ and $g : Y \to Z$ into a
pseudometric space $Z$ of arbitrary universe,
`realizationEGHDist X Y ≤ hausdorffEDist (Set.range f) (Set.range g)`. -/
theorem realizationEGHDist_le_hausdorffEDist {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [PseudoMetricSpace Z] {f : X → Z} {g : Y → Z}
    (hf : Isometry f) (hg : Isometry g) :
    realizationEGHDist X Y ≤ hausdorffEDist (Set.range f) (Set.range g) :=
  realizationEGHDist_le_of_isMetricRealization (IsMetricRealization.of_isometry hf hg)

/-- Subset specialization: for any subsets $A, B \subseteq Z$ of a metric space $Z$,
`realizationEGHDist A B ≤ hausdorffEDist A B`. -/
theorem realizationEGHDist_le_hausdorffEDist_subset {Z : Type w} [MetricSpace Z] (A B : Set Z) :
    realizationEGHDist A B ≤ hausdorffEDist A B := by
  simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
    realizationEGHDist_le_hausdorffEDist (isometry_subtypeVal : Isometry ((↑) : A → Z))
      (isometry_subtypeVal : Isometry ((↑) : B → Z))

private lemma realizationEGHDist_congr_le {A : Type u} {A' : Type u'} {B : Type v} {B' : Type v'}
    [MetricSpace A] [MetricSpace A'] [MetricSpace B] [MetricSpace B']
    (eA : A ≃ᵢ A') (eB : B ≃ᵢ B') :
    realizationEGHDist A B ≤ realizationEGHDist A' B' := by
  rw [realizationEGHDist_eq_iInf_hausdorffEDist A' B']
  exact le_iInf fun M ↦ realizationEGHDist_le_of_isMetricRealization
    ⟨⟨eA.trans M.isoX⟩, ⟨eB.trans M.isoY⟩⟩

/-- Invariance of `Metric.realizationEGHDist` under surjective isometries across arbitrary
universes. -/
theorem realizationEGHDist_congr {X : Type u} {X' : Type u'} {Y : Type v} {Y' : Type v'}
    [MetricSpace X] [MetricSpace X'] [MetricSpace Y] [MetricSpace Y']
    (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y') :
    realizationEGHDist X Y = realizationEGHDist X' Y' :=
  le_antisymm (realizationEGHDist_congr_le eX eY)
    (realizationEGHDist_congr_le eX.symm eY.symm)

/-- The extended Gromov–Hausdorff distance between a subset $X \subseteq Z$ and its closure
$\overline{X}$ vanishes. -/
@[simp]
theorem realizationEGHDist_self_closure {Z : Type*} [MetricSpace Z] (X : Set Z) :
    realizationEGHDist X (closure X) = 0 :=
  nonpos_iff_eq_zero.mp ((realizationEGHDist_le_hausdorffEDist_subset X (closure X)).trans_eq
    hausdorffEDist_self_closure)

/-- Replacing the left subset $X \subseteq Z$ by its closure preserves `Metric.realizationEGHDist`.
-/
@[simp]
theorem realizationEGHDist_closure_left {Z : Type*} [MetricSpace Z] (X Y : Set Z) :
    realizationEGHDist (closure X) Y = realizationEGHDist X Y := by
  refine le_antisymm ?_ ?_
  · calc
      realizationEGHDist (closure X) Y ≤
          realizationEGHDist (closure X) X + realizationEGHDist X Y :=
        realizationEGHDist_triangle _ _ _
      _ = realizationEGHDist X Y := by
        rw [realizationEGHDist_comm, realizationEGHDist_self_closure, zero_add]
  · calc
      realizationEGHDist X Y ≤
          realizationEGHDist X (closure X) + realizationEGHDist (closure X) Y :=
        realizationEGHDist_triangle _ _ _
      _ = realizationEGHDist (closure X) Y := by
        rw [realizationEGHDist_self_closure, zero_add]

/-- Replacing the right subset $Y \subseteq Z$ by its closure preserves `Metric.realizationEGHDist`.
-/
@[simp]
theorem realizationEGHDist_closure_right {Z : Type*} [MetricSpace Z] (X Y : Set Z) :
    realizationEGHDist X (closure Y) = realizationEGHDist X Y := by
  rw [realizationEGHDist_comm, realizationEGHDist_closure_left, realizationEGHDist_comm]

/-- Closure invariance of `Metric.realizationEGHDist` on both arguments. -/
theorem realizationEGHDist_closure {Z : Type*} [MetricSpace Z] (X Y : Set Z) :
    realizationEGHDist (closure X) (closure Y) = realizationEGHDist X Y := by
  rw [realizationEGHDist_closure_left, realizationEGHDist_closure_right]

/-- Finiteness of `Metric.realizationEGHDist` between nonempty bounded metric spaces. -/
theorem realizationEGHDist_ne_top_of_boundedSpace (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [BoundedSpace X] [BoundedSpace Y] [Nonempty X] [Nonempty Y] :
    realizationEGHDist X Y ≠ ⊤ := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_def]
  have huniv : IsCorrespondence (Set.univ : Set (X × Y)) :=
    ⟨fun _ ↦ ⟨Classical.arbitrary Y, Set.mem_univ _⟩,
      fun _ ↦ ⟨Classical.arbitrary X, Set.mem_univ _⟩⟩
  have hle : (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) / 2 ≤
      edistortion (Set.univ : Set (X × Y)) / 2 := by
    gcongr
    exact iInf₂_le (Set.univ : Set (X × Y)) huniv
  exact ne_top_of_le_ne_top
    (ENNReal.div_ne_top (edistortion_ne_top_of_boundedSpace Set.univ) two_ne_zero) hle

end AmbientAndClosureProperties

section DiameterLowerBound

private lemma ediam_sub_le_edistortion {X : Type u} {Y : Type v} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {R : Set (X × Y)} (hR : IsCorrespondence R) :
    ediam (Set.univ : Set X) - ediam (Set.univ : Set Y) ≤ edistortion R := by
  rw [tsub_le_iff_right, ediam_le_iff]
  intro x₁ _ x₂ _
  obtain ⟨y₁, hy₁⟩ := hR.1 x₁
  obtain ⟨y₂, hy₂⟩ := hR.1 x₂
  have htri : dist x₁ x₂ ≤ |dist x₁ x₂ - dist y₁ y₂| + dist y₁ y₂ := by
    linarith [le_abs_self (dist x₁ x₂ - dist y₁ y₂)]
  calc
    edist x₁ x₂ = ENNReal.ofReal (dist x₁ x₂) := edist_dist x₁ x₂
    _ ≤ ENNReal.ofReal (|dist x₁ x₂ - dist y₁ y₂| + dist y₁ y₂) := ENNReal.ofReal_le_ofReal htri
    _ = ENNReal.ofReal |dist x₁ x₂ - dist y₁ y₂| + ENNReal.ofReal (dist y₁ y₂) :=
      ENNReal.ofReal_add (abs_nonneg _) dist_nonneg
    _ = edist (dist x₁ x₂) (dist y₁ y₂) + edist y₁ y₂ := by
      rw [edist_dist, Real.dist_eq, edist_dist]
    _ ≤ edistortion R + ediam (Set.univ : Set Y) :=
      add_le_add (edist_dist_le_edistortion hy₁ hy₂)
        (edist_le_ediam_of_mem (Set.mem_univ y₁) (Set.mem_univ y₂))

private lemma ediam_sub_le_two_mul_correspondenceEGHDist_left {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    ediam (Set.univ : Set X) - ediam (Set.univ : Set Y) ≤ 2 * correspondenceEGHDist X Y := by
  rw [correspondenceEGHDist_def, mul_comm,
    ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  exact le_iInf₂ fun R hR ↦ ediam_sub_le_edistortion hR

/-- Burago–Burago–Ivanov diameter lower bound for `Metric.correspondenceEGHDist`: the truncated
difference of extended diameters is bounded above by
$2\,\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, Y)$. -/
theorem ediam_sub_le_two_mul_correspondenceEGHDist {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    (ediam (Set.univ : Set X) - ediam (Set.univ : Set Y)) ⊔
        (ediam (Set.univ : Set Y) - ediam (Set.univ : Set X)) ≤
      2 * correspondenceEGHDist X Y := by
  refine sup_le ediam_sub_le_two_mul_correspondenceEGHDist_left ?_
  rw [correspondenceEGHDist_comm]
  exact ediam_sub_le_two_mul_correspondenceEGHDist_left

/-- Burago–Burago–Ivanov diameter lower bound for `Metric.realizationEGHDist`: the truncated
difference of extended diameters is bounded above by $2\,\mathrm{ed}_{\mathrm{GH}}(X, Y)$. -/
theorem ediam_sub_le_two_mul_realizationEGHDist {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] :
    (ediam (Set.univ : Set X) - ediam (Set.univ : Set Y)) ⊔
        (ediam (Set.univ : Set Y) - ediam (Set.univ : Set X)) ≤
      2 * realizationEGHDist X Y := by
  rw [realizationEGHDist_eq_correspondenceEGHDist]
  exact ediam_sub_le_two_mul_correspondenceEGHDist

/-- Half-diameter difference lower bound for `Metric.realizationEGHDist` when both spaces have
finite extended diameter. -/
theorem half_abs_diam_sub_le_realizationEGHDist {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y]
    (hX : ediam (Set.univ : Set X) ≠ ⊤) (hY : ediam (Set.univ : Set Y) ≠ ⊤) :
    ENNReal.ofReal (|diam (Set.univ : Set X) - diam (Set.univ : Set Y)| / 2) ≤
      realizationEGHDist X Y := by
  have hle : ENNReal.ofReal |diam (Set.univ : Set X) - diam (Set.univ : Set Y)| ≤
      2 * realizationEGHDist X Y := by
    rcases le_total (diam (Set.univ : Set Y)) (diam (Set.univ : Set X)) with hYX | hXY
    · rw [abs_of_nonneg (sub_nonneg.mpr hYX), ENNReal.ofReal_sub _ diam_nonneg, Metric.diam,
        Metric.diam, ENNReal.ofReal_toReal hX, ENNReal.ofReal_toReal hY]
      exact le_sup_left.trans ediam_sub_le_two_mul_realizationEGHDist
    · rw [abs_of_nonpos (sub_nonpos.mpr hXY), neg_sub, ENNReal.ofReal_sub _ diam_nonneg,
        Metric.diam, Metric.diam, ENNReal.ofReal_toReal hY, ENNReal.ofReal_toReal hX]
      exact le_sup_right.trans ediam_sub_le_two_mul_realizationEGHDist
  calc
    ENNReal.ofReal (|diam (Set.univ : Set X) - diam (Set.univ : Set Y)| / 2)
      = ENNReal.ofReal |diam (Set.univ : Set X) - diam (Set.univ : Set Y)| / 2 := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (abs_nonneg _),
          ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ← div_eq_mul_inv]
    _ ≤ (2 * realizationEGHDist X Y) / 2 := by gcongr
    _ = realizationEGHDist X Y := by
      rw [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

/-- Real-valued half-diameter difference lower bound when both diameters and
`Metric.realizationEGHDist X Y` are finite. -/
theorem half_abs_diam_sub_le_toReal_realizationEGHDist {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y]
    (hX : ediam (Set.univ : Set X) ≠ ⊤) (hY : ediam (Set.univ : Set Y) ≠ ⊤)
    (hgh : realizationEGHDist X Y ≠ ⊤) :
    |diam (Set.univ : Set X) - diam (Set.univ : Set Y)| / 2 ≤
      (realizationEGHDist X Y).toReal := by
  simpa only [ENNReal.toReal_ofReal (by positivity :
      0 ≤ |diam (Set.univ : Set X) - diam (Set.univ : Set Y)| / 2)] using
    ENNReal.toReal_mono hgh (half_abs_diam_sub_le_realizationEGHDist hX hY)

end DiameterLowerBound

section Witnesses

/-- The compact intervals $[0, 1]$ and $[1, 2]$ in $\mathbb{R}$ have extended Gromov–Hausdorff
distance zero. -/
theorem realizationEGHDist_Icc_zero_one_one_two :
    realizationEGHDist (Set.Icc (0 : ℝ) 1) (Set.Icc (1 : ℝ) 2) = 0 := by
  let _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  let _ : Nonempty (Set.Icc (1 : ℝ) 2) := ⟨⟨1, by norm_num⟩⟩
  rw [GromovHausdorff.realizationEGHDist_eq_ofReal_ghDist,
    GromovHausdorff.ghDist_Icc_zero_one_one_two, ENNReal.ofReal_zero]

/-- The compact intervals $[0, 1]$ and $[0, 2]$ in $\mathbb{R}$ have strictly positive extended
Gromov–Hausdorff distance. -/
theorem realizationEGHDist_Icc_zero_one_zero_two_pos :
    0 < realizationEGHDist (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 2) := by
  let _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  let _ : Nonempty (Set.Icc (0 : ℝ) 2) := ⟨⟨0, by norm_num⟩⟩
  rw [GromovHausdorff.realizationEGHDist_eq_ofReal_ghDist, ENNReal.ofReal_pos]
  exact GromovHausdorff.ghDist_Icc_zero_one_zero_two_pos

/-- The unbounded line $\mathbb{R}$ and the bounded interval $[0, 1]$ have infinite extended
Gromov–Hausdorff distance. -/
theorem realizationEGHDist_real_Icc_zero_one_eq_top :
    realizationEGHDist ℝ (Set.Icc (0 : ℝ) 1) = ⊤ := by
  have hIcc : ediam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ≠ ⊤ :=
    BoundedSpace.bounded_univ.ediam_ne_top
  have hR : ediam (Set.univ : Set ℝ) = ⊤ := ediam_univ_of_noncompact
  have hbound := ediam_sub_le_two_mul_realizationEGHDist (X := ℝ) (Y := Set.Icc (0 : ℝ) 1)
  have htop : ⊤ ≤ 2 * realizationEGHDist ℝ (Set.Icc (0 : ℝ) 1) := by
    have htop_sub : (⊤ : ℝ≥0∞) - ediam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = ⊤ :=
      ENNReal.top_sub hIcc
    rw [hR, htop_sub] at hbound
    exact le_sup_left.trans hbound
  by_contra hne
  exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hne (top_unique htop)

/-- Equipping $\mathbb{N}$ with its Euclidean metric induced from $\mathbb{R}$, the extended
Gromov–Hausdorff distance between $\mathbb{N}$ and the even naturals $\{n \in \mathbb{N} :
\mathrm{Even}\; n\}$ is at most $1$. -/
theorem realizationEGHDist_nat_even_le_one :
    realizationEGHDist ℕ {n : ℕ | Even n} ≤ 1 := by
  have hle : realizationEGHDist ℕ {n : ℕ | Even n} ≤
      hausdorffEDist (Set.range (id : ℕ → ℕ)) (Set.range ((↑) : {n : ℕ | Even n} → ℕ)) :=
    realizationEGHDist_le_hausdorffEDist isometry_id isometry_subtypeVal
  refine hle.trans (hausdorffEDist_le_of_mem_edist ?_ ?_)
  · rintro _ ⟨n, rfl⟩
    by_cases hn : Even n
    · exact ⟨n, ⟨⟨n, hn⟩, rfl⟩, by simp⟩
    · have hn1 : Even (n + 1) := (Nat.not_even_iff_odd.mp hn).add_one
      refine ⟨n + 1, ⟨⟨n + 1, hn1⟩, rfl⟩, ?_⟩
      rw [edist_dist, Nat.dist_eq]
      norm_num
  · rintro _ ⟨⟨n, _⟩, rfl⟩
    exact ⟨n, ⟨n, rfl⟩, by simp⟩

end Witnesses

end Metric
