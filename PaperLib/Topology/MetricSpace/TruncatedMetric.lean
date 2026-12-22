/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Standard Truncated Bounded Metric $d^*(x, y) = \min(d(x, y), 1)$

This module defines the canonical type wrapper `Metric.TruncatedMetric Y` equipping any
pseudometric or metric space $(Y, d)$ with the standard truncated metric
$$d^*(x, y) = \min(d(x, y), 1),$$
together with its extended metric $ed^*(x, y) = \min(\mathrm{edist}(x, y), 1)$.
All results are proved under standard Lean axioms.

## Main definitions

- `Metric.TruncatedMetric` (`ofVal`, `val`, `equiv`): wrapper type around `Y` carrying the
  truncated metric.
- `Metric.TruncatedMetric.instPseudoEMetricSpace`,
  `Metric.TruncatedMetric.instPseudoMetricSpace`,
  `Metric.TruncatedMetric.instMetricSpace`,
  `Metric.TruncatedMetric.instBoundedSpace`: metric and boundedness instances.
- `Metric.TruncatedMetric.uniformEquiv`, `Metric.TruncatedMetric.toHomeomorph`: canonical
  uniform equivalence `TruncatedMetric Y ≃ᵤ Y` and homeomorphism `TruncatedMetric Y ≃ₜ Y`.

## Main results

- `Metric.TruncatedMetric.dist_lt_iff`, `Metric.TruncatedMetric.ediam_lt_iff`,
  `Metric.TruncatedMetric.ediam_le_iff`: small-scale distance and extended-diameter preservation
  for thresholds $\varepsilon \le 1/2$.
- `Metric.TruncatedMetric.instCompleteSpace`, `Metric.TruncatedMetric.instSeparableSpace`,
  `Metric.TruncatedMetric.instSecondCountableTopology`, `Metric.TruncatedMetric.instPolishSpace`:
  invariance of completeness, separability, second-countability, and Polishness.

## References

- J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000, ISBN 0-13-181629-2 (standard bounded
  metric $d^*(x, y) = \min(d(x, y), 1)$).
- R. Engelking, *General Topology*, Heldermann Verlag, 1989, ISBN 3-88538-006-4.
* Marek Balcerzak, Ľubica Holá, Olena Karlova, Piotr Szuca, *Borel 1 type mappings and the
  respective equi-families*, arXiv:2512.15912 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set TopologicalSpace Topology
open scoped ENNReal Uniformity

namespace Metric

universe u

/-- Wrapper type equipping a space `Y` with the standard truncated bounded metric
$d^*(x, y) = \min(d(x, y), 1)$. -/
structure TruncatedMetric (Y : Type u) where
  /-- Construct a point of `TruncatedMetric Y` from a point of `Y`. -/
  ofVal ::
  /-- Extract the underlying point of `Y`. -/
  val : Y

namespace TruncatedMetric

variable {Y : Type u}

/-- Extensionality for `TruncatedMetric Y`. -/
@[ext]
theorem ext {a b : TruncatedMetric Y} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

lemma val_ofVal (y : Y) : (ofVal y).val = y := rfl

@[simp, grind =]
lemma ofVal_val (a : TruncatedMetric Y) : ofVal a.val = a := rfl

/-- Canonical bijection between `TruncatedMetric Y` and `Y`. -/
@[expose]
def equiv (Y : Type u) : TruncatedMetric Y ≃ Y where
  toFun := val
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl

lemma equiv_def (Y : Type u) : equiv Y = ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
lemma equiv_apply (a : TruncatedMetric Y) : equiv Y a = a.val := rfl

@[simp, grind =]
lemma equiv_symm_apply (y : Y) : (equiv Y).symm y = ofVal y := rfl

/-- `ofVal : Y → TruncatedMetric Y` is injective. -/
theorem ofVal_injective : Function.Injective (ofVal : Y → TruncatedMetric Y) :=
  (equiv Y).symm.injective

/-- `val : TruncatedMetric Y → Y` is injective. -/
theorem val_injective : Function.Injective (val : TruncatedMetric Y → Y) :=
  (equiv Y).injective

instance [Nonempty Y] : Nonempty (TruncatedMetric Y) :=
  Nonempty.map ofVal inferInstance

instance [Inhabited Y] : Inhabited (TruncatedMetric Y) :=
  ⟨ofVal default⟩

instance [Subsingleton Y] : Subsingleton (TruncatedMetric Y) :=
  ⟨fun a b ↦ ext (Subsingleton.elim a.val b.val)⟩

instance [Nontrivial Y] : Nontrivial (TruncatedMetric Y) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne Y
  ⟨⟨ofVal x, ofVal y, fun h ↦ hxy (congrArg val h)⟩⟩

instance [Countable Y] : Countable (TruncatedMetric Y) :=
  (equiv Y).countable_iff.mpr inferInstance

noncomputable instance instPseudoEMetricSpace [PseudoEMetricSpace Y] :
    PseudoEMetricSpace (TruncatedMetric Y) where
  edist a b := min (edist a.val b.val) 1
  edist_self a := by simp only [edist_self, zero_le, min_eq_left]
  edist_comm a b := by rw [edist_comm]
  edist_triangle a b c := by
    refine le_trans (min_le_min (edist_triangle a.val b.val c.val) le_rfl) ?_
    rcases le_total 1 (edist a.val b.val) with hu | hu
    · rw [min_eq_right hu]
      exact (min_le_right _ _).trans le_self_add
    · rcases le_total 1 (edist b.val c.val) with hv | hv
      · rw [min_eq_right hv]
        exact (min_le_right _ _).trans le_add_self
      · rw [min_eq_left hu, min_eq_left hv]
        exact min_le_left _ _

@[simp]
lemma edist_eq [PseudoEMetricSpace Y] (a b : TruncatedMetric Y) :
    (edist a b : ℝ≥0∞) = min (edist a.val b.val) 1 := rfl

/-- Extended distances in `TruncatedMetric Y` are bounded above by `1`. -/
theorem edist_le_one [PseudoEMetricSpace Y] (a b : TruncatedMetric Y) : edist a b ≤ 1 :=
  min_le_right _ _

/-- The extended diameter of `TruncatedMetric Y` is at most `1`. -/
theorem ediam_univ_le_one (Y : Type u) [PseudoEMetricSpace Y] :
    Metric.ediam (Set.univ : Set (TruncatedMetric Y)) ≤ 1 :=
  Metric.ediam_le fun a _ b _ ↦ edist_le_one a b

noncomputable instance instPseudoMetricSpace [PseudoMetricSpace Y] :
    PseudoMetricSpace (TruncatedMetric Y) :=
  PseudoEMetricSpace.toPseudoMetricSpaceOfDist
    (fun a b ↦ min (dist a.val b.val) 1)
    (fun _ _ ↦ le_min dist_nonneg zero_le_one)
    (fun a b ↦ by
      change min (edist a.val b.val) 1 = ENNReal.ofReal (min (dist a.val b.val) 1)
      rw [edist_dist, ENNReal.ofReal_min (dist a.val b.val) 1, ENNReal.ofReal_one])

@[simp]
lemma dist_eq [PseudoMetricSpace Y] (a b : TruncatedMetric Y) :
    (dist a b : ℝ) = min (dist a.val b.val) 1 := rfl

/-- Distances in `TruncatedMetric Y` are bounded above by `1`. -/
theorem dist_le_one [PseudoMetricSpace Y] (a b : TruncatedMetric Y) : dist a b ≤ 1 :=
  min_le_right _ _

instance instT0Space [MetricSpace Y] : T0Space (TruncatedMetric Y) := by
  refine (t0Space_iff_inseparable (TruncatedMetric Y)).mpr fun a b hab ↦ ?_
  have hed : min (edist a.val b.val) 1 = 0 := EMetric.inseparable_iff.mp hab
  have hval : edist a.val b.val = 0 := by
    rcases min_cases (edist a.val b.val) 1 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact h1.symm.trans hed
    · exact False.elim (one_ne_zero (h2.symm.trans hed))
  exact ext (edist_eq_zero.mp hval)

noncomputable instance instMetricSpace [MetricSpace Y] : MetricSpace (TruncatedMetric Y) :=
  MetricSpace.ofT0PseudoMetricSpace (TruncatedMetric Y)

noncomputable instance instBoundedSpace [PseudoMetricSpace Y] :
    BoundedSpace (TruncatedMetric Y) where
  bounded_univ := by
    rw [Metric.isBounded_iff_ediam_ne_top, ← lt_top_iff_ne_top]
    exact (ediam_univ_le_one Y).trans_lt ENNReal.one_lt_top

/-- `ofVal : Y → TruncatedMetric Y` is `1`-Lipschitz. -/
theorem lipschitzWith_ofVal [PseudoMetricSpace Y] :
    LipschitzWith 1 (ofVal : Y → TruncatedMetric Y) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [dist_eq, NNReal.coe_one, one_mul, min_le_left]

/-- `ofVal : Y → TruncatedMetric Y` is uniformly continuous. -/
theorem uniformContinuous_ofVal [PseudoMetricSpace Y] :
    UniformContinuous (ofVal : Y → TruncatedMetric Y) :=
  lipschitzWith_ofVal.uniformContinuous

/-- `val : TruncatedMetric Y → Y` is uniformly continuous. -/
theorem uniformContinuous_val [PseudoMetricSpace Y] :
    UniformContinuous (val : TruncatedMetric Y → Y) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun {a b} hab ↦ ?_⟩
  rw [dist_eq] at hab
  rcases lt_or_ge (dist a.val b.val) 1 with h1 | h1
  · rw [min_eq_left h1.le] at hab
    exact hab.trans_le (min_le_left _ _)
  · rw [min_eq_right h1] at hab
    linarith [min_le_right ε (1 / 2)]

/-- Canonical uniform equivalence `TruncatedMetric Y ≃ᵤ Y`. -/
@[expose]
def uniformEquiv (Y : Type u) [PseudoMetricSpace Y] : TruncatedMetric Y ≃ᵤ Y where
  toEquiv := equiv Y
  uniformContinuous_toFun := uniformContinuous_val
  uniformContinuous_invFun := uniformContinuous_ofVal

/-- Canonical homeomorphism `TruncatedMetric Y ≃ₜ Y`. -/
@[expose]
noncomputable def toHomeomorph (Y : Type u) [PseudoMetricSpace Y] : TruncatedMetric Y ≃ₜ Y :=
  (uniformEquiv Y).toHomeomorph

instance instCompleteSpace [PseudoMetricSpace Y] [CompleteSpace Y] :
    CompleteSpace (TruncatedMetric Y) :=
  (uniformEquiv Y).completeSpace_iff.mpr inferInstance

instance instSeparableSpace [PseudoMetricSpace Y] [SeparableSpace Y] :
    SeparableSpace (TruncatedMetric Y) :=
  (toHomeomorph Y).symm.surjective.denseRange.separableSpace (toHomeomorph Y).symm.continuous

instance instSecondCountableTopology [PseudoMetricSpace Y] [SecondCountableTopology Y] :
    SecondCountableTopology (TruncatedMetric Y) :=
  (toHomeomorph Y).isInducing.secondCountableTopology

instance instPolishSpace [PseudoMetricSpace Y] [PolishSpace Y] :
    PolishSpace (TruncatedMetric Y) :=
  (toHomeomorph Y).isClosedEmbedding.polishSpace

/-- For `ε ≤ 1 / 2`, strict `ε`-closeness in `TruncatedMetric Y` coincides with strict
`ε`-closeness in `Y`. -/
theorem dist_lt_iff [PseudoMetricSpace Y] {a b : TruncatedMetric Y} {ε : ℝ} (hε : ε ≤ 1 / 2) :
    dist a b < ε ↔ dist a.val b.val < ε := by
  rw [dist_eq]
  constructor
  · intro h
    rcases lt_or_ge (dist a.val b.val) 1 with h1 | h1
    · rwa [min_eq_left h1.le] at h
    · rw [min_eq_right h1] at h; linarith
  · intro h
    exact lt_of_le_of_lt (min_le_left _ _) h

/-- For `ε ≤ 1 / 2`, strict `ε`-smallness of extended diameter is preserved between `Y` and
`TruncatedMetric Y`. -/
theorem ediam_lt_iff [PseudoMetricSpace Y] {S : Set Y} {ε : ℝ} (hε : ε ≤ 1 / 2) :
    Metric.ediam (ofVal '' S) < ENNReal.ofReal ε ↔ Metric.ediam S < ENNReal.ofReal ε := by
  constructor
  · intro h
    refine lt_of_le_of_lt (Metric.ediam_le_iff.mpr fun x hx y hy ↦ ?_) h
    have hmem : edist (ofVal x) (ofVal y) ≤ Metric.ediam (ofVal '' S) :=
      Metric.edist_le_ediam_of_mem (mem_image_of_mem ofVal hx) (mem_image_of_mem ofVal hy)
    have hlt1 : edist (ofVal x) (ofVal y) < 1 :=
      (hmem.trans_lt h).trans_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith))
    rw [edist_eq] at hlt1
    rcases min_lt_iff.mp hlt1 with hx1 | h11
    · exact (min_eq_left hx1.le).symm.trans_le hmem
    · exact False.elim (lt_irrefl (1 : ℝ≥0∞) h11)
  · intro h
    refine lt_of_le_of_lt (Metric.ediam_le_iff.mpr ?_) h
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (min_le_left _ _).trans (Metric.edist_le_ediam_of_mem hx hy)

/-- For `0 ≤ ε ≤ 1 / 2`, non-strict `ε`-smallness of extended diameter is preserved between `Y` and
`TruncatedMetric Y`. -/
theorem ediam_le_iff [PseudoMetricSpace Y] {S : Set Y} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    Metric.ediam (ofVal '' S) ≤ ENNReal.ofReal ε ↔ Metric.ediam S ≤ ENNReal.ofReal ε := by
  simp only [Metric.ediam_le_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, edist_dist]
  constructor
  · intro h x hx y hy
    have h2 : dist (ofVal x) (ofVal y) ≤ ε :=
      (ENNReal.ofReal_le_ofReal_iff hε0).mp (h x hx y hy)
    rcases lt_or_ge (dist x y) 1 with h1 | h1
    · rw [dist_eq, min_eq_left h1.le] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hε0).mpr h2
    · rw [dist_eq, min_eq_right h1] at h2
      linarith
  · intro h x hx y hy
    have h2 : dist x y ≤ ε := (ENNReal.ofReal_le_ofReal_iff hε0).mp (h x hx y hy)
    exact (ENNReal.ofReal_le_ofReal_iff hε0).mpr ((min_le_left _ _).trans h2)

/-- Non-degenerate witness: `TruncatedMetric ℝ` is a nontrivial bounded Polish metric space that
truncates large Euclidean distances to `1` while preserving small distances. -/
theorem nontrivial_bounded_truncatedMetric_real :
    Nontrivial (TruncatedMetric ℝ) ∧ BoundedSpace (TruncatedMetric ℝ) ∧
      PolishSpace (TruncatedMetric ℝ) ∧
      dist (ofVal (0 : ℝ)) (ofVal 5) = 1 ∧ dist (ofVal (0 : ℝ)) (ofVal (1 / 4)) = 1 / 4 := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [dist_eq, Real.dist_eq]
    norm_num
  · rw [dist_eq, Real.dist_eq]
    norm_num

end TruncatedMetric

end Metric
