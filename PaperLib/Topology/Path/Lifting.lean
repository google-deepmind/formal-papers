module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Partial Path Lifting, Rectifiable Lifts, Monodromy, and Asymptotic Values

This module develops a general topological and metric theory of partial, closed partial, and full
path lifts of real-parameterized curves through arbitrary maps `f : X → Y`, together with
uniqueness for locally injective maps into Hausdorff domains, supremum continuation and bounded
partial-lift extension for local homeomorphisms, asymptotic paths and asymptotic values, and
homotopy monodromy and global injectivity on simply connected codomains.

## Main declarations

- `IsPartialPathLift`, `IsClosedPartialPathLift`, `IsPathLift`: partial lifts on `[0, t)`, closed
  partial lifts on `[0, t]`, and full lifts on `[0, 1]`, together with projection, restriction,
  reversal (`IsPathLift.comp_one_sub`), left-limit gluing
  (`IsPartialPathLift.isClosedPartialPathLift_update_of_tendsto`), and `TauCeti.IsCurveJoining`
  bridge (`IsPathLift.isCurveJoining`) APIs.
- `HasPathLiftingProperty`, `HasRectifiablePathLiftingPropertyWith`: global path lifting and
  quantitative rectifiable path lifting with total variation bound
  `eVariationOn β (Set.Icc 0 1) ≤ L * eVariationOn α (Set.Icc 0 1)` and endpoint distance bound.
- `IsLocallyInjective.eqOn_of_isPartialPathLift`,
  `IsLocallyInjective.eqOn_of_isClosedPartialPathLift`, `IsLocallyInjective.eqOn_of_isPathLift`,
  `IsLocalHomeomorph.eqOn_of_isPartialPathLift`,
  `IsLocalHomeomorph.eqOn_of_isClosedPartialPathLift`, `IsLocalHomeomorph.eqOn_of_isPathLift`,
  `IsLocalHomeomorph.eqOn_of_isPathLift_of_map_one_eq`,
  `IsLocalHomeomorph.eq_of_isPathLift_of_map_one_eq`: uniqueness of lifts via
  `T2Space.isSeparatedMap` and `IsSeparatedMap.eqOn_of_comp_eqOn`.
- `IsLocalHomeomorph.exists_isClosedPartialPathLift_pos`,
  `IsLocalHomeomorph.exists_extend_isClosedPartialPathLift`,
  `IsLocalHomeomorph.exists_isPathLift_of_limit_extension`: local starting lifts, right extensions,
  and supremum continuation for local homeomorphisms.
- `IsLocalHomeomorph.tendsto_of_isPartialPathLift_of_mapClusterPt`,
  `IsLocalHomeomorph.tendsto_of_isPartialPathLift_of_isCompact`,
  `IsLocalHomeomorph.exists_isClosedPartialPathLift_of_subset_closedBall`,
  `IsLocalHomeomorph.not_subset_closedBall_of_maximal_isPartialPathLift`,
  `IsLocalHomeomorph.exists_dist_gt_of_maximal_isPartialPathLift`: cluster-point convergence and
  escape-to-infinity of maximal partial lifts in proper metric spaces.
- `IsAsymptoticPath`, `HasAsymptoticValue`, `IsAsymptoticPath.exists_dist_gt`: asymptotic paths
  escaping every compact set and their asymptotic values.
- `HasPathLiftingProperty.endpoint_eq_of_homotopic`,
  `IsLocalHomeomorph.injective_of_simplyConnectedSpace`: homotopy monodromy (via
  `IsLocalHomeomorph.monodromy_theorem`) and global injectivity of local homeomorphisms with the
  path lifting property into simply connected spaces.
- Concrete positive and negative witnesses on `ℝ`: `hasPathLiftingProperty_id`,
  `not_hasPathLiftingProperty_const_real`, `hasRectifiablePathLiftingPropertyWith_id`,
  `not_hasRectifiablePathLiftingPropertyWith_const_real`,
  `isAsymptoticPath_inv_one_add_sq`, `hasAsymptoticValue_inv_one_add_sq_zero`,
  `not_hasAsymptoticValue_id_real`.
-/

@[expose] public section

open Filter Function Set
open scoped NNReal ENNReal Topology unitInterval

/-! ### Partial, closed partial, and full path lifts -/

section PartialAndFullLifts

variable {X Y : Type*} [TopologicalSpace X]

/-- A partial path lift of a real-parameterized curve `α : ℝ → Y` along `f : X → Y` starting
at `x₀ : X` on the half-open interval `[0, t)` (`0 < t`). -/
def IsPartialPathLift (f : X → Y) (α : ℝ → Y) (x₀ : X) (t : ℝ) (β : ℝ → X) : Prop :=
  0 < t ∧ ContinuousOn β (Ico 0 t) ∧ β 0 = x₀ ∧ EqOn (f ∘ β) α (Ico 0 t)

/-- A closed partial path lift of a real-parameterized curve `α : ℝ → Y` along `f : X → Y`
starting at `x₀ : X` on the compact interval `[0, t]` (`0 ≤ t`). -/
def IsClosedPartialPathLift (f : X → Y) (α : ℝ → Y) (x₀ : X) (t : ℝ) (β : ℝ → X) :
    Prop :=
  0 ≤ t ∧ ContinuousOn β (Icc 0 t) ∧ β 0 = x₀ ∧ EqOn (f ∘ β) α (Icc 0 t)

/-- A full path lift of a real-parameterized curve `α : ℝ → Y` along `f : X → Y` starting at
`x₀ : X` on the unit interval `[0, 1]`. -/
def IsPathLift (f : X → Y) (α : ℝ → Y) (x₀ : X) (β : ℝ → X) : Prop :=
  ContinuousOn β (Icc 0 1) ∧ β 0 = x₀ ∧ EqOn (f ∘ β) α (Icc 0 1)

theorem isPartialPathLift_def (f : X → Y) (α : ℝ → Y) (x₀ : X) (t : ℝ) (β : ℝ → X) :
    IsPartialPathLift f α x₀ t β =
      (0 < t ∧ ContinuousOn β (Ico 0 t) ∧ β 0 = x₀ ∧ EqOn (f ∘ β) α (Ico 0 t)) := rfl

@[simp, grind =]
theorem isPartialPathLift_iff {f : X → Y} {α : ℝ → Y} {x₀ : X} {t : ℝ} {β : ℝ → X} :
    IsPartialPathLift f α x₀ t β ↔
      0 < t ∧ ContinuousOn β (Ico 0 t) ∧ β 0 = x₀ ∧ EqOn (f ∘ β) α (Ico 0 t) :=
  Iff.rfl

theorem isClosedPartialPathLift_def (f : X → Y) (α : ℝ → Y) (x₀ : X) (t : ℝ)
    (β : ℝ → X) :
    IsClosedPartialPathLift f α x₀ t β =
      (0 ≤ t ∧ ContinuousOn β (Icc 0 t) ∧ β 0 = x₀ ∧ EqOn (f ∘ β) α (Icc 0 t)) :=
  rfl

@[simp, grind =]
theorem isClosedPartialPathLift_iff {f : X → Y} {α : ℝ → Y} {x₀ : X} {t : ℝ}
    {β : ℝ → X} :
    IsClosedPartialPathLift f α x₀ t β ↔
      0 ≤ t ∧ ContinuousOn β (Icc 0 t) ∧ β 0 = x₀ ∧ EqOn (f ∘ β) α (Icc 0 t) :=
  Iff.rfl

theorem isPathLift_def (f : X → Y) (α : ℝ → Y) (x₀ : X) (β : ℝ → X) :
    IsPathLift f α x₀ β =
      (ContinuousOn β (Icc 0 1) ∧ β 0 = x₀ ∧ EqOn (f ∘ β) α (Icc 0 1)) := rfl

@[simp, grind =]
theorem isPathLift_iff {f : X → Y} {α : ℝ → Y} {x₀ : X} {β : ℝ → X} :
    IsPathLift f α x₀ β ↔
      ContinuousOn β (Icc 0 1) ∧ β 0 = x₀ ∧ EqOn (f ∘ β) α (Icc 0 1) := Iff.rfl

namespace IsPartialPathLift

variable {f : X → Y} {α : ℝ → Y} {x₀ : X} {t s : ℝ} {β : ℝ → X}

theorem pos (h : IsPartialPathLift f α x₀ t β) : 0 < t := h.1

theorem nonneg (h : IsPartialPathLift f α x₀ t β) : 0 ≤ t := h.1.le

theorem continuousOn (h : IsPartialPathLift f α x₀ t β) : ContinuousOn β (Ico 0 t) := h.2.1

theorem map_zero (h : IsPartialPathLift f α x₀ t β) : β 0 = x₀ := h.2.2.1

theorem eqOn_comp (h : IsPartialPathLift f α x₀ t β) : EqOn (f ∘ β) α (Ico 0 t) := h.2.2.2

theorem comp_apply (h : IsPartialPathLift f α x₀ t β) (hs : s ∈ Ico 0 t) : f (β s) = α s :=
  h.eqOn_comp hs

theorem mono (h : IsPartialPathLift f α x₀ t β) (hs : 0 < s) (hst : s ≤ t) :
    IsPartialPathLift f α x₀ s β :=
  ⟨hs, h.continuousOn.mono (Ico_subset_Ico_right hst), h.map_zero,
    h.eqOn_comp.mono (Ico_subset_Ico_right hst)⟩

theorem isClosedPartialPathLift_of_lt (h : IsPartialPathLift f α x₀ t β) (hs0 : 0 ≤ s)
    (hst : s < t) : IsClosedPartialPathLift f α x₀ s β :=
  ⟨hs0, h.continuousOn.mono (Icc_subset_Ico_right hst), h.map_zero,
    h.eqOn_comp.mono (Icc_subset_Ico_right hst)⟩

/-- Gluing a left limit `z` at `t` onto a partial path lift on `[0, t)` yields a closed partial
path lift on `[0, t]` via `Function.update β t z`, provided `f z = α t`. -/
theorem isClosedPartialPathLift_update_of_tendsto [DecidableEq ℝ]
    (h : IsPartialPathLift f α x₀ t β) {z : X} (hz : Tendsto β (𝓝[<] t) (𝓝 z))
    (hfz : f z = α t) : IsClosedPartialPathLift f α x₀ t (Function.update β t z) := by
  refine ⟨h.nonneg, fun s hs ↦ ?_, ?_, fun s hs ↦ ?_⟩
  · rcases hs.2.lt_or_eq with hlt | rfl
    · have hnhds : Ico 0 t =ᶠ[𝓝 s] Icc 0 t :=
        Filter.eventuallyEqSet_iff.2 <| eventually_of_mem (Iio_mem_nhds hlt) fun _ hu ↦
          ⟨fun h' ↦ ⟨h'.1, h'.2.le⟩, fun h' ↦ ⟨h'.1, hu⟩⟩
      have hmem : Ico 0 t ∈ 𝓝[Icc 0 t] s :=
        mem_nhdsWithin.2 ⟨Iio t, isOpen_Iio, hlt, fun u hu ↦ ⟨hu.2.1, hu.1⟩⟩
      have hc := (continuousWithinAt_congr_set hnhds).1 (h.continuousOn s ⟨hs.1, hlt⟩)
      exact hc.congr_of_eventuallyEq
        (eventually_of_mem hmem fun u hu ↦ Function.update_of_ne hu.2.ne z β)
        (Function.update_of_ne hlt.ne z β)
    · rw [ContinuousWithinAt, ← insert_right_Ico h.nonneg, nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_nhds _ _, ?_⟩
      rw [Function.update_self, nhdsWithin_Ico_eq_nhdsLT h.pos]
      exact hz.congr' (eventually_of_mem (Ioo_mem_nhdsLT h.pos) fun u hu ↦
        (Function.update_of_ne hu.2.ne z β).symm)
  · rw [Function.update_of_ne h.pos.ne, h.map_zero]
  · simp only [Function.comp_apply]
    rcases eq_or_ne s t with rfl | hne
    · rw [Function.update_self]; exact hfz
    · rw [Function.update_of_ne hne]; exact h.comp_apply ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩

end IsPartialPathLift

namespace IsClosedPartialPathLift

variable {f : X → Y} {α : ℝ → Y} {x₀ : X} {t s : ℝ} {β : ℝ → X}

theorem nonneg (h : IsClosedPartialPathLift f α x₀ t β) : 0 ≤ t := h.1

theorem continuousOn (h : IsClosedPartialPathLift f α x₀ t β) :
    ContinuousOn β (Icc 0 t) := h.2.1

theorem map_zero (h : IsClosedPartialPathLift f α x₀ t β) : β 0 = x₀ := h.2.2.1

theorem eqOn_comp (h : IsClosedPartialPathLift f α x₀ t β) :
    EqOn (f ∘ β) α (Icc 0 t) := h.2.2.2

theorem comp_apply (h : IsClosedPartialPathLift f α x₀ t β) (hs : s ∈ Icc 0 t) :
    f (β s) = α s := h.eqOn_comp hs

theorem mono (h : IsClosedPartialPathLift f α x₀ t β) (hs : 0 ≤ s) (hst : s ≤ t) :
    IsClosedPartialPathLift f α x₀ s β :=
  ⟨hs, h.continuousOn.mono (Icc_subset_Icc_right hst), h.map_zero,
    h.eqOn_comp.mono (Icc_subset_Icc_right hst)⟩

theorem isPartialPathLift (h : IsClosedPartialPathLift f α x₀ t β) (ht : 0 < t) :
    IsPartialPathLift f α x₀ t β :=
  ⟨ht, h.continuousOn.mono Ico_subset_Icc_self, h.map_zero,
    h.eqOn_comp.mono Ico_subset_Icc_self⟩

theorem isPathLift (h : IsClosedPartialPathLift f α x₀ 1 β) : IsPathLift f α x₀ β :=
  ⟨h.continuousOn, h.map_zero, h.eqOn_comp⟩

end IsClosedPartialPathLift

namespace IsPathLift

variable {f : X → Y} {α : ℝ → Y} {x₀ : X} {s : ℝ} {β : ℝ → X}

theorem continuousOn (h : IsPathLift f α x₀ β) : ContinuousOn β (Icc 0 1) := h.1

theorem map_zero (h : IsPathLift f α x₀ β) : β 0 = x₀ := h.2.1

theorem eqOn_comp (h : IsPathLift f α x₀ β) : EqOn (f ∘ β) α (Icc 0 1) := h.2.2

theorem comp_apply (h : IsPathLift f α x₀ β) (hs : s ∈ Icc 0 1) : f (β s) = α s :=
  h.eqOn_comp hs

theorem map_one (h : IsPathLift f α x₀ β) : f (β 1) = α 1 :=
  h.comp_apply (right_mem_Icc.2 zero_le_one)

theorem isClosedPartialPathLift_one (h : IsPathLift f α x₀ β) :
    IsClosedPartialPathLift f α x₀ 1 β :=
  ⟨zero_le_one, h.continuousOn, h.map_zero, h.eqOn_comp⟩

theorem isClosedPartialPathLift (h : IsPathLift f α x₀ β) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : IsClosedPartialPathLift f α x₀ t β :=
  h.isClosedPartialPathLift_one.mono ht0 ht1

theorem isPartialPathLift (h : IsPathLift f α x₀ β) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IsPartialPathLift f α x₀ t β :=
  (h.isClosedPartialPathLift ht0.le ht1).isPartialPathLift ht0

/-- Every full path lift `β` of `α` starting at `x₀` is a `TauCeti.IsCurveJoining` curve from
`x₀` to `β 1`. -/
theorem isCurveJoining (h : IsPathLift f α x₀ β) : TauCeti.IsCurveJoining β x₀ (β 1) :=
  ⟨h.continuousOn, h.map_zero, rfl⟩

/-- Reversing the parameter via `t ↦ 1 - t` turns a full path lift `β` of `α` into a full path
lift of `fun t ↦ α (1 - t)` starting at `β 1`. -/
theorem comp_one_sub (h : IsPathLift f α x₀ β) :
    IsPathLift f (fun t ↦ α (1 - t)) (β 1) (fun t ↦ β (1 - t)) := by
  have hmaps : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht ↦
    ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
  refine ⟨h.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hmaps, by simp,
    fun t ht ↦ ?_⟩
  exact h.comp_apply (hmaps ht)

end IsPathLift

end PartialAndFullLifts

/-! ### Global and rectifiable path lifting properties -/

section LiftingProperties

/-- A map `f : X → Y` between topological spaces has the *path lifting property* if every
real-parameterized curve continuous on `[0, 1]` and every preimage `x₀` of its initial point admit
a continuous lift on `[0, 1]` starting at `x₀`. -/
def HasPathLiftingProperty {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ (α : ℝ → Y) (x₀ : X), ContinuousOn α (Icc 0 1) → f x₀ = α 0 →
    ∃ β : ℝ → X, IsPathLift f α x₀ β

theorem hasPathLiftingProperty_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) :
    HasPathLiftingProperty f =
      (∀ (α : ℝ → Y) (x₀ : X), ContinuousOn α (Icc 0 1) → f x₀ = α 0 →
        ∃ β : ℝ → X, IsPathLift f α x₀ β) := rfl

@[simp, grind =]
theorem hasPathLiftingProperty_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} :
    HasPathLiftingProperty f ↔
      ∀ (α : ℝ → Y) (x₀ : X), ContinuousOn α (Icc 0 1) → f x₀ = α 0 →
        ∃ β : ℝ → X, IsPathLift f α x₀ β := Iff.rfl

/-- A map `f : X → Y` between pseudometric spaces has the *rectifiable path lifting property with
constant `L : ℝ≥0`* if `1 ≤ L` and every continuous rectifiable curve `α` on `[0, 1]` lifts
from any initial preimage `x₀` to a curve `β` whose total variation is at most `L` times that
of `α` and whose endpoint distance from `x₀` is at most
`L * (eVariationOn α (Icc 0 1)).toReal`. -/
def HasRectifiablePathLiftingPropertyWith {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (L : ℝ≥0) (f : X → Y) : Prop :=
  1 ≤ L ∧ ∀ (α : ℝ → Y) (x₀ : X), ContinuousOn α (Icc 0 1) →
    eVariationOn α (Icc 0 1) < ⊤ → f x₀ = α 0 →
    ∃ β : ℝ → X, IsPathLift f α x₀ β ∧
      eVariationOn β (Icc 0 1) ≤ (L : ℝ≥0∞) * eVariationOn α (Icc 0 1) ∧
      dist x₀ (β 1) ≤ (L : ℝ) * (eVariationOn α (Icc 0 1)).toReal

theorem hasRectifiablePathLiftingPropertyWith_def {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (L : ℝ≥0) (f : X → Y) :
    HasRectifiablePathLiftingPropertyWith L f =
      (1 ≤ L ∧ ∀ (α : ℝ → Y) (x₀ : X), ContinuousOn α (Icc 0 1) →
        eVariationOn α (Icc 0 1) < ⊤ → f x₀ = α 0 →
        ∃ β : ℝ → X, IsPathLift f α x₀ β ∧
          eVariationOn β (Icc 0 1) ≤ (L : ℝ≥0∞) * eVariationOn α (Icc 0 1) ∧
          dist x₀ (β 1) ≤ (L : ℝ) * (eVariationOn α (Icc 0 1)).toReal) := rfl

@[simp, grind =]
theorem hasRectifiablePathLiftingPropertyWith_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {L : ℝ≥0} {f : X → Y} :
    HasRectifiablePathLiftingPropertyWith L f ↔
      1 ≤ L ∧ ∀ (α : ℝ → Y) (x₀ : X), ContinuousOn α (Icc 0 1) →
        eVariationOn α (Icc 0 1) < ⊤ → f x₀ = α 0 →
        ∃ β : ℝ → X, IsPathLift f α x₀ β ∧
          eVariationOn β (Icc 0 1) ≤ (L : ℝ≥0∞) * eVariationOn α (Icc 0 1) ∧
          dist x₀ (β 1) ≤ (L : ℝ) * (eVariationOn α (Icc 0 1)).toReal := Iff.rfl

namespace HasRectifiablePathLiftingPropertyWith

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {L L' : ℝ≥0} {f : X → Y}

theorem one_le (h : HasRectifiablePathLiftingPropertyWith L f) : 1 ≤ L := h.1

theorem exists_lift (h : HasRectifiablePathLiftingPropertyWith L f) {α : ℝ → Y} {x₀ : X}
    (hα : ContinuousOn α (Icc 0 1)) (hvar : eVariationOn α (Icc 0 1) < ⊤)
    (hx₀ : f x₀ = α 0) :
    ∃ β : ℝ → X, IsPathLift f α x₀ β ∧
      eVariationOn β (Icc 0 1) ≤ (L : ℝ≥0∞) * eVariationOn α (Icc 0 1) ∧
      dist x₀ (β 1) ≤ (L : ℝ) * (eVariationOn α (Icc 0 1)).toReal :=
  h.2 α x₀ hα hvar hx₀

theorem mono (h : HasRectifiablePathLiftingPropertyWith L f) (hLL' : L ≤ L') :
    HasRectifiablePathLiftingPropertyWith L' f := by
  refine ⟨h.1.trans hLL', fun α x₀ hα hvar hx₀ ↦ ?_⟩
  obtain ⟨β, hβ, hlen, hdist⟩ := h.exists_lift hα hvar hx₀
  refine ⟨β, hβ, ?_, ?_⟩
  · exact hlen.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hLL') _)
  · exact hdist.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hLL') ENNReal.toReal_nonneg)

end HasRectifiablePathLiftingPropertyWith

end LiftingProperties

/-! ### Uniqueness of lifts for locally injective maps and local homeomorphisms -/

section LiftUniqueness

section LocallyInjective

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] {f : X → Y}
  {α : ℝ → Y} {x₀ : X} {t : ℝ} {β₁ β₂ : ℝ → X}

/-- Two partial path lifts of the same curve on `[0, t)` starting at `x₀` through a locally
injective map out of a Hausdorff space coincide on `[0, t)`. -/
theorem IsLocallyInjective.eqOn_of_isPartialPathLift (hf : IsLocallyInjective f)
    (h₁ : IsPartialPathLift f α x₀ t β₁) (h₂ : IsPartialPathLift f α x₀ t β₂) :
    EqOn β₁ β₂ (Ico 0 t) :=
  (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf isPreconnected_Ico
    h₁.continuousOn h₂.continuousOn
    (fun _ hs ↦ (h₁.comp_apply hs).trans (h₂.comp_apply hs).symm)
    (left_mem_Ico.2 h₁.pos) (h₁.map_zero.trans h₂.map_zero.symm)

/-- Two closed partial path lifts of the same curve on `[0, t]` starting at `x₀` through a locally
injective map out of a Hausdorff space coincide on `[0, t]`. -/
theorem IsLocallyInjective.eqOn_of_isClosedPartialPathLift (hf : IsLocallyInjective f)
    (h₁ : IsClosedPartialPathLift f α x₀ t β₁)
    (h₂ : IsClosedPartialPathLift f α x₀ t β₂) : EqOn β₁ β₂ (Icc 0 t) :=
  (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf isPreconnected_Icc
    h₁.continuousOn h₂.continuousOn
    (fun _ hs ↦ (h₁.comp_apply hs).trans (h₂.comp_apply hs).symm)
    (left_mem_Icc.2 h₁.nonneg) (h₁.map_zero.trans h₂.map_zero.symm)

/-- Two full path lifts of the same curve on `[0, 1]` starting at `x₀` through a locally injective
map out of a Hausdorff space coincide on `[0, 1]`. -/
theorem IsLocallyInjective.eqOn_of_isPathLift (hf : IsLocallyInjective f)
    (h₁ : IsPathLift f α x₀ β₁) (h₂ : IsPathLift f α x₀ β₂) :
    EqOn β₁ β₂ (Icc 0 1) :=
  hf.eqOn_of_isClosedPartialPathLift
    h₁.isClosedPartialPathLift_one h₂.isClosedPartialPathLift_one

end LocallyInjective

section LocalHomeomorphUniqueness

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] {f : X → Y}
  {α : ℝ → Y} {x₀ x₁ : X} {t : ℝ} {β₁ β₂ : ℝ → X}

/-- Two partial path lifts of the same curve on `[0, t)` through a local homeomorphism from a
Hausdorff space coincide on `[0, t)`. -/
theorem IsLocalHomeomorph.eqOn_of_isPartialPathLift (hf : IsLocalHomeomorph f)
    (h₁ : IsPartialPathLift f α x₀ t β₁) (h₂ : IsPartialPathLift f α x₀ t β₂) :
    EqOn β₁ β₂ (Ico 0 t) :=
  hf.isLocallyInjective.eqOn_of_isPartialPathLift h₁ h₂

/-- Two closed partial path lifts of the same curve on `[0, t]` through a local homeomorphism from
a Hausdorff space coincide on `[0, t]`. -/
theorem IsLocalHomeomorph.eqOn_of_isClosedPartialPathLift (hf : IsLocalHomeomorph f)
    (h₁ : IsClosedPartialPathLift f α x₀ t β₁)
    (h₂ : IsClosedPartialPathLift f α x₀ t β₂) : EqOn β₁ β₂ (Icc 0 t) :=
  hf.isLocallyInjective.eqOn_of_isClosedPartialPathLift h₁ h₂

/-- Two full path lifts of the same curve on `[0, 1]` starting at `x₀` through a local
homeomorphism from a Hausdorff space coincide on `[0, 1]`. -/
theorem IsLocalHomeomorph.eqOn_of_isPathLift (hf : IsLocalHomeomorph f)
    (h₁ : IsPathLift f α x₀ β₁) (h₂ : IsPathLift f α x₀ β₂) :
    EqOn β₁ β₂ (Icc 0 1) :=
  hf.isLocallyInjective.eqOn_of_isPathLift h₁ h₂

/-- Two full path lifts of the same curve on `[0, 1]` through a local homeomorphism from a
Hausdorff space that agree at `t = 1` coincide on all of `[0, 1]`. -/
theorem IsLocalHomeomorph.eqOn_of_isPathLift_of_map_one_eq (hf : IsLocalHomeomorph f)
    (h₁ : IsPathLift f α x₀ β₁) (h₂ : IsPathLift f α x₁ β₂)
    (h1 : β₁ 1 = β₂ 1) : EqOn β₁ β₂ (Icc 0 1) :=
  (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective isPreconnected_Icc
    h₁.continuousOn h₂.continuousOn
    (fun _ hs ↦ (h₁.comp_apply hs).trans (h₂.comp_apply hs).symm)
    (right_mem_Icc.2 zero_le_one) h1

/-- Two full path lifts of the same curve on `[0, 1]` through a local homeomorphism from a
Hausdorff space that agree at `t = 1` must also share their starting point. -/
theorem IsLocalHomeomorph.eq_of_isPathLift_of_map_one_eq (hf : IsLocalHomeomorph f)
    (h₁ : IsPathLift f α x₀ β₁) (h₂ : IsPathLift f α x₁ β₂)
    (h1 : β₁ 1 = β₂ 1) : x₀ = x₁ := by
  rw [← h₁.map_zero, ← h₂.map_zero]
  exact hf.eqOn_of_isPathLift_of_map_one_eq h₁ h₂ h1 (left_mem_Icc.2 zero_le_one)

end LocalHomeomorphUniqueness

end LiftUniqueness

/-! ### Local lifting, right extension, and supremum continuation -/

section Continuation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- Any continuous curve `α` on `[0, 1]` with initial preimage `x₀` lifts through a local
homeomorphism `f` onto `[0, δ]` for some `0 < δ ≤ 1`. -/
theorem IsLocalHomeomorph.exists_isClosedPartialPathLift_pos (hf : IsLocalHomeomorph f)
    {α : ℝ → Y} {x₀ : X} (hα : ContinuousOn α (Icc 0 1)) (hx₀ : f x₀ = α 0) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ β : ℝ → X, IsClosedPartialPathLift f α x₀ δ β := by
  obtain ⟨e, hx₀e, hef⟩ := hf x₀
  have hmem : α 0 ∈ e.target := by
    rw [← hx₀, hef]; exact e.map_source hx₀e
  have hnhds : α ⁻¹' e.target ∈ 𝓝[Icc (0 : ℝ) 1] 0 :=
    hα 0 (left_mem_Icc.2 zero_le_one) (e.open_target.mem_nhds hmem)
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨ε, hε, hsub⟩ := hnhds
  let δ : ℝ := min 1 (ε / 2)
  have hδ0 : 0 < δ := lt_min one_pos (half_pos hε)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hmaps : MapsTo α (Icc 0 δ) e.target := fun s hs ↦ by
    apply hsub
    refine ⟨?_, ⟨hs.1, hs.2.trans hδ1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt ((min_le_right 1 (ε / 2)).trans_lt (half_lt_self hε))
  refine ⟨δ, ⟨hδ0, hδ1⟩, e.symm ∘ α, hδ0.le,
    e.continuousOn_symm.comp (hα.mono (Icc_subset_Icc_right hδ1)) hmaps, ?_, fun s hs ↦ ?_⟩
  · simp only [Function.comp_apply, ← hx₀, hef]; exact e.left_inv hx₀e
  · simp only [Function.comp_apply, hef]; exact e.right_inv (hmaps hs)

/-- Any closed partial path lift on `[0, t]` (`t < 1`) through a local homeomorphism `f` extends
to a closed partial path lift on `[0, t']` (`t < t' ≤ 1`) agreeing with `β` on `[0, t]`. -/
theorem IsLocalHomeomorph.exists_extend_isClosedPartialPathLift (hf : IsLocalHomeomorph f)
    {α : ℝ → Y} {x₀ : X} {t : ℝ} {β : ℝ → X} (hα : ContinuousOn α (Icc 0 1))
    (ht1 : t < 1) (hβ : IsClosedPartialPathLift f α x₀ t β) :
    ∃ t' ∈ Ioc t 1, ∃ β' : ℝ → X,
      IsClosedPartialPathLift f α x₀ t' β' ∧ EqOn β' β (Icc 0 t) := by
  classical
  obtain ⟨e, hβte, hef⟩ := hf (β t)
  have hft : f (β t) = α t := hβ.comp_apply (right_mem_Icc.2 hβ.nonneg)
  have hmem : α t ∈ e.target := by
    rw [← hft, hef]; exact e.map_source hβte
  have hnhds : α ⁻¹' e.target ∈ 𝓝[Icc (0 : ℝ) 1] t :=
    hα t ⟨hβ.nonneg, ht1.le⟩ (e.open_target.mem_nhds hmem)
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨ε, hε, hsub⟩ := hnhds
  let t' : ℝ := min 1 (t + ε / 2)
  have htt' : t < t' := lt_min ht1 (lt_add_of_pos_right t (half_pos hε))
  have ht'1 : t' ≤ 1 := min_le_left _ _
  have hmaps : MapsTo α (Icc t t') e.target := fun s hs ↦ by
    apply hsub
    refine ⟨?_, ⟨hβ.nonneg.trans hs.1, hs.2.trans ht'1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
    have hle : s - t ≤ ε / 2 := by
      have : s ≤ t + ε / 2 := hs.2.trans (min_le_right _ _)
      linarith
    exact hle.trans_lt (half_lt_self hε)
  let β' : ℝ → X := fun s ↦ if s ≤ t then β s else e.symm (α s)
  have hagree : β t = e.symm (α t) := by
    rw [← hft, hef]; exact (e.left_inv hβte).symm
  have hcont_left : ContinuousOn β' (Icc 0 t) :=
    hβ.continuousOn.congr fun s hs ↦ ite_eq_left hs.2
  have hcont_right : ContinuousOn β' (Icc t t') := by
    refine (e.continuousOn_symm.comp (hα.mono (Icc_subset_Icc hβ.nonneg ht'1)) hmaps).congr ?_
    intro s hs
    by_cases hst : s ≤ t
    · have heq : s = t := le_antisymm hst hs.1
      subst heq
      simp only [β', ite_eq_left le_rfl, Function.comp_apply, hagree]
    · simp only [β', ite_eq_right hst, Function.comp_apply]
  have hcont : ContinuousOn β' (Icc 0 t') := by
    rw [← Icc_union_Icc_eq_Icc hβ.nonneg htt'.le]
    exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
  refine ⟨t', ⟨htt', ht'1⟩, β', ⟨hβ.nonneg.trans htt'.le, hcont, ?_, fun s hs ↦ ?_⟩,
    fun s hs ↦ ite_eq_left hs.2⟩
  · simp only [β', ite_eq_left hβ.nonneg, hβ.map_zero]
  · simp only [Function.comp_apply, β']
    split_ifs with hst
    · exact hβ.comp_apply ⟨hs.1, hst⟩
    · rw [hef]; exact e.right_inv (hmaps ⟨le_of_not_ge hst, hs.2⟩)

/-- Supremum continuation for local homeomorphisms: if `X` is Hausdorff, `f : X → Y` is a local
homeomorphism, `α` is continuous on `[0, 1]` with `f x₀ = α 0`, and every partial lift of `α`
on `[0, t)` (`0 < t ≤ 1`) extends to a closed partial lift on `[0, t]`, then `α` admits a full
path lift on `[0, 1]`. -/
theorem IsLocalHomeomorph.exists_isPathLift_of_limit_extension [T2Space X]
    (hf : IsLocalHomeomorph f) {α : ℝ → Y} {x₀ : X} (hα : ContinuousOn α (Icc 0 1))
    (hx₀ : f x₀ = α 0)
    (hext : ∀ (t : ℝ) (β : ℝ → X), t ≤ 1 → IsPartialPathLift f α x₀ t β →
      ∃ β' : ℝ → X, IsClosedPartialPathLift f α x₀ t β') :
    ∃ β : ℝ → X, IsPathLift f α x₀ β := by
  classical
  let S : Set ℝ :=
    {t ∈ Icc (0 : ℝ) 1 | ∃ β : ℝ → X, IsClosedPartialPathLift f α x₀ t β}
  obtain ⟨δ, ⟨hδ0, hδ1⟩, βδ, hβδ⟩ := hf.exists_isClosedPartialPathLift_pos hα hx₀
  have hS_ne : S.Nonempty := ⟨δ, ⟨hδ0.le, hδ1⟩, βδ, hβδ⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  let τ : ℝ := sSup S
  have hδτ : δ ≤ τ := le_csSup hS_bdd ⟨⟨hδ0.le, hδ1⟩, βδ, hβδ⟩
  have hτ0 : 0 < τ := hδ0.trans_le hδτ
  have hτ1 : τ ≤ 1 := csSup_le hS_ne fun _ ht ↦ ht.1.2
  have hex_lt : ∀ s ∈ Ico 0 τ, ∃ r ∈ S, s < r := fun s hs ↦ by
    obtain ⟨r, hrS, hsr⟩ := exists_lt_of_lt_csSup hS_ne hs.2
    exact ⟨r, hrS, hsr⟩
  let γ : ℝ → X := fun s ↦
    if hs : s ∈ Ico 0 τ then
      (hex_lt s hs).choose_spec.1.2.choose s
    else x₀
  have hγ_eq : ∀ {r : ℝ} {βr : ℝ → X}, r ≤ τ →
      IsClosedPartialPathLift f α x₀ r βr → EqOn γ βr (Ico 0 r) := by
    intro r βr hrτ hβr s hs
    have hsτ : s ∈ Ico 0 τ := ⟨hs.1, hs.2.trans_le hrτ⟩
    simp only [γ, dite_eq_left hsτ]
    set r' := (hex_lt s hsτ).choose
    have hr'S : r' ∈ S := (hex_lt s hsτ).choose_spec.1
    have hsr' : s < r' := (hex_lt s hsτ).choose_spec.2
    set β' := hr'S.2.choose
    have hβ' : IsClosedPartialPathLift f α x₀ r' β' := hr'S.2.choose_spec
    have hmin : s ≤ min r r' := le_min hs.2.le hsr'.le
    exact hf.eqOn_of_isClosedPartialPathLift
      (hβ'.mono (hs.1.trans hmin) (min_le_right r r'))
      (hβr.mono (hs.1.trans hmin) (min_le_left r r')) ⟨hs.1, hmin⟩
  have hγ_part : IsPartialPathLift f α x₀ τ γ := by
    refine ⟨hτ0, fun s hs ↦ ?_, ?_, fun s hs ↦ ?_⟩
    · obtain ⟨r, hrS, hsr⟩ := hex_lt s hs
      obtain ⟨βr, hβr⟩ := hrS.2
      have hrτ : r ≤ τ := le_csSup hS_bdd hrS
      have hnhds : Ico 0 r ∈ 𝓝[Ico 0 τ] s :=
        mem_nhdsWithin.2 ⟨Iio r, isOpen_Iio, hsr, fun u hu ↦ ⟨hu.2.1, hu.1⟩⟩
      have hc : ContinuousWithinAt βr (Ico 0 r) s :=
        (hβr.continuousOn.mono Ico_subset_Icc_self) s ⟨hs.1, hsr⟩
      exact (hc.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
        (eventually_of_mem hnhds fun u hu ↦ hγ_eq hrτ hβr hu)
        (hγ_eq hrτ hβr ⟨hs.1, hsr⟩)
    · rw [hγ_eq hδτ hβδ ⟨le_rfl, hδ0⟩, hβδ.map_zero]
    · obtain ⟨r, hrS, hsr⟩ := hex_lt s hs
      obtain ⟨βr, hβr⟩ := hrS.2
      have hrτ : r ≤ τ := le_csSup hS_bdd hrS
      simp only [Function.comp_apply]
      rw [hγ_eq hrτ hβr ⟨hs.1, hsr⟩]
      exact hβr.comp_apply ⟨hs.1, hsr.le⟩
  obtain ⟨βτ, hβτ⟩ := hext τ γ hτ1 hγ_part
  rcases hτ1.lt_or_eq with hlt | hτ_eq
  · obtain ⟨t', ⟨hτt', ht'1⟩, β', hβ', -⟩ :=
      hf.exists_extend_isClosedPartialPathLift hα hlt hβτ
    have ht'S : t' ∈ S := ⟨⟨hτ0.le.trans hτt'.le, ht'1⟩, β', hβ'⟩
    exact absurd (le_csSup hS_bdd ht'S) (not_le.2 hτt')
  · rw [hτ_eq] at hβτ
    exact ⟨βτ, hβτ.isPathLift⟩

end Continuation

/-! ### Bounded partial lift continuation via cluster points and properness -/

section BoundedContinuation

section TopologicalCluster

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {f : X → Y}

/-- If a partial path lift `β` on `[0, t)` (`0 < t ≤ 1`) of a continuous curve `α` through a
local homeomorphism `f : X → Y` between Hausdorff spaces has a left cluster point `z` as
`s → t⁻`, then `β s → z` as `s → t⁻` and `f z = α t`. -/
theorem IsLocalHomeomorph.tendsto_of_isPartialPathLift_of_mapClusterPt (hf : IsLocalHomeomorph f)
    {α : ℝ → Y} {x₀ z : X} {t : ℝ} {β : ℝ → X}
    (hα : ContinuousOn α (Icc 0 1)) (ht1 : t ≤ 1)
    (hβ : IsPartialPathLift f α x₀ t β) (hclus : MapClusterPt z (𝓝[<] t) β) :
    Tendsto β (𝓝[<] t) (𝓝 z) ∧ f z = α t := by
  have hαt : Tendsto α (𝓝[<] t) (𝓝 (α t)) :=
    (hα t ⟨hβ.nonneg, ht1⟩).mono_left <|
      nhdsWithin_le_iff.2 (mem_of_superset (Ico_mem_nhdsLT hβ.pos) (Ico_subset_Icc_self.trans
        (Icc_subset_Icc_right ht1)))
  have hfβt : Tendsto (f ∘ β) (𝓝[<] t) (𝓝 (α t)) :=
    hαt.congr' (eventually_of_mem (Ico_mem_nhdsLT hβ.pos) fun s hs ↦ (hβ.comp_apply hs).symm)
  have hfz : f z = α t := by
    have hcl_y : ClusterPt (f z) (map (f ∘ β) (𝓝[<] t)) :=
      (hclus.continuousAt_comp hf.continuous.continuousAt).clusterPt
    exact eq_of_nhds_neBot (hcl_y.mono hfβt).neBot
  obtain ⟨e, hze, hef⟩ := hf z
  have hα_mem : α t ∈ e.target := by
    rw [← hfz, hef]; exact e.map_source hze
  have hα_ev : ∀ᶠ s in 𝓝[<] t, α s ∈ e.target := hαt (e.open_target.mem_nhds hα_mem)
  obtain ⟨a, hat, ha⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hβ.pos).mp
    (hα_ev.and (Ico_mem_nhdsLT hβ.pos))
  have hfreq : ∃ᶠ s in 𝓝[<] t, β s ∈ e.source :=
    hclus.frequently (e.open_source.mem_nhds hze)
  have hfreq_and : ∃ᶠ s in 𝓝[<] t, β s ∈ e.source ∧ s ∈ Ioo a t :=
    hfreq.and_eventually (Ioo_mem_nhdsLT hat)
  obtain ⟨s₀, hβs₀, has₀, hs₀t⟩ := hfreq_and.exists
  have hmaps : MapsTo α (Ico s₀ t) e.target := fun s hs ↦
    (ha ⟨has₀.trans_le hs.1, hs.2⟩).1
  have hsub_Ico : Ico s₀ t ⊆ Ico 0 t :=
    Ico_subset_Ico_left (ha ⟨has₀, hs₀t⟩).2.1
  have hcont_β : ContinuousOn β (Ico s₀ t) := hβ.continuousOn.mono hsub_Ico
  have hcont_e : ContinuousOn (e.symm ∘ α) (Ico s₀ t) :=
    e.continuousOn_symm.comp
      (hα.mono (hsub_Ico.trans (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht1)))) hmaps
  have heq_comp : EqOn (f ∘ β) (f ∘ (e.symm ∘ α)) (Ico s₀ t) := fun s hs ↦ by
    simp only [Function.comp_apply]
    rw [hβ.comp_apply (hsub_Ico hs), hef, e.right_inv (hmaps hs)]
  have heq_s₀ : β s₀ = (e.symm ∘ α) s₀ := by
    simp only [Function.comp_apply]
    rw [← hβ.comp_apply (hsub_Ico (left_mem_Ico.2 hs₀t)), hef, e.left_inv hβs₀]
  have heq_on : EqOn β (e.symm ∘ α) (Ico s₀ t) :=
    (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective isPreconnected_Ico
      hcont_β hcont_e heq_comp (left_mem_Ico.2 hs₀t) heq_s₀
  have htend_e : Tendsto (e.symm ∘ α) (𝓝[<] t) (𝓝 z) := by
    have hz_eq : e.symm (α t) = z := by rw [← hfz, hef]; exact e.left_inv hze
    rw [← hz_eq]
    exact (e.continuousAt_symm hα_mem).tendsto.comp hαt
  refine ⟨htend_e.congr' ?_, hfz⟩
  exact eventually_of_mem (Ico_mem_nhdsLT hs₀t) fun s hs ↦ (heq_on hs).symm

/-- If a partial path lift `β` on `[0, t)` (`0 < t ≤ 1`) of a continuous curve `α` through a
local homeomorphism `f : X → Y` between Hausdorff spaces stays inside a compact subset `K ⊆ X`,
then `β` converges as `s → t⁻` to a point `z ∈ K` with `f z = α t`. -/
theorem IsLocalHomeomorph.tendsto_of_isPartialPathLift_of_isCompact (hf : IsLocalHomeomorph f)
    {α : ℝ → Y} {x₀ : X} {t : ℝ} {β : ℝ → X} {K : Set X}
    (hα : ContinuousOn α (Icc 0 1)) (ht1 : t ≤ 1) (hβ : IsPartialPathLift f α x₀ t β)
    (hK : IsCompact K) (hsub : β '' Ico 0 t ⊆ K) :
    ∃ z ∈ K, Tendsto β (𝓝[<] t) (𝓝 z) ∧ f z = α t := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hβ.pos⟩
  have hmem : Tendsto β (𝓝[<] t) (𝓟 K) :=
    tendsto_principal.2 <| eventually_of_mem (Ico_mem_nhdsLT hβ.pos) fun s hs ↦
      hsub ⟨s, hs, rfl⟩
  obtain ⟨z, hzK, hclus⟩ := hK.exists_mapClusterPt hmem
  obtain ⟨htend, hfz⟩ := hf.tendsto_of_isPartialPathLift_of_mapClusterPt hα ht1 hβ hclus
  exact ⟨z, hzK, htend, hfz⟩

end TopologicalCluster

section ProperMetricContinuation

variable {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y] [T2Space Y]
  {f : X → Y}

/-- In a proper metric space, any partial path lift `β` on `[0, t)` (`0 < t ≤ 1`) of a continuous
curve `α` through a local homeomorphism `f : X → Y` (with `Y` Hausdorff) whose trace lies in a
closed ball extends to a closed partial path lift on `[0, t]` agreeing with `β` on `[0, t)`. -/
theorem IsLocalHomeomorph.exists_isClosedPartialPathLift_of_subset_closedBall
    (hf : IsLocalHomeomorph f) {α : ℝ → Y} {x₀ c : X} {t R : ℝ} {β : ℝ → X}
    (hα : ContinuousOn α (Icc 0 1)) (ht1 : t ≤ 1) (hβ : IsPartialPathLift f α x₀ t β)
    (hsub : β '' Ico 0 t ⊆ Metric.closedBall c R) :
    ∃ β' : ℝ → X, IsClosedPartialPathLift f α x₀ t β' ∧ EqOn β' β (Ico 0 t) := by
  classical
  obtain ⟨z, -, htend, hfz⟩ :=
    hf.tendsto_of_isPartialPathLift_of_isCompact hα ht1 hβ (isCompact_closedBall c R) hsub
  refine ⟨Function.update β t z, hβ.isClosedPartialPathLift_update_of_tendsto htend hfz, ?_⟩
  intro s hs
  exact Function.update_of_ne hs.2.ne z β

/-- A maximal partial path lift `β` on `[0, t)` (`0 < t ≤ 1`) that cannot be extended to a closed
partial path lift on `[0, t]` cannot remain inside any closed ball of a proper metric space. -/
theorem IsLocalHomeomorph.not_subset_closedBall_of_maximal_isPartialPathLift
    (hf : IsLocalHomeomorph f) {α : ℝ → Y} {x₀ c : X} {t R : ℝ} {β : ℝ → X}
    (hα : ContinuousOn α (Icc 0 1)) (ht1 : t ≤ 1) (hβ : IsPartialPathLift f α x₀ t β)
    (hmax : ¬ ∃ β' : ℝ → X, IsClosedPartialPathLift f α x₀ t β') :
    ¬ β '' Ico 0 t ⊆ Metric.closedBall c R := fun hsub ↦
  let ⟨β', hβ', _⟩ := hf.exists_isClosedPartialPathLift_of_subset_closedBall hα ht1 hβ hsub
  hmax ⟨β', hβ'⟩

/-- A maximal partial path lift `β` on `[0, t)` (`0 < t ≤ 1`) that cannot be extended to a closed
partial path lift on `[0, t]` must escape every ball around every point `c : X` in a proper metric
space. -/
theorem IsLocalHomeomorph.exists_dist_gt_of_maximal_isPartialPathLift
    (hf : IsLocalHomeomorph f) {α : ℝ → Y} {x₀ c : X} {t R : ℝ} {β : ℝ → X}
    (hα : ContinuousOn α (Icc 0 1)) (ht1 : t ≤ 1) (hβ : IsPartialPathLift f α x₀ t β)
    (hmax : ¬ ∃ β' : ℝ → X, IsClosedPartialPathLift f α x₀ t β') :
    ∃ s ∈ Ico 0 t, R < dist c (β s) := by
  by_contra h
  push Not at h
  refine hf.not_subset_closedBall_of_maximal_isPartialPathLift (c := c) (R := R) hα ht1 hβ hmax ?_
  rintro _ ⟨s, hs, rfl⟩
  rw [Metric.mem_closedBall, dist_comm]
  exact h s hs

end ProperMetricContinuation

end BoundedContinuation

/-! ### Asymptotic paths and asymptotic values -/

section AsymptoticValues

section Topological

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A real-parameterized curve `γ : ℝ → X` is an *asymptotic path* of `f : X → Y` with
asymptotic value `y : Y` if `γ` is continuous on `[0, 1)`, its trace `γ '' [0, 1)` is not
contained in any compact subset of `X`, and `f (γ t) → y` as `t → 1⁻`. -/
def IsAsymptoticPath (f : X → Y) (γ : ℝ → X) (y : Y) : Prop :=
  ContinuousOn γ (Ico 0 1) ∧ (∀ K : Set X, IsCompact K → ¬ γ '' Ico 0 1 ⊆ K) ∧
    Tendsto (f ∘ γ) (𝓝[<] 1) (𝓝 y)

/-- A point `y : Y` is an *asymptotic value* of `f : X → Y` if there exists an asymptotic path of
`f` converging under `f` to `y`. -/
def HasAsymptoticValue (f : X → Y) (y : Y) : Prop :=
  ∃ γ : ℝ → X, IsAsymptoticPath f γ y

theorem isAsymptoticPath_def (f : X → Y) (γ : ℝ → X) (y : Y) :
    IsAsymptoticPath f γ y =
      (ContinuousOn γ (Ico 0 1) ∧ (∀ K : Set X, IsCompact K → ¬ γ '' Ico 0 1 ⊆ K) ∧
        Tendsto (f ∘ γ) (𝓝[<] 1) (𝓝 y)) := rfl

@[simp, grind =]
theorem isAsymptoticPath_iff {f : X → Y} {γ : ℝ → X} {y : Y} :
    IsAsymptoticPath f γ y ↔
      ContinuousOn γ (Ico 0 1) ∧ (∀ K : Set X, IsCompact K → ¬ γ '' Ico 0 1 ⊆ K) ∧
        Tendsto (f ∘ γ) (𝓝[<] 1) (𝓝 y) := Iff.rfl

theorem hasAsymptoticValue_def (f : X → Y) (y : Y) :
    HasAsymptoticValue f y = (∃ γ : ℝ → X, IsAsymptoticPath f γ y) := rfl

@[simp, grind =]
theorem hasAsymptoticValue_iff {f : X → Y} {y : Y} :
    HasAsymptoticValue f y ↔ ∃ γ : ℝ → X, IsAsymptoticPath f γ y := Iff.rfl

namespace IsAsymptoticPath

variable {f : X → Y} {γ : ℝ → X} {y : Y}

theorem continuousOn (h : IsAsymptoticPath f γ y) : ContinuousOn γ (Ico 0 1) := h.1

theorem not_subset_isCompact (h : IsAsymptoticPath f γ y) {K : Set X} (hK : IsCompact K) :
    ¬ γ '' Ico 0 1 ⊆ K := h.2.1 K hK

theorem tendsto_comp (h : IsAsymptoticPath f γ y) :
    Tendsto (f ∘ γ) (𝓝[<] 1) (𝓝 y) := h.2.2

theorem hasAsymptoticValue (h : IsAsymptoticPath f γ y) : HasAsymptoticValue f y := ⟨γ, h⟩

end IsAsymptoticPath

end Topological

section ProperMetric

/-- In a proper pseudometric space, an asymptotic path escapes every ball around every center
`x₀ : X`. -/
theorem IsAsymptoticPath.exists_dist_gt {X Y : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [TopologicalSpace Y] {f : X → Y} {γ : ℝ → X} {y : Y} (h : IsAsymptoticPath f γ y)
    (x₀ : X) (R : ℝ) : ∃ t ∈ Ico (0 : ℝ) 1, R < dist x₀ (γ t) := by
  by_contra hle
  push Not at hle
  refine h.not_subset_isCompact (isCompact_closedBall x₀ R) ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_comm]
  exact hle t ht

end ProperMetric

end AsymptoticValues

/-! ### Homotopy monodromy and injectivity on simply connected spaces -/

section MonodromyAndInjectivity

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]

/-- Homotopy monodromy for local homeomorphisms with the path lifting property: if `f : X → Y`
is a local homeomorphism from a Hausdorff space with `HasPathLiftingProperty f`, and `γ₀, γ₁`
in `Path y₀ y₁` are homotopic relative to `{0, 1}`, then lifts `β₀, β₁` from `x₀` satisfy
`β₀ 1 = β₁ 1`. -/
theorem HasPathLiftingProperty.endpoint_eq_of_homotopic {f : X → Y} (hf : IsLocalHomeomorph f)
    (hlift : HasPathLiftingProperty f) {y₀ y₁ : Y} {γ₀ γ₁ : Path y₀ y₁}
    (hH : γ₀.Homotopic γ₁) {x₀ : X} {β₀ β₁ : ℝ → X}
    (hβ₀ : IsPathLift f γ₀.extend x₀ β₀)
    (hβ₁ : IsPathLift f γ₁.extend x₀ β₁) : β₀ 1 = β₁ 1 := by
  obtain ⟨H⟩ := hH
  have hx₀ : f x₀ = y₀ := by
    rw [← hβ₀.map_zero]
    simpa [Path.extend_zero] using hβ₀.comp_apply (left_mem_Icc.2 zero_le_one)
  have hlift_t : ∀ t : I, ∃ β : ℝ → X, IsPathLift f (H.eval t).extend x₀ β := fun t ↦
    hlift (H.eval t).extend x₀ (H.eval t).continuous_extend.continuousOn
      (by simpa [Path.extend_zero] using hx₀)
  choose β hβ using hlift_t
  let Γ : I → C(I, X) := fun t ↦
    ⟨fun s : I ↦ β t (s : ℝ),
      (hβ t).continuousOn.comp_continuous continuous_subtypeVal fun s ↦ s.property⟩
  have hΓ_lifts : ∀ (t s : I), f (Γ t s) = H (t, s) := fun t s ↦ by
    change f (β t (s : ℝ)) = H (t, s)
    rw [(hβ t).comp_apply s.property, Path.extend_apply _ s.property]
    rfl
  have hΓ_0 : ∀ t : I, Γ t 0 = Γ 0 0 := fun t ↦ by
    change β t 0 = β 0 0
    rw [(hβ t).map_zero, (hβ 0).map_zero]
  have hmono : Γ 1 1 = Γ 0 1 :=
    hf.monodromy_theorem (T2Space.isSeparatedMap f) H Γ hΓ_lifts hΓ_0 1
  have h0_eq : β₀ 1 = Γ 0 1 := by
    have hlift0 : IsPathLift f γ₀.extend x₀ (β 0) := by
      simpa [Path.Homotopy.eval_zero] using hβ 0
    exact hf.eqOn_of_isPathLift hβ₀ hlift0 (right_mem_Icc.2 zero_le_one)
  have h1_eq : β₁ 1 = Γ 1 1 := by
    have hlift1 : IsPathLift f γ₁.extend x₀ (β 1) := by
      simpa [Path.Homotopy.eval_one] using hβ 1
    exact hf.eqOn_of_isPathLift hβ₁ hlift1 (right_mem_Icc.2 zero_le_one)
  rw [h0_eq, h1_eq, hmono]

/-- A local homeomorphism `f : X → Y` from a path-connected Hausdorff space `X` into a simply
connected space `Y` satisfying `HasPathLiftingProperty f` is globally injective. -/
theorem IsLocalHomeomorph.injective_of_simplyConnectedSpace [PathConnectedSpace X]
    [SimplyConnectedSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f)
    (hlift : HasPathLiftingProperty f) : Injective f := by
  intro x₀ x₁ hfx
  obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ x₁
  let α : Path (f x₀) (f x₀) := (γ.map hf.continuous).cast rfl hfx
  have hhom : α.Homotopic (Path.refl (f x₀)) := SimplyConnectedSpace.paths_homotopic α _
  have hβ₀ : IsPathLift f α.extend x₀ γ.extend := by
    refine ⟨γ.continuous_extend.continuousOn, γ.extend_zero, fun t ht ↦ ?_⟩
    simp only [Function.comp_apply, α, Path.extend_apply _ ht, Path.cast_coe]
    rfl
  have hβ₁ : IsPathLift f (Path.refl (f x₀)).extend x₀ (fun _ ↦ x₀) := by
    refine ⟨continuous_const.continuousOn, rfl, fun t ht ↦ ?_⟩
    simp only [Function.comp_apply, Path.extend_apply _ ht, Path.refl_apply]
  have hend : γ.extend 1 = x₀ := hlift.endpoint_eq_of_homotopic hf hhom hβ₀ hβ₁
  simpa [Path.extend_one] using hend.symm

end MonodromyAndInjectivity

/-! ### Nontrivial positive and negative witnesses on `ℝ` -/

section Witnesses

/-- The identity map on any topological space has the path lifting property. -/
theorem hasPathLiftingProperty_id (X : Type*) [TopologicalSpace X] :
    HasPathLiftingProperty (id : X → X) := fun α _ hα hx₀ ↦
  ⟨α, hα, hx₀.symm, fun _ _ ↦ rfl⟩

/-- A constant map `ℝ → ℝ` does not have the path lifting property. -/
theorem not_hasPathLiftingProperty_const_real (c : ℝ) :
    ¬ HasPathLiftingProperty (fun _ : ℝ ↦ c) := by
  intro h
  obtain ⟨β, hβ⟩ := h (fun t ↦ c + t) 0 (by fun_prop) (by simp)
  have h1 : c = c + 1 := hβ.map_one
  linarith

/-- Non-vacuity witness: there exists a map `ℝ → ℝ` with `HasPathLiftingProperty`. -/
theorem exists_hasPathLiftingProperty_real : ∃ f : ℝ → ℝ, HasPathLiftingProperty f :=
  ⟨id, hasPathLiftingProperty_id ℝ⟩

/-- Non-tautology witness: there exists a map `ℝ → ℝ` without `HasPathLiftingProperty`. -/
theorem exists_not_hasPathLiftingProperty_real : ∃ f : ℝ → ℝ, ¬ HasPathLiftingProperty f :=
  ⟨fun _ ↦ 0, not_hasPathLiftingProperty_const_real 0⟩

/-- The identity map on any pseudometric space has `HasRectifiablePathLiftingPropertyWith L` for
every `1 ≤ L`. -/
theorem hasRectifiablePathLiftingPropertyWith_id (X : Type*) [PseudoMetricSpace X] {L : ℝ≥0}
    (hL : 1 ≤ L) : HasRectifiablePathLiftingPropertyWith L (id : X → X) := by
  refine ⟨hL, fun α x₀ hα hvar hx₀ ↦ ?_⟩
  refine ⟨α, ⟨hα, hx₀.symm, fun _ _ ↦ rfl⟩, ?_, ?_⟩
  · calc
      eVariationOn α (Icc 0 1) = 1 * eVariationOn α (Icc 0 1) := (one_mul _).symm
      _ ≤ (L : ℝ≥0∞) * eVariationOn α (Icc 0 1) :=
        mul_le_mul_left (by exact_mod_cast hL) _
  · have hed : edist x₀ (α 1) ≤ eVariationOn α (Icc 0 1) := by
      have hx₀' : x₀ = α 0 := hx₀
      rw [hx₀']
      exact eVariationOn.edist_le α (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    have hdist : dist x₀ (α 1) ≤ (eVariationOn α (Icc 0 1)).toReal := by
      rw [← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
      exact ENNReal.toReal_mono hvar.ne hed
    calc
      dist x₀ (α 1) ≤ (eVariationOn α (Icc 0 1)).toReal := hdist
      _ = 1 * (eVariationOn α (Icc 0 1)).toReal := (one_mul _).symm
      _ ≤ (L : ℝ) * (eVariationOn α (Icc 0 1)).toReal :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hL) ENNReal.toReal_nonneg

/-- A constant map `ℝ → ℝ` does not have `HasRectifiablePathLiftingPropertyWith L` for any
`L : ℝ≥0`. -/
theorem not_hasRectifiablePathLiftingPropertyWith_const_real (L : ℝ≥0) (c : ℝ) :
    ¬ HasRectifiablePathLiftingPropertyWith L (fun _ : ℝ ↦ c) := by
  intro h
  have hvar : eVariationOn (fun t : ℝ ↦ c + t) (Icc 0 1) < ⊤ := by
    have hlip : LipschitzOnWith 1 (fun t : ℝ ↦ c + t) (Icc 0 1) :=
      LipschitzOnWith.of_dist_le_mul fun s _ t _ ↦ by
        simp [Real.dist_eq]
    have hle : eVariationOn (fun t : ℝ ↦ c + t) (Icc 0 1) ≤
        (1 : ℝ≥0) * eVariationOn (id : ℝ → ℝ) (Icc 0 1) :=
      hlip.comp_eVariationOn_le (mapsTo_id _)
    have hid : eVariationOn (id : ℝ → ℝ) (Icc 0 1) = ENNReal.ofReal (1 - 0) := by
      simpa only [inter_self, id_eq] using
        (monotone_id.monotoneOn (Icc (0 : ℝ) 1)).eVariationOn_eq
          (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    calc
      eVariationOn (fun t : ℝ ↦ c + t) (Icc 0 1) ≤ (1 : ℝ≥0) * ENNReal.ofReal (1 - 0) :=
        hid ▸ hle
      _ < ⊤ := by simp
  obtain ⟨β, hβ, -, -⟩ := h.exists_lift (x₀ := 0) (by fun_prop) hvar (by simp)
  have h1 : c = c + 1 := hβ.map_one
  linarith

/-- Non-vacuity witness: there exists a map `ℝ → ℝ` with
`HasRectifiablePathLiftingPropertyWith 1`. -/
theorem exists_hasRectifiablePathLiftingPropertyWith_real :
    ∃ f : ℝ → ℝ, HasRectifiablePathLiftingPropertyWith 1 f :=
  ⟨id, hasRectifiablePathLiftingPropertyWith_id ℝ le_rfl⟩

/-- Non-tautology witness: there exists a map `ℝ → ℝ` without
`HasRectifiablePathLiftingPropertyWith 1`. -/
theorem exists_not_hasRectifiablePathLiftingPropertyWith_real :
    ∃ f : ℝ → ℝ, ¬ HasRectifiablePathLiftingPropertyWith 1 f :=
  ⟨fun _ ↦ 0, not_hasRectifiablePathLiftingPropertyWith_const_real 1 0⟩

/-- On `ℝ`, the curve `t ↦ (1 - t)⁻¹` is an asymptotic path for `x ↦ (1 + x ^ 2)⁻¹` with
asymptotic value `0`. -/
theorem isAsymptoticPath_inv_one_add_sq :
    IsAsymptoticPath (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (fun t : ℝ ↦ (1 - t)⁻¹) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn ?_
    intro t ht
    exact sub_ne_zero.2 ht.2.ne'
  · intro K hK hsub
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    let M : ℝ := max R 0 + 1
    have hM0 : 0 < M := by positivity
    let t : ℝ := 1 - M⁻¹
    have ht : t ∈ Ico (0 : ℝ) 1 := by
      refine ⟨?_, sub_lt_self 1 (inv_pos.2 hM0)⟩
      have hM1 : 1 ≤ M := by
        have : 0 ≤ max R 0 := le_max_right R 0
        linarith
      exact sub_nonneg.2 (inv_le_one_of_one_le₀ hM1)
    have hmem : (1 - t)⁻¹ ∈ Metric.closedBall (0 : ℝ) R := hR (hsub ⟨t, ht, rfl⟩)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have hval : (1 - t)⁻¹ = M := by simp [t]
    rw [hval, abs_of_pos hM0] at hmem
    have : R ≤ max R 0 := le_max_left R 0
    linarith
  · have hsub_pos : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h0 : (1 : ℝ) - 1 = 0 := sub_self 1
        rw [← h0]
        exact ((continuous_const.sub continuous_id).tendsto 1).mono_left nhdsWithin_le_nhds
      · exact eventually_of_mem self_mem_nhdsWithin fun t ht ↦ sub_pos.2 ht
    have hinv : Tendsto (fun t : ℝ ↦ (1 - t)⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub_pos
    have hden : Tendsto (fun t : ℝ ↦ 1 + ((1 - t)⁻¹) ^ 2) (𝓝[<] 1) atTop := by
      have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      exact tendsto_atTop_add_const_left _ 1 (hsq.comp hinv)
    exact tendsto_inv_atTop_zero.comp hden

/-- The map `x ↦ (1 + x ^ 2)⁻¹` on `ℝ` has `0` as an asymptotic value. -/
theorem hasAsymptoticValue_inv_one_add_sq_zero :
    HasAsymptoticValue (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) 0 :=
  isAsymptoticPath_inv_one_add_sq.hasAsymptoticValue

/-- The identity map `id : ℝ → ℝ` has no asymptotic value. -/
theorem not_hasAsymptoticValue_id_real (y : ℝ) : ¬ HasAsymptoticValue (id : ℝ → ℝ) y := by
  rintro ⟨γ, hγ⟩
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), γ t ∈ Metric.closedBall y 1 :=
    hγ.tendsto_comp (Metric.closedBall_mem_nhds y one_pos)
  obtain ⟨a, ha1, ha⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' one_pos).mp hev
  let a' : ℝ := max 0 a
  have ha'1 : a' < 1 := max_lt one_pos ha1
  have hcomp_init : IsCompact (γ '' Icc 0 a') :=
    isCompact_Icc.image_of_continuousOn (hγ.continuousOn.mono (Icc_subset_Ico_right ha'1))
  have hK : IsCompact (γ '' Icc 0 a' ∪ Metric.closedBall y 1) :=
    hcomp_init.union (isCompact_closedBall y 1)
  refine hγ.not_subset_isCompact hK ?_
  rintro _ ⟨t, ht, rfl⟩
  by_cases hta' : t ≤ a'
  · exact Or.inl ⟨t, ⟨ht.1, hta'⟩, rfl⟩
  · exact Or.inr (ha ⟨(le_max_right 0 a).trans_lt (lt_of_not_ge hta'), ht.2⟩)

/-- Non-vacuity witness: there exists a map `ℝ → ℝ` possessing an asymptotic value. -/
theorem exists_hasAsymptoticValue_real : ∃ (f : ℝ → ℝ) (y : ℝ), HasAsymptoticValue f y :=
  ⟨fun x ↦ (1 + x ^ 2)⁻¹, 0, hasAsymptoticValue_inv_one_add_sq_zero⟩

/-- Non-tautology witness: there exists a map `ℝ → ℝ` possessing no asymptotic value. -/
theorem exists_not_hasAsymptoticValue_real :
    ∃ f : ℝ → ℝ, ∀ y : ℝ, ¬ HasAsymptoticValue f y :=
  ⟨id, not_hasAsymptoticValue_id_real⟩

end Witnesses
