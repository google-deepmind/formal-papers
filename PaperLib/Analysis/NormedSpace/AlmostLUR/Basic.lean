module

public import PaperLib.Analysis.NormedSpace.KadecKlee
public import PaperLib.Analysis.NormedSpace.RotundPoint
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Foundations of Almost Locally Uniformly Rotund Points and Nested Balls

This module defines the basic iterated limit predicates (`Filter.IsLimLim`, `Filter.IsLimLiminf`),
sphere-rotundity (`NormedSpace.IsSphereRotundPoint`), almost locally uniformly rotund points
(`NormedSpace.IsAlmostLURPoint`, `NormedSpace.IsWeaklyAlmostLURPoint`,
`NormedSpace.IsWeakStarAlmostLURPoint`), midpoint LUR points (`NormedSpace.IsMidpointLURPoint`,
`NormedSpace.IsWeaklyMidpointLURPoint`), bidual near rotundity (`NormedSpace.IsNearlyRotundPoint`),
CWALUR points (`NormedSpace.IsWeaklyCompactAlmostLURPoint`), unbounded nested sequences of balls
(`NormedSpace.IsUnboundedNestedBalls`), norming sets (`NormedSpace.IsNormingSet`), and
asymptotically norming sets (`NormedSpace.IsAsymptoticallyNormed`), together with linear isometric
invariance, the convexity and midpoint implications, and the exact open-ball infimum formula.

## Main declarations

* `Filter.IsLimLim`, `Filter.IsLimLiminf`, `Filter.IsLimLim.isLimLiminf`: iterated sequence limits
  and bounded iterated inferior limits.
* `NormedSpace.IsSphereRotundPoint`, `NormedSpace.IsSphereRotundPoint.isRotundPoint`,
  `NormedSpace.IsSphereRotundPoint.of_strictConvexSpace`: midpoint unit-sphere rotundity and its
  bridge to `NormedSpace.IsRotundPoint`.
* `NormedSpace.IsAlmostLURPoint`, `NormedSpace.IsWeaklyAlmostLURPoint`,
  `NormedSpace.IsWeakStarAlmostLURPoint`, `NormedSpace.IsMidpointLURPoint`,
  `NormedSpace.IsWeaklyMidpointLURPoint`, `NormedSpace.IsNearlyRotundPoint`,
  `NormedSpace.IsWeaklyCompactAlmostLURPoint`: ALUR-type and midpoint convexity notions.
* `NormedSpace.isAlmostLURPoint_of_isLocallyUniformlyConvex`,
  `NormedSpace.IsAlmostLURPoint.isWeaklyAlmostLURPoint`,
  `NormedSpace.IsAlmostLURPoint.isMidpointLURPoint`,
  `NormedSpace.IsWeaklyAlmostLURPoint.isWeaklyMidpointLURPoint`: convexity and midpoint
  implications.
* `NormedSpace.IsUnboundedNestedBalls`, `NormedSpace.sInf_image_ball_eq`,
  `NormedSpace.IsNormingSet`, `NormedSpace.IsAsymptoticallyNormed`: nested balls and asymptotic
  norming.

## References

* Constantin Zalinescu, *On the definition of "almost LUR (ALUR)" notion*, arXiv:2502.11637
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function Metric Set Topology

namespace Filter

/-- A double sequence `γ : ℕ → ℕ → ℝ` satisfies the iterated limit `IsLimLim γ l` if every row
`γ m` converges to some real limit `μ m` and `μ` converges to `l`. -/
def IsLimLim (γ : ℕ → ℕ → ℝ) (l : ℝ) : Prop :=
  ∃ μ : ℕ → ℝ, (∀ m : ℕ, Tendsto (γ m) atTop (𝓝 (μ m))) ∧ Tendsto μ atTop (𝓝 l)

/-- Defining characterization of `Filter.IsLimLim`. -/
theorem isLimLim_def (γ : ℕ → ℕ → ℝ) (l : ℝ) :
    IsLimLim γ l ↔
      ∃ μ : ℕ → ℝ, (∀ m : ℕ, Tendsto (γ m) atTop (𝓝 (μ m))) ∧ Tendsto μ atTop (𝓝 l) :=
  Iff.rfl

/-- Unfolded characterization of `Filter.IsLimLim`. -/
@[grind =]
theorem isLimLim_iff {γ : ℕ → ℕ → ℝ} {l : ℝ} :
    IsLimLim γ l ↔
      ∃ μ : ℕ → ℝ, (∀ m : ℕ, Tendsto (γ m) atTop (𝓝 (μ m))) ∧ Tendsto μ atTop (𝓝 l) :=
  Iff.rfl

/-- A double sequence `γ : ℕ → ℕ → ℝ` satisfies the iterated inferior limit `IsLimLiminf γ l` if
every row `γ m` is eventually bounded below and above (guarding against totalized `sSup` values)
and `m ↦ liminf (γ m) atTop` converges to `l`. -/
def IsLimLiminf (γ : ℕ → ℕ → ℝ) (l : ℝ) : Prop :=
  (∀ m : ℕ, IsBoundedUnder (· ≥ ·) atTop (γ m) ∧ IsBoundedUnder (· ≤ ·) atTop (γ m)) ∧
    Tendsto (fun m ↦ liminf (γ m) atTop) atTop (𝓝 l)

/-- Defining characterization of `Filter.IsLimLiminf`. -/
theorem isLimLiminf_def (γ : ℕ → ℕ → ℝ) (l : ℝ) :
    IsLimLiminf γ l ↔
      (∀ m : ℕ, IsBoundedUnder (· ≥ ·) atTop (γ m) ∧ IsBoundedUnder (· ≤ ·) atTop (γ m)) ∧
        Tendsto (fun m ↦ liminf (γ m) atTop) atTop (𝓝 l) :=
  Iff.rfl

/-- Unfolded characterization of `Filter.IsLimLiminf`. -/
@[grind =]
theorem isLimLiminf_iff {γ : ℕ → ℕ → ℝ} {l : ℝ} :
    IsLimLiminf γ l ↔
      (∀ m : ℕ, IsBoundedUnder (· ≥ ·) atTop (γ m) ∧ IsBoundedUnder (· ≤ ·) atTop (γ m)) ∧
        Tendsto (fun m ↦ liminf (γ m) atTop) atTop (𝓝 l) :=
  Iff.rfl

/-- When all rows of `γ` are eventually bounded below and above, `IsLimLiminf γ l` reduces to
convergence of `m ↦ liminf (γ m) atTop` to `l`. -/
theorem isLimLiminf_iff_of_bounded {γ : ℕ → ℕ → ℝ} {l : ℝ}
    (hb : ∀ m : ℕ, IsBoundedUnder (· ≥ ·) atTop (γ m) ∧ IsBoundedUnder (· ≤ ·) atTop (γ m)) :
    IsLimLiminf γ l ↔ Tendsto (fun m ↦ liminf (γ m) atTop) atTop (𝓝 l) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hb, h⟩⟩

/-- Iterated row-convergent limits satisfy the bounded iterated inferior limit condition. -/
theorem IsLimLim.isLimLiminf {γ : ℕ → ℕ → ℝ} {l : ℝ} (h : IsLimLim γ l) : IsLimLiminf γ l := by
  obtain ⟨μ, hrow, hlim⟩ := h
  refine ⟨fun m ↦ ⟨(hrow m).isBoundedUnder_ge, (hrow m).isBoundedUnder_le⟩, ?_⟩
  simpa only [(hrow _).liminf_eq] using hlim

/-- A constant double sequence converges to its constant value under `IsLimLiminf`. -/
@[simp]
theorem isLimLiminf_const (a b : ℝ) : IsLimLiminf (fun _ _ ↦ a) b ↔ a = b := by
  refine ⟨fun ⟨_, ht⟩ ↦ ?_, ?_⟩
  · simpa only [liminf_const] using tendsto_const_nhds_iff.1 ht
  · rintro rfl
    exact IsLimLim.isLimLiminf ⟨fun _ ↦ a, fun _ ↦ tendsto_const_nhds, tendsto_const_nhds⟩

/-- If `γ m n` is eventually squeezed between `a m` and `b m` where `a m → l` and `b m → l`,
then `IsLimLiminf γ l`. -/
theorem isLimLiminf_of_eventually_ge_le {γ : ℕ → ℕ → ℝ} {l : ℝ} {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 l)) (hb : Tendsto b atTop (𝓝 l))
    (hge : ∀ m : ℕ, ∀ᶠ n in atTop, a m ≤ γ m n) (hle : ∀ m : ℕ, ∀ᶠ n in atTop, γ m n ≤ b m) :
    IsLimLiminf γ l := by
  refine ⟨fun m ↦ ⟨⟨a m, hge m⟩, ⟨b m, hle m⟩⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ha hb (fun m ↦ ?_) (fun m ↦ ?_)
  · exact le_liminf_of_le
      (Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨b m, hle m⟩) (hge m)
  · exact liminf_le_of_frequently_le (hle m).frequently ⟨a m, hge m⟩

end Filter

namespace NormedSpace

section Definitions

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vector `x` in a real seminormed space is a **sphere-rotund point** of the unit ball if
`‖x‖ = 1` and every `y` with `‖y‖ = 1` and `‖(1 / 2 : ℝ) • (x + y)‖ = 1` equals `x`. -/
def IsSphereRotundPoint (x : E) : Prop :=
  ‖x‖ = 1 ∧ ∀ y : E, ‖y‖ = 1 → ‖(1 / 2 : ℝ) • (x + y)‖ = 1 → x = y

/-- Defining characterization of `NormedSpace.IsSphereRotundPoint`. -/
theorem isSphereRotundPoint_def (x : E) :
    IsSphereRotundPoint x ↔
      ‖x‖ = 1 ∧ ∀ y : E, ‖y‖ = 1 → ‖(1 / 2 : ℝ) • (x + y)‖ = 1 → x = y :=
  Iff.rfl

/-- Equivalence characterization of `NormedSpace.IsSphereRotundPoint`. -/
@[grind =]
theorem isSphereRotundPoint_iff {x : E} :
    IsSphereRotundPoint x ↔
      ‖x‖ = 1 ∧ ∀ y : E, ‖y‖ = 1 → ‖(1 / 2 : ℝ) • (x + y)‖ = 1 → x = y :=
  Iff.rfl

/-- Zero is never a sphere-rotund point. -/
@[simp]
theorem not_isSphereRotundPoint_zero : ¬ IsSphereRotundPoint (0 : E) := by
  intro h
  have := h.1
  norm_num at this

/-- A vector `x` in a real normed space is an **almost locally uniformly rotund (ALUR)** point
of the unit ball if `‖x‖ = 1` and for all sequences `u : ℕ → E` in `closedBall 0 1` and
`f : ℕ → StrongDual ℝ E` in `closedBall 0 1`, `IsLimLiminf (fun m n ↦ f m ((1/2) • (u n + x))) 1`
implies `u n → x` in norm. -/
def IsAlmostLURPoint (x : E) : Prop :=
  ‖x‖ = 1 ∧ ∀ (u : ℕ → E) (f : ℕ → StrongDual ℝ E),
    (∀ n, ‖u n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
    IsLimLiminf (fun m n ↦ f m ((1 / 2 : ℝ) • (u n + x))) 1 →
    Tendsto u atTop (𝓝 x)

/-- Defining characterization of `NormedSpace.IsAlmostLURPoint`. -/
theorem isAlmostLURPoint_def (x : E) :
    IsAlmostLURPoint x ↔
      ‖x‖ = 1 ∧ ∀ (u : ℕ → E) (f : ℕ → StrongDual ℝ E),
        (∀ n, ‖u n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
        IsLimLiminf (fun m n ↦ f m ((1 / 2 : ℝ) • (u n + x))) 1 →
        Tendsto u atTop (𝓝 x) :=
  Iff.rfl

/-- Equivalence characterization of `NormedSpace.IsAlmostLURPoint`. -/
@[grind =]
theorem isAlmostLURPoint_iff {x : E} :
    IsAlmostLURPoint x ↔
      ‖x‖ = 1 ∧ ∀ (u : ℕ → E) (f : ℕ → StrongDual ℝ E),
        (∀ n, ‖u n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
        IsLimLiminf (fun m n ↦ f m ((1 / 2 : ℝ) • (u n + x))) 1 →
        Tendsto u atTop (𝓝 x) :=
  Iff.rfl

/-- Zero is never an ALUR point. -/
@[simp]
theorem not_isAlmostLURPoint_zero : ¬ IsAlmostLURPoint (0 : E) := by
  intro h
  have := h.1
  norm_num at this

/-- A vector `x` in a real normed space is a **weakly almost locally uniformly rotund (WALUR)**
point of the unit ball if `‖x‖ = 1` and `IsLimLiminf (fun m n ↦ f m ((1/2) • (u n + x))) 1` for
unit-ball sequences `u` in `E` and `f` in `StrongDual ℝ E` implies weak convergence `u n →^w x`. -/
def IsWeaklyAlmostLURPoint (x : E) : Prop :=
  ‖x‖ = 1 ∧ ∀ (u : ℕ → E) (f : ℕ → StrongDual ℝ E),
    (∀ n, ‖u n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
    IsLimLiminf (fun m n ↦ f m ((1 / 2 : ℝ) • (u n + x))) 1 →
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))

/-- Defining characterization of `NormedSpace.IsWeaklyAlmostLURPoint`. -/
theorem isWeaklyAlmostLURPoint_def (x : E) :
    IsWeaklyAlmostLURPoint x ↔
      ‖x‖ = 1 ∧ ∀ (u : ℕ → E) (f : ℕ → StrongDual ℝ E),
        (∀ n, ‖u n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
        IsLimLiminf (fun m n ↦ f m ((1 / 2 : ℝ) • (u n + x))) 1 →
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) :=
  Iff.rfl

/-- Equivalence characterization of `NormedSpace.IsWeaklyAlmostLURPoint`. -/
@[grind =]
theorem isWeaklyAlmostLURPoint_iff {x : E} :
    IsWeaklyAlmostLURPoint x ↔
      ‖x‖ = 1 ∧ ∀ (u : ℕ → E) (f : ℕ → StrongDual ℝ E),
        (∀ n, ‖u n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
        IsLimLiminf (fun m n ↦ f m ((1 / 2 : ℝ) • (u n + x))) 1 →
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) :=
  Iff.rfl

/-- Zero is never a WALUR point. -/
@[simp]
theorem not_isWeaklyAlmostLURPoint_zero : ¬ IsWeaklyAlmostLURPoint (0 : E) := by
  intro h
  have := h.1
  norm_num at this

/-- A continuous functional `x' : StrongDual ℝ E` is a **weak-* almost locally uniformly rotund
(w*-ALUR)** point of the dual unit ball if `‖x'‖ = 1` and for any unit-ball sequences
`u' : ℕ → StrongDual ℝ E` and `v : ℕ → E`,
`IsLimLiminf (fun m n ↦ ((1 / 2 : ℝ) • (u' n + x')) (v m)) 1` implies `u' n →^{w*} x'`. -/
def IsWeakStarAlmostLURPoint (x' : StrongDual ℝ E) : Prop :=
  ‖x'‖ = 1 ∧ ∀ (u' : ℕ → StrongDual ℝ E) (v : ℕ → E),
    (∀ n, ‖u' n‖ ≤ 1) → (∀ m, ‖v m‖ ≤ 1) →
    IsLimLiminf (fun m n ↦ ((1 / 2 : ℝ) • (u' n + x')) (v m)) 1 →
    Tendsto (fun n ↦ StrongDual.toWeakDual (u' n)) atTop (𝓝 (StrongDual.toWeakDual x'))

/-- Defining characterization of `NormedSpace.IsWeakStarAlmostLURPoint`. -/
theorem isWeakStarAlmostLURPoint_def (x' : StrongDual ℝ E) :
    IsWeakStarAlmostLURPoint x' ↔
      ‖x'‖ = 1 ∧ ∀ (u' : ℕ → StrongDual ℝ E) (v : ℕ → E),
        (∀ n, ‖u' n‖ ≤ 1) → (∀ m, ‖v m‖ ≤ 1) →
        IsLimLiminf (fun m n ↦ ((1 / 2 : ℝ) • (u' n + x')) (v m)) 1 →
        Tendsto (fun n ↦ StrongDual.toWeakDual (u' n)) atTop (𝓝 (StrongDual.toWeakDual x')) :=
  Iff.rfl

/-- Equivalence characterization of `NormedSpace.IsWeakStarAlmostLURPoint`. -/
@[grind =]
theorem isWeakStarAlmostLURPoint_iff {x' : StrongDual ℝ E} :
    IsWeakStarAlmostLURPoint x' ↔
      ‖x'‖ = 1 ∧ ∀ (u' : ℕ → StrongDual ℝ E) (v : ℕ → E),
        (∀ n, ‖u' n‖ ≤ 1) → (∀ m, ‖v m‖ ≤ 1) →
        IsLimLiminf (fun m n ↦ ((1 / 2 : ℝ) • (u' n + x')) (v m)) 1 →
        Tendsto (fun n ↦ StrongDual.toWeakDual (u' n)) atTop (𝓝 (StrongDual.toWeakDual x')) :=
  Iff.rfl

/-- Zero is never a `w*`-ALUR point. -/
@[simp]
theorem not_isWeakStarAlmostLURPoint_zero :
    ¬ IsWeakStarAlmostLURPoint (0 : StrongDual ℝ E) := by
  intro h
  have := h.1
  norm_num at this

/-- A unit vector `x` is a **weakly midpoint locally uniformly rotund (WMLUR)** point of the unit
ball if `‖x + u n‖ → 1` and `‖x - u n‖ → 1` imply weak convergence `u n →^w 0`. -/
def IsWeaklyMidpointLURPoint (x : E) : Prop :=
  ‖x‖ = 1 ∧ ∀ u : ℕ → E,
    Tendsto (fun n ↦ ‖x + u n‖) atTop (𝓝 1) →
    Tendsto (fun n ↦ ‖x - u n‖) atTop (𝓝 1) →
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E 0))

/-- Defining characterization of `NormedSpace.IsWeaklyMidpointLURPoint`. -/
theorem isWeaklyMidpointLURPoint_def (x : E) :
    IsWeaklyMidpointLURPoint x ↔
      ‖x‖ = 1 ∧ ∀ u : ℕ → E,
        Tendsto (fun n ↦ ‖x + u n‖) atTop (𝓝 1) →
        Tendsto (fun n ↦ ‖x - u n‖) atTop (𝓝 1) →
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E 0)) :=
  Iff.rfl

/-- Equivalence characterization of `NormedSpace.IsWeaklyMidpointLURPoint`. -/
@[grind =]
theorem isWeaklyMidpointLURPoint_iff {x : E} :
    IsWeaklyMidpointLURPoint x ↔
      ‖x‖ = 1 ∧ ∀ u : ℕ → E,
        Tendsto (fun n ↦ ‖x + u n‖) atTop (𝓝 1) →
        Tendsto (fun n ↦ ‖x - u n‖) atTop (𝓝 1) →
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E 0)) :=
  Iff.rfl

/-- Zero is never a WMLUR point. -/
@[simp]
theorem not_isWeaklyMidpointLURPoint_zero : ¬ IsWeaklyMidpointLURPoint (0 : E) := by
  intro h
  have := h.1
  norm_num at this

/-- A unit vector `x` is a **nearly rotund point** of `B_{E^{**}}` if every bidual unit vector
`φ` with `‖(1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)‖ = 1` lies in the canonical image of
`E`. -/
def IsNearlyRotundPoint (x : E) : Prop :=
  ‖x‖ = 1 ∧ ∀ φ : StrongDual ℝ (StrongDual ℝ E), ‖φ‖ = 1 →
    ‖(1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)‖ = 1 →
    φ ∈ Set.range (inclusionInDoubleDual ℝ E)

/-- Defining characterization of `NormedSpace.IsNearlyRotundPoint`. -/
theorem isNearlyRotundPoint_def (x : E) :
    IsNearlyRotundPoint x ↔
      ‖x‖ = 1 ∧ ∀ φ : StrongDual ℝ (StrongDual ℝ E), ‖φ‖ = 1 →
        ‖(1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)‖ = 1 →
        φ ∈ Set.range (inclusionInDoubleDual ℝ E) :=
  Iff.rfl

/-- Equivalence characterization of `NormedSpace.IsNearlyRotundPoint`. -/
@[grind =]
theorem isNearlyRotundPoint_iff {x : E} :
    IsNearlyRotundPoint x ↔
      ‖x‖ = 1 ∧ ∀ φ : StrongDual ℝ (StrongDual ℝ E), ‖φ‖ = 1 →
        ‖(1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)‖ = 1 →
        φ ∈ Set.range (inclusionInDoubleDual ℝ E) :=
  Iff.rfl

/-- Zero is never a nearly rotund point. -/
@[simp]
theorem not_isNearlyRotundPoint_zero : ¬ IsNearlyRotundPoint (0 : E) := by
  intro h
  have := h.1
  norm_num at this

/-- A unit vector `x` is a **CWALUR point** of the unit ball if for all unit-ball sequences
`u : ℕ → E` and `f : ℕ → StrongDual ℝ E`, `IsLimLiminf (fun m n ↦ f m ((1/2) • (u n + x))) 1`
implies that `Set.range u` is relatively weakly compact in `E`. -/
def IsWeaklyCompactAlmostLURPoint (x : E) : Prop :=
  ‖x‖ = 1 ∧ ∀ (u : ℕ → E) (f : ℕ → StrongDual ℝ E),
    (∀ n, ‖u n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
    IsLimLiminf (fun m n ↦ f m ((1 / 2 : ℝ) • (u n + x))) 1 →
    IsCompact (closure (toWeakSpace ℝ E '' Set.range u))

/-- Defining characterization of `NormedSpace.IsWeaklyCompactAlmostLURPoint`. -/
theorem isWeaklyCompactAlmostLURPoint_def (x : E) :
    IsWeaklyCompactAlmostLURPoint x ↔
      ‖x‖ = 1 ∧ ∀ (u : ℕ → E) (f : ℕ → StrongDual ℝ E),
        (∀ n, ‖u n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
        IsLimLiminf (fun m n ↦ f m ((1 / 2 : ℝ) • (u n + x))) 1 →
        IsCompact (closure (toWeakSpace ℝ E '' Set.range u)) :=
  Iff.rfl

/-- Equivalence characterization of `NormedSpace.IsWeaklyCompactAlmostLURPoint`. -/
@[grind =]
theorem isWeaklyCompactAlmostLURPoint_iff {x : E} :
    IsWeaklyCompactAlmostLURPoint x ↔
      ‖x‖ = 1 ∧ ∀ (u : ℕ → E) (f : ℕ → StrongDual ℝ E),
        (∀ n, ‖u n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
        IsLimLiminf (fun m n ↦ f m ((1 / 2 : ℝ) • (u n + x))) 1 →
        IsCompact (closure (toWeakSpace ℝ E '' Set.range u)) :=
  Iff.rfl

/-- Zero is never a CWALUR point. -/
@[simp]
theorem not_isWeaklyCompactAlmostLURPoint_zero : ¬ IsWeaklyCompactAlmostLURPoint (0 : E) := by
  intro h
  have := h.1
  norm_num at this

end Definitions

section MidpointDef

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A unit vector `x` is a **midpoint locally uniformly rotund (MLUR)** point of the unit ball if
`‖x + u n‖ → 1` and `‖x - u n‖ → 1` imply `u n → 0` in norm. -/
def IsMidpointLURPoint (x : E) : Prop :=
  ‖x‖ = 1 ∧ ∀ u : ℕ → E,
    Tendsto (fun n ↦ ‖x + u n‖) atTop (𝓝 1) →
    Tendsto (fun n ↦ ‖x - u n‖) atTop (𝓝 1) →
    Tendsto u atTop (𝓝 0)

/-- Defining characterization of `NormedSpace.IsMidpointLURPoint`. -/
theorem isMidpointLURPoint_def (x : E) :
    IsMidpointLURPoint x ↔
      ‖x‖ = 1 ∧ ∀ u : ℕ → E,
        Tendsto (fun n ↦ ‖x + u n‖) atTop (𝓝 1) →
        Tendsto (fun n ↦ ‖x - u n‖) atTop (𝓝 1) →
        Tendsto u atTop (𝓝 0) :=
  Iff.rfl

/-- Equivalence characterization of `NormedSpace.IsMidpointLURPoint`. -/
@[grind =]
theorem isMidpointLURPoint_iff {x : E} :
    IsMidpointLURPoint x ↔
      ‖x‖ = 1 ∧ ∀ u : ℕ → E,
        Tendsto (fun n ↦ ‖x + u n‖) atTop (𝓝 1) →
        Tendsto (fun n ↦ ‖x - u n‖) atTop (𝓝 1) →
        Tendsto u atTop (𝓝 0) :=
  Iff.rfl

/-- Zero is never an MLUR point. -/
@[simp]
theorem not_isMidpointLURPoint_zero : ¬ IsMidpointLURPoint (0 : E) := by
  intro h
  have := h.1
  norm_num at this

end MidpointDef

section IsometricInvariance

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

private lemma tendsto_toWeakSpace_linearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] F)
    {u : ℕ → E} {x : E} :
    Tendsto (fun n ↦ toWeakSpace ℝ F (e (u n))) atTop (𝓝 (toWeakSpace ℝ F (e x))) ↔
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto,
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  refine ⟨fun h f ↦ ?_, fun h g ↦ h (g.comp e.toContinuousLinearEquiv.toContinuousLinearMap)⟩
  simpa using h (f.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma opNorm_comp_le_one_of_le_one {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : StrongDual ℝ X) (hf : ‖f‖ ≤ 1) (e : Y ≃ₗᵢ[ℝ] X) :
    ‖f.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    calc ‖(f.comp e.toContinuousLinearEquiv.toContinuousLinearMap) y‖
        = ‖f (e y)‖ := rfl
      _ ≤ ‖f‖ * ‖e y‖ := f.le_opNorm _
      _ ≤ 1 * ‖y‖ := by rw [e.norm_map]; exact mul_le_mul_of_nonneg_right hf (norm_nonneg y)

/-- `IsSphereRotundPoint` is invariant under real-linear isometric equivalence. -/
theorem _root_.LinearIsometryEquiv.isSphereRotundPoint_iff (e : E ≃ₗᵢ[ℝ] F) (x : E) :
    IsSphereRotundPoint (e x) ↔ IsSphereRotundPoint x := by
  simp only [NormedSpace.isSphereRotundPoint_iff, e.norm_map]
  refine and_congr_right fun _ ↦ ⟨fun h y hy hmid ↦ e.injective ?_, fun h y hy hmid ↦ ?_⟩
  · exact h (e y) (by rwa [e.norm_map])
      (by simpa only [← map_add, ← map_smul, e.norm_map] using hmid)
  · rw [← e.apply_symm_apply y]
    exact congrArg e <| h (e.symm y) (by rwa [e.symm.norm_map]) <| by
      simpa only [← e.symm.norm_map, map_smul, map_add, e.symm_apply_apply] using hmid

/-- `IsAlmostLURPoint` is invariant under real-linear isometric equivalence. -/
theorem _root_.LinearIsometryEquiv.isAlmostLURPoint_iff (e : E ≃ₗᵢ[ℝ] F) (x : E) :
    IsAlmostLURPoint (e x) ↔ IsAlmostLURPoint x := by
  simp only [NormedSpace.isAlmostLURPoint_iff, e.norm_map]
  refine and_congr_right fun _ ↦ ⟨fun h u f hu hf hlim ↦ ?_, fun h u f hu hf hlim ↦ ?_⟩
  · let g : ℕ → StrongDual ℝ F :=
      fun m ↦ (f m).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hg : ∀ m, ‖g m‖ ≤ 1 := fun m ↦ opNorm_comp_le_one_of_le_one (f m) (hf m) e.symm
    have ht := h (fun n ↦ e (u n)) g (fun n ↦ by simpa using hu n) hg <| by
      simpa [g, map_smul, map_add] using hlim
    rw [tendsto_iff_norm_sub_tendsto_zero] at ht ⊢
    simpa only [← map_sub, e.norm_map] using ht
  · let g : ℕ → StrongDual ℝ E :=
      fun m ↦ (f m).comp e.toContinuousLinearEquiv.toContinuousLinearMap
    have hg : ∀ m, ‖g m‖ ≤ 1 := fun m ↦ opNorm_comp_le_one_of_le_one (f m) (hf m) e
    have ht := h (fun n ↦ e.symm (u n)) g (fun n ↦ by simpa using hu n) hg <| by
      simpa [g, map_smul, map_add] using hlim
    rw [tendsto_iff_norm_sub_tendsto_zero] at ht ⊢
    simpa only [← e.symm.norm_map, map_sub, e.symm_apply_apply] using ht

/-- `IsWeaklyAlmostLURPoint` is invariant under real-linear isometric equivalence. -/
theorem _root_.LinearIsometryEquiv.isWeaklyAlmostLURPoint_iff (e : E ≃ₗᵢ[ℝ] F) (x : E) :
    IsWeaklyAlmostLURPoint (e x) ↔ IsWeaklyAlmostLURPoint x := by
  simp only [NormedSpace.isWeaklyAlmostLURPoint_iff, e.norm_map]
  refine and_congr_right fun _ ↦ ⟨fun h u f hu hf hlim ↦ ?_, fun h u f hu hf hlim ↦ ?_⟩
  · let g : ℕ → StrongDual ℝ F :=
      fun m ↦ (f m).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hg : ∀ m, ‖g m‖ ≤ 1 := fun m ↦ opNorm_comp_le_one_of_le_one (f m) (hf m) e.symm
    exact (tendsto_toWeakSpace_linearIsometryEquiv_iff e).mp <|
      h (fun n ↦ e (u n)) g (fun n ↦ by simpa using hu n) hg <| by
        simpa [g, map_smul, map_add] using hlim
  · let g : ℕ → StrongDual ℝ E :=
      fun m ↦ (f m).comp e.toContinuousLinearEquiv.toContinuousLinearMap
    have hg : ∀ m, ‖g m‖ ≤ 1 := fun m ↦ opNorm_comp_le_one_of_le_one (f m) (hf m) e
    have ht := h (fun n ↦ e.symm (u n)) g (fun n ↦ by simpa using hu n) hg <| by
      simpa [g, map_smul, map_add] using hlim
    simpa only [e.apply_symm_apply] using
      (tendsto_toWeakSpace_linearIsometryEquiv_iff e).mpr ht

/-- `IsMidpointLURPoint` is invariant under real-linear isometric equivalence. -/
theorem _root_.LinearIsometryEquiv.isMidpointLURPoint_iff (e : E ≃ₗᵢ[ℝ] F) (x : E) :
    IsMidpointLURPoint (e x) ↔ IsMidpointLURPoint x := by
  simp only [NormedSpace.isMidpointLURPoint_iff, e.norm_map]
  refine and_congr_right fun _ ↦ ⟨fun h u hp hm ↦ ?_, fun h u hp hm ↦ ?_⟩
  · have ht := h (fun n ↦ e (u n))
      (by simpa only [← map_add, e.norm_map] using hp)
      (by simpa only [← map_sub, e.norm_map] using hm)
    rw [tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
    simpa only [e.norm_map] using ht
  · have ht := h (fun n ↦ e.symm (u n))
      (by simpa only [← e.symm.norm_map, map_add, e.symm_apply_apply] using hp)
      (by simpa only [← e.symm.norm_map, map_sub, e.symm_apply_apply] using hm)
    rw [tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
    simpa only [e.symm.norm_map] using ht

/-- `IsWeaklyMidpointLURPoint` is invariant under real-linear isometric equivalence. -/
theorem _root_.LinearIsometryEquiv.isWeaklyMidpointLURPoint_iff (e : E ≃ₗᵢ[ℝ] F) (x : E) :
    IsWeaklyMidpointLURPoint (e x) ↔ IsWeaklyMidpointLURPoint x := by
  simp only [NormedSpace.isWeaklyMidpointLURPoint_iff, e.norm_map]
  refine and_congr_right fun _ ↦ ⟨fun h u hp hm ↦ ?_, fun h u hp hm ↦ ?_⟩
  · exact (tendsto_toWeakSpace_linearIsometryEquiv_iff e (x := 0)).mp <| by
      simpa only [map_zero] using h (fun n ↦ e (u n))
        (by simpa only [← map_add, e.norm_map] using hp)
        (by simpa only [← map_sub, e.norm_map] using hm)
  · have ht := h (fun n ↦ e.symm (u n))
      (by simpa only [← e.symm.norm_map, map_add, e.symm_apply_apply] using hp)
      (by simpa only [← e.symm.norm_map, map_sub, e.symm_apply_apply] using hm)
    simpa only [map_zero, e.apply_symm_apply] using
      (tendsto_toWeakSpace_linearIsometryEquiv_iff e (x := 0)).mpr ht

end IsometricInvariance

section SphereRotundAndHierarchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Norm-sum-two characterization of `NormedSpace.IsSphereRotundPoint`. -/
theorem isSphereRotundPoint_iff_forall_norm_add_eq_two {x : E} :
    IsSphereRotundPoint x ↔ ‖x‖ = 1 ∧ ∀ y : E, ‖y‖ = 1 → ‖x + y‖ = 2 → x = y := by
  rw [isSphereRotundPoint_iff]
  refine and_congr_right fun _ ↦ ?_
  have hmid (y : E) : ‖(1 / 2 : ℝ) • (x + y)‖ = 1 ↔ ‖x + y‖ = 2 := by
    rw [norm_smul_of_nonneg (by positivity)]
    constructor <;> intro h <;> linarith
  simp_rw [hmid]

/-- Closed-unit-ball characterization of `NormedSpace.IsSphereRotundPoint`. -/
theorem isSphereRotundPoint_iff_forall_le_one {x : E} :
    IsSphereRotundPoint x ↔
      ‖x‖ = 1 ∧ ∀ y : E, ‖y‖ ≤ 1 → ‖(1 / 2 : ℝ) • (x + y)‖ = 1 → x = y := by
  rw [isSphereRotundPoint_iff]
  refine and_congr_right fun hx ↦ ⟨fun h y hy hmid ↦ h y ?_ hmid, fun h y hy hmid ↦ h y hy.le hmid⟩
  rw [norm_smul_of_nonneg (by positivity)] at hmid
  have htri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  linarith

/-- Sphere-segment characterization of `NormedSpace.IsSphereRotundPoint`. -/
theorem isSphereRotundPoint_iff_forall_segment_subset_sphere {x : E} :
    IsSphereRotundPoint x ↔
      ‖x‖ = 1 ∧ ∀ u : E, segment ℝ u x ⊆ sphere (0 : E) 1 → u = x := by
  rw [isSphereRotundPoint_iff]
  refine and_congr_right fun hx ↦ ⟨fun h u hseg ↦ ?_, fun h y hy hmid ↦ ?_⟩
  · obtain ⟨hu, _, hmid⟩ := segment_subset_sphere_zero_iff_midpoint.mp hseg
    rw [add_comm] at hmid
    exact (h u hu hmid).symm
  · exact (h y (segment_subset_sphere_zero_iff_midpoint.mpr ⟨hy, hx, by rwa [add_comm]⟩)).symm

/-- Triangle-equality characterization of `NormedSpace.IsSphereRotundPoint` via
`NormedSpace.IsSameDirection` and `SameRay ℝ`. -/
theorem isSphereRotundPoint_iff_forall_isSameDirection_sameRay {x : E} :
    IsSphereRotundPoint x ↔
      ‖x‖ = 1 ∧ ∀ u : E, IsSameDirection u x ↔ SameRay ℝ u x := by
  rw [isSphereRotundPoint_iff_forall_segment_subset_sphere]
  refine and_congr_right fun hx ↦ ?_
  simpa only [hx] using forall_segment_subset_sphere_eq_iff_forall_isSameDirection_sameRay x

/-- Every sphere-rotund point is an extreme point of the closed unit ball (`IsRotundPoint`). -/
theorem IsSphereRotundPoint.isRotundPoint {x : E} (hx : IsSphereRotundPoint x) :
    IsRotundPoint x := by
  obtain ⟨hnorm, hray⟩ := isSphereRotundPoint_iff_forall_isSameDirection_sameRay.mp hx
  exact isRotundPoint_of_forall_isSameDirection_sameRay
    (fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm) hray

/-- Every unit vector in a strictly convex real normed space is sphere-rotund. -/
theorem IsSphereRotundPoint.of_strictConvexSpace [StrictConvexSpace ℝ E] {x : E} (hx : ‖x‖ = 1) :
    IsSphereRotundPoint x :=
  isSphereRotundPoint_iff_forall_norm_add_eq_two.mpr
    ⟨hx, fun y hy hsum ↦ eq_of_norm_eq_of_norm_add_eq (hx.trans hy.symm)
      (by rw [hx, hy, hsum]; norm_num)⟩

/-- Every locally uniformly convex real normed space is ALUR at each unit vector. -/
theorem isAlmostLURPoint_of_isLocallyUniformlyConvex [IsLocallyUniformlyConvex E]
    {x : E} (hx : ‖x‖ = 1) : IsAlmostLURPoint x := by
  refine ⟨hx, fun u f hu hf ⟨hb, hlim⟩ ↦ ?_⟩
  have hle_two : ∀ n, ‖x + u n‖ ≤ 2 := fun n ↦
    (norm_add_le x (u n)).trans (by linarith [hu n])
  have hsum_tendsto : Tendsto (fun n ↦ ‖x + u n‖) atTop (𝓝 2) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (hlim.eventually (Ioi_mem_nhds (sub_lt_self (1 : ℝ) (half_pos (half_pos hε)))))
    have hlt_lim : 1 - ε / 2 < liminf (fun n ↦ f M ((1 / 2 : ℝ) • (u n + x))) atTop := by
      linarith [hM M le_rfl]
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (eventually_lt_of_lt_liminf hlt_lim (hb M).1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hfn : 1 - ε / 2 < f M ((1 / 2 : ℝ) • (u n + x)) := hN n hn
    have hfm : f M ((1 / 2 : ℝ) • (u n + x)) ≤ (1 / 2 : ℝ) * ‖x + u n‖ := by
      calc f M ((1 / 2 : ℝ) • (u n + x))
          ≤ ‖f M ((1 / 2 : ℝ) • (u n + x))‖ := le_abs_self _
        _ ≤ ‖f M‖ * ‖(1 / 2 : ℝ) • (u n + x)‖ := (f M).le_opNorm _
        _ ≤ 1 * ‖(1 / 2 : ℝ) • (u n + x)‖ := by gcongr; exact hf M
        _ = (1 / 2 : ℝ) * ‖x + u n‖ := by
            rw [one_mul, norm_smul_of_nonneg (by positivity), add_comm]
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hle_two n)), neg_sub]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hconv⟩ := exists_forall_closedBall_norm_add_le_two_sub hx hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hsum_tendsto.eventually (Ioi_mem_nhds (sub_lt_self 2 hδ)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  by_contra! hge
  exact (hN n hn).not_ge (hconv (hu n) hge)

/-- Every ALUR point is WALUR. -/
theorem IsAlmostLURPoint.isWeaklyAlmostLURPoint {x : E} (hx : IsAlmostLURPoint x) :
    IsWeaklyAlmostLURPoint x :=
  ⟨hx.1, fun u f hu hf hlim ↦
    ((toWeakSpaceCLM ℝ E).continuous.tendsto x).comp (hx.2 u f hu hf hlim)⟩

private lemma exists_dual_unit_eval_eq_one {x : E} (hx : ‖x‖ = 1) :
    ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ f x = 1 := by
  have hx0 : ‖x‖ ≠ 0 := by rw [hx]; exact one_ne_zero
  obtain ⟨f, hfn, hfx⟩ := exists_dual_vector ℝ x hx0
  rw [hx, RCLike.ofReal_one] at hfx
  exact ⟨f, hfn, hfx⟩

private lemma midpoint_helper {x : E} (hx : ‖x‖ = 1) {u : ℕ → E}
    (hp : Tendsto (fun n ↦ ‖x + u n‖) atTop (𝓝 1))
    (hm : Tendsto (fun n ↦ ‖x - u n‖) atTop (𝓝 1)) :
    ∃ (f : StrongDual ℝ E), ‖f‖ = 1 ∧
      let c : ℕ → ℝ := fun n ↦ max 1 ‖x + u n‖
      let v : ℕ → E := fun n ↦ (c n)⁻¹ • (x + u n)
      (∀ n, ‖v n‖ ≤ 1) ∧
      Tendsto c atTop (𝓝 1) ∧
      Filter.IsLimLiminf (fun _ n ↦ f ((1 / 2 : ℝ) • (v n + x))) 1 := by
  obtain ⟨f, hfn, hfx⟩ := exists_dual_unit_eval_eq_one hx
  let c : ℕ → ℝ := fun n ↦ max 1 ‖x + u n‖
  let v : ℕ → E := fun n ↦ (c n)⁻¹ • (x + u n)
  have hc_ge (n : ℕ) : 1 ≤ c n := le_max_left _ _
  have hc_pos (n : ℕ) : 0 < c n := zero_lt_one.trans_le (hc_ge n)
  have hv_norm (n : ℕ) : ‖v n‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.2 (hc_pos n).le), inv_mul_le_one₀ (hc_pos n)]
    exact le_max_right _ _
  have hc_tendsto : Tendsto c atTop (𝓝 1) := by
    simpa only [max_self] using (tendsto_const_nhds (x := (1 : ℝ))).max hp
  have hc_inv : Tendsto (fun n ↦ (c n)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hc_tendsto.inv₀ one_ne_zero
  have hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 0) := by
    have hlow (n : ℕ) : 1 - ‖x - u n‖ ≤ f (u n) := by
      have hsub : 1 - f (u n) = f (x - u n) := by rw [map_sub, hfx]
      have hle : f (x - u n) ≤ ‖x - u n‖ :=
        (le_abs_self _).trans ((f.le_opNorm _).trans (by rw [hfn, one_mul]))
      linarith
    have hupp (n : ℕ) : f (u n) ≤ ‖x + u n‖ - 1 := by
      have hadd : 1 + f (u n) = f (x + u n) := by rw [map_add, hfx]
      have hle : f (x + u n) ≤ ‖x + u n‖ :=
        (le_abs_self _).trans ((f.le_opNorm _).trans (by rw [hfn, one_mul]))
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hm)
      (by simpa only [sub_self] using hp.sub (tendsto_const_nhds (x := (1 : ℝ)))) hlow hupp
  have hrow : Tendsto (fun n ↦ f ((1 / 2 : ℝ) • (v n + x))) atTop (𝓝 1) := by
    have heq (n : ℕ) : f ((1 / 2 : ℝ) • (v n + x)) =
        (1 / 2 : ℝ) * ((c n)⁻¹ * (1 + f (u n)) + 1) := by
      simp only [v, map_smul, map_add, smul_eq_mul, hfx]
    simp_rw [heq]
    have h1 : Tendsto (fun n ↦ (1 / 2 : ℝ) * ((c n)⁻¹ * (1 + f (u n)) + 1)) atTop
        (𝓝 ((1 / 2 : ℝ) * (1 * (1 + 0) + 1))) :=
      tendsto_const_nhds.mul ((hc_inv.mul (tendsto_const_nhds.add hfu)).add tendsto_const_nhds)
    rwa [show ((1 / 2 : ℝ) * (1 * (1 + 0) + 1) : ℝ) = 1 by norm_num] at h1
  exact ⟨f, hfn, hv_norm, hc_tendsto,
    Filter.IsLimLim.isLimLiminf ⟨fun _ ↦ 1, fun _ ↦ hrow, tendsto_const_nhds⟩⟩

/-- Every ALUR point is MLUR. -/
theorem IsAlmostLURPoint.isMidpointLURPoint {x : E} (hx : IsAlmostLURPoint x) :
    IsMidpointLURPoint x := by
  refine ⟨hx.1, fun u hp hm ↦ ?_⟩
  obtain ⟨f, hfn, hv_norm, hc_tendsto, hlim⟩ := midpoint_helper hx.1 hp hm
  let c : ℕ → ℝ := fun n ↦ max 1 ‖x + u n‖
  let v : ℕ → E := fun n ↦ (c n)⁻¹ • (x + u n)
  have hvt : Tendsto v atTop (𝓝 x) := hx.2 v (fun _ ↦ f) hv_norm (fun _ ↦ hfn.le) hlim
  have hxu : Tendsto (fun n ↦ x + u n) atTop (𝓝 x) := by
    have hsmul : Tendsto (fun n ↦ c n • v n) atTop (𝓝 ((1 : ℝ) • x)) := hc_tendsto.smul hvt
    rw [one_smul] at hsmul
    refine hsmul.congr fun n ↦ ?_
    have hc_pos : 0 < c n := zero_lt_one.trans_le (le_max_left _ _)
    simp only [v, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  simpa only [add_sub_cancel_left, sub_self] using hxu.sub (tendsto_const_nhds (x := x))

/-- Every WALUR point is WMLUR. -/
theorem IsWeaklyAlmostLURPoint.isWeaklyMidpointLURPoint {x : E}
    (hx : IsWeaklyAlmostLURPoint x) : IsWeaklyMidpointLURPoint x := by
  refine ⟨hx.1, fun u hp hm ↦ ?_⟩
  obtain ⟨f, hfn, hv_norm, hc_tendsto, hlim⟩ := midpoint_helper hx.1 hp hm
  let c : ℕ → ℝ := fun n ↦ max 1 ‖x + u n‖
  let v : ℕ → E := fun n ↦ (c n)⁻¹ • (x + u n)
  have hvt : Tendsto (fun n ↦ toWeakSpace ℝ E (v n)) atTop (𝓝 (toWeakSpace ℝ E x)) :=
    hx.2 v (fun _ ↦ f) hv_norm (fun _ ↦ hfn.le) hlim
  have hxu : Tendsto (fun n ↦ toWeakSpace ℝ E (x + u n)) atTop (𝓝 (toWeakSpace ℝ E x)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hvt ⊢
    intro g
    have hmul : Tendsto (fun n ↦ c n * g (v n)) atTop (𝓝 (1 * g x)) :=
      hc_tendsto.mul (hvt g)
    rw [one_mul] at hmul
    refine hmul.congr fun n ↦ ?_
    have hc_pos : 0 < c n := zero_lt_one.trans_le (le_max_left _ _)
    simp only [v, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hxu ⊢
  intro g
  simpa only [map_add, map_zero, add_sub_cancel_left, sub_self] using
    (hxu g).sub (tendsto_const_nhds (x := g x))

end SphereRotundAndHierarchy

section NestedBalls

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A sequence of open balls `Metric.ball (c n) (r n)` is an **unbounded nested sequence of
balls** if every radius is positive, the balls are nested
(`ball (c n) (r n) ⊆ ball (c (n+1)) (r (n+1))`), the radii are monotone, and `r n → +∞`. -/
def IsUnboundedNestedBalls (c : ℕ → E) (r : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < r n) ∧ Monotone (fun n ↦ ball (c n) (r n)) ∧ Monotone r ∧
    Tendsto r atTop atTop

/-- Defining characterization of `NormedSpace.IsUnboundedNestedBalls`. -/
theorem isUnboundedNestedBalls_def (c : ℕ → E) (r : ℕ → ℝ) :
    IsUnboundedNestedBalls c r ↔
      (∀ n : ℕ, 0 < r n) ∧ Monotone (fun n ↦ ball (c n) (r n)) ∧ Monotone r ∧
        Tendsto r atTop atTop :=
  Iff.rfl

/-- Equivalence characterization of `NormedSpace.IsUnboundedNestedBalls`. -/
@[grind =]
theorem isUnboundedNestedBalls_iff {c : ℕ → E} {r : ℕ → ℝ} :
    IsUnboundedNestedBalls c r ↔
      (∀ n : ℕ, 0 < r n) ∧ Monotone (fun n ↦ ball (c n) (r n)) ∧ Monotone r ∧
        Tendsto r atTop atTop :=
  Iff.rfl

end NestedBalls

section NestedBallsAndNorming

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a nontrivial real normed space, positivity of radii, ball nesting, and `r n → ∞` imply
monotonicity of radii (`IsUnboundedNestedBalls`). -/
theorem IsUnboundedNestedBalls.of_ball_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] {c : ℕ → F} {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hmono : Monotone (fun n ↦ ball (c n) (r n))) (htop : Tendsto r atTop atTop) :
    IsUnboundedNestedBalls c r := by
  refine ⟨hr_pos, hmono, monotone_nat_of_le_succ fun n ↦ ?_, htop⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let e : F := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let t : ℝ := max 0 (r n - ε / 2)
  have ht_nonneg : 0 ≤ t := le_max_left _ _
  have ht_lt : t < r n := max_lt (hr_pos n) (sub_lt_self _ (half_pos hε))
  have hp : c n + t • e ∈ ball (c (n + 1)) (r (n + 1)) := by
    refine hmono (Nat.le_succ n) ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul_of_nonneg ht_nonneg, he, mul_one]
    exact ht_lt
  have hm : c n - t • e ∈ ball (c (n + 1)) (r (n + 1)) := by
    refine hmono (Nat.le_succ n) ?_
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_smul_of_nonneg ht_nonneg, he,
      mul_one]
    exact ht_lt
  rw [mem_ball_iff_norm] at hp hm
  have hdiam : ‖(c n + t • e) - (c n - t • e)‖ < 2 * r (n + 1) := by
    calc ‖(c n + t • e) - (c n - t • e)‖
        = ‖((c n + t • e) - c (n + 1)) - ((c n - t • e) - c (n + 1))‖ := by congr 1; abel
      _ ≤ ‖(c n + t • e) - c (n + 1)‖ + ‖(c n - t • e) - c (n + 1)‖ := norm_sub_le _ _
      _ < r (n + 1) + r (n + 1) := add_lt_add hp hm
      _ = 2 * r (n + 1) := by ring
  have hte : ‖(c n + t • e) - (c n - t • e)‖ = 2 * t := by
    have heq : (c n + t • e) - (c n - t • e) = (2 * t) • e := by module
    rw [heq, norm_smul_of_nonneg (by positivity), he, mul_one]
  linarith [le_max_right (0 : ℝ) (r n - ε / 2)]

/-- Exact infimum of a continuous real linear functional on a nonempty open ball:
`sInf (f '' Metric.ball z r) = f z - r * ‖f‖` for every `0 < r`. -/
theorem sInf_image_ball_eq (f : StrongDual ℝ E) (z : E) {r : ℝ} (hr : 0 < r) :
    sInf (f '' ball z r) = f z - r * ‖f‖ := by
  have hne : (f '' ball z r).Nonempty := (nonempty_ball.2 hr).image f
  have h_low (y : E) (hy : y ∈ ball z r) : f z - r * ‖f‖ ≤ f y := by
    have hnorm : f z - f y ≤ ‖f‖ * r := by
      calc f z - f y = f (z - y) := (map_sub f z y).symm
        _ ≤ ‖f (z - y)‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖z - y‖ := f.le_opNorm _
        _ = ‖f‖ * ‖y - z‖ := by rw [norm_sub_rev]
        _ ≤ ‖f‖ * r := mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hy).le (norm_nonneg f)
    linarith
  have h_bdd_fn : ∀ y ∈ f '' ball z r, f z - r * ‖f‖ ≤ y := by
    rintro _ ⟨y, hy, rfl⟩
    exact h_low y hy
  have h_bdd : BddBelow (f '' ball z r) := ⟨f z - r * ‖f‖, h_bdd_fn⟩
  have hle : f z - r * ‖f‖ ≤ sInf (f '' ball z r) := le_csInf hne h_bdd_fn
  refine le_antisymm ?_ hle
  rcases eq_or_lt_of_le (norm_nonneg f) with hf0 | hf_pos
  · calc sInf (f '' ball z r) ≤ f z := csInf_le h_bdd (mem_image_of_mem f (mem_ball_self hr))
      _ = f z - r * ‖f‖ := by rw [← hf0, mul_zero, sub_zero]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := min (r * ‖f‖) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (mul_pos hr hf_pos) (half_pos hε)
    have hlt_norm : (‖f‖ * r - δ) / r < ‖f‖ := by rw [div_lt_iff₀ hr]; linarith
    have hnonneg_s : 0 ≤ max 0 ((‖f‖ * r - δ) / r) := le_max_left _ _
    have hlt_s : max 0 ((‖f‖ * r - δ) / r) < ‖f‖ := max_lt hf_pos hlt_norm
    obtain ⟨w, hw⟩ := (StrongDual.exists_mul_norm_lt_re_apply_iff f hnonneg_s).mpr hlt_s
    rw [RCLike.re_to_real] at hw
    have hw_pos : 0 < ‖w‖ := by
      by_contra hle0
      have hwn : ‖w‖ = 0 := le_antisymm (not_lt.1 hle0) (norm_nonneg w)
      have hfw0 : ‖f w‖ ≤ 0 := (f.le_opNorm w).trans (by rw [hwn, mul_zero])
      have hfw' : f w = 0 := by simpa [Real.norm_eq_abs] using hfw0
      rw [hwn, mul_zero, hfw'] at hw
      exact lt_irrefl 0 hw
    set t : ℝ := max (r / 2) (r - ε / (4 * ‖f‖))
    have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hr) (le_max_left _ _)
    have ht_lt_r : t < r := max_lt (half_lt_self hr) (sub_lt_self r (by positivity))
    set y : E := z - (t / ‖w‖) • w
    have hy_ball : y ∈ ball z r := by
      rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg,
        norm_smul_of_nonneg (div_nonneg ht_pos.le hw_pos.le),
        div_mul_cancel₀ _ hw_pos.ne']
      exact ht_lt_r
    have hfw : ((‖f‖ * r - δ) / r) * ‖w‖ < f w :=
      calc ((‖f‖ * r - δ) / r) * ‖w‖
          ≤ max 0 ((‖f‖ * r - δ) / r) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w)
        _ < f w := hw
    have hfy_bound : f y < f z - r * ‖f‖ + ε := by
      have hscale : f ((t / ‖w‖) • w) = (t / ‖w‖) * f w := by simp
      have hdiv : (‖f‖ * r - δ) / r * t < (t / ‖w‖) * f w := by
        calc ((‖f‖ * r - δ) / r) * t
            = (t / ‖w‖) * (((‖f‖ * r - δ) / r) * ‖w‖) := by field_simp [hw_pos.ne']
          _ < (t / ‖w‖) * f w := mul_lt_mul_of_pos_left hfw (div_pos ht_pos hw_pos)
      have hsub1 : f z - f y = (t / ‖w‖) * f w := by simp [y, hscale]
      have hrt : (‖f‖ * r - δ) / r * t = (r * ‖f‖ - δ) * (t / r) := by ring
      have htr : r - ε / (4 * ‖f‖) ≤ t := le_max_right _ _
      have hloss : (r * ‖f‖ - δ) * (t / r) ≥ r * ‖f‖ - δ - ε / 4 := by
        have h1 : (r - ε / (4 * ‖f‖)) / r = 1 - ε / (4 * r * ‖f‖) := by
          field_simp [hr.ne', hf_pos.ne']
        have hpos_coef : 0 ≤ r * ‖f‖ - δ := sub_nonneg.2 (min_le_left _ _)
        calc r * ‖f‖ - δ - ε / 4
            ≤ r * ‖f‖ - δ - (r * ‖f‖ - δ) * (ε / (4 * r * ‖f‖)) := by
              have hmul : (r * ‖f‖ - δ) * (ε / (4 * r * ‖f‖)) ≤
                  (r * ‖f‖) * (ε / (4 * r * ‖f‖)) := by gcongr; linarith [hδ_pos]
              have hsimp : (r * ‖f‖) * (ε / (4 * r * ‖f‖)) = ε / 4 := by
                field_simp [hr.ne', hf_pos.ne']
              linarith
          _ = (r * ‖f‖ - δ) * (1 - ε / (4 * r * ‖f‖)) := by ring
          _ = (r * ‖f‖ - δ) * ((r - ε / (4 * ‖f‖)) / r) := by rw [h1]
          _ ≤ (r * ‖f‖ - δ) * (t / r) := by gcongr
      have hδ_le : δ ≤ ε / 2 := min_le_right _ _
      linarith
    exact (csInf_le h_bdd (mem_image_of_mem f hy_ball)).trans hfy_bound.le

/-- A subset `Φ ⊆ closedBall (0 : StrongDual ℝ E) 1` is a **norming set** for `E` if
`‖x‖ = sSup ((fun f ↦ f x) '' Φ)` for every `x : E`. -/
def IsNormingSet (Φ : Set (StrongDual ℝ E)) : Prop :=
  Φ ⊆ closedBall (0 : StrongDual ℝ E) 1 ∧ ∀ x : E, ‖x‖ = sSup ((fun f ↦ f x) '' Φ)

/-- Defining characterization of `NormedSpace.IsNormingSet`. -/
theorem isNormingSet_def (Φ : Set (StrongDual ℝ E)) :
    IsNormingSet Φ ↔
      Φ ⊆ closedBall (0 : StrongDual ℝ E) 1 ∧ ∀ x : E, ‖x‖ = sSup ((fun f ↦ f x) '' Φ) :=
  Iff.rfl

/-- Equivalence characterization of `NormedSpace.IsNormingSet`. -/
@[grind =]
theorem isNormingSet_iff {Φ : Set (StrongDual ℝ E)} :
    IsNormingSet Φ ↔
      Φ ⊆ closedBall (0 : StrongDual ℝ E) 1 ∧ ∀ x : E, ‖x‖ = sSup ((fun f ↦ f x) '' Φ) :=
  Iff.rfl

/-- A sequence `u : ℕ → E` is **asymptotically normed** by `Φ ⊆ StrongDual ℝ E` if for every
`ε > 0`, there exist `f ∈ Φ` and `N : ℕ` such that `1 - ε < f (u n)` for all `n ≥ N`. -/
def IsAsymptoticallyNormed (u : ℕ → E) (Φ : Set (StrongDual ℝ E)) : Prop :=
  ∀ ε > 0, ∃ f ∈ Φ, ∃ N : ℕ, ∀ n ≥ N, 1 - ε < f (u n)

/-- Defining characterization of `NormedSpace.IsAsymptoticallyNormed`. -/
theorem isAsymptoticallyNormed_def (u : ℕ → E) (Φ : Set (StrongDual ℝ E)) :
    IsAsymptoticallyNormed u Φ ↔ ∀ ε > 0, ∃ f ∈ Φ, ∃ N : ℕ, ∀ n ≥ N, 1 - ε < f (u n) :=
  Iff.rfl

/-- Equivalence characterization of `NormedSpace.IsAsymptoticallyNormed`. -/
@[grind =]
theorem isAsymptoticallyNormed_iff {u : ℕ → E} {Φ : Set (StrongDual ℝ E)} :
    IsAsymptoticallyNormed u Φ ↔ ∀ ε > 0, ∃ f ∈ Φ, ∃ N : ℕ, ∀ n ≥ N, 1 - ε < f (u n) :=
  Iff.rfl

/-- For a dual sequence `u' : ℕ → StrongDual ℝ E`, being asymptotically normed by the canonical
image of a predual set `S : Set E` unfolds to predual evaluations `1 - ε < u' n x`. -/
@[simp, grind =]
theorem isAsymptoticallyNormed_image_inclusionInDoubleDual_iff
    {u' : ℕ → StrongDual ℝ E} {S : Set E} :
    IsAsymptoticallyNormed u' (inclusionInDoubleDual ℝ E '' S) ↔
      ∀ ε > 0, ∃ x ∈ S, ∃ N : ℕ, ∀ n ≥ N, 1 - ε < u' n x := by
  simp only [isAsymptoticallyNormed_iff, mem_image]
  constructor
  · intro h ε hε
    obtain ⟨_, ⟨x, hx, rfl⟩, N, hN⟩ := h ε hε
    exact ⟨x, hx, N, fun n hn ↦ by simpa only [dual_def] using hN n hn⟩
  · intro h ε hε
    obtain ⟨x, hx, N, hN⟩ := h ε hε
    exact ⟨inclusionInDoubleDual ℝ E x, ⟨x, hx, rfl⟩, N,
      fun n hn ↦ by simpa only [dual_def] using hN n hn⟩

end NestedBallsAndNorming

end NormedSpace
