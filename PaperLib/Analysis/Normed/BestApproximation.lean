module

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Normed.Module.DualitySet
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Proximinal and Chebyshev Subsets, Metric Projections, and Singer's Theorem

This module develops best approximation in pseudo-metric, seminormed, and normed vector spaces over
`ℝ` and `ℂ`, linking metric minimization to extremal Hahn--Banach functionals annihilating the
approximating subspace (Singer, 1970).

Given `s : Set X` in a pseudo-metric space `X` and `x : X`, `NormedSpace.metricProjSet s x` is the
set of best approximations `{y ∈ s | dist x y = Metric.infDist x s}`, `NormedSpace.IsProximinal s`
asserts that `metricProjSet s x` is nonempty for every `x`, and `NormedSpace.IsChebyshev s` asserts
that `metricProjSet s x` is a singleton for every `x`, inducing `NormedSpace.chebyshevProj`.

We prove convexity, closedness, and boundedness of `metricProjSet s x`, closedness of proximinal
subsets in metric spaces, proximinality of finite-dimensional subspaces over proper nontrivially
normed fields and of nonempty closed convex subsets in reflexive spaces, and uniqueness of best
approximations on convex subsets of strictly convex real normed spaces. For `M : Submodule 𝕜 E`
over `RCLike 𝕜`, we prove Singer's dual extremal characterization via `TauCeti.dualitySet` and
`Submodule.exists_dual_eq_infDist`, the nonlinear calculus and Holmes--Singer linearity criterion
for `chebyshevProj`, the bridge to `Submodule.starProjection` in inner product spaces, James's
non-proximinal closed hyperplane in `C₀(ℕ, ℝ)`, a proximinal non-Chebyshev subspace of `Fin 2 → ℝ`,
and a nontrivial Chebyshev subspace of `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `NormedSpace.metricProjSet`, `NormedSpace.IsProximinal`, `NormedSpace.IsChebyshev`,
  `NormedSpace.chebyshevProj`: metric projection sets, proximinal and Chebyshev sets, and the
  Chebyshev metric projection map.
* `NormedSpace.mem_metricProjSet_iff_forall_dist_le`,
  `NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le`: guarded best-approximation
  characterizations for nonempty sets.
* `NormedSpace.convex_metricProjSet`, `NormedSpace.isClosed_metricProjSet`,
  `NormedSpace.isBounded_metricProjSet`, `NormedSpace.IsProximinal.isClosed`,
  `NormedSpace.IsProximinal.nonempty`: geometric and topological properties of metric projections.
* `Submodule.isProximinal_of_finiteDimensional`,
  `NormedSpace.isProximinal_of_surjective_inclusionInDoubleDual`,
  `Submodule.isProximinal_of_isClosed_of_surjective_inclusionInDoubleDual`: finite-dimensional and
  reflexive Banach existence of best approximations.
* `NormedSpace.subsingleton_metricProjSet_of_convex`,
  `NormedSpace.isChebyshev_iff_isProximinal_of_convex`, `Submodule.isChebyshev_iff_isProximinal`,
  `NormedSpace.isChebyshev_of_surjective_inclusionInDoubleDual`: strict-convexity uniqueness.
* `Submodule.mem_metricProjSet_iff_exists_dualitySet`,
  `Submodule.mem_metricProjSet_iff_exists_norm_le_one`, `Submodule.mem_metricProjSet_tfae`:
  Singer's dual extremal characterization of best approximations.
* `Submodule.chebyshevProj_eq_self_of_mem`, `Submodule.chebyshevProj_zero`,
  `Submodule.chebyshevProj_idem`, `Submodule.chebyshevProj_add_mem`,
  `Submodule.chebyshevProj_smul`, `Submodule.norm_chebyshevProj_sub_le`,
  `Submodule.isLinearMap_chebyshevProj_iff`, `Submodule.exists_linearMap_eq_chebyshevProj_iff`,
  `Submodule.isChebyshev_of_hasOrthogonalProjection`,
  `Submodule.chebyshevProj_eq_starProjection`: Chebyshev projection calculus, Holmes--Singer
  linearity criterion, and inner-product orthogonal projection bridge.
* `NormedSpace.dyadicFunctional`, `NormedSpace.norm_dyadicFunctional`,
  `NormedSpace.abs_dyadicFunctional_lt_one`, `NormedSpace.isClosed_ker_dyadicFunctional`,
  `NormedSpace.not_isProximinal_ker_dyadicFunctional`, `NormedSpace.fstAxisSubmodule`,
  `NormedSpace.isProximinal_fstAxisSubmodule`, `NormedSpace.not_isChebyshev_fstAxisSubmodule`,
  `NormedSpace.euclideanFstAxisSubmodule`, `NormedSpace.isChebyshev_euclideanFstAxisSubmodule`:
  counterexamples and nontrivial witnesses in `C₀(ℕ, ℝ)`, `Fin 2 → ℝ`, and
  `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open Bornology Filter Function Metric Set Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace NormedSpace

/-! ### Metric projection sets, proximinal sets, and Chebyshev sets -/

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- The **metric projection set** (or set of best approximations) of `x : X` onto `s : Set X`:
`P_s(x) = {y ∈ s | dist x y = Metric.infDist x s}`. -/
def metricProjSet (s : Set X) (x : X) : Set X := {y ∈ s | dist x y = infDist x s}

/-- Defining formula for `NormedSpace.metricProjSet`. -/
theorem metricProjSet_def (s : Set X) (x : X) :
    metricProjSet s x = {y ∈ s | dist x y = infDist x s} := rfl

/-- Membership in `NormedSpace.metricProjSet s x` unfolds to membership in `s` and minimal distance
`dist x y = Metric.infDist x s`. -/
@[simp, grind =]
theorem mem_metricProjSet_iff {s : Set X} {x y : X} :
    y ∈ metricProjSet s x ↔ y ∈ s ∧ dist x y = infDist x s := Iff.rfl

/-- Every best approximation in `metricProjSet s x` belongs to `s`. -/
theorem metricProjSet_subset (s : Set X) (x : X) :
    metricProjSet s x ⊆ s := fun _ hy ↦ hy.1

/-- The metric projection set equals the intersection of `s` with the closed ball of radius
`Metric.infDist x s` centered at `x`. -/
theorem metricProjSet_eq_inter_closedBall (s : Set X) (x : X) :
    metricProjSet s x = s ∩ closedBall x (infDist x s) := by
  ext y
  simp only [mem_metricProjSet_iff, mem_inter_iff, mem_closedBall']
  exact and_congr_right fun hy ↦ ⟨le_of_eq, fun hle ↦ le_antisymm hle (infDist_le_dist_of_mem hy)⟩

/-- The metric projection set onto the empty set is empty. -/
@[simp, grind =]
theorem metricProjSet_empty (x : X) : metricProjSet (∅ : Set X) x = ∅ := by ext y; simp

/-- At any point `x ∈ s`, `x` is a best approximation to itself in `s`. -/
theorem self_mem_metricProjSet {s : Set X} {x : X} (hx : x ∈ s) :
    x ∈ metricProjSet s x :=
  ⟨hx, by simp [infDist_zero_of_mem hx]⟩

/-- Membership in the metric projection set onto `Set.univ` is equivalent to zero distance from
`x`. -/
theorem mem_metricProjSet_univ_iff {x y : X} :
    y ∈ metricProjSet (Set.univ : Set X) x ↔ dist x y = 0 := by
  simp [infDist_zero_of_mem (Set.mem_univ x)]

/-- Guarded characterization of best approximations for a nonempty set `s`: `y ∈ metricProjSet s x`
holds if and only if `y ∈ s` and `dist x y ≤ dist x z` for all `z ∈ s`. -/
theorem mem_metricProjSet_iff_forall_dist_le {s : Set X} (hs : s.Nonempty) {x y : X} :
    y ∈ metricProjSet s x ↔ y ∈ s ∧ ∀ z ∈ s, dist x y ≤ dist x z := by
  rw [mem_metricProjSet_iff]
  refine and_congr_right fun hy ↦ ⟨fun h z hz ↦ h ▸ infDist_le_dist_of_mem hz, fun h ↦ ?_⟩
  exact le_antisymm ((le_infDist hs).mpr h) (infDist_le_dist_of_mem hy)

/-- If `s` is closed in `X`, then `metricProjSet s x` is closed for every `x : X`. -/
theorem isClosed_metricProjSet {s : Set X} (hs : IsClosed s) (x : X) :
    IsClosed (metricProjSet s x) := by
  rw [metricProjSet_eq_inter_closedBall]
  exact hs.inter isClosed_closedBall

/-- For any subset `s : Set X` and `x : X`, `metricProjSet s x` is bounded in `X`. -/
theorem isBounded_metricProjSet (s : Set X) (x : X) :
    IsBounded (metricProjSet s x) := by
  rw [metricProjSet_eq_inter_closedBall]
  exact isBounded_closedBall.subset Set.inter_subset_right

/-- A subset `s : Set X` of a pseudo-metric space is **proximinal** if every `x : X` admits at
least one best approximation in `s`. -/
def IsProximinal (s : Set X) : Prop := ∀ x : X, (metricProjSet s x).Nonempty

/-- Defining characterization of `NormedSpace.IsProximinal`. -/
theorem isProximinal_def (s : Set X) :
    IsProximinal s ↔ ∀ x : X, (metricProjSet s x).Nonempty := Iff.rfl

/-- Unfolding characterization of `NormedSpace.IsProximinal`. -/
@[grind =]
theorem isProximinal_iff {s : Set X} :
    IsProximinal s ↔ ∀ x : X, ∃ y ∈ s, dist x y = infDist x s := Iff.rfl

/-- A subset `s : Set X` of a pseudo-metric space is a **Chebyshev set** if every `x : X` admits a
unique best approximation in `s`. -/
def IsChebyshev (s : Set X) : Prop := ∀ x : X, ∃! y : X, y ∈ metricProjSet s x

/-- Defining characterization of `NormedSpace.IsChebyshev`. -/
theorem isChebyshev_def (s : Set X) :
    IsChebyshev s ↔ ∀ x : X, ∃! y : X, y ∈ metricProjSet s x := Iff.rfl

/-- Unfolding characterization of `NormedSpace.IsChebyshev`. -/
@[grind =]
theorem isChebyshev_iff {s : Set X} :
    IsChebyshev s ↔ ∀ x : X, ∃! y : X, y ∈ s ∧ dist x y = infDist x s := Iff.rfl

/-- Every Chebyshev set is proximinal. -/
theorem IsChebyshev.isProximinal {s : Set X} (hs : IsChebyshev s) :
    IsProximinal s :=
  fun x ↦ let ⟨y, hy, _⟩ := hs x; ⟨y, hy⟩

/-- A subset `s` is Chebyshev if and only if it is proximinal and every metric projection set
`metricProjSet s x` is a subsingleton. -/
theorem isChebyshev_iff_isProximinal_and_subsingleton {s : Set X} :
    IsChebyshev s ↔ IsProximinal s ∧ ∀ x : X, (metricProjSet s x).Subsingleton :=
  ⟨fun hs ↦ ⟨hs.isProximinal, fun x _ hy₁ _ hy₂ ↦ (hs x).unique hy₁ hy₂⟩,
    fun ⟨hp, hsub⟩ x ↦
      let ⟨y, hy⟩ := hp x
      ⟨y, hy, fun _ hz ↦ hsub x hz hy⟩⟩

/-- The **Chebyshev metric projection** `π_s : X → X` onto a Chebyshev subset `s : Set X`,
sending each `x : X` to the unique element of `metricProjSet s x`. -/
noncomputable def chebyshevProj {s : Set X} (hs : IsChebyshev s) (x : X) : X := (hs x).choose

/-- Defining formula for `NormedSpace.chebyshevProj`. -/
theorem chebyshevProj_def {s : Set X} (hs : IsChebyshev s) (x : X) :
    chebyshevProj hs x = (hs x).choose := rfl

/-- The Chebyshev projection of `x` lies in `metricProjSet s x`. -/
@[grind .]
theorem chebyshevProj_mem_metricProjSet {s : Set X} (hs : IsChebyshev s) (x : X) :
    chebyshevProj hs x ∈ metricProjSet s x := (hs x).choose_spec.1

/-- The Chebyshev projection of `x` belongs to `s`. -/
@[simp, grind .]
theorem chebyshevProj_mem {s : Set X} (hs : IsChebyshev s) (x : X) :
    chebyshevProj hs x ∈ s := (chebyshevProj_mem_metricProjSet hs x).1

/-- The distance from `x` to `chebyshevProj hs x` equals `Metric.infDist x s`. -/
@[simp, grind =]
theorem dist_chebyshevProj_eq_infDist {s : Set X} (hs : IsChebyshev s) (x : X) :
    dist x (chebyshevProj hs x) = infDist x s := (chebyshevProj_mem_metricProjSet hs x).2

/-- Uniqueness characterization of `chebyshevProj`: a point `y : X` equals `chebyshevProj hs x`
if and only if `y ∈ metricProjSet s x`. -/
theorem eq_chebyshevProj_iff {s : Set X} (hs : IsChebyshev s) {x y : X} :
    y = chebyshevProj hs x ↔ y ∈ metricProjSet s x :=
  ⟨fun h ↦ h ▸ chebyshevProj_mem_metricProjSet hs x, (hs x).choose_spec.2 y⟩

/-- Symmetric uniqueness characterization of `chebyshevProj`. -/
theorem chebyshevProj_eq_iff {s : Set X} (hs : IsChebyshev s) {x y : X} :
    chebyshevProj hs x = y ↔ y ∈ metricProjSet s x := by
  rw [eq_comm, eq_chebyshevProj_iff]

/-- Every point `y ∈ s` bounds the distance `dist x (chebyshevProj hs x)` from above. -/
theorem dist_chebyshevProj_le {s : Set X} (hs : IsChebyshev s) (x : X) {y : X} (hy : y ∈ s) :
    dist x (chebyshevProj hs x) ≤ dist x y := by
  rw [dist_chebyshevProj_eq_infDist]
  exact infDist_le_dist_of_mem hy

/-- A point `y` equals `chebyshevProj hs x` if and only if `y ∈ s` and `dist x y ≤ dist x z` for
all `z ∈ s`. -/
theorem eq_chebyshevProj_iff_forall_dist_le {s : Set X} (hs : IsChebyshev s) {x y : X} :
    y = chebyshevProj hs x ↔ y ∈ s ∧ ∀ z ∈ s, dist x y ≤ dist x z := by
  rw [eq_chebyshevProj_iff,
    mem_metricProjSet_iff_forall_dist_le ⟨chebyshevProj hs x, chebyshevProj_mem hs x⟩]

/-- Every proximinal subset of a nonempty pseudo-metric space is nonempty. -/
theorem IsProximinal.nonempty [Nonempty X] {s : Set X} (hs : IsProximinal s) :
    s.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy, -⟩ := hs x
  exact ⟨y, hy⟩

/-- In a nonempty pseudo-metric space, the empty set is not proximinal. -/
@[simp]
theorem not_isProximinal_empty [Nonempty X] : ¬ IsProximinal (∅ : Set X) :=
  fun hs ↦ Set.not_nonempty_empty hs.nonempty

/-- In a nonempty pseudo-metric space, the empty set is not Chebyshev. -/
@[simp]
theorem not_isChebyshev_empty [Nonempty X] : ¬ IsChebyshev (∅ : Set X) :=
  fun hs ↦ not_isProximinal_empty hs.isProximinal

/-- The whole space `Set.univ` is proximinal in any pseudo-metric space. -/
@[simp]
theorem isProximinal_univ : IsProximinal (Set.univ : Set X) :=
  fun x ↦ ⟨x, self_mem_metricProjSet (Set.mem_univ x)⟩

/-- Every nonempty compact subset of a pseudo-metric space is proximinal. -/
theorem _root_.IsCompact.isProximinal {s : Set X} (hs : IsCompact s) (hne : s.Nonempty) :
    IsProximinal s :=
  fun x ↦ by
    obtain ⟨y, hys, hy⟩ := hs.exists_infDist_eq_dist hne x
    exact ⟨y, hys, hy.symm⟩

/-- Every nonempty closed subset of a proper pseudo-metric space is proximinal. -/
theorem _root_.IsClosed.isProximinal [ProperSpace X] {s : Set X} (hs : IsClosed s)
    (hne : s.Nonempty) : IsProximinal s :=
  fun x ↦ by
    obtain ⟨y, hys, hy⟩ := hs.exists_infDist_eq_dist hne x
    exact ⟨y, hys, hy.symm⟩

end PseudoMetricSpace

section MetricSpace

variable {X : Type*} [MetricSpace X]

/-- In a metric space, the metric projection set onto `{a}` is `{a}`. -/
@[simp]
theorem metricProjSet_singleton (a x : X) :
    metricProjSet ({a} : Set X) x = {a} := by
  ext y
  simp only [mem_metricProjSet_iff, mem_singleton_iff, infDist_singleton, and_iff_left_iff_imp]
  rintro rfl
  rfl

/-- Every singleton in a metric space is a Chebyshev set. -/
@[simp]
theorem isChebyshev_singleton (a : X) : IsChebyshev ({a} : Set X) :=
  fun _ ↦ ⟨a, by simp, fun _ hy ↦ by simpa using hy⟩

/-- Every singleton in a metric space is proximinal. -/
@[simp]
theorem isProximinal_singleton (a : X) :
    IsProximinal ({a} : Set X) := (isChebyshev_singleton a).isProximinal

/-- In a metric space, the whole space `Set.univ` is a Chebyshev set. -/
@[simp]
theorem isChebyshev_univ :
    IsChebyshev (Set.univ : Set X) :=
  fun x ↦ ⟨x, self_mem_metricProjSet (Set.mem_univ x), fun _ hy ↦
    (dist_eq_zero.mp ((mem_metricProjSet_univ_iff.mp hy))).symm⟩

/-- In a metric space, every proximinal subset is closed. -/
theorem IsProximinal.isClosed {s : Set X} (hs : IsProximinal s) :
    IsClosed s := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨y, hys, hyd⟩ := hs x
  have hne : s.Nonempty := ⟨y, hys⟩
  have hzero : infDist x s = 0 := (mem_closure_iff_infDist_zero hne).mp hx
  have hxy : x = y := dist_eq_zero.mp (hyd.trans hzero)
  exact hxy ▸ hys

/-- In a metric space, every Chebyshev subset is closed. -/
theorem IsChebyshev.isClosed {s : Set X} (hs : IsChebyshev s) :
    IsClosed s := hs.isProximinal.isClosed

/-- On a Chebyshev subset of a metric space, `chebyshevProj hs` fixes every element of `s`. -/
@[simp, grind =]
theorem chebyshevProj_eq_self_of_mem {s : Set X} (hs : IsChebyshev s) {x : X} (hx : x ∈ s) :
    chebyshevProj hs x = x :=
  (chebyshevProj_eq_iff hs).mpr (self_mem_metricProjSet hx)

/-- On a Chebyshev subset of a metric space, `chebyshevProj hs x = x` holds if and only if
`x ∈ s`. -/
@[simp]
theorem chebyshevProj_eq_self_iff {s : Set X} (hs : IsChebyshev s) {x : X} :
    chebyshevProj hs x = x ↔ x ∈ s :=
  ⟨fun h ↦ h ▸ chebyshevProj_mem hs x, chebyshevProj_eq_self_of_mem hs⟩

/-- The Chebyshev metric projection onto a Chebyshev subset of a metric space is idempotent. -/
@[grind =]
theorem chebyshevProj_idem {s : Set X} (hs : IsChebyshev s) (x : X) :
    chebyshevProj hs (chebyshevProj hs x) = chebyshevProj hs x :=
  chebyshevProj_eq_self_of_mem hs (chebyshevProj_mem hs x)

end MetricSpace

/-! ### Convexity, reflexive existence, and strict-convexity uniqueness -/

section SeminormedAddCommGroup

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Norm characterization of membership in `metricProjSet s x`. -/
theorem mem_metricProjSet_iff_norm_sub_eq_infDist {s : Set E} {x y : E} :
    y ∈ metricProjSet s x ↔ y ∈ s ∧ ‖x - y‖ = infDist x s := by
  rw [mem_metricProjSet_iff, dist_eq_norm]

/-- Guarded norm characterization of best approximations for a nonempty subset `s : Set E`:
`y ∈ metricProjSet s x` holds if and only if `y ∈ s` and `‖x - y‖ ≤ ‖x - z‖` for all `z ∈ s`. -/
theorem mem_metricProjSet_iff_forall_norm_sub_le {s : Set E} (hs : s.Nonempty) {x y : E} :
    y ∈ metricProjSet s x ↔ y ∈ s ∧ ∀ z ∈ s, ‖x - y‖ ≤ ‖x - z‖ := by
  simp_rw [mem_metricProjSet_iff_forall_dist_le hs, dist_eq_norm]

/-- For a Chebyshev subset `s : Set E`, `‖x - chebyshevProj hs x‖ = Metric.infDist x s`. -/
@[simp, grind =]
theorem norm_sub_chebyshevProj_eq_infDist {s : Set E} (hs : IsChebyshev s) (x : E) :
    ‖x - chebyshevProj hs x‖ = infDist x s := by
  rw [← dist_eq_norm, dist_chebyshevProj_eq_infDist]

/-- Every `y ∈ s` bounds `‖x - chebyshevProj hs x‖` from above. -/
theorem norm_sub_chebyshevProj_le {s : Set E} (hs : IsChebyshev s) (x : E) {y : E} (hy : y ∈ s) :
    ‖x - chebyshevProj hs x‖ ≤ ‖x - y‖ := by
  simpa only [dist_eq_norm] using dist_chebyshevProj_le hs x hy

/-- A point `y` equals `chebyshevProj hs x` if and only if `y ∈ s` and `‖x - y‖ ≤ ‖x - z‖` for all
`z ∈ s`. -/
theorem eq_chebyshevProj_iff_forall_norm_sub_le {s : Set E} (hs : IsChebyshev s) {x y : E} :
    y = chebyshevProj hs x ↔ y ∈ s ∧ ∀ z ∈ s, ‖x - y‖ ≤ ‖x - z‖ := by
  simp_rw [eq_chebyshevProj_iff_forall_dist_le hs, dist_eq_norm]

/-- The metric projection set `metricProjSet s x` is convex whenever `s` is convex over `ℝ`. -/
theorem convex_metricProjSet [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s) (x : E) :
    Convex ℝ (metricProjSet s x) := by
  rw [metricProjSet_eq_inter_closedBall]
  exact hs.inter (convex_closedBall x (infDist x s))

/-- **Reflexive Banach existence of best approximations**: in a reflexive seminormed space over
`𝕜` (`RCLike 𝕜`), every nonempty norm-closed real-convex subset `s : Set E` is proximinal. -/
theorem isProximinal_of_surjective_inclusionInDoubleDual {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (hE : Surjective (inclusionInDoubleDual 𝕜 E))
    {s : Set E} (hs : s.Nonempty) (hclosed : IsClosed s) (hconv : Convex ℝ s) :
    IsProximinal s := by
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' 𝕜
  intro x
  let K : ℕ → Set E := fun n ↦ s ∩ closedBall x (infDist x s + 1 / (n + 1 : ℝ))
  have hK_ne : ∀ n, (K n).Nonempty := fun n ↦ by
    have hlt : infDist x s < infDist x s + 1 / (n + 1 : ℝ) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨y, hys, hy⟩ := (infDist_lt_iff hs).mp hlt
    exact ⟨y, hys, mem_closedBall'.mpr hy.le⟩
  have hK_compact : ∀ n, IsCompact (toWeakSpace 𝕜 E '' K n) := fun n ↦
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hE
      (hclosed.inter isClosed_closedBall)
      (hconv.inter (convex_closedBall x _))
      (IsBounded.subset isBounded_closedBall Set.inter_subset_right)
  have hK_closed : ∀ n, IsClosed (toWeakSpace 𝕜 E '' K n) := fun n ↦ by
    have hcl : IsClosed (K n) := hclosed.inter isClosed_closedBall
    have hcv : Convex ℝ (K n) := hconv.inter (convex_closedBall x _)
    have heq : toWeakSpace 𝕜 E '' K n = closure (toWeakSpace 𝕜 E '' K n) := by
      rw [← hcv.toWeakSpace_closure 𝕜, hcl.closure_eq]
    rw [heq]
    exact isClosed_closure
  have hK_anti : ∀ n, toWeakSpace 𝕜 E '' K (n + 1) ⊆ toWeakSpace 𝕜 E '' K n := fun n ↦ by
    refine Set.image_mono (Set.inter_subset_inter_right s (closedBall_subset_closedBall ?_))
    gcongr
    exact Nat.le_succ n
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ toWeakSpace 𝕜 E '' K n) hK_anti (fun n ↦ (hK_ne n).image _) (hK_compact 0) hK_closed
  rw [Set.mem_iInter] at hw
  let y : E := (toWeakSpace 𝕜 E).symm w
  have hyK : ∀ n, y ∈ K n := fun n ↦ by
    obtain ⟨z, hz, hzw⟩ := hw n
    have hzy : z = y := by
      simpa [y] using congrArg (toWeakSpace 𝕜 E).symm hzw
    rwa [← hzy]
  refine ⟨y, (hyK 0).1, le_antisymm ?_ (infDist_le_dist_of_mem (hyK 0).1)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hyn : dist x y ≤ infDist x s + 1 / (n + 1 : ℝ) := by
    simpa [mem_closedBall, dist_comm] using (hyK n).2
  linarith

end SeminormedAddCommGroup

section StrictConvexSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

/-- **Strict-convexity uniqueness of best approximations**: in a strictly convex real normed space,
for every convex subset `s : Set E` and every `x : E`, `metricProjSet s x` has at most one
element. -/
theorem subsingleton_metricProjSet_of_convex {s : Set E} (hs : Convex ℝ s) (x : E) :
    (metricProjSet s x).Subsingleton := by
  rintro y₁ ⟨hy₁s, hy₁d⟩ y₂ ⟨hy₂s, hy₂d⟩
  by_contra hne
  have hm_mem : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ ∈ s :=
    hs hy₁s hy₂s (by positivity) (by positivity) (by norm_num)
  have hy₁_ball : y₁ ∈ closedBall x (infDist x s) := mem_closedBall'.mpr hy₁d.le
  have hy₂_ball : y₂ ∈ closedBall x (infDist x s) := mem_closedBall'.mpr hy₂d.le
  have hm_ball : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ ∈ ball x (infDist x s) :=
    combo_mem_ball_of_ne hy₁_ball hy₂_ball hne (by positivity) (by positivity) (by norm_num)
  rw [mem_ball'] at hm_ball
  exact hm_ball.not_ge (infDist_le_dist_of_mem hm_mem)

/-- In a strictly convex real normed space, a convex subset `s : Set E` is Chebyshev if and only if
it is proximinal. -/
theorem isChebyshev_iff_isProximinal_of_convex {s : Set E} (hs : Convex ℝ s) :
    IsChebyshev s ↔ IsProximinal s := by
  rw [isChebyshev_iff_isProximinal_and_subsingleton]
  exact and_iff_left (subsingleton_metricProjSet_of_convex hs)

/-- In a strictly convex real normed space, every nonempty closed convex subset in a reflexive
space is a Chebyshev set. -/
theorem isChebyshev_of_surjective_inclusionInDoubleDual {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] (hE : Surjective (inclusionInDoubleDual 𝕜 E))
    {s : Set E} (hs : s.Nonempty) (hclosed : IsClosed s) (hconv : Convex ℝ s) :
    IsChebyshev s :=
  (isChebyshev_iff_isProximinal_of_convex hconv).mpr
    (isProximinal_of_surjective_inclusionInDoubleDual hE hs hclosed hconv)

end StrictConvexSpace

end NormedSpace

namespace Submodule

/-! ### Finite-dimensional, reflexive, and strictly convex subspace specializations -/

section FiniteDimensional

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every finite-dimensional subspace `M : Submodule 𝕜 E` over a proper nontrivially normed field
`𝕜` is proximinal in `E`. -/
theorem isProximinal_of_finiteDimensional (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M] :
    NormedSpace.IsProximinal (M : Set E) := by
  have : ProperSpace M := FiniteDimensional.proper 𝕜 M
  intro x
  let K : Set E := (M : Set E) ∩ closedBall x ‖x‖
  have h0K : (0 : E) ∈ K := ⟨M.zero_mem, by simp [mem_closedBall, dist_zero_left]⟩
  have hK : IsCompact K := by
    have hpre : K = (Subtype.val : M → E) '' ((Subtype.val : M → E) ⁻¹' closedBall x ‖x‖) := by
      ext z
      simp only [K, mem_inter_iff, SetLike.mem_coe, mem_image, mem_preimage]
      exact ⟨fun ⟨hzM, hzx⟩ ↦ ⟨⟨z, hzM⟩, hzx, rfl⟩, fun ⟨m, hm, hmz⟩ ↦ hmz ▸ ⟨m.property, hm⟩⟩
    rw [hpre]
    refine ((isCompact_closedBall (0 : M) (2 * ‖x‖)).of_isClosed_subset
      (isClosed_closedBall.preimage continuous_subtypeVal) ?_).image continuous_subtypeVal
    intro m hm
    rw [mem_closedBall_zero_iff]
    change ‖(m : E)‖ ≤ 2 * ‖x‖
    have hmx : ‖(m : E) - x‖ ≤ ‖x‖ := by simpa [mem_closedBall, dist_eq_norm] using hm
    calc ‖(m : E)‖ = ‖((m : E) - x) + x‖ := by abel_nf
      _ ≤ ‖(m : E) - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 2 * ‖x‖ := by linarith
  obtain ⟨y, ⟨hyM, _⟩, hyd⟩ := hK.exists_infDist_eq_dist ⟨0, h0K⟩ x
  refine ⟨y, hyM, le_antisymm ?_ (infDist_le_dist_of_mem hyM)⟩
  rw [← hyd]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨w, hwM, hw⟩ := (infDist_lt_iff ⟨0, M.zero_mem⟩).mp (lt_add_of_pos_right _ hε)
  by_cases hwx : dist x w ≤ ‖x‖
  · exact (infDist_le_dist_of_mem (⟨hwM, mem_closedBall'.mpr hwx⟩ : w ∈ K)).trans hw.le
  · push Not at hwx
    calc infDist x K ≤ dist x 0 := infDist_le_dist_of_mem h0K
      _ = ‖x‖ := dist_zero_right x
      _ ≤ dist x w := hwx.le
      _ ≤ infDist x (M : Set E) + ε := hw.le

end FiniteDimensional

section ReflexiveAndStrictConvex

/-- Every norm-closed subspace `M : Submodule 𝕜 E` of a reflexive seminormed space over `RCLike 𝕜`
is proximinal in `E`. -/
theorem isProximinal_of_isClosed_of_surjective_inclusionInDoubleDual
    {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (M : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hE : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    NormedSpace.IsProximinal (M : Set E) := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := .of_algebraMap_smul fun _ _ ↦ rfl
  have hconv : Convex ℝ (M : Set E) := by
    simpa only [Submodule.coe_restrictScalars] using (M.restrictScalars ℝ).convex
  exact NormedSpace.isProximinal_of_surjective_inclusionInDoubleDual hE ⟨0, M.zero_mem⟩ hM hconv

/-- In a strictly convex real normed space, a subspace `M : Submodule 𝕜 E` (over any scalar
semiring `𝕜` forming a real scalar tower) is Chebyshev if and only if it is proximinal. -/
theorem isChebyshev_iff_isProximinal
    {𝕜 E : Type*} [Semiring 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    [Module 𝕜 E] [Module ℝ 𝕜] [IsScalarTower ℝ 𝕜 E] (M : Submodule 𝕜 E) :
    NormedSpace.IsChebyshev (M : Set E) ↔ NormedSpace.IsProximinal (M : Set E) := by
  have hconv : Convex ℝ (M : Set E) := by
    simpa only [Submodule.coe_restrictScalars] using (M.restrictScalars ℝ).convex
  exact NormedSpace.isChebyshev_iff_isProximinal_of_convex hconv

end ReflexiveAndStrictConvex

/-! ### Singer's dual extremal characterization -/

section Singer

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Singer's dual extremal theorem** (`TFAE` form): for a subspace `M : Submodule 𝕜 E` over
`RCLike 𝕜`, `x : E`, and `y₀ ∈ M`, the following are equivalent:
1. `y₀ ∈ NormedSpace.metricProjSet (M : Set E) x`;
2. there exists `f ∈ TauCeti.dualitySet 𝕜 (x - y₀)` annihilating `M`;
3. there exists `g : StrongDual 𝕜 E` with `‖g‖ ≤ 1`, `∀ m ∈ M, g m = 0`, and
   `g (x - y₀) = ‖x - y₀‖`. -/
theorem mem_metricProjSet_tfae (M : Submodule 𝕜 E) (x : E) {y₀ : E} (hy₀ : y₀ ∈ M) :
    List.TFAE
      [y₀ ∈ NormedSpace.metricProjSet (M : Set E) x,
       ∃ f ∈ TauCeti.dualitySet 𝕜 (x - y₀), ∀ m ∈ M, f m = 0,
       ∃ g : StrongDual 𝕜 E, ‖g‖ ≤ 1 ∧ (∀ m ∈ M, g m = 0) ∧ g (x - y₀) = (‖x - y₀‖ : 𝕜)] := by
  tfae_have 1 → 3 := fun ⟨_, hd⟩ ↦ by
    obtain ⟨g, hgM, hgn, hgx⟩ := M.exists_dual_eq_infDist x
    exact ⟨g, hgn, hgM, by rw [map_sub, hgM y₀ hy₀, sub_zero, hgx, ← hd, dist_eq_norm]⟩
  tfae_have 3 → 2 := fun ⟨g, hgn, hgM, hgx⟩ ↦
    ⟨(‖x - y₀‖ : 𝕜) • g, TauCeti.smul_mem_dualitySet hgn hgx, fun m hm ↦ by simp [hgM m hm]⟩
  tfae_have 2 → 1 := fun ⟨f, hfJ, hfM⟩ ↦ by
    obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hfJ
    refine (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, M.zero_mem⟩).mpr
      ⟨hy₀, fun z hz ↦ ?_⟩
    rcases eq_or_lt_of_le (norm_nonneg (x - y₀)) with h0 | hpos
    · exact h0 ▸ norm_nonneg (x - z)
    · have hsub : f (x - y₀) = f (x - z) := by
        have heq : x - y₀ = (x - z) + (z - y₀) := by abel
        rw [heq, map_add, hfM _ (M.sub_mem hz hy₀), add_zero]
      have hsq : ‖x - y₀‖ ^ 2 ≤ ‖x - y₀‖ * ‖x - z‖ := by
        calc ‖x - y₀‖ ^ 2 = ‖(‖x - y₀‖ : 𝕜) ^ 2‖ := by rw [norm_pow, RCLike.norm_ofReal, abs_norm]
          _ = ‖f (x - z)‖ := by rw [← hfx, hsub]
          _ ≤ ‖f‖ * ‖x - z‖ := f.le_opNorm (x - z)
          _ = ‖x - y₀‖ * ‖x - z‖ := by rw [hfn]
      exact le_of_mul_le_mul_left (by rwa [← sq]) hpos
  tfae_finish

/-- **Singer's dual extremal characterization** via `TauCeti.dualitySet`: for `y₀ ∈ M`,
`y₀ ∈ NormedSpace.metricProjSet (M : Set E) x` holds if and only if some functional in
`TauCeti.dualitySet 𝕜 (x - y₀)` annihilates `M`. -/
theorem mem_metricProjSet_iff_exists_dualitySet (M : Submodule 𝕜 E) (x : E)
    {y₀ : E} (hy₀ : y₀ ∈ M) :
    y₀ ∈ NormedSpace.metricProjSet (M : Set E) x ↔
      ∃ f ∈ TauCeti.dualitySet 𝕜 (x - y₀), ∀ m ∈ M, f m = 0 :=
  (M.mem_metricProjSet_tfae x hy₀).out 1 2

/-- **Singer's dual extremal characterization** via unit-ball functionals: for `y₀ ∈ M`,
`y₀ ∈ NormedSpace.metricProjSet (M : Set E) x` holds if and only if some `g : StrongDual 𝕜 E`
with `‖g‖ ≤ 1`, `∀ m ∈ M, g m = 0`, and `g (x - y₀) = ‖x - y₀‖`. -/
theorem mem_metricProjSet_iff_exists_norm_le_one (M : Submodule 𝕜 E) (x : E)
    {y₀ : E} (hy₀ : y₀ ∈ M) :
    y₀ ∈ NormedSpace.metricProjSet (M : Set E) x ↔
      ∃ g : StrongDual 𝕜 E, ‖g‖ ≤ 1 ∧ (∀ m ∈ M, g m = 0) ∧ g (x - y₀) = (‖x - y₀‖ : 𝕜) :=
  (M.mem_metricProjSet_tfae x hy₀).out 1 3

end Singer

/-! ### Chebyshev projection calculus and Holmes--Singer linearity criterion -/

section ChebyshevCalculus

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On a Chebyshev subspace `M`, `NormedSpace.chebyshevProj hM` fixes every element `m ∈ M`. -/
theorem chebyshevProj_eq_self_of_mem {M : Submodule 𝕜 E} (hM : NormedSpace.IsChebyshev (M : Set E))
    {m : E} (hm : m ∈ M) :
    NormedSpace.chebyshevProj hM m = m :=
  (NormedSpace.chebyshevProj_eq_iff hM).mpr (NormedSpace.self_mem_metricProjSet hm)

/-- On a Chebyshev subspace `M`, `NormedSpace.chebyshevProj hM 0 = 0`. -/
@[simp, grind =]
theorem chebyshevProj_zero {M : Submodule 𝕜 E} (hM : NormedSpace.IsChebyshev (M : Set E)) :
    NormedSpace.chebyshevProj hM 0 = 0 :=
  chebyshevProj_eq_self_of_mem hM M.zero_mem

/-- On a Chebyshev subspace `M`, `NormedSpace.chebyshevProj hM` is idempotent. -/
theorem chebyshevProj_idem {M : Submodule 𝕜 E} (hM : NormedSpace.IsChebyshev (M : Set E))
    (x : E) :
    NormedSpace.chebyshevProj hM (NormedSpace.chebyshevProj hM x) =
      NormedSpace.chebyshevProj hM x :=
  chebyshevProj_eq_self_of_mem hM (NormedSpace.chebyshevProj_mem hM x)

/-- Translation equivariance of the Chebyshev metric projection along elements of `M`:
`π_M(x + m) = π_M(x) + m` for all `m ∈ M`. -/
theorem chebyshevProj_add_mem {M : Submodule 𝕜 E} (hM : NormedSpace.IsChebyshev (M : Set E))
    (x : E) {m : E} (hm : m ∈ M) :
    NormedSpace.chebyshevProj hM (x + m) = NormedSpace.chebyshevProj hM x + m := by
  symm
  refine (NormedSpace.eq_chebyshevProj_iff_forall_norm_sub_le hM).mpr
    ⟨M.add_mem (NormedSpace.chebyshevProj_mem hM x) hm, fun z hz ↦ ?_⟩
  calc ‖(x + m) - (NormedSpace.chebyshevProj hM x + m)‖
      = ‖x - NormedSpace.chebyshevProj hM x‖ := by abel_nf
    _ ≤ ‖x - (z - m)‖ := NormedSpace.norm_sub_chebyshevProj_le hM x (M.sub_mem hz hm)
    _ = ‖(x + m) - z‖ := by abel_nf

/-- Subtraction equivariance of `NormedSpace.chebyshevProj` along elements of `M`. -/
theorem chebyshevProj_sub_mem {M : Submodule 𝕜 E} (hM : NormedSpace.IsChebyshev (M : Set E))
    (x : E) {m : E} (hm : m ∈ M) :
    NormedSpace.chebyshevProj hM (x - m) = NormedSpace.chebyshevProj hM x - m := by
  simpa [sub_eq_add_neg] using chebyshevProj_add_mem hM x (M.neg_mem hm)

/-- For every `x : E`, the residual `x - π_M(x)` lies in the metric kernel `π_M⁻¹({0})`. -/
@[simp, grind =]
theorem chebyshevProj_sub_chebyshevProj_self {M : Submodule 𝕜 E}
    (hM : NormedSpace.IsChebyshev (M : Set E)) (x : E) :
    NormedSpace.chebyshevProj hM (x - NormedSpace.chebyshevProj hM x) = 0 := by
  rw [chebyshevProj_sub_mem hM x (NormedSpace.chebyshevProj_mem hM x), sub_self]

/-- Homogeneity of the Chebyshev metric projection onto a subspace `M`:
`π_M(c • x) = c • π_M(x)` for all `c : 𝕜` and `x : E`. -/
theorem chebyshevProj_smul {M : Submodule 𝕜 E} (hM : NormedSpace.IsChebyshev (M : Set E))
    (c : 𝕜) (x : E) :
    NormedSpace.chebyshevProj hM (c • x) = c • NormedSpace.chebyshevProj hM x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [chebyshevProj_zero]
  · symm
    refine (NormedSpace.eq_chebyshevProj_iff_forall_norm_sub_le hM).mpr
      ⟨M.smul_mem c (NormedSpace.chebyshevProj_mem hM x), fun z hz ↦ ?_⟩
    calc ‖c • x - c • NormedSpace.chebyshevProj hM x‖
        = ‖c‖ * ‖x - NormedSpace.chebyshevProj hM x‖ := by rw [← smul_sub, norm_smul]
      _ ≤ ‖c‖ * ‖x - c⁻¹ • z‖ := mul_le_mul_of_nonneg_left
          (NormedSpace.norm_sub_chebyshevProj_le hM x (M.smul_mem c⁻¹ hz)) (norm_nonneg c)
      _ = ‖c • x - z‖ := by rw [← norm_smul, smul_sub, smul_inv_smul₀ hc]

/-- Quasi-nonexpansiveness of the Chebyshev metric projection relative to points `m ∈ M`:
`‖π_M(x) - m‖ ≤ 2 * ‖x - m‖`. -/
theorem norm_chebyshevProj_sub_le {M : Submodule 𝕜 E} (hM : NormedSpace.IsChebyshev (M : Set E))
    (x : E) {m : E} (hm : m ∈ M) :
    ‖NormedSpace.chebyshevProj hM x - m‖ ≤ 2 * ‖x - m‖ := by
  have hle : ‖x - NormedSpace.chebyshevProj hM x‖ ≤ ‖x - m‖ :=
    NormedSpace.norm_sub_chebyshevProj_le hM x hm
  calc ‖NormedSpace.chebyshevProj hM x - m‖
      = ‖(NormedSpace.chebyshevProj hM x - x) + (x - m)‖ := by abel_nf
    _ ≤ ‖NormedSpace.chebyshevProj hM x - x‖ + ‖x - m‖ := norm_add_le _ _
    _ = ‖x - NormedSpace.chebyshevProj hM x‖ + ‖x - m‖ := by rw [norm_sub_rev]
    _ ≤ 2 * ‖x - m‖ := by linarith

/-- **Holmes--Singer linearity criterion** (`IsLinearMap` form): the Chebyshev metric projection
onto a Chebyshev subspace `M : Submodule 𝕜 E` is `𝕜`-linear if and only if its metric kernel
`{x : E | 0 ∈ NormedSpace.metricProjSet (M : Set E) x}` is closed under addition. -/
theorem isLinearMap_chebyshevProj_iff {M : Submodule 𝕜 E}
    (hM : NormedSpace.IsChebyshev (M : Set E)) :
    IsLinearMap 𝕜 (NormedSpace.chebyshevProj hM) ↔
      ∀ x y : E, 0 ∈ NormedSpace.metricProjSet (M : Set E) x →
        0 ∈ NormedSpace.metricProjSet (M : Set E) y →
        0 ∈ NormedSpace.metricProjSet (M : Set E) (x + y) := by
  simp_rw [← NormedSpace.chebyshevProj_eq_iff hM]
  refine ⟨fun hlin x y hx hy ↦ by rw [hlin.map_add, hx, hy, add_zero], fun hadd ↦ ?_⟩
  refine ⟨fun x y ↦ ?_, chebyshevProj_smul hM⟩
  have hsum := hadd _ _ (chebyshevProj_sub_chebyshevProj_self hM x)
    (chebyshevProj_sub_chebyshevProj_self hM y)
  have hsplit : (x - NormedSpace.chebyshevProj hM x) + (y - NormedSpace.chebyshevProj hM y) =
      (x + y) - (NormedSpace.chebyshevProj hM x + NormedSpace.chebyshevProj hM y) := by abel
  rw [hsplit, chebyshevProj_sub_mem hM (x + y)
    (M.add_mem (NormedSpace.chebyshevProj_mem hM x) (NormedSpace.chebyshevProj_mem hM y))] at hsum
  exact sub_eq_zero.mp hsum

/-- **Holmes--Singer linearity criterion** (`LinearMap` form): there exists a `𝕜`-linear map
`L : E →ₗ[𝕜] E` agreeing pointwise with `NormedSpace.chebyshevProj hM` if and only if the metric
kernel `{x : E | 0 ∈ NormedSpace.metricProjSet (M : Set E) x}` is closed under addition. -/
theorem exists_linearMap_eq_chebyshevProj_iff {M : Submodule 𝕜 E}
    (hM : NormedSpace.IsChebyshev (M : Set E)) :
    (∃ L : E →ₗ[𝕜] E, ⇑L = NormedSpace.chebyshevProj hM) ↔
      ∀ x y : E, 0 ∈ NormedSpace.metricProjSet (M : Set E) x →
        0 ∈ NormedSpace.metricProjSet (M : Set E) y →
        0 ∈ NormedSpace.metricProjSet (M : Set E) (x + y) := by
  rw [← isLinearMap_chebyshevProj_iff hM]
  exact ⟨fun ⟨L, hL⟩ ↦ hL ▸ L.isLinear, fun hlin ↦ ⟨hlin.mk' _, rfl⟩⟩

end ChebyshevCalculus

/-! ### Orthogonal projection bridge in inner product spaces -/

section InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Every subspace `M : Submodule 𝕜 E` admitting an orthogonal projection (in particular, every
complete subspace of an inner product space) is a Chebyshev set in `E`. -/
theorem isChebyshev_of_hasOrthogonalProjection (M : Submodule 𝕜 E)
    [M.HasOrthogonalProjection] :
    NormedSpace.IsChebyshev (M : Set E) := by
  intro x
  refine ⟨M.starProjection x,
    ⟨M.starProjection_apply_mem x, M.dist_starProjection_eq_infDist x⟩, fun y ⟨hyM, hyd⟩ ↦ ?_⟩
  have hmin : ‖x - y‖ = ⨅ w : M, ‖x - w‖ := by
    rw [← dist_eq_norm, hyd, Metric.infDist_eq_iInf]
    simp [dist_eq_norm]
  exact (M.eq_starProjection_of_mem_of_inner_eq_zero hyM
    ((M.norm_eq_iInf_iff_inner_eq_zero hyM).mp hmin)).symm

/-- On a subspace `M : Submodule 𝕜 E` admitting an orthogonal projection, the Chebyshev metric
projection coincides with `Submodule.starProjection`. -/
@[simp, grind =]
theorem chebyshevProj_eq_starProjection (M : Submodule 𝕜 E) [M.HasOrthogonalProjection]
    (hM : NormedSpace.IsChebyshev (M : Set E)) (x : E) :
    NormedSpace.chebyshevProj hM x = M.starProjection x :=
  (NormedSpace.chebyshevProj_eq_iff hM).mpr
    ⟨M.starProjection_apply_mem x, M.dist_starProjection_eq_infDist x⟩

end InnerProductSpace

end Submodule

namespace NormedSpace

/-! ### Counterexamples and nontriviality witnesses -/

section Counterexamples

open scoped ENNReal

private theorem hasSum_dyadic : HasSum (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) 1 := by
  simpa only [div_eq_mul_inv, one_mul, ← inv_pow, ← pow_succ'] using hasSum_geometric_two' (1 : ℝ)

/-- **James's dyadic functional** on `C₀(ℕ, ℝ)`, sending `u` to `∑' n : ℕ, 2⁻¹ ^ (n + 1) * u n` via
`ZeroAtInftyContinuousMap.dualEquiv`. -/
@[no_expose]
noncomputable def dyadicFunctional : StrongDual ℝ C₀(ℕ, ℝ) :=
  dualEquiv ℝ ℕ ⟨fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1), memℓp_gen <|
    by simpa [abs_of_pos (pow_pos (by positivity : (0 : ℝ) < 2⁻¹) _)] using hasSum_dyadic.summable⟩

/-- Series evaluation formula for `NormedSpace.dyadicFunctional`. -/
@[grind =]
theorem dyadicFunctional_apply (u : C₀(ℕ, ℝ)) :
    dyadicFunctional u = ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * u n :=
  dualEquiv_apply _ u

/-- Defining formula for `NormedSpace.dyadicFunctional` on underlying functions. -/
theorem dyadicFunctional_def :
    ⇑dyadicFunctional = fun u : C₀(ℕ, ℝ) ↦ ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * u n := by
  ext u; exact dyadicFunctional_apply u

/-- Coordinate evaluation of `NormedSpace.dyadicFunctional` on `ZeroAtInftyContinuousMap.single`. -/
@[simp, grind =]
theorem dyadicFunctional_single (n : ℕ) (r : ℝ) :
    dyadicFunctional (single n r) = (2 : ℝ)⁻¹ ^ (n + 1) * r :=
  dualEquiv_apply_single _ n r

/-- `NormedSpace.dyadicFunctional` has operator norm `1`. -/
@[simp]
theorem norm_dyadicFunctional : ‖dyadicFunctional‖ = 1 := by
  rw [norm_eq_tsum_norm_apply_single_one]
  have h (n : ℕ) : ‖dyadicFunctional (single n 1)‖ = (2 : ℝ)⁻¹ ^ (n + 1) := by
    rw [dyadicFunctional_single, mul_one, Real.norm_eq_abs, abs_of_pos (pow_pos (by positivity) _)]
  simp_rw [h]
  exact hasSum_dyadic.tsum_eq

/-- `NormedSpace.dyadicFunctional` never attains its norm on the closed unit ball of `C₀(ℕ, ℝ)`:
for every `u : C₀(ℕ, ℝ)` with `‖u‖ ≤ 1`, `|dyadicFunctional u| < 1`. -/
theorem abs_dyadicFunctional_lt_one {u : C₀(ℕ, ℝ)} (hu : ‖u‖ ≤ 1) :
    |dyadicFunctional u| < 1 := by
  have htend : Tendsto u atTop (𝓝 0) := by simpa [Nat.cofinite_eq_atTop] using u.tendsto_cofinite
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by positivity)
  have huN : |u N| < 1 / 2 := by simpa [Real.dist_eq] using hN N le_rfl
  have hterm (n : ℕ) : ‖(2 : ℝ)⁻¹ ^ (n + 1) * u n‖ ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (by positivity) _)]
    exact mul_le_of_le_one_right (by positivity)
      ((Real.norm_eq_abs (u n)).symm.trans_le ((norm_coe_le_norm u n).trans hu))
  have hsum_norm : Summable (fun n : ℕ ↦ ‖(2 : ℝ)⁻¹ ^ (n + 1) * u n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hasSum_dyadic.summable
  rw [dyadicFunctional_apply, ← Real.norm_eq_abs]
  calc ‖∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * u n‖
      ≤ ∑' n : ℕ, ‖(2 : ℝ)⁻¹ ^ (n + 1) * u n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ = ‖(2 : ℝ)⁻¹ ^ (N + 1) * u N‖ +
        ∑' n : ℕ, (if n = N then 0 else ‖(2 : ℝ)⁻¹ ^ (n + 1) * u n‖) :=
        hsum_norm.tsum_eq_add_tsum_ite N
    _ < (2 : ℝ)⁻¹ ^ (N + 1) + ∑' n : ℕ, (if n = N then 0 else (2 : ℝ)⁻¹ ^ (n + 1)) := by
        refine add_lt_add_of_lt_of_le ?_ (Summable.tsum_le_tsum (fun n ↦ ?_) ?_ ?_)
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (by positivity) _)]
          have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (N + 1) := pow_pos (by positivity) _
          nlinarith
        · split_ifs; exacts [le_rfl, hterm n]
        · exact Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
            (fun n ↦ by split_ifs; exacts [norm_nonneg _, le_rfl]) hsum_norm
        · exact Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
            (fun n ↦ by split_ifs; exacts [by positivity, le_rfl]) hasSum_dyadic.summable
    _ = ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) := (hasSum_dyadic.summable.tsum_eq_add_tsum_ite N).symm
    _ = 1 := hasSum_dyadic.tsum_eq

/-- The hyperplane kernel of `NormedSpace.dyadicFunctional` is norm-closed in `C₀(ℕ, ℝ)`. -/
theorem isClosed_ker_dyadicFunctional :
    IsClosed (LinearMap.ker dyadicFunctional.toLinearMap : Set C₀(ℕ, ℝ)) :=
  dyadicFunctional.isClosed_ker

/-- **Non-proximinal closed Banach hyperplane**: the closed hyperplane
`LinearMap.ker dyadicFunctional.toLinearMap` in `C₀(ℕ, ℝ)` is not proximinal. -/
theorem not_isProximinal_ker_dyadicFunctional :
    ¬ IsProximinal (LinearMap.ker dyadicFunctional.toLinearMap : Set C₀(ℕ, ℝ)) := by
  intro hprox
  let u₀ : C₀(ℕ, ℝ) := single 0 2
  have hu₀ : dyadicFunctional u₀ = 1 := by rw [dyadicFunctional_single]; norm_num
  obtain ⟨w, hw_ker, hwd⟩ := hprox u₀
  have hw0 : dyadicFunctional w = 0 := hw_ker
  have hφ : dyadicFunctional (u₀ - w) = 1 := by rw [map_sub, hu₀, hw0, sub_zero]
  have hinf_le : infDist u₀ (LinearMap.ker dyadicFunctional.toLinearMap : Set C₀(ℕ, ℝ)) ≤ 1 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 : ℝ)⁻¹ ^ (N + 1) < ε / (1 + ε) := by
      have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)
      exact (ht.eventually (gt_mem_nhds (by positivity))).exists
    let eN : C₀(ℕ, ℝ) := ∑ k ∈ Finset.range (N + 1), single k (1 : ℝ)
    have heN_norm : ‖eN‖ = 1 := by
      have hsup : ∀ i ∉ Finset.range (N + 1), eN i = 0 := fun i hi ↦ by simp [eN, hi]
      rw [norm_eq_sup_of_forall_eq_zero hsup]
      have hle : (Finset.range (N + 1)).sup (fun i ↦ ‖eN i‖₊) = 1 := by
        refine le_antisymm (Finset.sup_le fun i hi ↦ by simp [eN, hi]) ?_
        have h0mem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ N)
        exact (by simp [eN, h0mem] : (1 : NNReal) = ‖eN 0‖₊).trans_le
          (Finset.le_sup (f := fun i ↦ ‖eN i‖₊) h0mem)
      simp [hle]
    have heN_eval : dyadicFunctional eN = 1 - (2 : ℝ)⁻¹ ^ (N + 1) := by
      simp only [eN, map_sum, dyadicFunctional_single, mul_one, pow_succ', ← Finset.mul_sum,
        geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
      ring
    have hpos_den : 0 < 1 - (2 : ℝ)⁻¹ ^ (N + 1) := by
      have : (2 : ℝ)⁻¹ ^ (N + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos N)
      linarith
    let c : ℝ := (1 - (2 : ℝ)⁻¹ ^ (N + 1))⁻¹
    let wN : C₀(ℕ, ℝ) := u₀ - c • eN
    have hwN_ker : wN ∈ LinearMap.ker dyadicFunctional.toLinearMap := by
      change dyadicFunctional wN = 0
      rw [map_sub, map_smul, hu₀, heN_eval, smul_eq_mul, inv_mul_cancel₀ hpos_den.ne', sub_self]
    calc infDist u₀ (LinearMap.ker dyadicFunctional.toLinearMap : Set C₀(ℕ, ℝ))
        ≤ dist u₀ wN := infDist_le_dist_of_mem hwN_ker
      _ = c := by
          rw [dist_eq_norm, show u₀ - wN = c • eN by simp [wN], norm_smul, heN_norm, mul_one,
            Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_den)]
      _ ≤ 1 + ε := by
          rw [inv_le_comm₀ hpos_den (by positivity)]
          have h1 : (2 : ℝ)⁻¹ ^ (N + 1) * (1 + ε) < ε := (lt_div_iff₀ (by positivity)).mp hN
          have h2 : (1 + ε)⁻¹ = 1 - ε / (1 + ε) := by field_simp; ring
          rw [h2]; linarith
  have hlt1 : |dyadicFunctional (u₀ - w)| < 1 :=
    abs_dyadicFunctional_lt_one (by rwa [← dist_eq_norm, hwd])
  rw [hφ, abs_one] at hlt1
  exact lt_irrefl 1 hlt1

/-- The first-coordinate axis `ℝ × {0}` inside `Fin 2 → ℝ` (equipped with the `ℓ^∞` norm). -/
def fstAxisSubmodule : Submodule ℝ (Fin 2 → ℝ) :=
  LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)

/-- Defining formula for `NormedSpace.fstAxisSubmodule`. -/
theorem fstAxisSubmodule_def :
    fstAxisSubmodule = LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) := rfl

/-- Membership in `NormedSpace.fstAxisSubmodule` is vanishing of the second coordinate. -/
@[simp, grind =]
theorem mem_fstAxisSubmodule_iff {v : Fin 2 → ℝ} :
    v ∈ fstAxisSubmodule ↔ v 1 = 0 := Iff.rfl

/-- The subspace `ℝ × {0}` is proximinal in `ℓ^∞_2(ℝ)` (`Fin 2 → ℝ`). -/
theorem isProximinal_fstAxisSubmodule :
    IsProximinal (fstAxisSubmodule : Set (Fin 2 → ℝ)) :=
  fstAxisSubmodule.isProximinal_of_finiteDimensional

/-- **Proximinal non-Chebyshev subspace**: in `ℓ^∞_2(ℝ)` (`Fin 2 → ℝ`), the subspace `ℝ × {0}` is
proximinal (`isProximinal_fstAxisSubmodule`) but not Chebyshev, since both `(0, 0)` and `(1, 0)`
are best approximations to `(0, 1)`. -/
theorem not_isChebyshev_fstAxisSubmodule :
    ¬ IsChebyshev (fstAxisSubmodule : Set (Fin 2 → ℝ)) := by
  intro hcheb
  let s : Set (Fin 2 → ℝ) := (fstAxisSubmodule : Set (Fin 2 → ℝ))
  let p : Fin 2 → ℝ := ![0, 1]
  have hinf : infDist p s = 1 := by
    refine le_antisymm ?_ ((le_infDist ⟨0, fstAxisSubmodule.zero_mem⟩).mpr fun z hz ↦ ?_)
    · calc infDist p s ≤ dist p ![(0 : ℝ), 0] := infDist_le_dist_of_mem (by simp [s])
        _ = 1 := by rw [dist_pi_def]; simp [p, Fin.univ_succ]
    · have hz1 : z 1 = 0 := hz
      calc (1 : ℝ) = dist (p 1) (z 1) := by simp [p, hz1]
        _ ≤ dist p z := dist_le_pi_dist p z 1
  have hmem0 : ![(0 : ℝ), 0] ∈ metricProjSet s p :=
    ⟨by simp [s], by rw [hinf, dist_pi_def]; simp [p, Fin.univ_succ]⟩
  have hmem1 : ![(1 : ℝ), 0] ∈ metricProjSet s p :=
    ⟨by simp [s], by rw [hinf, dist_pi_def]; simp [p, Fin.univ_succ]⟩
  have h01 : (0 : ℝ) = 1 := congrFun ((hcheb p).unique hmem0 hmem1) 0
  norm_num at h01

/-- The first-coordinate axis `ℝ ∙ e_0` inside the 2-dimensional real Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclideanFstAxisSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}

/-- Defining formula for `NormedSpace.euclideanFstAxisSubmodule`. -/
theorem euclideanFstAxisSubmodule_def :
    euclideanFstAxisSubmodule = Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} := rfl

/-- **Nontrivial Chebyshev subspace witness**: the 1-dimensional subspace
`euclideanFstAxisSubmodule` of the strictly convex Hilbert plane `EuclideanSpace ℝ (Fin 2)` is a
Chebyshev set. -/
theorem isChebyshev_euclideanFstAxisSubmodule :
    IsChebyshev (euclideanFstAxisSubmodule : Set (EuclideanSpace ℝ (Fin 2))) :=
  euclideanFstAxisSubmodule.isChebyshev_of_hasOrthogonalProjection

end Counterexamples

end NormedSpace
