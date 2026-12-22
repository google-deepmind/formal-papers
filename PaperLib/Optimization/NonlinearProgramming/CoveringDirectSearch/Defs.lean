module

public import PaperLib.Optimization.Convex.ParametricStability.Basic
public import PaperLib.Optimization.TrustRegion.ClusterSet
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Real

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Foundations of Covering Direct Search and Generalized Local Minima

Reusable topological and metric primitives underlying covering direct search in nonsmooth and
discontinuous optimization (Audet, Bouchet, and Bourdin 2025):

- **Ample sets (`IsAmple`)**: subsets `A` satisfying `A ⊆ closure (interior A)`, closed under
  openness, closure, binary unions, and intersection with open sets.
- **Continuity sets (`IsContinuitySetOn`)**: subsets `A` on which an `EReal`-valued objective is
  finite and continuous within `A`, with restriction monotonicity and equivalence to `ContinuousOn`
  for `ℝ`-valued objectives lifted via `Real.toEReal`.
- **Extreme barrier and sequential accumulation (`extremeBarrier`, `seqAccumPoints`,
  `seqAccumPointsOn`)**: the extended-real barrier equal to `f` on `A` and `⊤` off `A`, together
  with the union of cluster-point sets along convergent sequences, neighborhood-infimum bounds
  (`sInf_image_nhds_le_sInf_seqAccumPoints`), and reduction of `sInf` on `extremeBarrier` to
  `seqAccumPointsOn A f a`.
- **Optimality notions (`IsGlobalMinOn`, `IsLocalMinOn`, `IsGeneralizedLocalMinOn`)**: global,
  local, and generalized local minimizers with the implication hierarchy
  `IsGlobalMinOn → IsLocalMinOn → IsGeneralizedLocalMinOn` and recovery of `IsLocalMinOn` under
  `LowerSemicontinuousAt`.
- **Covering operator (`coveringOperator`)**: closed-unit-ball maximizers of `Metric.infDist` to
  a history set `H`, with closedness, compactness, and nonemptiness in proper and
  finite-dimensional real normed spaces.
- **Concrete `[Nontrivial]` / `ℝ` witnesses**: positive (`Set.Ici 0`) and negative (`{0}`,
  `ℚ ⊆ ℝ`) ample witnesses, two `IsGeneralizedLocalMinOn` witnesses failing `IsLocalMinOn`
  (open feasible domain `(0, ∞)` and jump-discontinuous objective at `0`), and
  `coveringOperator (0 : ℝ) {0} = {-1, 1}`.

## Main declarations

- `PaperLib.Optimization.IsAmple`, `PaperLib.Optimization.isAmple_def`,
  `PaperLib.Optimization.isAmple_iff`, `PaperLib.Optimization.isAmple_of_isOpen`,
  `PaperLib.Optimization.IsAmple.closure`, `PaperLib.Optimization.isAmple_empty`,
  `PaperLib.Optimization.isAmple_univ`, `PaperLib.Optimization.IsAmple.union`,
  `PaperLib.Optimization.IsAmple.inter_isOpen`, `PaperLib.Optimization.IsAmple.nonempty_interior`.
- `PaperLib.Optimization.IsContinuitySetOn`, `PaperLib.Optimization.isContinuitySetOn_def`,
  `PaperLib.Optimization.isContinuitySetOn_iff`, `PaperLib.Optimization.isContinuitySetOn_empty`,
  `PaperLib.Optimization.IsContinuitySetOn.mono`,
  `PaperLib.Optimization.IsContinuitySetOn.tendstoWithinAt`,
  `PaperLib.Optimization.IsContinuitySetOn.continuousOn_toReal`,
  `PaperLib.Optimization.isContinuitySetOn_coe_iff`,
  `PaperLib.Optimization.ContinuousOn.isContinuitySetOn_coe`.
- `PaperLib.Optimization.extremeBarrier`, `PaperLib.Optimization.extremeBarrier_def`,
  `PaperLib.Optimization.extremeBarrier_of_mem`, `PaperLib.Optimization.extremeBarrier_of_notMem`,
  `PaperLib.Optimization.le_extremeBarrier`, `PaperLib.Optimization.extremeBarrier_mono_set`,
  `PaperLib.Optimization.sInf_image_extremeBarrier_eq`.
- `PaperLib.Optimization.seqAccumPoints`, `PaperLib.Optimization.seqAccumPointsOn`,
  `PaperLib.Optimization.seqAccumPoints_def`, `PaperLib.Optimization.seqAccumPointsOn_def`,
  `PaperLib.Optimization.mem_seqAccumPoints_iff`,
  `PaperLib.Optimization.mem_seqAccumPointsOn_iff`,
  `PaperLib.Optimization.apply_mem_seqAccumPoints`,
  `PaperLib.Optimization.seqAccumPoints_extremeBarrier_self`,
  `PaperLib.Optimization.sInf_image_nhds_le_sInf_seqAccumPoints`,
  `PaperLib.Optimization.sInf_seqAccumPoints_extremeBarrier_eq`.
- `PaperLib.Optimization.IsGlobalMinOn`, `PaperLib.Optimization.IsLocalMinOn`,
  `PaperLib.Optimization.IsGeneralizedLocalMinOn`,
  `PaperLib.Optimization.IsGlobalMinOn.isLocalMinOn`,
  `PaperLib.Optimization.IsLocalMinOn.isGeneralizedLocalMinOn`,
  `PaperLib.Optimization.IsGeneralizedLocalMinOn.isLocalMinOn_of_lowerSemicontinuousAt`.
- `PaperLib.Optimization.coveringOperator`, `PaperLib.Optimization.coveringOperator_def`,
  `PaperLib.Optimization.mem_coveringOperator_iff`,
  `PaperLib.Optimization.coveringOperator_empty`,
  `PaperLib.Optimization.coveringOperator_subset_closedBall`,
  `PaperLib.Optimization.coveringOperator_nonempty_of_properSpace`,
  `PaperLib.Optimization.coveringOperator_nonempty`.
- `PaperLib.Optimization.isAmple_Ici_zero`, `PaperLib.Optimization.not_isAmple_singleton_zero`,
  `PaperLib.Optimization.not_isAmple_ratCast`,
  `PaperLib.Optimization.isGeneralizedLocalMinOn_Ioi_zero`,
  `PaperLib.Optimization.not_isLocalMinOn_Ioi_zero`,
  `PaperLib.Optimization.isGeneralizedLocalMinOn_jump`,
  `PaperLib.Optimization.not_isLocalMinOn_jump`,
  `PaperLib.Optimization.coveringOperator_zero_singleton_zero`.

## References

- C. Audet and W. Hare, *Derivative-Free and Blackbox Optimization*, Springer, 2017.
  DOI: `10.1007/978-3-032-00906-7`.
- A. R. Conn, K. Scheinberg, and L. N. Vicente, *Introduction to Derivative-Free Optimization*,
  SIAM, 2009. DOI: `10.1137/1.9780898718768`.
- C. Audet and J. E. Dennis Jr., *Mesh Adaptive Direct Search Algorithms for Constrained
  Optimization*, SIAM J. Optim. 17 (2006), 188–217. DOI: `10.1137/040603371`.
- L. N. Vicente and A. L. Custódio, *Analysis of direct searches for discontinuous functions*,
  Math. Program. 133 (2012), 299–325. DOI: `10.1007/s10107-010-0429-8`.
* Charles Audet, Pierre-Yves Bouchet, Loïc Bourdin, *A Partitioned Optimization Framework for
  Structure-Aware Problems*, arXiv:2407.05046 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Optimization
open scoped Topology

noncomputable section

namespace PaperLib.Optimization

/-! ### Ample sets and continuity sets -/

section AmpleAndContinuity

variable {E : Type*} [TopologicalSpace E]

/-- A subset `A` of a topological space `E` is *ample* if every point of `A` lies in the closure
of the interior of `A`, i.e., `A ⊆ closure (interior A)`. -/
@[expose] def IsAmple (A : Set E) : Prop :=
  A ⊆ closure (interior A)

/-- Definitional equality unfolding `PaperLib.Optimization.IsAmple`. -/
theorem isAmple_def (A : Set E) : IsAmple A = (A ⊆ closure (interior A)) := rfl

/-- Characterization of `PaperLib.Optimization.IsAmple`. -/
@[simp, grind =]
theorem isAmple_iff {A : Set E} : IsAmple A ↔ A ⊆ closure (interior A) := Iff.rfl

/-- Alias extracting the defining inclusion from `IsAmple`. -/
theorem IsAmple.subset_closure_interior {A : Set E} (hA : IsAmple A) :
    A ⊆ closure (interior A) :=
  hA

/-- Every open set is ample. -/
theorem isAmple_of_isOpen {A : Set E} (hA : IsOpen A) : IsAmple A := by
  rw [isAmple_iff, hA.interior_eq]
  exact subset_closure

/-- The closure of an ample set is ample. -/
theorem IsAmple.closure {A : Set E} (hA : IsAmple A) : IsAmple (closure A) := by
  rw [isAmple_iff] at hA ⊢
  exact (closure_minimal hA isClosed_closure).trans
    (closure_mono (interior_mono subset_closure))

/-- The empty set is ample. -/
theorem isAmple_empty : IsAmple (∅ : Set E) := by
  rw [isAmple_iff]
  exact empty_subset _

/-- The whole space `Set.univ` is ample. -/
theorem isAmple_univ : IsAmple (Set.univ : Set E) :=
  isAmple_of_isOpen isOpen_univ

/-- The union of two ample sets is ample. -/
theorem IsAmple.union {A B : Set E} (hA : IsAmple A) (hB : IsAmple B) : IsAmple (A ∪ B) := by
  rw [isAmple_iff] at hA hB ⊢
  refine union_subset ?_ ?_
  · exact hA.trans (closure_mono (interior_mono subset_union_left))
  · exact hB.trans (closure_mono (interior_mono subset_union_right))

/-- Intersecting an ample set with an open set yields an ample set. -/
theorem IsAmple.inter_isOpen {A U : Set E} (hA : IsAmple A) (hU : IsOpen U) :
    IsAmple (A ∩ U) := by
  rw [isAmple_iff] at hA ⊢
  intro x ⟨hxA, hxU⟩
  rw [mem_closure_iff]
  intro V hV hxV
  obtain ⟨y, hyV, hyA⟩ := mem_closure_iff.mp (hA hxA) (V ∩ U) (hV.inter hU) ⟨hxV, hxU⟩
  refine ⟨y, hyV.1, ?_⟩
  rw [interior_inter, hU.interior_eq]
  exact ⟨hyA, hyV.2⟩

/-- Every nonempty ample set has nonempty interior. -/
theorem IsAmple.nonempty_interior {A : Set E} (hA : IsAmple A) (hne : A.Nonempty) :
    (interior A).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  obtain ⟨x, hx⟩ := hne
  have hmem := hA hx
  rw [h, closure_empty] at hmem
  exact hmem

/-- A subset `A` of `E` is a *continuity set* of `f : E → EReal` if `f` takes only finite values
on `A` and is continuous on `A`. -/
@[expose] def IsContinuitySetOn (f : E → EReal) (A : Set E) : Prop :=
  (∀ a ∈ A, f a ≠ ⊤ ∧ f a ≠ ⊥) ∧ ContinuousOn f A

/-- Definitional equality unfolding `PaperLib.Optimization.IsContinuitySetOn`. -/
theorem isContinuitySetOn_def (f : E → EReal) (A : Set E) :
    IsContinuitySetOn f A = ((∀ a ∈ A, f a ≠ ⊤ ∧ f a ≠ ⊥) ∧ ContinuousOn f A) := rfl

/-- Characterization of `PaperLib.Optimization.IsContinuitySetOn`. -/
@[grind =]
theorem isContinuitySetOn_iff {f : E → EReal} {A : Set E} :
    IsContinuitySetOn f A ↔ (∀ a ∈ A, f a ≠ ⊤ ∧ f a ≠ ⊥) ∧ ContinuousOn f A := Iff.rfl

/-- On a continuity set `A`, `f a ≠ ⊤` for all `a ∈ A`. -/
theorem IsContinuitySetOn.ne_top {f : E → EReal} {A : Set E} (hf : IsContinuitySetOn f A)
    {a : E} (ha : a ∈ A) : f a ≠ ⊤ :=
  (hf.1 a ha).1

/-- On a continuity set `A`, `f a ≠ ⊥` for all `a ∈ A`. -/
theorem IsContinuitySetOn.ne_bot {f : E → EReal} {A : Set E} (hf : IsContinuitySetOn f A)
    {a : E} (ha : a ∈ A) : f a ≠ ⊥ :=
  (hf.1 a ha).2

/-- On a continuity set `A`, `f` is `ContinuousOn` `A`. -/
theorem IsContinuitySetOn.continuousOn {f : E → EReal} {A : Set E}
    (hf : IsContinuitySetOn f A) : ContinuousOn f A :=
  hf.2

/-- The empty set is a continuity set of any extended-real function. -/
theorem isContinuitySetOn_empty (f : E → EReal) : IsContinuitySetOn f ∅ :=
  ⟨fun _ h ↦ False.elim h, continuousOn_empty f⟩

/-- A subset of a continuity set is a continuity set. -/
theorem IsContinuitySetOn.mono {f : E → EReal} {A B : Set E} (hf : IsContinuitySetOn f B)
    (hAB : A ⊆ B) : IsContinuitySetOn f A :=
  ⟨fun a ha ↦ hf.1 a (hAB ha), hf.2.mono hAB⟩

/-- On a continuity set `A`, `f` tends to `f a` along `𝓝[A] a` at every `a ∈ A`. -/
theorem IsContinuitySetOn.tendstoWithinAt {f : E → EReal} {A : Set E}
    (hf : IsContinuitySetOn f A) {a : E} (ha : a ∈ A) : Tendsto f (𝓝[A] a) (𝓝 (f a)) :=
  hf.2 a ha

/-- On a continuity set `A`, the truncated real part `a ↦ (f a).toReal` is continuous on `A`. -/
theorem IsContinuitySetOn.continuousOn_toReal {f : E → EReal} {A : Set E}
    (hf : IsContinuitySetOn f A) : ContinuousOn (fun a ↦ (f a).toReal) A :=
  EReal.continuousOn_toReal.comp hf.2 fun a ha hmem ↦ by
    rcases hmem with hbot | htop
    · exact (hf.ne_bot ha) hbot
    · exact (hf.ne_top ha) (by simpa using htop)

/-- A real-valued function `g : E → ℝ` lifted to `EReal` has `A` as a continuity set if and only
if `g` is continuous on `A`. -/
theorem isContinuitySetOn_coe_iff {g : E → ℝ} {A : Set E} :
    IsContinuitySetOn (fun a ↦ Real.toEReal (g a)) A ↔ ContinuousOn g A := by
  constructor
  · intro hg
    simpa [Function.comp_def] using hg.continuousOn_toReal
  · intro hg
    exact ⟨fun _ _ ↦ ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩,
      continuous_coe_real_ereal.comp_continuousOn hg⟩

/-- Lifting a `ContinuousOn` real-valued function to `EReal` yields a continuity set. -/
theorem ContinuousOn.isContinuitySetOn_coe {g : E → ℝ} {A : Set E} (hg : ContinuousOn g A) :
    IsContinuitySetOn (fun a ↦ Real.toEReal (g a)) A :=
  isContinuitySetOn_coe_iff.mpr hg

end AmpleAndContinuity

/-! ### Extreme barrier and sequential accumulation sets -/

section ExtremeBarrierAndAccum

/-- The *extreme barrier function* associated with `f : E → EReal` and constraint set `A : Set E`,
agreeing with `f` on `A` and taking value `⊤` outside `A`. -/
@[expose] def extremeBarrier {E : Type*} (f : E → EReal) (A : Set E) (a : E) : EReal := by
  classical exact if a ∈ A then f a else ⊤

/-- Definitional equality unfolding `PaperLib.Optimization.extremeBarrier`. -/
theorem extremeBarrier_def {E : Type*} (f : E → EReal) (A : Set E) (a : E) :
    extremeBarrier f A a = by classical exact if a ∈ A then f a else ⊤ := rfl

/-- On `A`, `extremeBarrier f A` agrees with `f`. -/
@[simp, grind =]
theorem extremeBarrier_of_mem {E : Type*} {f : E → EReal} {A : Set E} {a : E} (ha : a ∈ A) :
    extremeBarrier f A a = f a := by
  classical
  rw [extremeBarrier]
  split_ifs
  rfl

/-- Outside `A`, `extremeBarrier f A` equals `⊤`. -/
@[simp, grind =]
theorem extremeBarrier_of_notMem {E : Type*} {f : E → EReal} {A : Set E} {a : E} (ha : a ∉ A) :
    extremeBarrier f A a = ⊤ := by
  classical
  rw [extremeBarrier]
  split_ifs
  rfl

/-- The objective `f` is everywhere bounded above by `extremeBarrier f A`. -/
theorem le_extremeBarrier {E : Type*} (f : E → EReal) (A : Set E) (a : E) :
    f a ≤ extremeBarrier f A a := by
  by_cases ha : a ∈ A
  · simp [ha]
  · simp [ha]

/-- Shrinking the feasible set increases the extreme barrier pointwise. -/
theorem extremeBarrier_mono_set {E : Type*} (f : E → EReal) {A B : Set E} (hAB : A ⊆ B) (a : E) :
    extremeBarrier f B a ≤ extremeBarrier f A a := by
  by_cases ha : a ∈ A
  · simp [ha, hAB ha]
  · simp [ha]

/-- On `Set.univ`, `extremeBarrier` coincides with `f`. -/
theorem extremeBarrier_univ {E : Type*} (f : E → EReal) (a : E) :
    extremeBarrier f Set.univ a = f a :=
  extremeBarrier_of_mem (mem_univ a)

/-- On `∅`, `extremeBarrier` is identically `⊤`. -/
theorem extremeBarrier_empty {E : Type*} (f : E → EReal) (a : E) :
    extremeBarrier f ∅ a = ⊤ :=
  extremeBarrier_of_notMem (notMem_empty a)

/-- `extremeBarrier f A` agrees with `f` on `A`. -/
theorem extremeBarrier_eqOn {E : Type*} (f : E → EReal) (A : Set E) :
    Set.EqOn (extremeBarrier f A) f A :=
  fun _ ha ↦ extremeBarrier_of_mem ha

/-- The infimum of `extremeBarrier f A` over any subset `U` equals the infimum of `f` over
`U ∩ A`. -/
theorem sInf_image_extremeBarrier_eq {E : Type*} (f : E → EReal) (A U : Set E) :
    sInf (extremeBarrier f A '' U) = sInf (f '' (U ∩ A)) := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro y ⟨x, hx, rfl⟩
    exact sInf_le ⟨x, hx.1, extremeBarrier_of_mem hx.2⟩
  · rintro y ⟨x, hxU, rfl⟩
    by_cases hxA : x ∈ A
    · rw [extremeBarrier_of_mem hxA]
      exact sInf_le ⟨x, ⟨hxU, hxA⟩, rfl⟩
    · rw [extremeBarrier_of_notMem hxA]
      exact le_top

/-- The global infimum of `extremeBarrier f A` equals the infimum of `f` over `A`. -/
theorem sInf_range_extremeBarrier_eq {E : Type*} (f : E → EReal) (A : Set E) :
    sInf (Set.range (extremeBarrier f A)) = sInf (f '' A) := by
  simpa [Set.image_univ, Set.univ_inter] using sInf_image_extremeBarrier_eq f A Set.univ

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- The set of sequential accumulation points of `g : E → F` at `a : E`: the union of
`clusterSet (g ∘ u)` over all sequences `u : ℕ → E` converging to `a`. -/
@[expose] def seqAccumPoints (g : E → F) (a : E) : Set F :=
  {z : F | ∃ u : ℕ → E, Tendsto u atTop (𝓝 a) ∧ z ∈ clusterSet (g ∘ u)}

/-- Definitional equality unfolding `PaperLib.Optimization.seqAccumPoints`. -/
theorem seqAccumPoints_def (g : E → F) (a : E) :
    seqAccumPoints g a = {z : F | ∃ u : ℕ → E, Tendsto u atTop (𝓝 a) ∧ z ∈ clusterSet (g ∘ u)} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.seqAccumPoints`. -/
@[grind =]
theorem mem_seqAccumPoints_iff {g : E → F} {a : E} {z : F} :
    z ∈ seqAccumPoints g a ↔ ∃ u : ℕ → E, Tendsto u atTop (𝓝 a) ∧ z ∈ clusterSet (g ∘ u) :=
  Iff.rfl

/-- The set of constrained sequential accumulation points of `g : E → F` at `a : E` along `A`:
the union of `clusterSet (g ∘ u)` over all sequences `u : ℕ → E` in `A` converging to `a`. -/
@[expose] def seqAccumPointsOn (A : Set E) (g : E → F) (a : E) : Set F :=
  {z : F | ∃ u : ℕ → E, (∀ k, u k ∈ A) ∧ Tendsto u atTop (𝓝 a) ∧ z ∈ clusterSet (g ∘ u)}

/-- Definitional equality unfolding `PaperLib.Optimization.seqAccumPointsOn`. -/
theorem seqAccumPointsOn_def (A : Set E) (g : E → F) (a : E) :
    seqAccumPointsOn A g a =
      {z : F | ∃ u : ℕ → E, (∀ k, u k ∈ A) ∧ Tendsto u atTop (𝓝 a) ∧ z ∈ clusterSet (g ∘ u)} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.seqAccumPointsOn`. -/
@[grind =]
theorem mem_seqAccumPointsOn_iff {A : Set E} {g : E → F} {a : E} {z : F} :
    z ∈ seqAccumPointsOn A g a ↔
      ∃ u : ℕ → E, (∀ k, u k ∈ A) ∧ Tendsto u atTop (𝓝 a) ∧ z ∈ clusterSet (g ∘ u) :=
  Iff.rfl

/-- On `Set.univ`, constrained sequential accumulation points agree with `seqAccumPoints`. -/
theorem seqAccumPointsOn_univ (g : E → F) (a : E) :
    seqAccumPointsOn Set.univ g a = seqAccumPoints g a := by
  ext z
  simp [mem_seqAccumPointsOn_iff, mem_seqAccumPoints_iff]

/-- On `∅`, there are no constrained sequential accumulation points. -/
theorem seqAccumPointsOn_empty (g : E → F) (a : E) : seqAccumPointsOn ∅ g a = ∅ := by
  ext z
  simp only [mem_seqAccumPointsOn_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro u hu
  exact False.elim (hu 0)

/-- Constrained sequential accumulation points are monotone in the constraint set `A`. -/
theorem seqAccumPointsOn_mono {A B : Set E} (hAB : A ⊆ B) (g : E → F) (a : E) :
    seqAccumPointsOn A g a ⊆ seqAccumPointsOn B g a := by
  rintro z ⟨u, huA, hu, hz⟩
  exact ⟨u, fun k ↦ hAB (huA k), hu, hz⟩

/-- Every constrained sequential accumulation point is an unconstrained sequential accumulation
point. -/
theorem seqAccumPointsOn_subset (A : Set E) (g : E → F) (a : E) :
    seqAccumPointsOn A g a ⊆ seqAccumPoints g a := by
  rintro z ⟨u, _, hu, hz⟩
  exact ⟨u, hu, hz⟩

/-- The value `g a` always belongs to `seqAccumPoints g a` via the constant sequence `k ↦ a`. -/
theorem apply_mem_seqAccumPoints (g : E → F) (a : E) : g a ∈ seqAccumPoints g a :=
  ⟨fun _ ↦ a, tendsto_const_nhds, tendsto_const_nhds.mapClusterPt⟩

/-- If `a ∈ A`, then `g a` belongs to `seqAccumPointsOn A g a`. -/
theorem apply_mem_seqAccumPointsOn {A : Set E} (g : E → F) {a : E} (ha : a ∈ A) :
    g a ∈ seqAccumPointsOn A g a :=
  ⟨fun _ ↦ a, fun _ ↦ ha, tendsto_const_nhds, tendsto_const_nhds.mapClusterPt⟩

/-- The set `seqAccumPoints g a` is always nonempty. -/
theorem seqAccumPoints_nonempty (g : E → F) (a : E) : (seqAccumPoints g a).Nonempty :=
  ⟨g a, apply_mem_seqAccumPoints g a⟩

/-- The extreme barrier value at `a` belongs to `seqAccumPoints (extremeBarrier f A) a`. -/
theorem seqAccumPoints_extremeBarrier_self (f : E → EReal) (A : Set E) (a : E) :
    extremeBarrier f A a ∈ seqAccumPoints (extremeBarrier f A) a :=
  apply_mem_seqAccumPoints (extremeBarrier f A) a

/-- If `u → a` and `g ∘ u → z`, then `z ∈ seqAccumPoints g a`. -/
theorem mem_seqAccumPoints_of_tendsto {g : E → F} {a : E} {u : ℕ → E} {z : F}
    (hu : Tendsto u atTop (𝓝 a)) (hgu : Tendsto (g ∘ u) atTop (𝓝 z)) :
    z ∈ seqAccumPoints g a :=
  ⟨u, hu, hgu.mapClusterPt⟩

/-- If `u k ∈ A`, `u → a`, and `g ∘ u → z`, then `z ∈ seqAccumPointsOn A g a`. -/
theorem mem_seqAccumPointsOn_of_tendsto {A : Set E} {g : E → F} {a : E} {u : ℕ → E} {z : F}
    (huA : ∀ k, u k ∈ A) (hu : Tendsto u atTop (𝓝 a)) (hgu : Tendsto (g ∘ u) atTop (𝓝 z)) :
    z ∈ seqAccumPointsOn A g a :=
  ⟨u, huA, hu, hgu.mapClusterPt⟩

/-- A sequence eventually in `A` whose image has cluster point `z` witnesses
`z ∈ seqAccumPointsOn A g a`. -/
theorem mem_seqAccumPointsOn_of_eventually {A : Set E} {g : E → F} {a : E} {u : ℕ → E} {z : F}
    (huA : ∀ᶠ k in atTop, u k ∈ A) (hu : Tendsto u atTop (𝓝 a)) (hz : z ∈ clusterSet (g ∘ u)) :
    z ∈ seqAccumPointsOn A g a := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp huA
  refine ⟨fun k ↦ u (k + N), fun k ↦ hN (k + N) (Nat.le_add_left N k),
    hu.comp (tendsto_add_atTop_nat N), ?_⟩
  rw [mem_clusterSet_iff, MapClusterPt, ClusterPt,
    show g ∘ (fun k ↦ u (k + N)) = (g ∘ u) ∘ (· + N) from rfl, ← Filter.map_map,
    Filter.map_add_atTop_eq_nat]
  exact mem_clusterSet_iff.mp hz

/-- At a continuity point in a Hausdorff codomain, `seqAccumPoints g a = {g a}`. -/
theorem seqAccumPoints_eq_singleton_of_continuousAt [T2Space F] {g : E → F} {a : E}
    (hg : ContinuousAt g a) : seqAccumPoints g a = {g a} := by
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr (apply_mem_seqAccumPoints g a))
  rintro z ⟨u, hu, hz⟩
  rw [clusterSet_eq_singleton_of_tendsto (hg.tendsto.comp hu)] at hz
  exact hz

/-- At a feasible point of continuity within `A` in a Hausdorff codomain,
`seqAccumPointsOn A g a = {g a}`. -/
theorem seqAccumPointsOn_eq_singleton_of_continuousWithinAt [T2Space F] {A : Set E} {g : E → F}
    {a : E} (ha : a ∈ A) (hg : ContinuousWithinAt g A a) : seqAccumPointsOn A g a = {g a} := by
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr (apply_mem_seqAccumPointsOn g ha))
  rintro z ⟨u, huA, hu, hz⟩
  have hu_within : Tendsto u atTop (𝓝[A] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu (Eventually.of_forall huA)
  rw [clusterSet_eq_singleton_of_tendsto (hg.tendsto.comp hu_within)] at hz
  exact hz

/-- For any `EReal`-valued function `g` and neighborhood `U ∈ 𝓝 a`, the infimum of `g` on `U`
is at most the infimum of `seqAccumPoints g a`. -/
theorem sInf_image_nhds_le_sInf_seqAccumPoints (g : E → EReal) {a : E} {U : Set E}
    (hU : U ∈ 𝓝 a) : sInf (g '' U) ≤ sInf (seqAccumPoints g a) := by
  refine le_sInf ?_
  rintro z ⟨u, hu, hz⟩
  have hev : ∀ᶠ k in atTop, (g ∘ u) k ∈ Set.Ici (sInf (g '' U)) := by
    filter_upwards [hu hU] with k hk
    exact sInf_le (mem_image_of_mem g hk)
  exact isClosed_Ici.mem_of_mapClusterPt hz hev

/-- Restricting sequences to `A` does not change the infimum of sequential accumulation points of
`extremeBarrier f A`. -/
theorem sInf_seqAccumPoints_extremeBarrier_eq (f : E → EReal) (A : Set E) (a : E) :
    sInf (seqAccumPoints (extremeBarrier f A) a) = sInf (seqAccumPointsOn A f a) := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro z ⟨u, huA, hu, hz⟩
    refine sInf_le ⟨u, hu, ?_⟩
    have hcomp : extremeBarrier f A ∘ u = f ∘ u := funext fun k ↦ extremeBarrier_of_mem (huA k)
    simpa [hcomp] using hz
  · rintro z ⟨u, hu, hz⟩
    by_cases htop : z = ⊤
    · subst htop
      exact le_top
    · have hzlt : z < ⊤ := lt_top_iff_ne_top.mpr htop
      obtain ⟨φ, hφ_mono, hφ_lim⟩ := (mem_clusterSet_iff.mp hz).tendsto_subseq
      have hev_lt : ∀ᶠ m in atTop, (extremeBarrier f A ∘ u ∘ φ) m < ⊤ := hφ_lim (Iio_mem_nhds hzlt)
      obtain ⟨M, hM⟩ := eventually_atTop.mp hev_lt
      let v : ℕ → E := fun m ↦ u (φ (m + M))
      have hvA : ∀ m, v m ∈ A := fun m ↦ by
        by_contra hnot
        have hlt := hM (m + M) (Nat.le_add_left M m)
        dsimp [Function.comp_def] at hlt
        rw [extremeBarrier_of_notMem hnot] at hlt
        exact lt_irrefl ⊤ hlt
      have hv_lim : Tendsto v atTop (𝓝 a) :=
        hu.comp (hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat M))
      have hfv_lim : Tendsto (f ∘ v) atTop (𝓝 z) := by
        have heq : f ∘ v = (extremeBarrier f A ∘ u ∘ φ) ∘ (· + M) := by
          ext m
          exact (extremeBarrier_of_mem (hvA m)).symm
        rw [heq]
        exact hφ_lim.comp (tendsto_add_atTop_nat M)
      exact sInf_le (mem_seqAccumPointsOn_of_tendsto hvA hv_lim hfv_lim)

/-- If `a ∈ closure A` in a first-countable space, then `seqAccumPointsOn A f a` is nonempty for
any `f : E → EReal`. -/
theorem seqAccumPointsOn_nonempty_of_mem_closure [FirstCountableTopology E] {A : Set E}
    (f : E → EReal) {a : E} (ha : a ∈ closure A) : (seqAccumPointsOn A f a).Nonempty := by
  obtain ⟨u, huA, hu⟩ := mem_closure_iff_seq_limit.mp ha
  obtain ⟨z, hz⟩ := clusterSet_nonempty_of_isCompact (isCompact_univ (X := EReal))
    (Eventually.of_forall fun _ ↦ mem_univ _)
  exact ⟨z, u, huA, hu, hz⟩

end ExtremeBarrierAndAccum

/-! ### Global, local, and generalized local minimizers -/

section Optimality

/-- A point `a` is a *global minimizer* of `f : E → EReal` on `A` if `a ∈ A` and `f a ≤ f x` for
all `x ∈ A`. -/
@[expose] def IsGlobalMinOn {E : Type*} (f : E → EReal) (A : Set E) (a : E) : Prop :=
  a ∈ A ∧ ∀ x ∈ A, f a ≤ f x

/-- Definitional equality unfolding `PaperLib.Optimization.IsGlobalMinOn`. -/
theorem isGlobalMinOn_def {E : Type*} (f : E → EReal) (A : Set E) (a : E) :
    IsGlobalMinOn f A a = (a ∈ A ∧ ∀ x ∈ A, f a ≤ f x) := rfl

/-- Characterization of `PaperLib.Optimization.IsGlobalMinOn`. -/
@[grind =]
theorem isGlobalMinOn_iff {E : Type*} {f : E → EReal} {A : Set E} {a : E} :
    IsGlobalMinOn f A a ↔ a ∈ A ∧ ∀ x ∈ A, f a ≤ f x := Iff.rfl

/-- Bridge between `PaperLib.Optimization.IsGlobalMinOn` and `Optimization.argminOn`. -/
theorem isGlobalMinOn_iff_mem_argminOn {E : Type*} {f : E → EReal} {A : Set E} {a : E} :
    IsGlobalMinOn f A a ↔ a ∈ argminOn A f :=
  Iff.rfl

/-- Bridge between `PaperLib.Optimization.IsGlobalMinOn` and Mathlib's `IsMinOn`. -/
theorem isGlobalMinOn_iff_isMinOn {E : Type*} {f : E → EReal} {A : Set E} {a : E} :
    IsGlobalMinOn f A a ↔ a ∈ A ∧ IsMinOn f A a :=
  Iff.rfl

/-- Global minimizers belong to the feasible set `A`. -/
theorem IsGlobalMinOn.mem {E : Type*} {f : E → EReal} {A : Set E} {a : E}
    (ha : IsGlobalMinOn f A a) : a ∈ A :=
  ha.1

/-- Global minimality inequality on `A`. -/
theorem IsGlobalMinOn.le {E : Type*} {f : E → EReal} {A : Set E} {a : E}
    (ha : IsGlobalMinOn f A a) {x : E} (hx : x ∈ A) : f a ≤ f x :=
  ha.2 x hx

/-- Extreme-barrier characterization of global minimizers. -/
theorem isGlobalMinOn_iff_forall_le_extremeBarrier {E : Type*} {f : E → EReal} {A : Set E} {a : E} :
    IsGlobalMinOn f A a ↔ a ∈ A ∧ ∀ x : E, f a ≤ extremeBarrier f A x := by
  constructor
  · rintro ⟨ha, hmin⟩
    refine ⟨ha, fun x ↦ ?_⟩
    by_cases hx : x ∈ A
    · rw [extremeBarrier_of_mem hx]; exact hmin x hx
    · rw [extremeBarrier_of_notMem hx]; exact le_top
  · rintro ⟨ha, hbar⟩
    refine ⟨ha, fun x hx ↦ ?_⟩
    simpa [extremeBarrier_of_mem hx] using hbar x

variable {E : Type*} [TopologicalSpace E]

/-- A point `a` is a *local minimizer* of `f : E → EReal` on `A` if `a ∈ A` and there exists a
neighborhood `U ∈ 𝓝 a` such that `f a ≤ f x` for all `x ∈ U ∩ A`. -/
@[expose] def IsLocalMinOn (f : E → EReal) (A : Set E) (a : E) : Prop :=
  a ∈ A ∧ ∃ U ∈ 𝓝 a, ∀ x ∈ U ∩ A, f a ≤ f x

/-- Definitional equality unfolding `PaperLib.Optimization.IsLocalMinOn`. -/
theorem isLocalMinOn_def (f : E → EReal) (A : Set E) (a : E) :
    IsLocalMinOn f A a = (a ∈ A ∧ ∃ U ∈ 𝓝 a, ∀ x ∈ U ∩ A, f a ≤ f x) := rfl

/-- Characterization of `PaperLib.Optimization.IsLocalMinOn`. -/
@[grind =]
theorem isLocalMinOn_iff {f : E → EReal} {A : Set E} {a : E} :
    IsLocalMinOn f A a ↔ a ∈ A ∧ ∃ U ∈ 𝓝 a, ∀ x ∈ U ∩ A, f a ≤ f x := Iff.rfl

/-- Local minimizers belong to the feasible set `A`. -/
theorem IsLocalMinOn.mem {f : E → EReal} {A : Set E} {a : E} (ha : IsLocalMinOn f A a) :
    a ∈ A :=
  ha.1

/-- Bridge between `PaperLib.Optimization.IsLocalMinOn` and Mathlib's `_root_.IsLocalMinOn`. -/
theorem isLocalMinOn_iff_mem_and_root {f : E → EReal} {A : Set E} {a : E} :
    IsLocalMinOn f A a ↔ a ∈ A ∧ _root_.IsLocalMinOn f A a := by
  simp only [isLocalMinOn_iff, _root_.IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff,
    eventually_nhds_iff]
  constructor
  · rintro ⟨ha, U, hU, hmin⟩
    obtain ⟨V, hVU, hVopen, haV⟩ := mem_nhds_iff.mp hU
    exact ⟨ha, V, fun x hxV hxA ↦ hmin x ⟨hVU hxV, hxA⟩, hVopen, haV⟩
  · rintro ⟨ha, V, hmin, hVopen, haV⟩
    exact ⟨ha, V, hVopen.mem_nhds haV, fun x hx ↦ hmin x hx.1 hx.2⟩

/-- Local minimality restricts to smaller feasible sets containing `a`. -/
theorem IsLocalMinOn.mono_set {f : E → EReal} {A B : Set E} {a : E}
    (ha : IsLocalMinOn f B a) (hAB : A ⊆ B) (haA : a ∈ A) : IsLocalMinOn f A a := by
  obtain ⟨_, U, hU, hmin⟩ := ha
  exact ⟨haA, U, hU, fun x hx ↦ hmin x ⟨hx.1, hAB hx.2⟩⟩

/-- Every global minimizer on `A` is a local minimizer on `A`. -/
theorem IsGlobalMinOn.isLocalMinOn {f : E → EReal} {A : Set E} {a : E}
    (ha : IsGlobalMinOn f A a) : IsLocalMinOn f A a :=
  ⟨ha.1, Set.univ, Filter.univ_mem, fun x hx ↦ ha.2 x hx.2⟩

/-- A point `a` is a *generalized local minimizer* of `f : E → EReal` on `A` if `a ∈ closure A`
and there exists a neighborhood `U ∈ 𝓝 a` such that
`sInf (extremeBarrier f A '' U) = sInf (seqAccumPoints (extremeBarrier f A) a)`. -/
@[expose] def IsGeneralizedLocalMinOn (f : E → EReal) (A : Set E) (a : E) : Prop :=
  a ∈ closure A ∧
    ∃ U ∈ 𝓝 a, sInf (extremeBarrier f A '' U) = sInf (seqAccumPoints (extremeBarrier f A) a)

/-- Definitional equality unfolding `PaperLib.Optimization.IsGeneralizedLocalMinOn`. -/
theorem isGeneralizedLocalMinOn_def (f : E → EReal) (A : Set E) (a : E) :
    IsGeneralizedLocalMinOn f A a =
      (a ∈ closure A ∧
        ∃ U ∈ 𝓝 a, sInf (extremeBarrier f A '' U) = sInf (seqAccumPoints (extremeBarrier f A) a)) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsGeneralizedLocalMinOn`. -/
@[grind =]
theorem isGeneralizedLocalMinOn_iff {f : E → EReal} {A : Set E} {a : E} :
    IsGeneralizedLocalMinOn f A a ↔
      a ∈ closure A ∧
        ∃ U ∈ 𝓝 a, sInf (extremeBarrier f A '' U) = sInf (seqAccumPoints (extremeBarrier f A) a) :=
  Iff.rfl

/-- Generalized local minimizers belong to `closure A`. -/
theorem IsGeneralizedLocalMinOn.mem_closure {f : E → EReal} {A : Set E} {a : E}
    (ha : IsGeneralizedLocalMinOn f A a) : a ∈ closure A :=
  ha.1

/-- The generalized-local-minimum infimum equality persists on every smaller neighborhood `V ∈ 𝓝 a`
with `V ⊆ U`. -/
theorem IsGeneralizedLocalMinOn.mono_nhds {f : E → EReal} {A : Set E} {a : E}
    (ha : IsGeneralizedLocalMinOn f A a) :
    ∃ U ∈ 𝓝 a, ∀ V ∈ 𝓝 a, V ⊆ U →
      sInf (extremeBarrier f A '' V) = sInf (seqAccumPoints (extremeBarrier f A) a) := by
  obtain ⟨_, U, hU, hEq⟩ := ha
  refine ⟨U, hU, fun V hV hVU ↦ le_antisymm
    (sInf_image_nhds_le_sInf_seqAccumPoints (extremeBarrier f A) hV) ?_⟩
  rw [← hEq]
  exact sInf_le_sInf (Set.image_mono hVU)

/-- Since `sInf (extremeBarrier f A '' U) ≤ sInf (seqAccumPoints (extremeBarrier f A) a)` holds for
every `U ∈ 𝓝 a`, `IsGeneralizedLocalMinOn` is equivalent to the reverse inequality. -/
theorem isGeneralizedLocalMinOn_iff_exists_nhds_le {f : E → EReal} {A : Set E} {a : E} :
    IsGeneralizedLocalMinOn f A a ↔
      a ∈ closure A ∧
        ∃ U ∈ 𝓝 a, sInf (seqAccumPoints (extremeBarrier f A) a) ≤ sInf (extremeBarrier f A '' U) :=
  ⟨fun ⟨hc, U, hU, hEq⟩ ↦ ⟨hc, U, hU, hEq.ge⟩,
    fun ⟨hc, U, hU, hle⟩ ↦ ⟨hc, U, hU,
      le_antisymm (sInf_image_nhds_le_sInf_seqAccumPoints (extremeBarrier f A) hU) hle⟩⟩

/-- Constrained characterization of `IsGeneralizedLocalMinOn` directly via `f '' (U ∩ A)` and
`seqAccumPointsOn A f a`. -/
theorem isGeneralizedLocalMinOn_iff_on {f : E → EReal} {A : Set E} {a : E} :
    IsGeneralizedLocalMinOn f A a ↔
      a ∈ closure A ∧ ∃ U ∈ 𝓝 a, sInf (f '' (U ∩ A)) = sInf (seqAccumPointsOn A f a) := by
  simp only [isGeneralizedLocalMinOn_iff, sInf_image_extremeBarrier_eq,
    sInf_seqAccumPoints_extremeBarrier_eq]

/-- Every local minimizer on `A` is a generalized local minimizer on `A`. -/
theorem IsLocalMinOn.isGeneralizedLocalMinOn {f : E → EReal} {A : Set E} {a : E}
    (ha : IsLocalMinOn f A a) : IsGeneralizedLocalMinOn f A a := by
  obtain ⟨haA, U, hU, hmin⟩ := ha
  refine ⟨subset_closure haA, U, hU,
    le_antisymm (sInf_image_nhds_le_sInf_seqAccumPoints (extremeBarrier f A) hU) ?_⟩
  have hacc : sInf (seqAccumPoints (extremeBarrier f A) a) ≤ f a := by
    simpa [extremeBarrier_of_mem haA] using sInf_le (seqAccumPoints_extremeBarrier_self f A a)
  refine hacc.trans (le_sInf ?_)
  rintro y ⟨x, hxU, rfl⟩
  by_cases hxA : x ∈ A
  · rw [extremeBarrier_of_mem hxA]
    exact hmin x ⟨hxU, hxA⟩
  · rw [extremeBarrier_of_notMem hxA]
    exact le_top

/-- A feasible generalized local minimizer at which `f` is lower semicontinuous is a classical
local minimizer. -/
theorem IsGeneralizedLocalMinOn.isLocalMinOn_of_lowerSemicontinuousAt {f : E → EReal} {A : Set E}
    {a : E} (hgen : IsGeneralizedLocalMinOn f A a) (haA : a ∈ A)
    (hlsc : LowerSemicontinuousAt f a) : IsLocalMinOn f A a := by
  obtain ⟨_, U, hU, hEq⟩ := hgen
  refine ⟨haA, U, hU, fun x hx ↦ ?_⟩
  have hle_acc : f a ≤ sInf (seqAccumPoints (extremeBarrier f A) a) := by
    refine le_sInf ?_
    rintro z ⟨u, hu, hz⟩
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    have hev : ∀ᶠ k in atTop, (extremeBarrier f A ∘ u) k ∈ Set.Ici y := by
      filter_upwards [hu (hlsc y hy)] with k hk
      exact hk.le.trans (le_extremeBarrier f A (u k))
    exact isClosed_Ici.mem_of_mapClusterPt hz hev
  have hle_inf : f a ≤ sInf (extremeBarrier f A '' U) := hle_acc.trans hEq.ge
  simpa [extremeBarrier_of_mem hx.2] using hle_inf.trans (sInf_le (mem_image_of_mem _ hx.1))

end Optimality

/-! ### Covering operator -/

section CoveringOperator

/-- The *covering operator* at center `x : E` and history set `H : Set E`: the set of
directions `d` in the closed unit ball maximizing the point-to-set distance
`Metric.infDist (x + d) H` (equal to the full closed unit ball when `H = ∅`, matching the
`+∞` convention for distance to the empty set). -/
@[expose] def coveringOperator {E : Type*} [SeminormedAddCommGroup E] (x : E) (H : Set E) : Set E :=
  {d : E | ‖d‖ ≤ 1 ∧
    (H.Nonempty → ∀ d' : E, ‖d'‖ ≤ 1 → Metric.infDist (x + d') H ≤ Metric.infDist (x + d) H)}

/-- Definitional equality unfolding `PaperLib.Optimization.coveringOperator`. -/
theorem coveringOperator_def {E : Type*} [SeminormedAddCommGroup E] (x : E) (H : Set E) :
    coveringOperator x H =
      {d : E | ‖d‖ ≤ 1 ∧
        (H.Nonempty → ∀ d' : E, ‖d'‖ ≤ 1 → Metric.infDist (x + d') H ≤ Metric.infDist (x + d) H)} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.coveringOperator`. -/
@[grind =]
theorem mem_coveringOperator_iff {E : Type*} [SeminormedAddCommGroup E] {x : E} {H : Set E}
    {d : E} :
    d ∈ coveringOperator x H ↔
      ‖d‖ ≤ 1 ∧
        (H.Nonempty → ∀ d' : E, ‖d'‖ ≤ 1 → Metric.infDist (x + d') H ≤ Metric.infDist (x + d) H) :=
  Iff.rfl

/-- For an empty history set `∅`, `coveringOperator x ∅` is the closed unit ball around `0`. -/
theorem coveringOperator_empty {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    coveringOperator x ∅ = Metric.closedBall 0 1 := by
  ext d
  simp [mem_coveringOperator_iff, Metric.mem_closedBall, dist_zero_right]

/-- Every direction in `coveringOperator x H` lies in the closed unit ball around `0`. -/
theorem coveringOperator_subset_closedBall {E : Type*} [SeminormedAddCommGroup E] (x : E)
    (H : Set E) : coveringOperator x H ⊆ Metric.closedBall 0 1 :=
  fun _ hd ↦ mem_closedBall_zero_iff.mpr hd.1

/-- When `H.Nonempty`, `d ∈ coveringOperator x H` iff `d` is a maximizer of
`d' ↦ Metric.infDist (x + d') H` on `Metric.closedBall 0 1`. -/
theorem mem_coveringOperator_iff_isMaxOn {E : Type*} [SeminormedAddCommGroup E] {x : E}
    {H : Set E} (hH : H.Nonempty) {d : E} :
    d ∈ coveringOperator x H ↔
      d ∈ Metric.closedBall (0 : E) 1 ∧
        IsMaxOn (fun d' ↦ Metric.infDist (x + d') H) (Metric.closedBall 0 1) d := by
  simp only [mem_coveringOperator_iff, mem_closedBall_zero_iff, IsMaxOn, IsMaxFilter,
    Filter.eventually_principal]
  exact ⟨fun ⟨hd, hmax⟩ ↦ ⟨hd, fun d' hd' ↦ hmax hH d' hd'⟩,
    fun ⟨hd, hmax⟩ ↦ ⟨hd, fun _ d' hd' ↦ hmax d' hd'⟩⟩

/-- Every direction `d ∈ coveringOperator x H` achieves at least the distance to `H` of any
unit-ball direction `d'`, provided `H` is nonempty. -/
theorem infDist_add_le_of_mem_coveringOperator {E : Type*} [SeminormedAddCommGroup E] {x : E}
    {H : Set E} (hH : H.Nonempty) {d d' : E} (hd : d ∈ coveringOperator x H) (hd' : ‖d'‖ ≤ 1) :
    Metric.infDist (x + d') H ≤ Metric.infDist (x + d) H :=
  hd.2 hH d' hd'

/-- For any point `y` in `Metric.closedBall x 1` and `d ∈ coveringOperator x H` (with
`H.Nonempty`), `Metric.infDist y H ≤ Metric.infDist (x + d) H`. -/
theorem infDist_le_infDist_add_of_mem_coveringOperator {E : Type*} [SeminormedAddCommGroup E]
    {x y d : E} {H : Set E} (hH : H.Nonempty) (hy : y ∈ Metric.closedBall x 1)
    (hd : d ∈ coveringOperator x H) :
    Metric.infDist y H ≤ Metric.infDist (x + d) H := by
  have hyx : ‖y - x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  simpa [add_sub_cancel] using infDist_add_le_of_mem_coveringOperator hH hd hyx

/-- `coveringOperator x H` is a closed set in any seminormed additive group. -/
theorem isClosed_coveringOperator {E : Type*} [SeminormedAddCommGroup E] (x : E) (H : Set E) :
    IsClosed (coveringOperator x H) := by
  by_cases hH : H.Nonempty
  · have hEq : coveringOperator x H = Metric.closedBall (0 : E) 1 ∩
        ⋂ d' ∈ Metric.closedBall (0 : E) 1,
          {d : E | Metric.infDist (x + d') H ≤ Metric.infDist (x + d) H} := by
      ext d
      simp only [mem_coveringOperator_iff, mem_inter_iff, mem_closedBall_zero_iff, mem_iInter,
        mem_ofPred_eq]
      exact ⟨fun ⟨hd, hmax⟩ ↦ ⟨hd, fun d' hd' ↦ hmax hH d' hd'⟩,
        fun ⟨hd, hmax⟩ ↦ ⟨hd, fun _ d' hd' ↦ hmax d' hd'⟩⟩
    rw [hEq]
    refine Metric.isClosed_closedBall.inter (isClosed_biInter fun d' _ ↦ ?_)
    have hcont : Continuous (fun d : E ↦ Metric.infDist (x + d) H) :=
      (Metric.continuous_infDist_pt H).comp (continuous_const.add continuous_id)
    exact isClosed_le continuous_const hcont
  · rw [Set.not_nonempty_iff_eq_empty.mp hH, coveringOperator_empty]
    exact Metric.isClosed_closedBall

/-- In a proper seminormed additive group, `coveringOperator x H` is always nonempty. -/
theorem coveringOperator_nonempty_of_properSpace {E : Type*} [SeminormedAddCommGroup E]
    [ProperSpace E] (x : E) (H : Set E) : (coveringOperator x H).Nonempty := by
  by_cases hH : H.Nonempty
  · have hcomp : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall 0 1
    have hne : (Metric.closedBall (0 : E) 1).Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have hcont : ContinuousOn (fun d : E ↦ Metric.infDist (x + d) H) (Metric.closedBall 0 1) :=
      ((Metric.continuous_infDist_pt H).comp (continuous_const.add continuous_id)).continuousOn
    obtain ⟨d, hd_ball, hd_max⟩ := hcomp.exists_isMaxOn hne hcont
    exact ⟨d, (mem_coveringOperator_iff_isMaxOn hH).mpr ⟨hd_ball, hd_max⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hH, coveringOperator_empty]
    exact ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- In a proper seminormed additive group, `coveringOperator x H` is compact. -/
theorem isCompact_coveringOperator_of_properSpace {E : Type*} [SeminormedAddCommGroup E]
    [ProperSpace E] (x : E) (H : Set E) : IsCompact (coveringOperator x H) :=
  (isCompact_closedBall (0 : E) 1).of_isClosed_subset (isClosed_coveringOperator x H)
    (coveringOperator_subset_closedBall x H)

/-- In a finite-dimensional real normed space, `coveringOperator x H` is always nonempty. -/
theorem coveringOperator_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) (H : Set E) : (coveringOperator x H).Nonempty :=
  coveringOperator_nonempty_of_properSpace x H

end CoveringOperator

/-! ### Concrete `[Nontrivial]` and `ℝ` witnesses -/

section Witnesses

/-- Positive `IsAmple` witness: `[0, ∞)` is ample in `ℝ`. -/
theorem isAmple_Ici_zero : IsAmple (Set.Ici (0 : ℝ)) := by
  rw [isAmple_iff, interior_Ici, closure_Ioi]

/-- Negative `IsAmple` witness: `{0}` is not ample in `ℝ`. -/
theorem not_isAmple_singleton_zero : ¬ IsAmple ({0} : Set ℝ) := by
  intro h
  have hmem : (0 : ℝ) ∈ closure (interior ({0} : Set ℝ)) := h (mem_singleton 0)
  rw [interior_singleton, closure_empty] at hmem
  exact hmem

/-- Negative `IsAmple` witness: `ℚ ⊆ ℝ` is dense in `ℝ` yet not ample because its interior is
empty. -/
theorem not_isAmple_ratCast : ¬ IsAmple (Set.range ((↑) : ℚ → ℝ)) := by
  intro h
  have hint_empty : interior (Set.range ((↑) : ℚ → ℝ)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨y, hy_irr, hxy, hy_lt⟩ := exists_irrational_btwn (lt_add_of_pos_right x hε)
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
      linarith
    have hy_rat : y ∈ Set.range ((↑) : ℚ → ℝ) := interior_subset (hball hy_ball)
    exact hy_irr hy_rat
  have hmem : (0 : ℝ) ∈ closure (interior (Set.range ((↑) : ℚ → ℝ))) := h ⟨0, Rat.cast_zero⟩
  rw [hint_empty, closure_empty] at hmem
  exact hmem

/-- Generalized local minimum witness failing feasibility: `0` is a generalized local minimizer of
`Real.toEReal` on `Set.Ioi (0 : ℝ)`. -/
theorem isGeneralizedLocalMinOn_Ioi_zero :
    IsGeneralizedLocalMinOn Real.toEReal (Set.Ioi (0 : ℝ)) 0 := by
  refine ⟨by rw [closure_Ioi]; exact le_rfl, Set.univ, Filter.univ_mem, ?_⟩
  rw [sInf_image_extremeBarrier_eq, Set.univ_inter]
  have hInf_Ioi : sInf (Real.toEReal '' Set.Ioi (0 : ℝ)) = 0 := by
    refine le_antisymm ?_ (le_sInf ?_)
    · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
      rcases EReal.exists_between_coe_real hb with ⟨r, hr0, hrb⟩
      have hr_pos : 0 < r := EReal.coe_pos.mp hr0
      exact (sInf_le (mem_image_of_mem Real.toEReal hr_pos)).trans hrb.le
    · rintro y ⟨x, hx, rfl⟩
      exact EReal.coe_nonneg.mpr (le_of_lt hx)
  have hle_acc :
      sInf (extremeBarrier Real.toEReal (Set.Ioi (0 : ℝ)) '' Set.univ) ≤
        sInf (seqAccumPoints (extremeBarrier Real.toEReal (Set.Ioi (0 : ℝ))) 0) :=
    sInf_image_nhds_le_sInf_seqAccumPoints _ Filter.univ_mem
  rw [sInf_image_extremeBarrier_eq, Set.univ_inter, hInf_Ioi] at hle_acc
  rw [hInf_Ioi]
  refine le_antisymm hle_acc ?_
  let u : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hev : (0 : EReal) ∈ seqAccumPoints (extremeBarrier Real.toEReal (Set.Ioi (0 : ℝ))) 0 := by
    refine mem_seqAccumPoints_of_tendsto hu ?_
    have hfu :
        (extremeBarrier Real.toEReal (Set.Ioi (0 : ℝ)) ∘ u) = fun k ↦ Real.toEReal (u k) := by
      ext k
      exact extremeBarrier_of_mem (by positivity : 0 < u k)
    rw [hfu]
    simpa using EReal.tendsto_coe.mpr hu
  exact sInf_le hev

/-- `0` is not a classical local minimizer of `Real.toEReal` on `Set.Ioi (0 : ℝ)` since
`0 ∉ Set.Ioi 0`. -/
theorem not_isLocalMinOn_Ioi_zero : ¬ IsLocalMinOn Real.toEReal (Set.Ioi (0 : ℝ)) 0 :=
  fun h ↦ lt_irrefl (0 : ℝ) h.mem

/-- Generalized local minimum witness failing lower semicontinuity at a feasible point: on
`A = Set.univ`, `a ↦ if 0 ≤ a then Real.toEReal (a + 1) else Real.toEReal |a|` has `0` as a
generalized local minimizer. -/
theorem isGeneralizedLocalMinOn_jump :
    let f : ℝ → EReal := fun a ↦ if 0 ≤ a then Real.toEReal (a + 1) else Real.toEReal |a|
    IsGeneralizedLocalMinOn f Set.univ 0 := by
  intro f
  refine ⟨by rw [closure_univ]; exact mem_univ _, Set.univ, Filter.univ_mem, ?_⟩
  have hInf_univ : sInf (extremeBarrier f Set.univ '' Set.univ) = 0 := by
    refine le_antisymm ?_ (le_sInf ?_)
    · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
      rcases EReal.exists_between_coe_real hb with ⟨r, hr0, hrb⟩
      have hr_pos : 0 < r := EReal.coe_pos.mp hr0
      let x : ℝ := -(r / 2)
      have hx_neg : x < 0 := by dsimp [x]; linarith
      have hfx : f x = Real.toEReal (r / 2) := by
        dsimp [f]
        split_ifs with hx
        · exact absurd hx hx_neg.not_ge
        · congr 1
          dsimp [x]
          rw [abs_neg, abs_of_pos (half_pos hr_pos)]
      have hle : Real.toEReal (r / 2) ≤ b :=
        (EReal.coe_le_coe_iff.mpr (by linarith)).trans hrb.le
      have hxmem : Real.toEReal (r / 2) ∈ extremeBarrier f Set.univ '' Set.univ :=
        ⟨x, mem_univ x, by rw [extremeBarrier_of_mem (mem_univ x), hfx]⟩
      exact (sInf_le hxmem).trans hle
    · rintro y ⟨x, _, rfl⟩
      rw [extremeBarrier_of_mem (mem_univ x)]
      dsimp [f]
      split_ifs with hx
      · exact EReal.coe_nonneg.mpr (by linarith)
      · exact EReal.coe_nonneg.mpr (abs_nonneg x)
  rw [hInf_univ]
  refine le_antisymm ?_ ?_
  · rw [← hInf_univ]
    exact sInf_image_nhds_le_sInf_seqAccumPoints _ Filter.univ_mem
  · let u : ℕ → ℝ := fun k ↦ -(1 / ((k : ℝ) + 1))
    have hpos_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hu : Tendsto u atTop (𝓝 (0 : ℝ)) := by
      simpa [u, neg_zero] using hpos_lim.neg
    have hev : (0 : EReal) ∈ seqAccumPoints (extremeBarrier f Set.univ) 0 := by
      refine mem_seqAccumPoints_of_tendsto hu ?_
      have hfu :
          (extremeBarrier f Set.univ ∘ u) = fun k : ℕ ↦ Real.toEReal (1 / ((k : ℝ) + 1)) := by
        ext k
        rw [Function.comp_apply, extremeBarrier_of_mem (mem_univ (u k))]
        have huk : u k < 0 := by
          dsimp [u]
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        dsimp [f]
        split_ifs with h0
        · exact absurd h0 huk.not_ge
        · congr 1
          dsimp [u]
          rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
      rw [hfu]
      simpa using EReal.tendsto_coe.mpr hpos_lim
    exact sInf_le hev

/-- At `0`, the jump-discontinuous function `a ↦ if 0 ≤ a then Real.toEReal (a + 1) else
Real.toEReal |a|` is not a classical local minimizer on `Set.univ`, even though `0 ∈ Set.univ`. -/
theorem not_isLocalMinOn_jump :
    let f : ℝ → EReal := fun a ↦ if 0 ≤ a then Real.toEReal (a + 1) else Real.toEReal |a|
    ¬ IsLocalMinOn f Set.univ 0 := by
  intro f ⟨_, U, hU, hmin⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
  let x : ℝ := -(min (r / 2) (1 / 2))
  have hx_abs : |x| = min (r / 2) (1 / 2) := by
    dsimp [x]
    rw [abs_neg, abs_of_pos (lt_min (half_pos hr_pos) (by norm_num))]
  have hx_ball : x ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, hx_abs]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hx_neg : x < 0 := by
    dsimp [x]
    have hpos : 0 < min (r / 2) (1 / 2) := lt_min (half_pos hr_pos) (by norm_num)
    linarith
  have hle := hmin x ⟨hr_sub hx_ball, mem_univ x⟩
  have hf0 : f 0 = 1 := by
    dsimp [f]
    split_ifs with h0
    · norm_num
    · exact absurd le_rfl h0
  have hfx : f x = Real.toEReal (min (r / 2) (1 / 2)) := by
    dsimp [f]
    split_ifs with h0
    · exact absurd h0 hx_neg.not_ge
    · rw [hx_abs]
  rw [hf0, hfx] at hle
  have hle_real : (1 : ℝ) ≤ min (r / 2) (1 / 2) := EReal.coe_le_coe_iff.mp hle
  linarith [min_le_right (r / 2) (1 / 2 : ℝ)]

/-- Concrete covering operator witness on `ℝ`: `coveringOperator (0 : ℝ) {0} = {-1, 1}`. -/
theorem coveringOperator_zero_singleton_zero :
    coveringOperator (0 : ℝ) ({0} : Set ℝ) = {-1, 1} := by
  ext d
  simp only [mem_coveringOperator_iff, Real.norm_eq_abs, zero_add, Metric.infDist_singleton,
    Real.dist_eq, sub_zero, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hd_le, hmax⟩
    have h1 : (1 : ℝ) ≤ |d| := by
      simpa using hmax (Set.singleton_nonempty 0) 1 (by norm_num)
    have hd_eq : |d| = 1 := le_antisymm hd_le h1
    rcases abs_eq zero_le_one |>.mp hd_eq with rfl | rfl
    · right; rfl
    · left; rfl
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, fun _ d' hd' ↦ ?_⟩
      simpa using hd'
    · refine ⟨by norm_num, fun _ d' hd' ↦ ?_⟩
      simpa using hd'

end Witnesses

end PaperLib.Optimization
