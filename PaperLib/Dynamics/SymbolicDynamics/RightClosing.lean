/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.LabeledGraph

/-!
# Asymptotic Pairs, Unstable Sets, Right-Closing Maps, and Lookahead Recoding

This module develops backward and forward asymptotic pairs on two-sided subshifts, unstable sets
and their characterization under arbitrary compatible metrics over finite discrete alphabets,
right-closing subshift morphisms, vertex-cardinality bounds on fibers of right-resolving label
maps, finite-delay right-closing labeled directed multigraphs, single-shot `D`-lookahead recoding
into right-resolving graphs, and right-resolving presentations of right-closing factor maps out of
subshifts of finite type under standard Lean axioms.

## Main definitions

* `SymbolicDynamics.FullShift.Subshift.IsBackwardAsymptotic`,
  `SymbolicDynamics.FullShift.Subshift.IsForwardAsymptotic`: backward and forward asymptotic
  equivalence relations on a two-sided subshift.
* `SymbolicDynamics.FullShift.Subshift.IsBackwardAsymptoticToSet`,
  `SymbolicDynamics.FullShift.Subshift.unstableSet`: backward asymptoticity to a subset and the
  unstable set `W^u(x)` of a configuration.
* `SymbolicDynamics.FullShift.Subshift.IsRightClosing`: right-closing maps between two-sided
  subshifts (injective on every unstable set).
* `SymbolicDynamics.FullShift.LabeledGraph.IsRightClosingWithDelay`: finite-delay right-closing
  property for labeled directed multigraphs.
* `SymbolicDynamics.FullShift.DelayLookaheadVertex`,
  `SymbolicDynamics.FullShift.DelayLookaheadEdge`,
  `SymbolicDynamics.FullShift.delayLookaheadGraph`,
  `SymbolicDynamics.FullShift.delayLookaheadEquiv`: single-shot `D`-lookahead right-resolving
  graph construction and its label-preserving topological conjugacy.
* `SymbolicDynamics.FullShift.delayOneGraph`: concrete essential labeled graph that is
  right-closing with delay `1` but not right-resolving.

## Main results

* `SymbolicDynamics.FullShift.Subshift.exists_compatible_metricSpace`,
  `SymbolicDynamics.FullShift.Subshift.isBackwardAsymptotic_iff_tendsto_dist`,
  `SymbolicDynamics.FullShift.Subshift.isForwardAsymptotic_iff_tendsto_dist`: existence of a
  compatible metric on a discrete-alphabet subshift and characterization of asymptotic pairs under
  every compatible metric over a finite discrete alphabet.
* `SymbolicDynamics.FullShift.Subshift.isRightClosing_iff_injOn_unstableSet`,
  `SymbolicDynamics.FullShift.Subshift.IsRightClosing.comp`: unstable-set injectivity
  characterization and closure of right-closing morphisms under composition and conjugacy.
* `SymbolicDynamics.FullShift.LabeledGraph.IsRightResolving.isRightClosing_labelMap`,
  `SymbolicDynamics.FullShift.LabeledGraph.IsRightResolving.finite_preimage_labelMap`,
  `SymbolicDynamics.FullShift.LabeledGraph.IsRightResolving.natCard_preimage_labelMap_le`:
  right-closingness and vertex-cardinality fiber bounds for right-resolving presentations.
* `SymbolicDynamics.FullShift.LabeledGraph.isRightClosing_labelMap_iff_exists_delay`:
  compactness characterization of right-closing label maps on essential finite labeled graphs by
  existence of a uniform finite delay.
* `SymbolicDynamics.FullShift.delayLookaheadGraph_isRightResolving`,
  `SymbolicDynamics.FullShift.delayLookaheadGraph_isEssential`,
  `SymbolicDynamics.FullShift.delayLookaheadGraph_presentedShift`,
  `SymbolicDynamics.FullShift.exists_rightResolving_presentation_of_isRightClosing`:
  single-shot `D`-lookahead recoding into an essential right-resolving presentation and the
  right-resolving presentation theorem for right-closing factor maps from shifts of finite type.

## References

* D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, 1995, §§5.1, 6.1, 8.1, doi:10.1017/9781108899727.
* B. P. Kitchens, *Symbolic Dynamics: One-sided, Two-sided and Countable State Markov Shifts*,
  Springer, 1998, doi:10.1007/978-3-642-58822-8.
* B. Kitchens, *An invariant for continuous factors of Markov shifts*, Proc. Amer. Math. Soc.
  **83** (1981), no. 4, 825–828, doi:10.1090/s0002-9939-1981-0630029-8.
* M. Nasu, *Topological conjugacy for sofic systems*, Ergodic Theory Dynam. Systems **6** (1986),
  no. 2, 265–280, doi:10.1017/s0143385700003448.
* M. Boyle, *Lower entropy factors of sofic systems*, Ergodic Theory Dynam. Systems **3** (1983),
  no. 4, 541–557, doi:10.1017/s0143385700002133.
* Klaus Thomsen, *On the future cover of a sofic shift*, arXiv:2512.01368 (2025) (source
  licensed under CC BY 4.0).

## Tags

symbolic dynamics, subshift, asymptotic pairs, unstable set, right-closing, right-resolving,
labeled graph, lookahead recoding, sofic shift
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped Uniformity

universe u v w

namespace SymbolicDynamics.FullShift

/-! ### 1. Asymptotic pairs, unstable sets, and compatible metric characterization -/

namespace Subshift

section AsymptoticBasic

variable {A : Type*} [TopologicalSpace A] {X : Subshift A ℤ}

/-- Two configurations `x, z ∈ X` are **backward asymptotic** if they agree on `(-∞, N]`. -/
def IsBackwardAsymptotic (x z : X) : Prop := ∃ N : ℤ, ∀ i ≤ N, z.val i = x.val i

/-- Definitional unfolding of `Subshift.IsBackwardAsymptotic`. -/
theorem isBackwardAsymptotic_def (x z : X) :
    X.IsBackwardAsymptotic x z = ∃ N : ℤ, ∀ i ≤ N, z.val i = x.val i := by rfl

/-- Characterization of `Subshift.IsBackwardAsymptotic` as eventual agreement in the past. -/
theorem isBackwardAsymptotic_iff {x z : X} :
    X.IsBackwardAsymptotic x z ↔ ∃ N : ℤ, ∀ i ≤ N, z.val i = x.val i := by rfl

/-- Every configuration is backward asymptotic to itself. -/
@[simp, refl] theorem IsBackwardAsymptotic.refl (x : X) : X.IsBackwardAsymptotic x x :=
  ⟨0, fun _ _ ↦ rfl⟩

/-- Backward asymptoticity is symmetric. -/
@[symm] theorem IsBackwardAsymptotic.symm {x z : X} (h : X.IsBackwardAsymptotic x z) :
    X.IsBackwardAsymptotic z x :=
  let ⟨N, hN⟩ := h
  ⟨N, fun i hi ↦ (hN i hi).symm⟩

/-- Backward asymptoticity is transitive. -/
@[trans] theorem IsBackwardAsymptotic.trans {x y z : X}
    (h₁ : X.IsBackwardAsymptotic x y) (h₂ : X.IsBackwardAsymptotic y z) :
    X.IsBackwardAsymptotic x z :=
  let ⟨N₁, hN₁⟩ := h₁
  let ⟨N₂, hN₂⟩ := h₂
  ⟨min N₁ N₂, fun i hi ↦ (hN₂ i (le_min_iff.mp hi).2).trans (hN₁ i (le_min_iff.mp hi).1)⟩

/-- Backward asymptoticity is symmetric as an equivalence. -/
theorem isBackwardAsymptotic_comm {x z : X} :
    X.IsBackwardAsymptotic x z ↔ X.IsBackwardAsymptotic z x := ⟨.symm, .symm⟩

/-- Backward asymptoticity is an equivalence relation on `X`. -/
theorem equivalence_isBackwardAsymptotic (X : Subshift A ℤ) :
    Equivalence X.IsBackwardAsymptotic := ⟨.refl, .symm, .trans⟩

/-- Backward asymptoticity is invariant under the restricted shift `σ^k`. -/
@[simp, grind =] theorem isBackwardAsymptotic_restrictShift_iff (k : ℤ) {x z : X} :
    X.IsBackwardAsymptotic (X.restrictShift k x) (X.restrictShift k z) ↔
      X.IsBackwardAsymptotic x z :=
  ⟨fun ⟨N, hN⟩ ↦ ⟨N + k, fun i _ ↦ by
      simpa [coe_restrictShift, shift_apply, show k + (i - k) = i by omega] using
        hN (i - k) (by omega)⟩,
    fun ⟨N, hN⟩ ↦ ⟨N - k, fun i _ ↦ by
      simpa [coe_restrictShift, shift_apply] using hN (k + i) (by omega)⟩⟩

/-- Two configurations `x, z ∈ X` are **forward asymptotic** if they agree on `[N, ∞)`. -/
def IsForwardAsymptotic (x z : X) : Prop := ∃ N : ℤ, ∀ i ≥ N, z.val i = x.val i

/-- Definitional unfolding of `Subshift.IsForwardAsymptotic`. -/
theorem isForwardAsymptotic_def (x z : X) :
    X.IsForwardAsymptotic x z = ∃ N : ℤ, ∀ i ≥ N, z.val i = x.val i := by rfl

/-- Characterization of `Subshift.IsForwardAsymptotic` as eventual agreement in the future. -/
theorem isForwardAsymptotic_iff {x z : X} :
    X.IsForwardAsymptotic x z ↔ ∃ N : ℤ, ∀ i ≥ N, z.val i = x.val i := by rfl

/-- Every configuration is forward asymptotic to itself. -/
@[simp, refl] theorem IsForwardAsymptotic.refl (x : X) : X.IsForwardAsymptotic x x :=
  ⟨0, fun _ _ ↦ rfl⟩

/-- Forward asymptoticity is symmetric. -/
@[symm] theorem IsForwardAsymptotic.symm {x z : X} (h : X.IsForwardAsymptotic x z) :
    X.IsForwardAsymptotic z x :=
  let ⟨N, hN⟩ := h
  ⟨N, fun i hi ↦ (hN i hi).symm⟩

/-- Forward asymptoticity is transitive. -/
@[trans] theorem IsForwardAsymptotic.trans {x y z : X}
    (h₁ : X.IsForwardAsymptotic x y) (h₂ : X.IsForwardAsymptotic y z) :
    X.IsForwardAsymptotic x z :=
  let ⟨N₁, hN₁⟩ := h₁
  let ⟨N₂, hN₂⟩ := h₂
  ⟨max N₁ N₂, fun i hi ↦ (hN₂ i ((le_max_right _ _).trans hi)).trans
    (hN₁ i ((le_max_left _ _).trans hi))⟩

/-- Forward asymptoticity is symmetric as an equivalence. -/
theorem isForwardAsymptotic_comm {x z : X} :
    X.IsForwardAsymptotic x z ↔ X.IsForwardAsymptotic z x := ⟨.symm, .symm⟩

/-- Forward asymptoticity is an equivalence relation on `X`. -/
theorem equivalence_isForwardAsymptotic (X : Subshift A ℤ) :
    Equivalence X.IsForwardAsymptotic := ⟨.refl, .symm, .trans⟩

/-- Forward asymptoticity is invariant under the restricted shift `σ^k`. -/
@[simp, grind =] theorem isForwardAsymptotic_restrictShift_iff (k : ℤ) {x z : X} :
    X.IsForwardAsymptotic (X.restrictShift k x) (X.restrictShift k z) ↔
      X.IsForwardAsymptotic x z :=
  ⟨fun ⟨N, hN⟩ ↦ ⟨N + k, fun i _ ↦ by
      simpa [coe_restrictShift, shift_apply, show k + (i - k) = i by omega] using
        hN (i - k) (by omega)⟩,
    fun ⟨N, hN⟩ ↦ ⟨N - k, fun i _ ↦ by
      simpa [coe_restrictShift, shift_apply] using hN (k + i) (by omega)⟩⟩

/-- Configuration `x : X` is **backward asymptotic to `S ⊆ X`** if backward asymptotic to some
`s ∈ S`. -/
def IsBackwardAsymptoticToSet (x : X) (S : Set X) : Prop := ∃ s ∈ S, X.IsBackwardAsymptotic x s

/-- Definitional unfolding of `Subshift.IsBackwardAsymptoticToSet`. -/
theorem isBackwardAsymptoticToSet_def (x : X) (S : Set X) :
    X.IsBackwardAsymptoticToSet x S = ∃ s ∈ S, X.IsBackwardAsymptotic x s := by rfl

/-- Characterization of `Subshift.IsBackwardAsymptoticToSet`. -/
theorem isBackwardAsymptoticToSet_iff {x : X} {S : Set X} :
    X.IsBackwardAsymptoticToSet x S ↔ ∃ s ∈ S, X.IsBackwardAsymptotic x s := by rfl

/-- The **unstable set** `W^u(x)` of `x ∈ X`, consisting of all `z ∈ X` backward asymptotic to
`x`. -/
def unstableSet (X : Subshift A ℤ) (x : X) : Set X := {z : X | X.IsBackwardAsymptotic x z}

/-- Definitional unfolding of `Subshift.unstableSet`. -/
theorem unstableSet_def (X : Subshift A ℤ) (x : X) :
    X.unstableSet x = {z : X | X.IsBackwardAsymptotic x z} := by rfl

/-- Membership in the unstable set `W^u(x)` is equivalent to backward asymptoticity to `x`. -/
@[simp, grind =] theorem mem_unstableSet_iff {x z : X} :
    z ∈ X.unstableSet x ↔ X.IsBackwardAsymptotic x z := by rfl

/-- Every configuration belongs to its own unstable set `W^u(x)`. -/
theorem self_mem_unstableSet (X : Subshift A ℤ) (x : X) : x ∈ X.unstableSet x := .refl x

/-- Any two configurations in the same unstable equivalence class share the same unstable set. -/
theorem unstableSet_eq_of_mem {x z : X} (hz : z ∈ X.unstableSet x) :
    X.unstableSet z = X.unstableSet x := Set.ext fun _ ↦ ⟨hz.trans, hz.symm.trans⟩

/-- The restricted shift `σ^k` maps `W^u(x)` into `W^u(σ^k x)`. -/
theorem mapsTo_restrictShift_unstableSet (X : Subshift A ℤ) (k : ℤ) (x : X) :
    MapsTo (X.restrictShift k) (X.unstableSet x) (X.unstableSet (X.restrictShift k x)) :=
  fun _ hz ↦ (isBackwardAsymptotic_restrictShift_iff k).mpr hz

end AsymptoticBasic

section AsymptoticMorphism

variable {A B : Type*} [TopologicalSpace A] [CompactSpace A]
  [TopologicalSpace B] [DiscreteTopology B] {X : Subshift A ℤ} {Y : Subshift B ℤ} {π : X → Y}

private theorem IsMorphism.exists_radius_eq (hπ : X.IsMorphism Y π) :
    ∃ R : ℕ, ∀ (x z : X) (j : ℤ),
      (∀ i : ℤ, -(R : ℤ) ≤ i - j → i - j ≤ (R : ℤ) → z.val i = x.val i) →
          (π z).val j = (π x).val j := by
  obtain ⟨hc, heq⟩ := isMorphism_iff_continuous_and_isShiftEquivariant.mp hπ
  obtain ⟨U, f₀, hf₀⟩ :=
    exists_restrictedSlidingBlockCode_of_continuous_of_isShiftEquivariant hc heq
  refine ⟨U.sup Int.natAbs, fun x z j hj ↦ ?_⟩
  have hπz : (π z).val j = X.restrictedSlidingBlockCode U f₀ z j := congrFun (congrFun hf₀ z) j
  have hπx : (π x).val j = X.restrictedSlidingBlockCode U f₀ x j := congrFun (congrFun hf₀ x) j
  rw [hπz, hπx, restrictedSlidingBlockCode_apply, restrictedSlidingBlockCode_apply]
  congr 1
  refine Subtype.ext (funext fun u ↦ hj (j + u.val) ?_ ?_) <;>
    (have := Finset.le_sup (f := Int.natAbs) u.property; omega)

/-- Every subshift morphism from a compact-alphabet subshift into a discrete-alphabet subshift
preserves backward-asymptotic pairs. -/
theorem IsMorphism.isBackwardAsymptotic (hπ : X.IsMorphism Y π) {x z : X}
    (hxz : X.IsBackwardAsymptotic x z) : Y.IsBackwardAsymptotic (π x) (π z) :=
  let ⟨R, hR⟩ := hπ.exists_radius_eq
  let ⟨N, hN⟩ := hxz
  ⟨N - (R : ℤ), fun j _ ↦ hR x z j fun i _ _ ↦ hN i (by omega)⟩

/-- Every subshift morphism from a compact-alphabet subshift into a discrete-alphabet subshift
preserves forward-asymptotic pairs. -/
theorem IsMorphism.isForwardAsymptotic (hπ : X.IsMorphism Y π) {x z : X}
    (hxz : X.IsForwardAsymptotic x z) : Y.IsForwardAsymptotic (π x) (π z) :=
  let ⟨R, hR⟩ := hπ.exists_radius_eq
  let ⟨N, hN⟩ := hxz
  ⟨N + (R : ℤ), fun j _ ↦ hR x z j fun i _ _ ↦ hN i (by omega)⟩

/-- Every subshift morphism preserves backward asymptoticity to a subset along `MapsTo π S T`. -/
theorem IsMorphism.isBackwardAsymptoticToSet (hπ : X.IsMorphism Y π) {S : Set X} {T : Set Y}
    (hST : MapsTo π S T) {x : X} (hx : X.IsBackwardAsymptoticToSet x S) :
    Y.IsBackwardAsymptoticToSet (π x) T :=
  let ⟨s, hs, hxs⟩ := hx
  ⟨π s, hST hs, hπ.isBackwardAsymptotic hxs⟩

/-- Every subshift morphism maps `W^u(x)` into `W^u(π x)`. -/
theorem IsMorphism.mapsTo_unstableSet (hπ : X.IsMorphism Y π) (x : X) :
    MapsTo π (X.unstableSet x) (Y.unstableSet (π x)) := fun _ hz ↦ hπ.isBackwardAsymptotic hz

end AsymptoticMorphism

end Subshift

section AsymptoticConjugacy

variable {A B : Type*} [TopologicalSpace A] [DiscreteTopology A] [CompactSpace A]
  [TopologicalSpace B] [DiscreteTopology B] [CompactSpace B] {X : Subshift A ℤ} {Y : Subshift B ℤ}

/-- A topological conjugacy between compact discrete-alphabet subshifts preserves backward
asymptoticity in both directions. -/
@[simp, grind =] theorem SubshiftEquiv.isBackwardAsymptotic_iff (e : SubshiftEquiv X Y)
    {x z : X} : Y.IsBackwardAsymptotic (e x) (e z) ↔ X.IsBackwardAsymptotic x z :=
  ⟨fun h ↦ by simpa using e.symm.isMorphism.isBackwardAsymptotic h,
    e.isMorphism.isBackwardAsymptotic⟩

/-- A topological conjugacy between compact discrete-alphabet subshifts preserves forward
asymptoticity in both directions. -/
@[simp, grind =] theorem SubshiftEquiv.isForwardAsymptotic_iff (e : SubshiftEquiv X Y) {x z : X} :
    Y.IsForwardAsymptotic (e x) (e z) ↔ X.IsForwardAsymptotic x z :=
  ⟨fun h ↦ by simpa using e.symm.isMorphism.isForwardAsymptotic h,
    e.isMorphism.isForwardAsymptotic⟩

/-- A topological conjugacy preserves backward asymptoticity to a subset and its image. -/
@[simp, grind =] theorem SubshiftEquiv.isBackwardAsymptoticToSet_image_iff (e : SubshiftEquiv X Y)
    {x : X} {S : Set X} :
    Y.IsBackwardAsymptoticToSet (e x) (e '' S) ↔ X.IsBackwardAsymptoticToSet x S :=
  ⟨fun ⟨_, ⟨s, hs, rfl⟩, h⟩ ↦ ⟨s, hs, e.isBackwardAsymptotic_iff.mp h⟩,
    fun ⟨s, hs, h⟩ ↦ ⟨e s, mem_image_of_mem e hs, e.isBackwardAsymptotic_iff.mpr h⟩⟩

/-- The image of the unstable set `W^u(x)` under a topological conjugacy `e` is `W^u(e x)`. -/
@[simp, grind =] theorem SubshiftEquiv.image_unstableSet (e : SubshiftEquiv X Y) (x : X) :
    e '' X.unstableSet x = Y.unstableSet (e x) :=
  Set.ext fun y ↦ ⟨fun ⟨_, hz, hy⟩ ↦ hy ▸ e.isMorphism.isBackwardAsymptotic hz, fun hy ↦
    ⟨e.symm y, by simpa using e.symm.isMorphism.isBackwardAsymptotic hy, e.apply_symm_apply y⟩⟩

end AsymptoticConjugacy

namespace Subshift

section CompatibleMetric

private abbrev piBotUniform (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    UniformSpace (ℤ → A) := @Pi.uniformSpace ℤ (fun _ ↦ A) fun _ ↦
      (⊥ : UniformSpace A).replaceTopology DiscreteTopology.eq_bot

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

/-- Every two-sided subshift over a discrete alphabet admits a metric inducing its subspace
topology. -/
theorem exists_compatible_metricSpace (X : Subshift A ℤ) : ∃ ms : MetricSpace X,
    ms.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X) := by
  let uA : UniformSpace A := (⊥ : UniformSpace A).replaceTopology DiscreteTopology.eq_bot
  have huA : (@uniformity A uA).IsCountablyGenerated := by
    change (@uniformity A ⊥).IsCountablyGenerated
    rw [bot_uniformity]
    exact Filter.isCountablyGenerated_principal _
  have huPi : 𝓤[piBotUniform A].IsCountablyGenerated := by
    rw [@Pi.uniformity ℤ (fun _ ↦ A) (fun _ ↦ uA)]
    exact @Filter.iInf.isCountablyGenerated _ _ _ _ fun _ ↦ Filter.comap.isCountablyGenerated _ _
  let uX : UniformSpace X := (piBotUniform A).comap Subtype.val
  have huX : (@uniformity X uX).IsCountablyGenerated :=
    Filter.comap.isCountablyGenerated (@uniformity (ℤ → A) (piBotUniform A))
      (Prod.map Subtype.val Subtype.val)
  have hT0 : @T0Space X uX.toTopologicalSpace := inferInstanceAs (T0Space X)
  exact ⟨@UniformSpace.metricSpace X uX huX hT0, rfl⟩

section MetricAsymptotic

variable [Finite A] (X : Subshift A ℤ) (ms : MetricSpace X)
  (hms : ms.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X))
include hms

private theorem tendsto_dist_iff_forall_eventually_eq {α : Type*} (l : Filter α) (f g : α → X) :
    Tendsto (fun t ↦ @dist X ms.toDist (f t) (g t)) l (𝓝 0) ↔
      ∀ k : ℤ, ∀ᶠ t in l, (f t).val k = (g t).val k := by
  have hums : ms.toUniformSpace = (piBotUniform A).comap Subtype.val :=
    unique_uniformity_of_compact hms rfl
  have h1 : Tendsto (fun t ↦ @dist X ms.toDist (f t) (g t)) l (𝓝 0) ↔
      Tendsto (fun t ↦ (f t, g t)) l 𝓤[ms.toUniformSpace] := by
    let : MetricSpace X := ms
    rw [Metric.tendsto_nhds,
      (@Metric.uniformity_basis_dist X ms.toPseudoMetricSpace).tendsto_right_iff]
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (@dist_nonneg X ms.toPseudoMetricSpace _ _)]
    rfl
  rw [h1, hums]
  change Tendsto (fun t ↦ (f t, g t)) l
    (Filter.comap (Prod.map Subtype.val Subtype.val) 𝓤[piBotUniform A]) ↔ _
  rw [tendsto_comap_iff, @Pi.uniformity ℤ (fun _ ↦ A), tendsto_iInf]
  refine forall_congr' fun k ↦ ?_
  rw [tendsto_comap_iff]
  change Tendsto (fun t ↦ ((f t).val k, (g t).val k)) l 𝓤[(⊥ : UniformSpace A)] ↔ _
  rw [bot_uniformity, tendsto_principal]
  rfl

/-- Under any compatible metric on a finite-alphabet subshift, `x` and `z` are backward asymptotic
if and only if `dist (σ^i z) (σ^i x) → 0` as `i → -∞`. -/
theorem isBackwardAsymptotic_iff_tendsto_dist (x z : X) : X.IsBackwardAsymptotic x z ↔
    Tendsto (fun i : ℤ ↦ @dist X ms.toDist (X.restrictShift i z) (X.restrictShift i x))
      atBot (𝓝 0) := by
  rw [tendsto_dist_iff_forall_eventually_eq X ms hms]
  simp only [coe_restrictShift, shift_apply, eventually_atBot]
  exact ⟨fun ⟨N, hN⟩ k ↦ ⟨N - k, fun i _ ↦ hN (i + k) (by omega)⟩,
    fun h ↦ let ⟨N, hN⟩ := h 0; ⟨N, fun i hi ↦ by simpa using hN i hi⟩⟩

/-- Sequential (`ℕ`-indexed) compatible-metric characterization of backward asymptoticity. -/
theorem isBackwardAsymptotic_iff_tendsto_dist_nat (x z : X) : X.IsBackwardAsymptotic x z ↔
    Tendsto (fun n : ℕ ↦ @dist X ms.toDist
      (X.restrictShift (-(n : ℤ)) z) (X.restrictShift (-(n : ℤ)) x)) atTop (𝓝 0) := by
  rw [tendsto_dist_iff_forall_eventually_eq X ms hms]
  simp only [coe_restrictShift, shift_apply, eventually_atTop]
  refine ⟨fun ⟨N, hN⟩ k ↦ ⟨(k - N).toNat, fun n _ ↦ hN (-(n : ℤ) + k) (by omega)⟩, fun h ↦ ?_⟩
  obtain ⟨M, hM⟩ := h 0
  refine ⟨-(M : ℤ), fun i _ ↦ ?_⟩
  have h1 := hM (-i).toNat (by omega)
  rwa [add_zero, Int.toNat_of_nonneg (by omega), neg_neg] at h1

/-- Compatible-metric characterization of membership in the unstable set `W^u(x)`. -/
theorem mem_unstableSet_iff_tendsto_dist (x z : X) : z ∈ X.unstableSet x ↔
    Tendsto (fun i : ℤ ↦ @dist X ms.toDist (X.restrictShift i z) (X.restrictShift i x))
      atBot (𝓝 0) := X.isBackwardAsymptotic_iff_tendsto_dist ms hms x z

/-- Under any compatible metric on a finite-alphabet subshift, `x` and `z` are forward asymptotic
if and only if `dist (σ^i z) (σ^i x) → 0` as `i → +∞`. -/
theorem isForwardAsymptotic_iff_tendsto_dist (x z : X) : X.IsForwardAsymptotic x z ↔
    Tendsto (fun i : ℤ ↦ @dist X ms.toDist (X.restrictShift i z) (X.restrictShift i x))
      atTop (𝓝 0) := by
  rw [tendsto_dist_iff_forall_eventually_eq X ms hms]
  simp only [coe_restrictShift, shift_apply, eventually_atTop]
  exact ⟨fun ⟨N, hN⟩ k ↦ ⟨N - k, fun i _ ↦ hN (i + k) (by omega)⟩,
    fun h ↦ let ⟨N, hN⟩ := h 0; ⟨N, fun i hi ↦ by simpa using hN i hi⟩⟩

/-- Sequential (`ℕ`-indexed) compatible-metric characterization of forward asymptoticity. -/
theorem isForwardAsymptotic_iff_tendsto_dist_nat (x z : X) : X.IsForwardAsymptotic x z ↔
    Tendsto (fun n : ℕ ↦ @dist X ms.toDist
      (X.restrictShift (n : ℤ) z) (X.restrictShift (n : ℤ) x)) atTop (𝓝 0) := by
  rw [tendsto_dist_iff_forall_eventually_eq X ms hms]
  simp only [coe_restrictShift, shift_apply, eventually_atTop]
  refine ⟨fun ⟨N, hN⟩ k ↦ ⟨(N - k).toNat, fun n _ ↦ hN ((n : ℤ) + k) (by omega)⟩, fun h ↦ ?_⟩
  obtain ⟨M, hM⟩ := h 0
  refine ⟨(M : ℤ), fun i _ ↦ ?_⟩
  have h1 := hM i.toNat (by omega)
  rwa [add_zero, Int.toNat_of_nonneg (by omega)] at h1

end MetricAsymptotic

end CompatibleMetric

end Subshift

/-! ### 2. Right-closing morphisms, finite-delay closing, and right-resolving fiber bounds -/

namespace Subshift

section RightClosingDefs

variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- A map `π : X → Y` between two-sided subshifts is **right-closing** if it never identifies two
distinct backward-asymptotic configurations (Lind and Marcus, Definition 8.1.8). -/
def IsRightClosing (X : Subshift A ℤ) (Y : Subshift B ℤ) (π : X → Y) : Prop :=
  ∀ x₁ x₂ : X, X.IsBackwardAsymptotic x₁ x₂ → π x₁ = π x₂ → x₁ = x₂

/-- Definitional unfolding of `Subshift.IsRightClosing`. -/
theorem isRightClosing_def (X : Subshift A ℤ) (Y : Subshift B ℤ) (π : X → Y) :
    X.IsRightClosing Y π = ∀ x₁ x₂ : X, X.IsBackwardAsymptotic x₁ x₂ → π x₁ = π x₂ → x₁ = x₂ := by
  rfl

/-- Characterization of `Subshift.IsRightClosing` via backward-asymptotic pairs. -/
theorem isRightClosing_iff {X : Subshift A ℤ} {Y : Subshift B ℤ} {π : X → Y} :
    X.IsRightClosing Y π ↔ ∀ x₁ x₂ : X, X.IsBackwardAsymptotic x₁ x₂ → π x₁ = π x₂ → x₁ = x₂ := by
  rfl

/-- A map `π : X → Y` is right-closing if and only if it is injective on every unstable set
`W^u(x)`. -/
theorem isRightClosing_iff_injOn_unstableSet {X : Subshift A ℤ} {Y : Subshift B ℤ} {π : X → Y} :
    X.IsRightClosing Y π ↔ ∀ x : X, InjOn π (X.unstableSet x) :=
  ⟨fun h _ _ hx₁ _ hx₂ hπ ↦ h _ _ (hx₁.symm.trans hx₂) hπ,
    fun h x₁ _ hxz hπ ↦ h x₁ (X.self_mem_unstableSet x₁) hxz hπ⟩

/-- Every injective map between two-sided subshifts is right-closing. -/
theorem IsRightClosing.of_injective {X : Subshift A ℤ} {Y : Subshift B ℤ} {π : X → Y}
    (hinj : Injective π) : X.IsRightClosing Y π := fun _ _ _ hπ ↦ hinj hπ

/-- The identity map on a two-sided subshift is right-closing. -/
theorem isRightClosing_id (X : Subshift A ℤ) : X.IsRightClosing X id := .of_injective injective_id

/-- If `π₂ ∘ π₁` is right-closing, then `π₁` is right-closing. -/
theorem IsRightClosing.of_comp {X : Subshift A ℤ} {Y : Subshift B ℤ} {Z : Subshift C ℤ}
    {π₁ : X → Y} {π₂ : Y → Z} (h : X.IsRightClosing Z (π₂ ∘ π₁)) : X.IsRightClosing Y π₁ :=
  fun x₁ x₂ hxz hπ ↦ h x₁ x₂ hxz (congrArg π₂ hπ)

/-- The composition of a right-closing subshift morphism (from a compact-alphabet subshift into a
discrete-alphabet subshift) with a right-closing map is right-closing. -/
theorem IsRightClosing.comp [CompactSpace A] [DiscreteTopology B]
    {X : Subshift A ℤ} {Y : Subshift B ℤ} {Z : Subshift C ℤ} {π₁ : X → Y} {π₂ : Y → Z}
    (h₂ : Y.IsRightClosing Z π₂) (h₁ : X.IsRightClosing Y π₁) (h₁m : X.IsMorphism Y π₁) :
    X.IsRightClosing Z (π₂ ∘ π₁) :=
  fun x₁ x₂ hxz hπ ↦ h₁ x₁ x₂ hxz (h₂ (π₁ x₁) (π₁ x₂) (h₁m.isBackwardAsymptotic hxz) hπ)

end RightClosingDefs

end Subshift

section RightClosingConjugacy

/-- Every topological conjugacy between two-sided subshifts is right-closing. -/
theorem SubshiftEquiv.isRightClosing {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X : Subshift A ℤ} {Y : Subshift B ℤ} (e : SubshiftEquiv X Y) : X.IsRightClosing Y e :=
  .of_injective e.toHomeomorph.injective

/-- Post-composition with a topological conjugacy preserves right-closingness. -/
@[simp, grind =] theorem Subshift.subshiftEquiv_comp_isRightClosing_iff {A B B' : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace B'] {X : Subshift A ℤ}
    {Y : Subshift B ℤ} {Y' : Subshift B' ℤ} (e : SubshiftEquiv Y Y') {π : X → Y} :
    X.IsRightClosing Y' (e ∘ π) ↔ X.IsRightClosing Y π :=
  ⟨fun h x₁ x₂ hxz hπ ↦ h x₁ x₂ hxz (congrArg e hπ),
    fun h x₁ x₂ hxz hπ ↦ h x₁ x₂ hxz (e.toHomeomorph.injective hπ)⟩

/-- Pre-composition with a topological conjugacy over compact discrete alphabets preserves
right-closingness. -/
@[simp, grind =] theorem Subshift.isRightClosing_comp_subshiftEquiv_iff {A' A B : Type*}
    [TopologicalSpace A'] [DiscreteTopology A'] [CompactSpace A'] [TopologicalSpace A]
    [DiscreteTopology A] [CompactSpace A] [TopologicalSpace B] {X' : Subshift A' ℤ}
    {X : Subshift A ℤ} {Y : Subshift B ℤ} (e : SubshiftEquiv X' X) {π : X → Y} :
    X'.IsRightClosing Y (π ∘ e) ↔ X.IsRightClosing Y π :=
  ⟨fun h x₁ x₂ hxz hπ ↦ e.symm.toHomeomorph.injective <|
      h (e.symm x₁) (e.symm x₂) (e.symm.isBackwardAsymptotic_iff.mpr hxz)
        (by simpa [Function.comp_apply, e.apply_symm_apply] using hπ),
    fun h x₁ x₂ hxz hπ ↦ e.toHomeomorph.injective <|
      h (e x₁) (e x₂) (e.isBackwardAsymptotic_iff.mpr hxz) hπ⟩

end RightClosingConjugacy

namespace LabeledGraph

section RightClosingAndFibers

variable {V : Type u} {E : Type v} {A : Type w}

/-- A labeled graph `G` is **right-closing with delay `D`** if walks of length `D + 1` with equal
initial vertex and label word share their initial edge (Lind and Marcus, Definition 5.1.4). -/
def IsRightClosingWithDelay (G : LabeledGraph V E A) (D : ℕ) : Prop :=
  ∀ (w₁ w₂ : G.Walk (D + 1)), w₁.src (Nat.succ_pos D) = w₂.src (Nat.succ_pos D) →
    w₁.label = w₂.label → w₁.edges ⟨0, Nat.succ_pos D⟩ = w₂.edges ⟨0, Nat.succ_pos D⟩

/-- Definitional unfolding of `LabeledGraph.IsRightClosingWithDelay`. -/
theorem isRightClosingWithDelay_def (G : LabeledGraph V E A) (D : ℕ) :
    G.IsRightClosingWithDelay D = ∀ (w₁ w₂ : G.Walk (D + 1)),
      w₁.src (Nat.succ_pos D) = w₂.src (Nat.succ_pos D) → w₁.label = w₂.label →
      w₁.edges ⟨0, Nat.succ_pos D⟩ = w₂.edges ⟨0, Nat.succ_pos D⟩ := by rfl

/-- Characterization of `LabeledGraph.IsRightClosingWithDelay`. -/
theorem isRightClosingWithDelay_iff {G : LabeledGraph V E A} {D : ℕ} :
    G.IsRightClosingWithDelay D ↔ ∀ (w₁ w₂ : G.Walk (D + 1)),
      w₁.src (Nat.succ_pos D) = w₂.src (Nat.succ_pos D) → w₁.label = w₂.label →
      w₁.edges ⟨0, Nat.succ_pos D⟩ = w₂.edges ⟨0, Nat.succ_pos D⟩ := by rfl

/-- Right-closing with delay `0` is equivalent to being right-resolving. -/
@[simp, grind =] theorem isRightClosingWithDelay_zero_iff {G : LabeledGraph V E A} :
    G.IsRightClosingWithDelay 0 ↔ G.IsRightResolving := by
  rw [isRightClosingWithDelay_iff, isRightResolving_iff]
  refine ⟨fun h e₁ e₂ hs hl ↦ by
      simpa using h (Walk.single G e₁) (Walk.single G e₂) (by simpa using hs) (by simp [hl]),
    fun h w₁ w₂ hs hl ↦ h _ _ (by simpa using hs)
      (by simpa using (by simp [hl] : w₁.label[0]'(by simp) = w₂.label[0]'(by simp)))⟩

/-- Delay right-closingness is monotone in the delay parameter `D`. -/
theorem IsRightClosingWithDelay.mono {G : LabeledGraph V E A} {D₁ D₂ : ℕ}
    (h : G.IsRightClosingWithDelay D₁) (hle : D₁ ≤ D₂) : G.IsRightClosingWithDelay D₂ := by
  intro w₁ w₂ hs hl
  have ht := h (w₁.take (D₁ + 1) (by omega)) (w₂.take (D₁ + 1) (by omega))
    (by simpa [Walk.take_def] using hs) (by simp [hl])
  simpa [Walk.take_def] using ht

/-- Every `1`-block label code out of the edge shift of a delay-`D` right-closing graph is
right-closing. -/
theorem IsRightClosingWithDelay.isRightClosing_of_oneBlockCode [TopologicalSpace E]
    [DiscreteTopology E] [TopologicalSpace A] {G : LabeledGraph V E A} {D : ℕ}
    (hD : G.IsRightClosingWithDelay D) {Y : Subshift A ℤ} {f : G.edgeShift → Y}
    (hf : ∀ x : G.edgeShift, (f x).val = oneBlockCode G.label x.val) :
    G.edgeShift.IsRightClosing Y f := by
  intro x₁ x₂ ⟨N, hN⟩ hf_eq
  have hlbl : ∀ i : ℤ, G.label (x₁.val i) = G.label (x₂.val i) := fun i ↦ by
    simpa [oneBlockCode_apply] using (congrFun (hf x₁) i).symm.trans
      ((congrFun (congrArg Subtype.val hf_eq) i).trans (congrFun (hf x₂) i))
  have hfwd : ∀ n : ℕ, x₁.val (N + (n : ℤ)) = x₂.val (N + (n : ℤ)) := fun n ↦ by
    induction n with
    | zero => simpa using (hN N le_rfl).symm
    | succ m ih =>
      let k : ℤ := N + ((m + 1 : ℕ) : ℤ)
      let w₁ := Walk.ofEdgeShift x₁.property k (D + 1)
      let w₂ := Walk.ofEdgeShift x₂.property k (D + 1)
      have h1 := mem_edgeShift_iff.mp x₁.property (N + (m : ℤ))
      have h2 := mem_edgeShift_iff.mp x₂.property (N + (m : ℤ))
      have hs : w₁.src (Nat.succ_pos D) = w₂.src (Nat.succ_pos D) := by
        simpa [w₁, w₂, k, Int.add_assoc] using h1.symm.trans ((congrArg G.tgt ih).trans h2)
      simpa [w₁, w₂, k] using hD w₁ w₂ hs
        (List.ext_getElem (by simp) fun _ _ _ ↦ by simp [w₁, w₂, hlbl])
  ext i
  rcases le_or_gt i N with hi | _
  · exact (hN i hi).symm
  · exact (show i = N + (((i - N).toNat : ℕ) : ℤ) by omega) ▸ hfwd (i - N).toNat

/-- The presentation label map `G.labelMap` of a delay-`D` right-closing graph is right-closing. -/
theorem IsRightClosingWithDelay.isRightClosing_labelMap [TopologicalSpace E] [DiscreteTopology E]
    [Finite E] [TopologicalSpace A] [T2Space A] {G : LabeledGraph V E A} {D : ℕ}
    (hD : G.IsRightClosingWithDelay D) : G.edgeShift.IsRightClosing G.presentedShift G.labelMap :=
  hD.isRightClosing_of_oneBlockCode G.coe_labelMap

/-- Every `1`-block label code out of the edge shift of a right-resolving graph is
right-closing. -/
theorem IsRightResolving.isRightClosing_of_oneBlockCode [TopologicalSpace E] [DiscreteTopology E]
    [TopologicalSpace A] {G : LabeledGraph V E A} (hG : G.IsRightResolving) {Y : Subshift A ℤ}
    {f : G.edgeShift → Y} (hf : ∀ x : G.edgeShift, (f x).val = oneBlockCode G.label x.val) :
    G.edgeShift.IsRightClosing Y f :=
  (isRightClosingWithDelay_zero_iff.mpr hG).isRightClosing_of_oneBlockCode hf

/-- The presentation label map `G.labelMap` of a right-resolving graph is right-closing. -/
theorem IsRightResolving.isRightClosing_labelMap [TopologicalSpace E] [DiscreteTopology E]
    [Finite E] [TopologicalSpace A] [T2Space A] {G : LabeledGraph V E A}
    (hG : G.IsRightResolving) : G.edgeShift.IsRightClosing G.presentedShift G.labelMap :=
  hG.isRightClosing_of_oneBlockCode G.coe_labelMap

private theorem card_finset_le_natCard_of_oneBlockCode [Finite V] [TopologicalSpace E]
    [DiscreteTopology E] {G : LabeledGraph V E A} (hG : G.IsRightResolving) (y : ℤ → A)
    (S : Finset G.edgeShift) (hS : ∀ x ∈ S, oneBlockCode G.label x.val = y) :
    S.card ≤ Nat.card V := by
  classical
  -- Step 1: Choose a separating coordinate for every distinct pair in `S` and bound their radii.
  have hne : ∀ p : S.offDiag, ∃ k : ℤ, p.val.1.val k ≠ p.val.2.val k := fun p ↦ by
    by_contra! h
    exact (Finset.mem_offDiag.mp p.property).2.2 (Subtype.ext (funext h))
  choose k hk using hne
  let R : ℕ := S.offDiag.attach.sup fun p ↦ (k p).natAbs
  -- Step 2: Inject `S` into `V` via the source vertex at coordinate `-R`.
  let φ : S → V := fun x ↦ G.src (x.val.val (-(R : ℤ)))
  have hφ : Injective φ := fun x₁ x₂ hsrc ↦ by
    by_contra hx_ne
    let p : S.offDiag := ⟨(x₁.val, x₂.val),
      Finset.mem_offDiag.mpr ⟨x₁.property, x₂.property, Subtype.coe_ne_coe.mpr hx_ne⟩⟩
    have hkR : (k p).natAbs ≤ R :=
      Finset.le_sup (f := fun q : S.offDiag ↦ (k q).natAbs) (Finset.mem_attach _ p)
    let n : ℕ := (k p + (R : ℤ)).toNat
    have hw := hG.walk_eq_of_src_eq_of_label_eq
      (w₁ := Walk.ofEdgeShift x₁.val.property (-(R : ℤ)) (n + 1))
      (w₂ := Walk.ofEdgeShift x₂.val.property (-(R : ℤ)) (n + 1)) (fun _ ↦ by simpa using hsrc)
      (List.ext_getElem (by simp) fun j _ _ ↦ by
        simpa [oneBlockCode_apply] using (congrFun (hS x₁.val x₁.property) (-(R : ℤ) +
            (j : ℤ))).trans
          (congrFun (hS x₂.val x₂.property) (-(R : ℤ) + (j : ℤ))).symm)
    have hed : x₁.val.val (-(R : ℤ) + (n : ℤ)) = x₂.val.val (-(R : ℤ) + (n : ℤ)) := by
      simpa using congrArg (fun w : G.Walk (n + 1) ↦ w.edges ⟨n, Nat.lt_succ_self n⟩) hw
    exact hk p ((show k p = -(R : ℤ) + (n : ℤ) by omega) ▸ hed)
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective φ hφ

/-- Every fiber of the presentation label map of a finite right-resolving graph is finite. -/
theorem IsRightResolving.finite_preimage_labelMap [Finite V] [Finite E] [TopologicalSpace E]
    [DiscreteTopology E] [TopologicalSpace A] [T2Space A] {G : LabeledGraph V E A}
    (hG : G.IsRightResolving) (y : G.presentedShift) : (G.labelMap ⁻¹' {y}).Finite := by
  by_contra hinf
  obtain ⟨S, hSub, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Nat.card V + 1)
  have hle := card_finset_le_natCard_of_oneBlockCode hG y.val S fun x hx ↦
    (G.coe_labelMap x).symm.trans (congrArg Subtype.val (mem_singleton_iff.mp (hSub hx)))
  omega

/-- Every fiber of the presentation label map of a finite right-resolving graph has cardinality at
most `Nat.card V` (Lind and Marcus, Proposition 8.1.9). -/
theorem IsRightResolving.natCard_preimage_labelMap_le [Finite V] [Finite E] [TopologicalSpace E]
    [DiscreteTopology E] [TopologicalSpace A] [T2Space A] {G : LabeledGraph V E A}
    (hG : G.IsRightResolving) (y : G.presentedShift) :
    Nat.card (G.labelMap ⁻¹' {y}) ≤ Nat.card V := by
  let hfin := hG.finite_preimage_labelMap y
  have hcard : Nat.card (G.labelMap ⁻¹' {y}) = hfin.toFinset.card := by
    let := hfin.fintype
    simp [Nat.card_eq_fintype_card]
  exact hcard ▸ card_finset_le_natCard_of_oneBlockCode hG y.val hfin.toFinset fun x hx ↦
    (G.coe_labelMap x).symm.trans
      (congrArg Subtype.val (mem_singleton_iff.mp (hfin.mem_toFinset.mp hx)))

private theorem mem_of_clusterPt_of_isClosed {α : Type*} [TopologicalSpace α] {p : α}
    {F : Filter α} (hp : ClusterPt p F) {S : Set α} (hS : IsClosed S) (hFS : S ∈ F) : p ∈ S := by
  by_contra hpS
  exact hp.neBot.ne' (Filter.empty_mem_iff_bot.mp
    (by simpa using Filter.inter_mem_inf (hS.isOpen_compl.mem_nhds hpS) hFS))

private def extendWalkToRay {G : LabeledGraph V E A} {n : ℕ} (w : G.Walk n) (γ : ℕ → E) : ℕ → E :=
  fun k ↦ if hk : k < n then w.edges ⟨k, hk⟩ else γ (k - n)

private theorem exists_glue_walk {G : LabeledGraph V E A} [TopologicalSpace E]
    [DiscreteTopology E] (hsink : G.HasNoSinks) {z : ℤ → E} (hz : z ∈ G.edgeShift) {D : ℕ}
    (w : G.Walk (D + 1)) (hjoin : G.tgt (z (-1)) = w.src (Nat.succ_pos D)) :
    ∃ x : G.edgeShift, (∀ i ≤ (-1 : ℤ), x.val i = z i) ∧
      ∀ (k : ℕ) (hk : k < D + 1), x.val (k : ℤ) = w.edges ⟨k, hk⟩ := by
  obtain ⟨γ, hγ, hγ0⟩ := hsink.exists_mem_oneSidedShift_src_eq (w.tgt (Nat.succ_pos D))
  let η := extendWalkToRay w γ
  have hη : η ∈ G.oneSidedShift := by
    rw [mem_oneSidedShift_iff]
    intro k
    dsimp only [η, extendWalkToRay]
    by_cases hk1 : k + 1 < D + 1
    · simp only [show k < D + 1 by omega, hk1, ↓reduceDIte]
      exact w.adj k hk1
    · by_cases hk0 : k < D + 1
      · obtain rfl : D = k := by omega
        simpa [hk0, Walk.tgt_apply] using hγ0.symm
      · simp only [hk0, hk1, ↓reduceDIte]
        simpa [show k + 1 - (D + 1) = k - (D + 1) + 1 by omega] using
          mem_oneSidedShift_iff.mp hγ (k - (D + 1))
  exact ⟨⟨glueRightRay z (-1) η, glueRightRay_mem_edgeShift hz hη
      (by simpa [η, extendWalkToRay] using hjoin)⟩,
    fun i hi ↦ glueRightRay_of_le _ _ hi, fun k hk ↦ by simp [η, extendWalkToRay, hk]⟩

/-- On an essential finite labeled graph over a Hausdorff alphabet, the presentation label map is
right-closing if and only if `G` is right-closing with some uniform finite delay `D` (Lind and
Marcus, Proposition 5.1.11). -/
theorem isRightClosing_labelMap_iff_exists_delay [TopologicalSpace E] [DiscreteTopology E]
    [Finite E] [TopologicalSpace A] [T2Space A] {G : LabeledGraph V E A} (hess : G.IsEssential) :
    G.edgeShift.IsRightClosing G.presentedShift G.labelMap ↔
      ∃ D : ℕ, G.IsRightClosingWithDelay D := by
  refine ⟨fun hrc ↦ ?_, fun ⟨D, hD⟩ ↦ hD.isRightClosing_labelMap⟩
  by_contra! hno
  -- Step 1: Extract diverging `(D + 1)`-walks with equal initial vertex and label for every `D`.
  have hbad : ∀ D : ℕ, ∃ (w₁ w₂ : G.Walk (D + 1)),
      w₁.src (Nat.succ_pos D) = w₂.src (Nat.succ_pos D) ∧ w₁.label = w₂.label ∧
      w₁.edges ⟨0, Nat.succ_pos D⟩ ≠ w₂.edges ⟨0, Nat.succ_pos D⟩ := fun D ↦ by
    simpa only [isRightClosingWithDelay_iff, not_forall, exists_prop] using hno D
  choose w₁ w₂ hsrc hlbl hne0 using hbad
  -- Step 2: Splice each diverging pair onto a common bi-infinite left ray to build pairs in `X_G²`.
  have hex : ∀ D : ℕ, ∃ p : G.edgeShift × G.edgeShift, (∀ i ≤ (-1 : ℤ), p.1.val i = p.2.val i) ∧
      p.1.val 0 ≠ p.2.val 0 ∧ ∀ i ≤ (D : ℤ), G.label (p.1.val i) = G.label (p.2.val i) := fun D ↦ by
    obtain ⟨ξ, hξ0, hξ⟩ := hess.hasNoSources.exists_leftRay_tgt_eq ((w₁ D).src (Nat.succ_pos D))
    obtain ⟨z, hz, hzξ⟩ := hess.hasNoSinks.exists_mem_edgeShift_extending_left hξ
    have hzt₁ : G.tgt (z (-1)) = (w₁ D).src (Nat.succ_pos D) := (congrArg G.tgt (hzξ 0)).trans hξ0
    obtain ⟨x₁, hx₁n, hx₁p⟩ := exists_glue_walk hess.hasNoSinks hz (w₁ D) hzt₁
    obtain ⟨x₂, hx₂n, hx₂p⟩ := exists_glue_walk hess.hasNoSinks hz (w₂ D) (hzt₁.trans (hsrc D))
    refine ⟨(x₁, x₂), fun i hi ↦ (hx₁n i hi).trans (hx₂n i hi).symm,
      (hx₁p 0 (Nat.succ_pos D)).symm ▸ (hx₂p 0 (Nat.succ_pos D)).symm ▸ hne0 D, fun i _ ↦ ?_⟩
    rcases le_or_gt i (-1) with hi1 | _
    · rw [hx₁n i hi1, hx₂n i hi1]
    · have hinat : i = ((i.toNat : ℕ) : ℤ) := by omega
      have hilt : i.toNat < D + 1 := by omega
      have hl_at : (w₁ D).label[i.toNat]'(by simp [hilt]) =
          (w₂ D).label[i.toNat]'(by simp [hilt]) := by simp [hlbl D]
      rw [hinat, hx₁p i.toNat hilt, hx₂p i.toNat hilt]
      simpa using hl_at
  choose u hu_neg hu_ne0 hu_lbl using hex
  -- Step 3: Extract a cluster point in the compact space `X_G × X_G` contradicting right-closing.
  let F : Filter (G.edgeShift × G.edgeShift) := Filter.map u atTop
  have : F.NeBot := Filter.map_neBot
  obtain ⟨p, -, hp⟩ := isCompact_univ (f := F) (Filter.le_principal_iff.mpr univ_mem)
  have hp_neg : ∀ i ≤ (-1 : ℤ), p.1.val i = p.2.val i := fun i hi ↦
    mem_of_clusterPt_of_isClosed (S := {q | q.1.val i = q.2.val i}) hp
      (isClosed_eq ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst))
        ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)))
      (Filter.mem_map.mpr (Filter.Eventually.of_forall fun D ↦ hu_neg D i hi))
  have hp_ne0 : p.1.val 0 ≠ p.2.val 0 := by
    let ev0 : G.edgeShift × G.edgeShift → E × E := fun q ↦ (q.1.val 0, q.2.val 0)
    have hc : Continuous ev0 :=
      (((continuous_apply 0).comp (continuous_subtypeVal.comp continuous_fst))).prodMk
        ((continuous_apply 0).comp (continuous_subtypeVal.comp continuous_snd))
    exact mem_of_clusterPt_of_isClosed (S := {q | q.1.val 0 ≠ q.2.val 0}) hp
      ((isOpen_discrete (diagonal E)).preimage hc).isClosed_compl
      (Filter.mem_map.mpr (Filter.Eventually.of_forall hu_ne0))
  have hp_lbl : G.labelMap p.1 = G.labelMap p.2 := by
    ext i
    simp only [coe_labelMap_apply]
    exact mem_of_clusterPt_of_isClosed (S := {q | G.label (q.1.val i) = G.label (q.2.val i)}) hp
      (isClosed_eq
        (continuous_of_discreteTopology.comp
          ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)))
        (continuous_of_discreteTopology.comp
          ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd))))
      (Filter.mem_map.mpr (eventually_atTop.mpr ⟨i.toNat, fun D _ ↦ hu_lbl D i (by omega)⟩))
  exact hp_ne0 (congrArg (fun x : G.edgeShift ↦ x.val 0)
    (hrc p.1 p.2 ⟨-1, fun i hi ↦ (hp_neg i hi).symm⟩ hp_lbl))

end RightClosingAndFibers

end LabeledGraph

/-! ### 3. Single-shot `D`-lookahead recoding and right-resolving presentations -/

section DelayLookaheadGraph

variable {V : Type u} {E : Type v} {A : Type w}

private def walkCons {G : LabeledGraph V E A} {n : ℕ} (e : E) (w : G.Walk n)
    (h : ∀ hn : 0 < n, G.tgt e = w.src hn) : G.Walk (n + 1) where
  edges i := if _ : i.val = 0 then e else w.edges ⟨i.val - 1, by omega⟩
  adj i hi := by
    by_cases h0 : i = 0
    · subst h0
      have h' := h (by omega)
      rwa [LabeledGraph.Walk.src_apply] at h'
    · simp only [h0, show i + 1 ≠ 0 by omega, ↓reduceDIte]
      simpa [show i + 1 - 1 = i - 1 + 1 by omega] using w.adj (i - 1) (by omega)

private theorem label_walkCons {G : LabeledGraph V E A} {n : ℕ} (e : E) (w : G.Walk n)
    (h : ∀ hn : 0 < n, G.tgt e = w.src hn) : (walkCons e w h).label = G.label e :: w.label :=
  List.ext_getElem (by simp) fun i _ _ ↦ by cases i <;> simp [walkCons]

/-- Vertex type of the single-shot `D`-lookahead graph of `G` (Lind and Marcus,
Proposition 5.1.11). -/
abbrev DelayLookaheadVertex (G : LabeledGraph V E A) (D : ℕ) : Type (max u w) :=
  {p : V × List A //
    p.2.length = D ∧ ∃ w : G.Walk D, (∀ h : 0 < D, w.src h = p.1) ∧ w.label = p.2}

/-- Directed edge of the single-shot `D`-lookahead graph of `G`. -/
@[ext] structure DelayLookaheadEdge (G : LabeledGraph V E A) (D : ℕ) : Type (max u w) where
  /-- Underlying `(vertex, symbol)` pair and its `(D + 1)`-walk realization proof. -/
  val : {t : DelayLookaheadVertex G D × A //
    ∃ w : G.Walk (D + 1), w.src (Nat.succ_pos D) = t.1.val.1 ∧ w.label = t.1.val.2 ++ [t.2]}

instance instTopologicalSpaceDelayLookaheadEdge (G : LabeledGraph V E A) (D : ℕ) :
    TopologicalSpace (DelayLookaheadEdge G D) := ⊥

instance instDiscreteTopologyDelayLookaheadEdge (G : LabeledGraph V E A) (D : ℕ) :
    DiscreteTopology (DelayLookaheadEdge G D) := ⟨rfl⟩

instance instFiniteDelayLookaheadVertex (G : LabeledGraph V E A) (D : ℕ) [Finite V] [Finite E] :
    Finite (DelayLookaheadVertex G D) := by
  rcases Nat.eq_zero_or_pos D with rfl | hDpos
  · refine Finite.of_injective (fun u : DelayLookaheadVertex G 0 ↦ u.val.1) fun u₁ u₂ h ↦ ?_
    ext1
    exact Prod.ext h ((List.length_eq_zero_iff.mp u₁.property.1).trans
      (List.length_eq_zero_iff.mp u₂.property.1).symm)
  · refine Finite.of_injective
      (fun u : DelayLookaheadVertex G D ↦ (Classical.choose u.property.2).edges) fun u₁ u₂ h ↦ ?_
    have hw : Classical.choose u₁.property.2 = Classical.choose u₂.property.2 :=
        LabeledGraph.Walk.ext h
    have h₁ := Classical.choose_spec u₁.property.2
    have h₂ := Classical.choose_spec u₂.property.2
    ext1
    exact Prod.ext ((h₁.1 hDpos).symm.trans (hw ▸ h₂.1 hDpos)) (h₁.2.symm.trans (hw ▸ h₂.2))

instance instFiniteDelayLookaheadEdge (G : LabeledGraph V E A) (D : ℕ) [Finite E] :
    Finite (DelayLookaheadEdge G D) := by
  refine Finite.of_injective
    (fun t : DelayLookaheadEdge G D ↦ (Classical.choose t.val.property).edges) fun t₁ t₂ h ↦ ?_
  have hw : Classical.choose t₁.val.property = Classical.choose t₂.val.property :=
      LabeledGraph.Walk.ext h
  have h₁ := Classical.choose_spec t₁.val.property
  have h₂ := Classical.choose_spec t₂.val.property
  obtain ⟨hl, ha⟩ := List.append_inj (h₁.2.symm.trans (hw ▸ h₂.2))
    (t₁.val.val.1.property.1.trans t₂.val.val.1.property.1.symm)
  ext1
  ext1
  exact Prod.ext (Subtype.ext (Prod.ext (h₁.1.symm.trans (hw ▸ h₂.1)) hl))
    (List.singleton_inj.mp ha)

/-- Initial edge in `G` of a `(D + 1)`-walk witnessing `t : DelayLookaheadEdge G D`. -/
def DelayLookaheadEdge.initEdge {G : LabeledGraph V E A} {D : ℕ}
    (t : DelayLookaheadEdge G D) : E := (Classical.choose t.val.property).edges ⟨0, Nat.succ_pos D⟩

/-- Definitional unfolding of `DelayLookaheadEdge.initEdge`. -/
theorem DelayLookaheadEdge.initEdge_def {G : LabeledGraph V E A} {D : ℕ}
    (t : DelayLookaheadEdge G D) :
    t.initEdge = (Classical.choose t.val.property).edges ⟨0, Nat.succ_pos D⟩ := by rfl

/-- The source vertex of `t.initEdge` equals the underlying vertex of `t`. -/
@[simp, grind =] theorem DelayLookaheadEdge.src_initEdge {G : LabeledGraph V E A} {D : ℕ}
    (t : DelayLookaheadEdge G D) : G.src t.initEdge = t.val.val.1.val.1 := by
  have h := (Classical.choose_spec t.val.property).1
  rwa [LabeledGraph.Walk.src_apply] at h

/-- When `G` is right-closing with delay `D`, every `(D + 1)`-walk realizing `t` starts with
`t.initEdge`. -/
theorem DelayLookaheadEdge.edges_zero_eq_initEdge {G : LabeledGraph V E A} {D : ℕ}
    (hD : G.IsRightClosingWithDelay D) (t : DelayLookaheadEdge G D) (w : G.Walk (D + 1))
    (hsrc : w.src (Nat.succ_pos D) = t.val.val.1.val.1)
    (hlbl : w.label = t.val.val.1.val.2 ++ [t.val.val.2]) : w.edges ⟨0, Nat.succ_pos D⟩ =
        t.initEdge :=
  hD w (Classical.choose t.val.property) (hsrc.trans (Classical.choose_spec t.val.property).1.symm)
    (hlbl.trans (Classical.choose_spec t.val.property).2.symm)

/-- Single-shot **`D`-lookahead labeled graph** of `G` (Lind and Marcus, Proposition 5.1.11). -/
def delayLookaheadGraph (G : LabeledGraph V E A) (D : ℕ) (_hD : G.IsRightClosingWithDelay D) :
    LabeledGraph (DelayLookaheadVertex G D) (DelayLookaheadEdge G D) A where
  src t := t.val.val.1
  tgt t :=
    let w := Classical.choose t.val.property
    ⟨(G.tgt t.initEdge, (t.val.val.1.val.2 ++ [t.val.val.2]).tail),
      ⟨by simp [t.val.val.1.property.1], w.drop 1 (Nat.succ_pos D), fun hD ↦ by
        rw [LabeledGraph.Walk.src_apply, LabeledGraph.Walk.drop_def]
        exact (w.adj 0 (Nat.succ_lt_succ hD)).symm,
      (LabeledGraph.Walk.label_drop 1 (Nat.succ_pos D) w).trans
        (List.drop_one.trans (congrArg List.tail (Classical.choose_spec t.val.property).2))⟩⟩
  label t := t.val.val.2

/-- Component formulas for the source, label, and target of `delayLookaheadGraph`. -/
theorem delayLookaheadGraph_def (G : LabeledGraph V E A) (D : ℕ)
    (hD : G.IsRightClosingWithDelay D) :
    (delayLookaheadGraph G D hD).src = (fun t ↦ t.val.val.1) ∧
      (delayLookaheadGraph G D hD).label = (fun t ↦ t.val.val.2) ∧
      ∀ t, ((delayLookaheadGraph G D hD).tgt t).val =
        (G.tgt t.initEdge, (t.val.val.1.val.2 ++ [t.val.val.2]).tail) := ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- The source vertex of an edge `t` in `delayLookaheadGraph G D hD`. -/
@[simp, grind =] theorem delayLookaheadGraph_src (G : LabeledGraph V E A) (D : ℕ)
    (hD : G.IsRightClosingWithDelay D) (t : DelayLookaheadEdge G D) :
    (delayLookaheadGraph G D hD).src t = t.val.val.1 := by rfl

/-- The label of an edge `t` in `delayLookaheadGraph G D hD`. -/
@[simp, grind =] theorem delayLookaheadGraph_label (G : LabeledGraph V E A) (D : ℕ)
    (hD : G.IsRightClosingWithDelay D) (t : DelayLookaheadEdge G D) :
    (delayLookaheadGraph G D hD).label t = t.val.val.2 := by rfl

/-- Underlying `(vertex, word)` pair of the target vertex of `t` in `delayLookaheadGraph G D hD`. -/
@[simp, grind =] theorem coe_delayLookaheadGraph_tgt (G : LabeledGraph V E A) (D : ℕ)
    (hD : G.IsRightClosingWithDelay D) (t : DelayLookaheadEdge G D) :
    ((delayLookaheadGraph G D hD).tgt t).val =
      (G.tgt t.initEdge, (t.val.val.1.val.2 ++ [t.val.val.2]).tail) := by rfl

/-- Computing the target vertex of `t` in `delayLookaheadGraph G D hD` from any realizing
`(D + 1)`-walk `w`. -/
theorem delayLookaheadGraph_tgt_eq_of_walk {G : LabeledGraph V E A} {D : ℕ}
    (hD : G.IsRightClosingWithDelay D) (t : DelayLookaheadEdge G D) (w : G.Walk (D + 1))
    (hsrc : w.src (Nat.succ_pos D) = t.val.val.1.val.1)
    (hlbl : w.label = t.val.val.1.val.2 ++ [t.val.val.2]) :
    ((delayLookaheadGraph G D hD).tgt t).val =
      (G.tgt (w.edges ⟨0, Nat.succ_pos D⟩), (t.val.val.1.val.2 ++ [t.val.val.2]).tail) := by
  rw [coe_delayLookaheadGraph_tgt, t.edges_zero_eq_initEdge hD w hsrc hlbl]

private abbrev WalkWindow (G : LabeledGraph V E A) (D : ℕ) : Type v :=
  {f : Fin (D + 1) → E // ∀ (i : ℕ) (hi : i + 1 < D + 1),
    G.tgt (f ⟨i, Nat.lt_of_succ_lt hi⟩) = G.src (f ⟨i + 1, hi⟩)}

private def edgeOfWindow {G : LabeledGraph V E A} (D : ℕ) (q : WalkWindow G D) :
    DelayLookaheadEdge G D :=
  let w : G.Walk (D + 1) := ⟨q.val, q.property⟩
  let wpre : G.Walk D := w.take D (Nat.le_succ D)
  ⟨⟨(⟨(G.src (q.val ⟨0, Nat.succ_pos D⟩), wpre.label),
      ⟨by simp, wpre, fun _ ↦ by simp [wpre, LabeledGraph.Walk.take_def, w], rfl⟩⟩,
    G.label (q.val ⟨D, Nat.lt_succ_self D⟩)),
    ⟨w, by simp [w], List.ext_getElem (by simp) fun i hi _ ↦ by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hilt | rfl
      · rw [List.getElem_append_left (by simp [hilt])]
        simp [wpre]
      · simp [w]⟩⟩⟩

@[simp] private theorem edgeOfWindow_fst_fst {G : LabeledGraph V E A} (D : ℕ)
    (q : WalkWindow G D) : (edgeOfWindow D q).val.val.1.val.1 =
        G.src (q.val ⟨0, Nat.succ_pos D⟩) := rfl

@[simp] private theorem edgeOfWindow_fst_snd {G : LabeledGraph V E A} (D : ℕ)
    (q : WalkWindow G D) : (edgeOfWindow D q).val.val.1.val.2 =
      ((⟨q.val, q.property⟩ : G.Walk (D + 1)).take D (Nat.le_succ D)).label := rfl

@[simp] private theorem edgeOfWindow_snd {G : LabeledGraph V E A} (D : ℕ) (q : WalkWindow G D) :
    (edgeOfWindow D q).val.val.2 = G.label (q.val ⟨D, Nat.lt_succ_self D⟩) := rfl

private theorem edgeOfWindow_label_eq {G : LabeledGraph V E A} (D : ℕ) (q : WalkWindow G D) :
    (⟨q.val, q.property⟩ : G.Walk (D + 1)).label =
      (edgeOfWindow D q).val.val.1.val.2 ++ [(edgeOfWindow D q).val.val.2] :=
  List.ext_getElem (by simp) fun j hj _ ↦ by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hj)) with hjlt | rfl
    · rw [List.getElem_append_left (by simp [hjlt])]
      simp
    · simp

/-- The single-shot `D`-lookahead graph is always right-resolving. -/
theorem delayLookaheadGraph_isRightResolving (G : LabeledGraph V E A) (D : ℕ)
    (hD : G.IsRightClosingWithDelay D) : (delayLookaheadGraph G D hD).IsRightResolving :=
  LabeledGraph.isRightResolving_iff.mpr fun _ _ hs hl ↦
    DelayLookaheadEdge.ext (Subtype.ext (Prod.ext hs hl))

/-- The single-shot `D`-lookahead graph preserves sink-freeness. -/
theorem delayLookaheadGraph_hasNoSinks {G : LabeledGraph V E A} {D : ℕ}
    (hD : G.IsRightClosingWithDelay D) (hG : G.HasNoSinks) :
    (delayLookaheadGraph G D hD).HasNoSinks :=
  LabeledGraph.hasNoSinks_iff.mpr fun u ↦ by
    obtain ⟨hulen, w, hwsrc, hwlbl⟩ := u.property
    rcases Nat.eq_zero_or_pos D with rfl | hDpos
    · obtain ⟨e, he⟩ := LabeledGraph.hasNoSinks_iff.mp hG u.val.1
      exact ⟨⟨⟨(u, G.label e), ⟨LabeledGraph.Walk.single G e, by simpa using he,
        by simp [List.length_eq_zero_iff.mp hulen]⟩⟩⟩, rfl⟩
    · obtain ⟨e, he⟩ := LabeledGraph.hasNoSinks_iff.mp hG (w.tgt hDpos)
      let w' := w.append (LabeledGraph.Walk.single G e) fun _ _ ↦ by simpa using he.symm
      exact ⟨⟨⟨(u, G.label e), ⟨w',
        by simpa [w', LabeledGraph.Walk.append_def, hDpos] using hwsrc hDpos,
        by simp [w', hwlbl]⟩⟩⟩, rfl⟩

/-- The single-shot `D`-lookahead graph preserves source-freeness. -/
theorem delayLookaheadGraph_hasNoSources {G : LabeledGraph V E A} {D : ℕ}
    (hD : G.IsRightClosingWithDelay D) (hG : G.HasNoSources) :
    (delayLookaheadGraph G D hD).HasNoSources :=
  LabeledGraph.hasNoSources_iff.mpr fun u ↦ by
    obtain ⟨_, w, hwsrc, hwlbl⟩ := u.property
    obtain ⟨e, he⟩ := LabeledGraph.hasNoSources_iff.mp hG u.val.1
    let w' : G.Walk (D + 1) := walkCons e w fun h0 ↦ he.trans (hwsrc h0).symm
    let q : WalkWindow G D := ⟨w'.edges, w'.adj⟩
    refine ⟨edgeOfWindow D q, Subtype.ext ?_⟩
    rw [delayLookaheadGraph_tgt_eq_of_walk hD (edgeOfWindow D q) w' (by simp [q])
      (edgeOfWindow_label_eq D q), ← edgeOfWindow_label_eq D q]
    have he0 : w'.edges ⟨0, Nat.succ_pos D⟩ = e := rfl
    rw [he0, he, show w'.label = G.label e :: u.val.2 from hwlbl ▸ label_walkCons e w _]
    rfl

/-- The single-shot `D`-lookahead graph preserves essentiality. -/
theorem delayLookaheadGraph_isEssential {G : LabeledGraph V E A} {D : ℕ}
    (hD : G.IsRightClosingWithDelay D) (hG : G.IsEssential) :
    (delayLookaheadGraph G D hD).IsEssential :=
  LabeledGraph.isEssential_iff.mpr
    ⟨delayLookaheadGraph_hasNoSinks hD hG.hasNoSinks,
      delayLookaheadGraph_hasNoSources hD hG.hasNoSources⟩

section LookaheadEquiv

variable [TopologicalSpace E] [DiscreteTopology E]

private def edgeShiftWindow {G : LabeledGraph V E A} (D : ℕ) (x : G.edgeShift) (i : ℤ) :
    WalkWindow G D :=
  ⟨fun k ↦ x.val (i + (k.val : ℤ)),
    fun k _ ↦ by simpa [Int.add_assoc] using LabeledGraph.mem_edgeShift_iff.mp x.property (i +
        (k : ℤ))⟩

private def unshiftedLookaheadMap (G : LabeledGraph V E A) (D : ℕ)
    (hD : G.IsRightClosingWithDelay D) (x : G.edgeShift) :
    (delayLookaheadGraph G D hD).edgeShift :=
  ⟨fun i ↦ edgeOfWindow D (edgeShiftWindow D x i),
    LabeledGraph.mem_edgeShift_iff.mpr fun i ↦ by
      let q := edgeShiftWindow D x i
      apply Subtype.ext
      rw [delayLookaheadGraph_tgt_eq_of_walk hD _ ⟨q.val, q.property⟩ (by simp)
        (edgeOfWindow_label_eq D q), ← edgeOfWindow_label_eq D q]
      refine Prod.ext
        (by simpa [q, edgeShiftWindow] using LabeledGraph.mem_edgeShift_iff.mp x.property i)
        (List.ext_getElem (by simp) fun j _ _ ↦ ?_)
      rw [List.getElem_tail]
      simp [q, edgeShiftWindow, Int.add_assoc, Int.add_comm (j : ℤ) 1]⟩

private def unshiftedLookaheadInv (G : LabeledGraph V E A) (D : ℕ)
    (hD : G.IsRightClosingWithDelay D) (η : (delayLookaheadGraph G D hD).edgeShift) :
    G.edgeShift :=
  ⟨oneBlockCode DelayLookaheadEdge.initEdge η.val,
    LabeledGraph.mem_edgeShift_iff.mpr fun i ↦ by
      have hfst : ((delayLookaheadGraph G D hD).tgt (η.val i)).val.1 =
          ((delayLookaheadGraph G D hD).src (η.val (i + 1))).val.1 :=
        congrArg (fun u : DelayLookaheadVertex G D ↦ u.val.1)
          (LabeledGraph.mem_edgeShift_iff.mp η.property i)
      simpa [oneBlockCode_apply] using hfst.trans (η.val (i + 1)).src_initEdge.symm⟩

private theorem unshiftedLookahead_leftInv (G : LabeledGraph V E A) (D : ℕ)
    (hD : G.IsRightClosingWithDelay D) (x : G.edgeShift) :
    unshiftedLookaheadInv G D hD (unshiftedLookaheadMap G D hD x) = x :=
  Subtype.ext <| funext fun i ↦ by
    let q := edgeShiftWindow D x i
    simpa [unshiftedLookaheadInv, unshiftedLookaheadMap, oneBlockCode_apply, q, edgeShiftWindow]
      using ((edgeOfWindow D q).edges_zero_eq_initEdge hD ⟨q.val, q.property⟩ (by simp)
        (edgeOfWindow_label_eq D q)).symm

private theorem unshiftedLookahead_rightInv (G : LabeledGraph V E A) (D : ℕ)
    (hD : G.IsRightClosingWithDelay D) (η : (delayLookaheadGraph G D hD).edgeShift) :
    unshiftedLookaheadMap G D hD (unshiftedLookaheadInv G D hD η) = η := by
  -- Step 1: Track the length-`(D + 1)` label word `u j` attached to edge `η_j`.
  let u : ℤ → List A := fun j ↦ (η.val j).val.val.1.val.2 ++ [(η.val j).val.val.2]
  have hu_len : ∀ j : ℤ, (u j).length = D + 1 := fun j ↦ by simp [u, (η.val j).val.val.1.property.1]
  have hu_zero : ∀ j : ℤ, (u j)[0]'(by rw [hu_len]; exact Nat.succ_pos D) =
      G.label (η.val j).initEdge := fun j ↦ by
    have hc : ∀ {l₁ l₂ : List A} (h : l₁ = l₂) (h₁ : 0 < l₁.length),
        l₁[0]'h₁ = l₂[0]'(h ▸ h₁) := by rintro _ _ rfl _; rfl
    rw [hc (Classical.choose_spec (η.val j).val.property).2.symm]
    simp [DelayLookaheadEdge.initEdge_def]
  -- Step 2: Propagate the overlap `tail (u j) = prefix (u (j + 1))` by induction on `m ≤ D`.
  have hu_step : ∀ (j : ℤ) (r : ℕ) (hr : r < D),
      (u j)[r + 1]'(by rw [hu_len]; omega) = (u (j + 1))[r]'(by rw [hu_len]; omega) := by
    intro j r hr
    have hsnd : (u j).tail = (η.val (j + 1)).val.val.1.val.2 :=
      congrArg (fun v : DelayLookaheadVertex G D ↦ v.val.2)
        (LabeledGraph.mem_edgeShift_iff.mp η.property j)
    have htl : r < (u j).tail.length := by simp [hu_len, hr]
    rw [(List.getElem_tail (i := r) (h := htl)).symm]
    simp only [hsnd, u]
    exact (List.getElem_append_left (by rw [(η.val (j + 1)).val.val.1.property.1]; exact hr)).symm
  have hu_eval : ∀ (m : ℕ) (hm : m < D + 1) (j : ℤ),
      (u j)[m]'(by rw [hu_len]; exact hm) = G.label (η.val (j + (m : ℤ))).initEdge := fun m ↦ by
    induction m with
    | zero => intro _ j; simpa using hu_zero j
    | succ r ih =>
      intro _ j
      rw [hu_step j r (by omega), ih (by omega) (j + 1)]
      exact congrArg (fun k : ℤ ↦ G.label (η.val k).initEdge) (by omega)
  -- Step 3: Match source vertex, lookahead prefix, and final label symbol at each coordinate `i`.
  refine Subtype.ext (funext fun i ↦ DelayLookaheadEdge.ext (Subtype.ext ?_))
  let q := edgeShiftWindow D (unshiftedLookaheadInv G D hD η) i
  have hlen : (edgeOfWindow D q).val.val.1.val.2.length = (η.val i).val.val.1.val.2.length :=
    (edgeOfWindow D q).val.val.1.property.1.trans (η.val i).val.val.1.property.1.symm
  have happ : (edgeOfWindow D q).val.val.1.val.2 ++ [(edgeOfWindow D q).val.val.2] = u i := by
    rw [← edgeOfWindow_label_eq D q]
    refine List.ext_getElem (by simp [hu_len]) fun m _ hm₂ ↦ ?_
    rw [hu_eval m (by rwa [hu_len] at hm₂) i]
    simp [q, edgeShiftWindow, unshiftedLookaheadInv, oneBlockCode_apply]
  obtain ⟨hl, ha⟩ := List.append_inj happ hlen
  refine Prod.ext (Subtype.ext (Prod.ext ?_ hl)) (List.singleton_inj.mp ha)
  simp [unshiftedLookaheadMap, edgeShiftWindow, unshiftedLookaheadInv, oneBlockCode_apply]

private def unshiftedLookaheadEquiv (G : LabeledGraph V E A) (D : ℕ)
    (hD : G.IsRightClosingWithDelay D) :
    SubshiftEquiv G.edgeShift (delayLookaheadGraph G D hD).edgeShift :=
  SubshiftEquiv.ofEquiv
    ⟨unshiftedLookaheadMap G D hD, unshiftedLookaheadInv G D hD,
      unshiftedLookahead_leftInv G D hD, unshiftedLookahead_rightInv G D hD⟩
    (by
      refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
      have hproj : Continuous (fun x : G.edgeShift ↦ edgeShiftWindow D x i) :=
        Continuous.subtype_mk
          (continuous_pi fun k ↦ (continuous_apply (i + (k.val : ℤ))).comp continuous_subtypeVal) _
      exact (continuous_of_discreteTopology (f := edgeOfWindow D)).comp hproj)
    (((continuous_oneBlockCode_of_discrete DelayLookaheadEdge.initEdge).comp
      continuous_subtypeVal).subtype_mk _)
    (fun k x ↦ Subtype.ext <| funext fun i ↦ DelayLookaheadEdge.ext <| Subtype.ext <|
      Prod.ext (Subtype.ext <| Prod.ext
        (by simp [unshiftedLookaheadMap, edgeShiftWindow,
          Subshift.coe_restrictShift, shift_apply])
        (List.ext_getElem (by simp [unshiftedLookaheadMap]) fun j _ _ ↦ by
          simp [unshiftedLookaheadMap, edgeShiftWindow, Subshift.coe_restrictShift, shift_apply,
            Int.add_assoc]))
        (by simp [unshiftedLookaheadMap, edgeShiftWindow, Subshift.coe_restrictShift, shift_apply,
          Int.add_assoc]))

/-- Topological conjugacy `G.edgeShift ≃ (delayLookaheadGraph G D hD).edgeShift` intertwining the
`1`-block edge labelings (Lind and Marcus, Proposition 5.1.11). -/
def delayLookaheadEquiv (G : LabeledGraph V E A) (D : ℕ) (hD : G.IsRightClosingWithDelay D) :
    SubshiftEquiv G.edgeShift (delayLookaheadGraph G D hD).edgeShift :=
  (SubshiftEquiv.ofEquiv
    ⟨G.edgeShift.restrictShift (-(D : ℤ)), G.edgeShift.restrictShift (D : ℤ),
      fun x ↦ by rw [← G.edgeShift.restrictShift_add]; simp,
      fun x ↦ by rw [← G.edgeShift.restrictShift_add]; simp⟩
    (G.edgeShift.continuous_restrictShift _) (G.edgeShift.continuous_restrictShift _)
    (fun k x ↦ by
      change G.edgeShift.restrictShift (-(D : ℤ)) (G.edgeShift.restrictShift k x) =
        G.edgeShift.restrictShift k (G.edgeShift.restrictShift (-(D : ℤ)) x)
      rw [← G.edgeShift.restrictShift_add, ← G.edgeShift.restrictShift_add, Int.add_comm])).trans
    (unshiftedLookaheadEquiv G D hD)

/-- Coordinatewise label intertwining identity for `delayLookaheadEquiv`. -/
theorem delayLookaheadEquiv_def (G : LabeledGraph V E A) (D : ℕ)
    (hD : G.IsRightClosingWithDelay D) (x : G.edgeShift) (i : ℤ) :
    (delayLookaheadGraph G D hD).label ((delayLookaheadEquiv G D hD x).val i) =
      G.label (x.val i) := by
  change G.label (x.val (-(D : ℤ) + (i + (((⟨D, Nat.lt_succ_self D⟩ : Fin (D +
      1)).val : ℕ) : ℤ)))) =
    G.label (x.val i)
  exact congrArg (fun k : ℤ ↦ G.label (x.val k)) (by dsimp; omega)

/-- The conjugacy `delayLookaheadEquiv` intertwines the `1`-block label codes of `G` and
`delayLookaheadGraph G D hD`. -/
@[simp, grind =] theorem oneBlockCode_label_delayLookaheadEquiv (G : LabeledGraph V E A) (D : ℕ)
    (hD : G.IsRightClosingWithDelay D) (x : G.edgeShift) :
    oneBlockCode (delayLookaheadGraph G D hD).label (delayLookaheadEquiv G D hD x).val =
      oneBlockCode G.label x.val := funext fun i ↦ delayLookaheadEquiv_def G D hD x i

/-- The single-shot `D`-lookahead graph presents the same sofic shift as `G`. -/
@[simp, grind =] theorem delayLookaheadGraph_presentedShift (G : LabeledGraph V E A) (D : ℕ)
    (hD : G.IsRightClosingWithDelay D) [Finite E] [TopologicalSpace A] [T2Space A] :
    (delayLookaheadGraph G D hD).presentedShift = G.presentedShift := by
  ext y
  simp only [LabeledGraph.mem_presentedShift_iff]
  refine ⟨fun ⟨η, hη, hy⟩ ↦ ?_, fun ⟨x, hx, hy⟩ ↦
    ⟨(delayLookaheadEquiv G D hD ⟨x, hx⟩).val, (delayLookaheadEquiv G D hD ⟨x, hx⟩).property,
      (oneBlockCode_label_delayLookaheadEquiv G D hD ⟨x, hx⟩).trans hy⟩⟩
  let x := (delayLookaheadEquiv G D hD).symm ⟨η, hη⟩
  have hxη : (delayLookaheadEquiv G D hD x).val = η :=
    congrArg Subtype.val ((delayLookaheadEquiv G D hD).apply_symm_apply ⟨η, hη⟩)
  exact ⟨x.val, x.property, (oneBlockCode_label_delayLookaheadEquiv G D hD x).symm.trans (hxη ▸ hy)⟩

end LookaheadEquiv

/-- Every right-closing factor map from a two-sided shift of finite type over a finite inhabited
discrete alphabet onto a discrete-alphabet subshift `Y` is conjugate to the `1`-block label map of
a finite essential right-resolving labeled graph presenting `Y`. -/
theorem exists_rightResolving_presentation_of_isRightClosing {B : Type u} {A : Type w}
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Inhabited B]
    [TopologicalSpace A] [DiscreteTopology A] {X : Subshift B ℤ} (hX : X.IsOfFiniteType)
    {Y : Subshift A ℤ} {π : X → Y} (hπ : X.IsFactorMap Y π) (hrc : X.IsRightClosing Y π) :
    ∃ (V E : Type (max u w)) (_ : Finite V) (_ : Finite E) (_ : TopologicalSpace E)
      (_ : DiscreteTopology E) (G : LabeledGraph V E A) (ψ : SubshiftEquiv X G.edgeShift),
      G.IsEssential ∧ G.IsRightResolving ∧ G.presentedShift = Y ∧
        ∀ x : X, oneBlockCode G.label (ψ x).val = (π x).val := by
  -- Step 1: Recode `π` as the `1`-block label map of a finite essential labeled graph `G₀`.
  obtain ⟨V₀, E₀, fV₀, fE₀, tE₀, dE₀, G₀, ψ₀, hess₀, hpres₀, hcode₀⟩ :=
    exists_labeledGraph_presentation_of_sft_factor hX hπ
  -- Step 2: Transfer right-closingness along `ψ₀` and extract a uniform delay `D`.
  have hrc₀ : G₀.edgeShift.IsRightClosing G₀.presentedShift G₀.labelMap := by
    intro ξ₁ ξ₂ hxz hlbl
    apply ψ₀.symm.toHomeomorph.injective
    refine hrc (ψ₀.symm ξ₁) (ψ₀.symm ξ₂) (ψ₀.symm.isBackwardAsymptotic_iff.mpr hxz) ?_
    ext i
    have h1 := congrFun (hcode₀ (ψ₀.symm ξ₁)) i
    have h2 := congrFun (hcode₀ (ψ₀.symm ξ₂)) i
    rw [ψ₀.apply_symm_apply] at h1 h2
    exact h1.symm.trans ((by simpa using congrFun (congrArg Subtype.val hlbl) i :
      G₀.label (ξ₁.val i) = G₀.label (ξ₂.val i)).trans h2)
  obtain ⟨D, hD⟩ := (G₀.isRightClosing_labelMap_iff_exists_delay hess₀).mp hrc₀
  -- Step 3: Apply single-shot `D`-lookahead recoding to obtain an essential right-resolving graph.
  exact ⟨DelayLookaheadVertex G₀ D, DelayLookaheadEdge G₀ D, inferInstance, inferInstance,
    inferInstance, inferInstance, delayLookaheadGraph G₀ D hD,
    ψ₀.trans (delayLookaheadEquiv G₀ D hD), delayLookaheadGraph_isEssential hD hess₀,
    delayLookaheadGraph_isRightResolving G₀ D hD,
    (delayLookaheadGraph_presentedShift G₀ D hD).trans hpres₀,
    fun x ↦ (oneBlockCode_label_delayLookaheadEquiv G₀ D hD (ψ₀ x)).trans (hcode₀ x)⟩

end DelayLookaheadGraph

/-! ### 4. Concrete delay-`1` right-closing witness separating `D = 0` from `D = 1` -/

section DelayOneWitness

/-- Two-vertex, three-edge labeled graph over `Bool` (`0 --0--> 0`, `0 --0--> 1`, `1 --1--> 0`)
that is not right-resolving (`D = 0`) yet is right-closing with delay `D = 1`. -/
def delayOneGraph : LabeledGraph Bool (Fin 3) Bool where
  src | 0 => false | 1 => false | 2 => true
  tgt | 0 => false | 1 => true | 2 => false
  label | 0 => false | 1 => false | 2 => true

/-- Definitional unfolding of `delayOneGraph`. -/
theorem delayOneGraph_def : delayOneGraph =
    ⟨fun e ↦ match e with | 0 => false | 1 => false | 2 => true,
     fun e ↦ match e with | 0 => false | 1 => true | 2 => false,
     fun e ↦ match e with | 0 => false | 1 => false | 2 => true⟩ := by rfl

/-- Source vertex function of `delayOneGraph`. -/
@[simp, grind =] theorem delayOneGraph_src (e : Fin 3) :
    delayOneGraph.src e = match e with | 0 => false | 1 => false | 2 => true := by rfl

/-- Target vertex function of `delayOneGraph`. -/
@[simp, grind =] theorem delayOneGraph_tgt (e : Fin 3) :
    delayOneGraph.tgt e = match e with | 0 => false | 1 => true | 2 => false := by rfl

/-- Edge labeling function of `delayOneGraph`. -/
@[simp, grind =] theorem delayOneGraph_label (e : Fin 3) :
    delayOneGraph.label e = match e with | 0 => false | 1 => false | 2 => true := by rfl

/-- The witness graph `delayOneGraph` is essential (has neither sinks nor sources). -/
theorem delayOneGraph_isEssential : delayOneGraph.IsEssential := LabeledGraph.isEssential_iff.mpr
  ⟨LabeledGraph.hasNoSinks_iff.mpr fun b ↦ by cases b <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩],
   LabeledGraph.hasNoSources_iff.mpr fun b ↦ by cases b <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩

/-- The witness graph `delayOneGraph` is not right-resolving (delay `0` fails). -/
theorem not_delayOneGraph_isRightResolving : ¬ delayOneGraph.IsRightResolving := fun h ↦ by
  have h01 : (0 : Fin 3) = 1 := LabeledGraph.isRightResolving_iff.mp h 0 1 rfl rfl
  omega

/-- The witness graph `delayOneGraph` is right-closing with delay `1`. -/
theorem delayOneGraph_isRightClosingWithDelay_one : delayOneGraph.IsRightClosingWithDelay 1 := by
  rw [LabeledGraph.isRightClosingWithDelay_iff]
  intro w₁ w₂ hs hl
  have hadj₁ := w₁.adj 0 (by omega)
  have hadj₂ := w₂.adj 0 (by omega)
  have hl0 : delayOneGraph.label (w₁.edges 0) = delayOneGraph.label (w₂.edges 0) := by
    simpa using (by simp [hl] : w₁.label[0]'(by simp) = w₂.label[0]'(by simp))
  have hl1 : delayOneGraph.label (w₁.edges 1) = delayOneGraph.label (w₂.edges 1) := by
    simpa using (by simp [hl] : w₁.label[1]'(by simp) = w₂.label[1]'(by simp))
  have hs0 : delayOneGraph.src (w₁.edges 0) = delayOneGraph.src (w₂.edges 0) := by simpa using hs
  generalize ha₁ : w₁.edges 0 = a₁ at *
  generalize ha₂ : w₂.edges 0 = a₂ at *
  generalize hb₁ : w₁.edges 1 = b₁ at *
  generalize hb₂ : w₂.edges 1 = b₂ at *
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp_all [delayOneGraph_src, delayOneGraph_tgt, delayOneGraph_label]

/-- The presentation label map of `delayOneGraph` is right-closing. -/
theorem delayOneGraph_isRightClosing_labelMap :
    delayOneGraph.edgeShift.IsRightClosing delayOneGraph.presentedShift delayOneGraph.labelMap :=
  delayOneGraph_isRightClosingWithDelay_one.isRightClosing_labelMap

end DelayOneWitness

end SymbolicDynamics.FullShift
