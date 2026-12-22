module

public import PaperLib.SetTheory.Descriptive.AsymptoticDimension
public import PaperLib.SetTheory.Descriptive.BorelGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.LocallyConstant.Basic

import PaperLib.SetTheory.Descriptive.BorelSharpness
import Mathlib.Topology.InductiveDimension.Functions

/-!
# Continuous Graphs, Clopen Colorings, Maximal Independent Sets, and Power Graphs

Continuous simple graphs on zero-dimensional topological spaces (`ZeroDimensionalSpace`), clopen
neighbor preservation, Bernshteyn's continuous `ℕ`-coloring and clopen maximal independent set
theorems, locally constant vertex degree, local and global continuous neighbor selectors, clopen
induced subgraphs, and power-graph permanence on acyclic continuous graphs.

## Main declarations

- `SimpleGraph.neighborSetUnion`, `SimpleGraph.IsClopenNeighborPreserving`,
  `SimpleGraph.IsContinuousGraph`, `SimpleGraph.HasContinuousDegree`,
  `SimpleGraph.IsContinuousGraph.isClosed_adjSet`, `SimpleGraph.IsContinuousGraph.isBorelGraph`.
- `Descriptive.ClopenLexLT`,
  `SimpleGraph.IsContinuousGraph.exists_locallyConstant_coloring_nat`,
  `SimpleGraph.IsContinuousGraph.exists_continuous_coloring_nat`,
  `SimpleGraph.IsContinuousGraph.exists_isClopen_maximal_isIndepSet`.
- `SimpleGraph.IsContinuousGraph.exists_local_continuous_neighbor_selectors`,
  `SimpleGraph.IsContinuousGraph.exists_continuous_neighbor_selectors_of_regular`,
  `SimpleGraph.IsContinuousGraph.induce_of_isClopen`, `SimpleGraph.IsContinuousGraph.powerGraph`,
  `SimpleGraph.HasContinuousDegree.powerGraph`,
  `SimpleGraph.IsContinuousGraph.exists_isClopen_maximal_rDiscrete`,
  `SimpleGraph.IsContinuousGraph.exists_locallyConstant_rDiscrete_coloring`.
- `Descriptive.isContinuousGraph_intStepGraph`, `Descriptive.onePointDoubleTreeGraph`,
  `Descriptive.not_isContinuousGraph_powerGraph_two_onePointDoubleTreeGraph`.

## References

* Felix Weilacher, *Computable vs Descriptive Combinatorics of Local Problems on Trees*,
  arXiv:2208.06689 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set TopologicalSpace Topology

namespace SimpleGraph
section ClopenNeighborPreservation
variable {X : Type*}

/-- The union of neighborhoods `G.neighborSetUnion U = {y : X | ∃ x ∈ U, G.Adj x y}` of `U`. -/
def neighborSetUnion (G : SimpleGraph X) (U : Set X) : Set X := {y : X | ∃ x ∈ U, G.Adj x y}

lemma neighborSetUnion_def (G : SimpleGraph X) (U : Set X) :
    G.neighborSetUnion U = {y : X | ∃ x ∈ U, G.Adj x y} := rfl

@[simp, grind =] lemma mem_neighborSetUnion {G : SimpleGraph X} {U : Set X} {y : X} :
    y ∈ G.neighborSetUnion U ↔ ∃ x ∈ U, G.Adj x y := Iff.rfl

lemma neighborSetUnion_eq_biUnion (G : SimpleGraph X) (U : Set X) :
    G.neighborSetUnion U = ⋃ x ∈ U, G.neighborSet x := by ext y; simp [mem_neighborSetUnion]

/-- Monotonicity of `SimpleGraph.neighborSetUnion` in `U`. -/
@[gcongr] lemma neighborSetUnion_mono {G : SimpleGraph X} {U V : Set X} (h : U ⊆ V) :
    G.neighborSetUnion U ⊆ G.neighborSetUnion V := fun _ ⟨x, hx, hadj⟩ ↦ ⟨x, h hx, hadj⟩

@[simp] lemma neighborSetUnion_empty (G : SimpleGraph X) : G.neighborSetUnion ∅ = ∅ := by
  ext y; simp

@[simp] lemma neighborSetUnion_singleton (G : SimpleGraph X) (x : X) :
    G.neighborSetUnion {x} = G.neighborSet x := by ext y; simp

lemma neighborSetUnion_union (G : SimpleGraph X) (U V : Set X) :
    G.neighborSetUnion (U ∪ V) = G.neighborSetUnion U ∪ G.neighborSetUnion V := by
  ext y; simp only [mem_neighborSetUnion, mem_union]
  exact ⟨fun ⟨x, hx, h⟩ ↦ hx.elim (fun hu ↦ Or.inl ⟨x, hu, h⟩) fun hv ↦ Or.inr ⟨x, hv, h⟩,
    fun h ↦ h.elim (fun ⟨x, hx, ha⟩ ↦ ⟨x, Or.inl hx, ha⟩) fun ⟨x, hx, ha⟩ ↦ ⟨x, Or.inr hx, ha⟩⟩

/-- Compatibility of `SimpleGraph.neighborSetUnion` with arbitrary indexed unions. -/
lemma neighborSetUnion_iUnion {ι : Sort*} (G : SimpleGraph X) (U : ι → Set X) :
    G.neighborSetUnion (⋃ i, U i) = ⋃ i, G.neighborSetUnion (U i) := by
  ext y; simp only [mem_neighborSetUnion, mem_iUnion]
  exact ⟨fun ⟨x, ⟨i, hx⟩, h⟩ ↦ ⟨i, x, hx, h⟩, fun ⟨i, x, hx, h⟩ ↦ ⟨x, ⟨i, hx⟩, h⟩⟩

/-- Adjacency symmetry: `Disjoint U (G.neighborSetUnion V) ↔ Disjoint (G.neighborSetUnion U) V`. -/
theorem disjoint_neighborSetUnion_right {G : SimpleGraph X} {U V : Set X} :
    Disjoint U (G.neighborSetUnion V) ↔ Disjoint (G.neighborSetUnion U) V := by
  simp only [Set.disjoint_left, mem_neighborSetUnion]
  exact ⟨fun h y ⟨x, hxU, hxy⟩ hyV ↦ h hxU ⟨y, hyV, hxy.symm⟩,
    fun h x hxU ⟨y, hyV, hyx⟩ ↦ h ⟨x, hxU, hyx.symm⟩ hyV⟩

/-- Subset-of-neighbors duality `{x : X | G.neighborSet x ⊆ V} = (G.neighborSetUnion Vᶜ)ᶜ`. -/
theorem setOf_neighborSet_subset (G : SimpleGraph X) (V : Set X) :
    {x : X | G.neighborSet x ⊆ V} = (G.neighborSetUnion Vᶜ)ᶜ := by
  ext x; simp only [mem_ofPred_eq, mem_compl_iff, mem_neighborSetUnion]
  exact ⟨fun h ⟨y, hyV, hyx⟩ ↦ hyV (h hyx.symm),
    fun h y hxy ↦ by_contra fun hyV ↦ h ⟨y, hyV, hxy.symm⟩⟩

lemma isIndepSet_iff_disjoint_neighborSetUnion {G : SimpleGraph X} {U : Set X} :
    G.IsIndepSet U ↔ Disjoint U (G.neighborSetUnion U) := by
  rw [Set.disjoint_left]
  exact ⟨fun hI y hyU ⟨x, hxU, hxy⟩ ↦ hI hxU hyU hxy.ne hxy,
    fun h x hxU y hyU _ hxy ↦ h hyU ⟨x, hxU, hxy⟩⟩

/-- `G` is **clopen-neighbor-preserving** if `IsClopen U → IsClopen (G.neighborSetUnion U)`. -/
def IsClopenNeighborPreserving [TopologicalSpace X] (G : SimpleGraph X) : Prop :=
  ∀ ⦃U : Set X⦄, IsClopen U → IsClopen (G.neighborSetUnion U)

lemma isClopenNeighborPreserving_def [TopologicalSpace X] (G : SimpleGraph X) :
    G.IsClopenNeighborPreserving = ∀ ⦃U : Set X⦄, IsClopen U → IsClopen (G.neighborSetUnion U) :=
  rfl

lemma isClopenNeighborPreserving_iff [TopologicalSpace X] {G : SimpleGraph X} :
    G.IsClopenNeighborPreserving ↔ ∀ ⦃U : Set X⦄, IsClopen U → IsClopen (G.neighborSetUnion U) :=
  Iff.rfl

lemma IsClopenNeighborPreserving.isClopen_neighborSetUnion [TopologicalSpace X]
    {G : SimpleGraph X} (hG : G.IsClopenNeighborPreserving) {U : Set X} (hU : IsClopen U) :
    IsClopen (G.neighborSetUnion U) := hG hU

/-- If `G.IsClopenNeighborPreserving` and `IsClopen V`, then `{x | G.neighborSet x ⊆ V}` is
clopen. -/
theorem IsClopenNeighborPreserving.isClopen_setOf_neighborSet_subset [TopologicalSpace X]
    {G : SimpleGraph X} (hG : G.IsClopenNeighborPreserving) {V : Set X} (hV : IsClopen V) :
    IsClopen {x : X | G.neighborSet x ⊆ V} :=
  G.setOf_neighborSet_subset V ▸ (hG hV.compl).compl

lemma isClopenNeighborPreserving_bot [TopologicalSpace X] :
    (⊥ : SimpleGraph X).IsClopenNeighborPreserving := fun U _ ↦
  (show (⊥ : SimpleGraph X).neighborSetUnion U = ∅ by ext y; simp) ▸ isClopen_empty

lemma isClopenNeighborPreserving_of_discreteTopology [TopologicalSpace X] [DiscreteTopology X]
    (G : SimpleGraph X) : G.IsClopenNeighborPreserving := fun _ _ ↦ isClopen_discrete _

/-- A graph `G` on `X` is a **continuous graph** (`G.IsContinuousGraph`) if `X` is
zero-dimensional and `G` preserves clopen neighborhoods. -/
def IsContinuousGraph [TopologicalSpace X] (G : SimpleGraph X) : Prop :=
  ZeroDimensionalSpace X ∧ G.IsClopenNeighborPreserving

lemma isContinuousGraph_def [TopologicalSpace X] (G : SimpleGraph X) :
    G.IsContinuousGraph = (ZeroDimensionalSpace X ∧ G.IsClopenNeighborPreserving) := rfl

lemma isContinuousGraph_iff [TopologicalSpace X] {G : SimpleGraph X} :
    G.IsContinuousGraph ↔ ZeroDimensionalSpace X ∧ G.IsClopenNeighborPreserving := Iff.rfl

lemma IsContinuousGraph.zeroDimensionalSpace [TopologicalSpace X] {G : SimpleGraph X}
    (hG : G.IsContinuousGraph) : ZeroDimensionalSpace X := hG.1

lemma IsContinuousGraph.isClopenNeighborPreserving [TopologicalSpace X] {G : SimpleGraph X}
    (hG : G.IsContinuousGraph) : G.IsClopenNeighborPreserving := hG.2

lemma IsContinuousGraph.isClopen_neighborSetUnion [TopologicalSpace X] {G : SimpleGraph X}
    (hG : G.IsContinuousGraph) {U : Set X} (hU : IsClopen U) :
    IsClopen (G.neighborSetUnion U) := hG.2 hU

lemma IsContinuousGraph.isClopen_setOf_neighborSet_subset [TopologicalSpace X] {G : SimpleGraph X}
    (hG : G.IsContinuousGraph) {V : Set X} (hV : IsClopen V) :
    IsClopen {x : X | G.neighborSet x ⊆ V} := hG.2.isClopen_setOf_neighborSet_subset hV

lemma isContinuousGraph_bot [TopologicalSpace X] [ZeroDimensionalSpace X] :
    (⊥ : SimpleGraph X).IsContinuousGraph := ⟨‹_›, isClopenNeighborPreserving_bot⟩

lemma isContinuousGraph_of_discreteTopology [TopologicalSpace X] [DiscreteTopology X]
    (G : SimpleGraph X) : G.IsContinuousGraph :=
  ⟨inferInstance, isClopenNeighborPreserving_of_discreteTopology G⟩

/-- On a Hausdorff zero-dimensional space `X`, any locally finite clopen-neighbor-preserving graph
has closed adjacency set `G.adjSet`. -/
theorem IsClopenNeighborPreserving.isClosed_adjSet [TopologicalSpace X] [T2Space X]
    [ZeroDimensionalSpace X] {G : SimpleGraph X} (hG : G.IsClopenNeighborPreserving)
    (hfin : ∀ x : X, (G.neighborSet x).Finite) : IsClosed G.adjSet := by
  rw [← isOpen_compl_iff, isOpen_prod_iff]; intro x y hxy
  obtain ⟨V, hVc, hyV, hVsub⟩ := exists_isClopen_mem_of_isOpen (hfin x).isClosed.isOpen_compl
    (show y ∈ (G.neighborSet x)ᶜ by simpa [mem_adjSet] using hxy)
  exact ⟨(G.neighborSetUnion V)ᶜ, V, (hG hVc).compl.isOpen, hVc.isOpen,
    fun ⟨z, hzV, hzx⟩ ↦ hVsub hzV hzx.symm, hyV,
    fun ⟨_, y'⟩ ⟨hx'U, hy'V⟩ hadj ↦ hx'U ⟨y', hy'V, (mem_adjSet.mp hadj).symm⟩⟩

/-- Every locally finite continuous graph on a Hausdorff space has closed `G.adjSet`. -/
theorem IsContinuousGraph.isClosed_adjSet [TopologicalSpace X] [T2Space X] {G : SimpleGraph X}
    (hG : G.IsContinuousGraph) (hfin : ∀ x : X, (G.neighborSet x).Finite) : IsClosed G.adjSet := by
  have := hG.zeroDimensionalSpace; exact hG.isClopenNeighborPreserving.isClosed_adjSet hfin

/-- Bounded-degree specialization of `SimpleGraph.IsContinuousGraph.isClosed_adjSet`. -/
theorem IsContinuousGraph.isClosed_adjSet_of_hasBoundedDegree [TopologicalSpace X] [T2Space X]
    {G : SimpleGraph X} (hG : G.IsContinuousGraph) {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) :
    IsClosed G.adjSet := hG.isClosed_adjSet hΔ.finite_neighborSet

/-- Every locally finite continuous graph on a second-countable Hausdorff `OpensMeasurableSpace`
is a Borel graph (`G.IsBorelGraph`). -/
theorem IsContinuousGraph.isBorelGraph [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {G : SimpleGraph X}
    (hG : G.IsContinuousGraph) (hfin : ∀ x : X, (G.neighborSet x).Finite) : G.IsBorelGraph :=
  isBorelGraph_iff.mpr (hG.isClosed_adjSet hfin).measurableSet

/-- Bounded-degree specialization of `SimpleGraph.IsContinuousGraph.isBorelGraph`. -/
theorem IsContinuousGraph.isBorelGraph_of_hasBoundedDegree [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {G : SimpleGraph X}
    (hG : G.IsContinuousGraph) {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) : G.IsBorelGraph :=
  hG.isBorelGraph hΔ.finite_neighborSet

/-- Every locally finite continuous graph on a second-countable Hausdorff `OpensMeasurableSpace`
is a locally finite Borel graph. -/
theorem IsContinuousGraph.isLocallyFiniteBorelGraph [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {G : SimpleGraph X}
    (hG : G.IsContinuousGraph) (hfin : ∀ x : X, (G.neighborSet x).Finite) :
    G.IsLocallyFiniteBorelGraph :=
  isLocallyFiniteBorelGraph_iff.mpr ⟨hG.isBorelGraph hfin, hfin⟩
end ClopenNeighborPreservation
end SimpleGraph

namespace Descriptive
section CountableClopenBasisAndLexOrder
variable {X : Type*}

/-- Open lexicographic strict order `Descriptive.ClopenLexLT B x y` induced by `B : ℕ → Set X`. -/
def ClopenLexLT (B : ℕ → Set X) (x y : X) : Prop :=
  ∃ n : ℕ, (∀ m < n, (x ∈ B m ↔ y ∈ B m)) ∧ x ∉ B n ∧ y ∈ B n

lemma clopenLexLT_def (B : ℕ → Set X) (x y : X) :
    ClopenLexLT B x y = (∃ n : ℕ, (∀ m < n, (x ∈ B m ↔ y ∈ B m)) ∧ x ∉ B n ∧ y ∈ B n) := rfl

lemma clopenLexLT_iff {B : ℕ → Set X} {x y : X} :
    ClopenLexLT B x y ↔ ∃ n : ℕ, (∀ m < n, (x ∈ B m ↔ y ∈ B m)) ∧ x ∉ B n ∧ y ∈ B n := Iff.rfl

lemma clopenLexLT_irrefl (B : ℕ → Set X) (x : X) : ¬ ClopenLexLT B x x :=
  fun ⟨_, _, hx₁, hx₂⟩ ↦ hx₁ hx₂

lemma clopenLexLT_trans {B : ℕ → Set X} {x y z : X} (hxy : ClopenLexLT B x y)
    (hyz : ClopenLexLT B y z) : ClopenLexLT B x z := by
  rcases hxy with ⟨n₁, h₁, hx₁, hy₁⟩; rcases hyz with ⟨n₂, h₂, hy₂, hz₂⟩
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact ⟨n₁, fun m hm ↦ (h₁ m hm).trans (h₂ m (hm.trans hlt)), hx₁, (h₂ n₁ hlt).mp hy₁⟩
  · exact False.elim (hy₂ hy₁)
  · exact ⟨n₂, fun m hm ↦ (h₁ m (hm.trans hgt)).trans (h₂ m hm),
      fun hx₂ ↦ hy₂ ((h₁ n₂ hgt).mp hx₂), hz₂⟩

/-- If `B : ℕ → Set X` is a topological basis of a `T2Space`, `ClopenLexLT B` is a strict total
order on `X`. -/
theorem isStrictTotalOrder_clopenLexLT [TopologicalSpace X] [T2Space X] {B : ℕ → Set X}
    (hB_basis : IsTopologicalBasis (Set.range B)) :
    IsStrictTotalOrder X (ClopenLexLT B) where
  trichotomous x y hxy hyx := by
    classical
    by_contra hne
    obtain ⟨_, ⟨n, rfl⟩, hxBn, hBn_sub⟩ :=
      hB_basis.exists_subset_of_mem_open (show x ∈ ({y}ᶜ : Set X) from hne) isOpen_compl_singleton
    have hex : ∃ k : ℕ, ¬ (x ∈ B k ↔ y ∈ B k) := ⟨n, fun hiff ↦ hBn_sub (hiff.mp hxBn) rfl⟩
    let n₀ := Nat.find hex
    have hmin : ∀ m < n₀, (x ∈ B m ↔ y ∈ B m) := fun m hm ↦
      Classical.not_not.mp (Nat.find_min hex hm)
    have hspec : ¬ (x ∈ B n₀ ↔ y ∈ B n₀) := Nat.find_spec hex
    by_cases hx₀ : x ∈ B n₀
    · exact hyx ⟨n₀, fun m hm ↦ (hmin m hm).symm,
        fun hy₀ ↦ hspec ⟨fun _ ↦ hy₀, fun _ ↦ hx₀⟩, hx₀⟩
    · exact hxy ⟨n₀, hmin, hx₀, by_contra fun hy₀ ↦
        hspec ⟨fun h ↦ False.elim (hx₀ h), fun h ↦ False.elim (hy₀ h)⟩⟩
  irrefl := clopenLexLT_irrefl B
  trans _ _ _ := clopenLexLT_trans

/-- Clopen box witness for `ClopenLexLT B`. -/
theorem exists_isClopen_clopenLexLT [TopologicalSpace X] {B : ℕ → Set X}
    (hB : ∀ n : ℕ, IsClopen (B n)) {x y : X} (hxy : ClopenLexLT B x y) :
    ∃ Ux Uy : Set X, IsClopen Ux ∧ IsClopen Uy ∧ x ∈ Ux ∧ y ∈ Uy ∧
      ∀ x' ∈ Ux, ∀ y' ∈ Uy, ClopenLexLT B x' y' := by
  classical
  rcases hxy with ⟨n, hpre, hx, hy⟩
  let piece : X → ℕ → Set X := fun z m ↦ if z ∈ B m then B m else (B m)ᶜ
  have hpc (z : X) (m : ℕ) : IsClopen (piece z m) := by
    by_cases hz : z ∈ B m <;> simp [piece, hz, hB m, (hB m).compl]
  have hpm (z : X) (m : ℕ) : z ∈ piece z m := by by_cases hz : z ∈ B m <;> simp [piece, hz]
  have hpiff (z z' : X) (m : ℕ) (hz' : z' ∈ piece z m) : z' ∈ B m ↔ z ∈ B m := by
    by_cases hz : z ∈ B m <;> simp_all [piece]
  refine ⟨(⋂ m ∈ Finset.range n, piece x m) ∩ (B n)ᶜ, (⋂ m ∈ Finset.range n, piece y m) ∩ B n,
    ((Finset.range n).finite_toSet.isClopen_biInter fun m _ ↦ hpc x m).inter (hB n).compl,
    ((Finset.range n).finite_toSet.isClopen_biInter fun m _ ↦ hpc y m).inter (hB n),
    ⟨mem_iInter₂.mpr fun m _ ↦ hpm x m, hx⟩, ⟨mem_iInter₂.mpr fun m _ ↦ hpm y m, hy⟩,
    fun x' hx' y' hy' ↦ ⟨n, fun m hm ↦ ?_, hx'.2, hy'.2⟩⟩
  have hm_mem : m ∈ Finset.range n := Finset.mem_range.mpr hm
  exact (hpiff x x' m (mem_iInter₂.mp hx'.1 m hm_mem)).trans
    ((hpre m hm).trans (hpiff y y' m (mem_iInter₂.mp hy'.1 m hm_mem)).symm)
end CountableClopenBasisAndLexOrder
end Descriptive

namespace SimpleGraph
section BernshteynColoringAndMIS
open Descriptive
variable {X : Type*}

/-- Every vertex of finite degree in a clopen-neighbor-preserving graph on a Hausdorff
zero-dimensional space admits a clopen `G`-independent neighborhood. -/
theorem IsClopenNeighborPreserving.exists_isClopen_mem_isIndepSet [TopologicalSpace X] [T2Space X]
    [ZeroDimensionalSpace X] {G : SimpleGraph X} (hG : G.IsClopenNeighborPreserving) {x : X}
    (hfin : (G.neighborSet x).Finite) :
    ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ G.IsIndepSet U := by
  have : Finite (G.neighborSet x) := hfin.to_subtype
  choose W hWc hyW hWx using fun y : G.neighborSet x ↦
    exists_isClopen_mem_of_isOpen (x := y.val) (U := {x}ᶜ) isOpen_compl_singleton y.property.ne'
  let V : Set X := ⋃ y : G.neighborSet x, W y
  have hVc : IsClopen V := isClopen_iUnion_of_finite hWc
  exact ⟨{z : X | G.neighborSet z ⊆ V} ∩ Vᶜ,
    (hG.isClopen_setOf_neighborSet_subset hVc).inter hVc.compl,
    ⟨fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hyW ⟨z, hz⟩⟩,
      fun hx ↦ let ⟨y, hxy⟩ := mem_iUnion.mp hx; hWx y hxy rfl⟩,
    fun _ hu _ hv _ hadj ↦ hv.2 (hu.1 hadj)⟩

/-- Continuous-graph wrapper for `exists_isClopen_mem_isIndepSet`. -/
theorem IsContinuousGraph.exists_isClopen_mem_isIndepSet [TopologicalSpace X] [T2Space X]
    {G : SimpleGraph X} (hG : G.IsContinuousGraph) {x : X} (hfin : (G.neighborSet x).Finite) :
    ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ G.IsIndepSet U := by
  have := hG.zeroDimensionalSpace
  exact hG.isClopenNeighborPreserving.exists_isClopen_mem_isIndepSet hfin

/-- **Bernshteyn's locally constant `ℕ`-coloring theorem**: every locally finite continuous graph
on a second-countable Hausdorff space admits a locally constant proper `ℕ`-coloring. -/
theorem IsContinuousGraph.exists_locallyConstant_coloring_nat [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] {G : SimpleGraph X} (hG : G.IsContinuousGraph)
    (hfin : ∀ x : X, (G.neighborSet x).Finite) :
    ∃ d : X → ℕ, IsLocallyConstant d ∧ ∀ ⦃x y : X⦄, G.Adj x y → d x ≠ d y := by
  classical
  have := hG.zeroDimensionalSpace
  obtain ⟨B, hBc, hB_basis, _⟩ := exists_countable_isClopen_basis X
  let U : ℕ → Set X := fun n ↦ if G.IsIndepSet (B n) then B n else ∅
  have hUc (n : ℕ) : IsClopen (U n) := by
    by_cases h : G.IsIndepSet (B n) <;> simp [U, h, hBc n, isClopen_empty]
  have hU_indep (n : ℕ) : G.IsIndepSet (U n) := by
    by_cases h : G.IsIndepSet (B n)
    · simp [U, h]
    · simp only [U, h, ↓reduceIte]; exact fun _ hx ↦ hx.elim
  have hcov (x : X) : ∃ n : ℕ, x ∈ U n := by
    obtain ⟨W, hWc, hxW, hWi⟩ := hG.exists_isClopen_mem_isIndepSet (hfin x)
    obtain ⟨_, ⟨n, rfl⟩, hxBn, hBnW⟩ := hB_basis.exists_subset_of_mem_open hxW hWc.isOpen
    exact ⟨n, by simp [U, hWi.mono hBnW, hxBn]⟩
  let d : X → ℕ := fun x ↦ Nat.find (hcov x)
  have hd_pre (n : ℕ) : d ⁻¹' {n} = U n \ ⋃ k < n, U k := by
    ext x
    simp only [d, mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_iUnion, exists_prop]
    exact ⟨fun h ↦ h ▸ ⟨Nat.find_spec (hcov x), fun ⟨k, hk, hxk⟩ ↦ Nat.find_min (hcov x) hk hxk⟩,
      fun ⟨hxU, hlt⟩ ↦ le_antisymm (Nat.find_min' (hcov x) hxU)
        (not_lt.mp fun hn ↦ hlt ⟨_, hn, Nat.find_spec (hcov x)⟩)⟩
  exact ⟨d, IsLocallyConstant.iff_isOpen_fiber.mpr fun n ↦ hd_pre n ▸
    ((hUc n).diff ((finite_lt_nat n).isClopen_biUnion fun k _ ↦ hUc k)).isOpen,
    fun x y hadj heq ↦ hU_indep (d x) (Nat.find_spec (hcov x))
      (heq ▸ Nat.find_spec (hcov y)) hadj.ne hadj⟩

/-- Bounded-degree specialization of `exists_locallyConstant_coloring_nat`. -/
theorem IsContinuousGraph.exists_locallyConstant_coloring_nat_of_hasBoundedDegree
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {G : SimpleGraph X}
    (hG : G.IsContinuousGraph) {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) :
    ∃ d : X → ℕ, IsLocallyConstant d ∧ ∀ ⦃x y : X⦄, G.Adj x y → d x ≠ d y :=
  hG.exists_locallyConstant_coloring_nat hΔ.finite_neighborSet

/-- **Bernshteyn's continuous `ℕ`-coloring theorem**: every locally finite continuous graph on a
second-countable Hausdorff space admits a continuous proper `ℕ`-coloring. -/
theorem IsContinuousGraph.exists_continuous_coloring_nat [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] {G : SimpleGraph X} (hG : G.IsContinuousGraph)
    (hfin : ∀ x : X, (G.neighborSet x).Finite) :
    ∃ d : X → ℕ, Continuous d ∧ ∀ ⦃x y : X⦄, G.Adj x y → d x ≠ d y :=
  let ⟨d, hd_lc, hd_prop⟩ := hG.exists_locallyConstant_coloring_nat hfin
  ⟨d, hd_lc.continuous, hd_prop⟩

/-- Bounded-degree specialization of `exists_continuous_coloring_nat`. -/
theorem IsContinuousGraph.exists_continuous_coloring_nat_of_hasBoundedDegree [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] {G : SimpleGraph X} (hG : G.IsContinuousGraph)
    {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) :
    ∃ d : X → ℕ, Continuous d ∧ ∀ ⦃x y : X⦄, G.Adj x y → d x ≠ d y :=
  hG.exists_continuous_coloring_nat hΔ.finite_neighborSet

private def clopenMISStage (G : SimpleGraph X) (C : ℕ → Set X) : ℕ → Set X
  | 0 => ∅
  | n + 1 => clopenMISStage G C n ∪ (C n \ G.neighborSetUnion (clopenMISStage G C n))

private lemma clopenMISStage_mono (G : SimpleGraph X) (C : ℕ → Set X) :
    Monotone (clopenMISStage G C) := monotone_nat_of_le_succ fun _ ↦ subset_union_left

private lemma isClopen_clopenMISStage [TopologicalSpace X] {G : SimpleGraph X}
    (hG : G.IsClopenNeighborPreserving) {C : ℕ → Set X} (hC : ∀ n : ℕ, IsClopen (C n)) :
    ∀ n : ℕ, IsClopen (clopenMISStage G C n)
  | 0 => isClopen_empty
  | n + 1 =>
    let ih := isClopen_clopenMISStage hG hC n; ih.union ((hC n).diff (hG ih))

private lemma isIndepSet_clopenMISStage {G : SimpleGraph X} {C : ℕ → Set X}
    (hC_indep : ∀ n : ℕ, G.IsIndepSet (C n)) : ∀ n : ℕ, G.IsIndepSet (clopenMISStage G C n)
  | 0 => fun _ hx ↦ hx.elim
  | n + 1 => fun u hu v hv hne hadj ↦ by
    rcases hu with huS | ⟨huC, huN⟩ <;> rcases hv with hvS | ⟨hvC, hvN⟩
    exacts [isIndepSet_clopenMISStage hC_indep n huS hvS hne hadj, hvN ⟨u, huS, hadj⟩,
      huN ⟨v, hvS, hadj.symm⟩, hC_indep n huC hvC hne hadj]

private lemma clopenMISStage_subset_biUnion (G : SimpleGraph X) (C : ℕ → Set X) :
    ∀ n : ℕ, clopenMISStage G C n ⊆ ⋃ k < n, C k
  | 0 => by simp [clopenMISStage]
  | n + 1 => union_subset
      ((clopenMISStage_subset_biUnion G C n).trans fun _ hx ↦
        let ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx; mem_iUnion₂.mpr ⟨k, Nat.lt_succ_of_lt hk, hxk⟩)
      (sdiff_subset.trans fun _ hx ↦ mem_iUnion₂.mpr ⟨n, Nat.lt_succ_self n, hx⟩)

/-- **Bernshteyn's clopen maximal independent set theorem**: every locally finite continuous graph
on a second-countable Hausdorff space admits a clopen maximal `G`-independent set `I`. -/
theorem IsContinuousGraph.exists_isClopen_maximal_isIndepSet [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] {G : SimpleGraph X} (hG : G.IsContinuousGraph)
    (hfin : ∀ x : X, (G.neighborSet x).Finite) :
    ∃ I : Set X, IsClopen I ∧ G.IsIndepSet I ∧ ∀ x : X, x ∉ I → ∃ y ∈ I, G.Adj x y := by
  obtain ⟨d, hd_lc, hd_prop⟩ := hG.exists_locallyConstant_coloring_nat hfin
  let C : ℕ → Set X := fun n ↦ d ⁻¹' {n}
  have hCc (n : ℕ) : IsClopen (C n) := hd_lc.isClopen_fiber n
  have hC_indep (n : ℕ) : G.IsIndepSet (C n) :=
    fun _ hx _ hy _ hadj ↦ hd_prop hadj (hx.trans hy.symm)
  let S := clopenMISStage G C
  have hSc : ∀ n : ℕ, IsClopen (S n) :=
    isClopen_clopenMISStage hG.isClopenNeighborPreserving hCc
  let I : Set X := ⋃ m : ℕ, S m
  have hI_inter (n : ℕ) : I ∩ C n = C n \ G.neighborSetUnion (S n) := by
    ext x; simp only [I, mem_inter_iff, mem_iUnion, Set.mem_sdiff]
    refine ⟨fun ⟨⟨m, hxm⟩, hxC⟩ ↦ ⟨hxC, ?_⟩,
      fun ⟨hxC, hxN⟩ ↦ ⟨⟨n + 1, Or.inr ⟨hxC, hxN⟩⟩, hxC⟩⟩
    have hdx : d x = n := hxC
    have hnot_le : ∀ k ≤ n, x ∉ S k := fun k hkn hxk ↦ by
      rcases mem_iUnion₂.mp (clopenMISStage_subset_biUnion G C k hxk) with ⟨j, hjk, hxj⟩
      have hdxj : d x = j := hxj; omega
    have hstab : ∀ m : ℕ, n + 1 ≤ m → x ∈ S m → x ∈ S (n + 1) := fun m hnm ↦ by
      induction m, hnm using Nat.le_induction with
      | base => exact id
      | succ m _ ih =>
        rintro (hxm | ⟨hxmC, -⟩)
        · exact ih hxm
        · have hdxm : d x = m := hxmC; omega
    rcases le_or_gt m n with hmn | hnm
    · exact False.elim (hnot_le m hmn hxm)
    · exact (hstab m hnm hxm).elim (fun hxn ↦ False.elim (hnot_le n le_rfl hxn)) And.right
  have hI_compl_inter (n : ℕ) : Iᶜ ∩ C n = C n ∩ G.neighborSetUnion (S n) := by
    ext x; simp only [mem_inter_iff, mem_compl_iff]
    refine ⟨fun ⟨hxI, hxC⟩ ↦ ⟨hxC, by_contra fun hxN ↦ ?_⟩, fun ⟨hxC, hxN⟩ ↦ ⟨fun hxI ↦ ?_, hxC⟩⟩
    · have hx_mem : x ∈ C n \ G.neighborSetUnion (S n) := ⟨hxC, hxN⟩
      rw [← hI_inter n] at hx_mem; exact hxI hx_mem.1
    · have hx_mem : x ∈ I ∩ C n := ⟨hxI, hxC⟩
      rw [hI_inter n] at hx_mem; exact hx_mem.2 hxN
  have hI_clopen : IsClopen I := by
    refine ⟨isOpen_compl_iff.mp ?_, isOpen_iUnion fun m ↦ (hSc m).isOpen⟩
    rw [show Iᶜ = ⋃ n : ℕ, Iᶜ ∩ C n by ext x; simp [C]]
    exact isOpen_iUnion fun n ↦ (hI_compl_inter n) ▸
      (hCc n).isOpen.inter (hG.isClopen_neighborSetUnion (hSc n)).isOpen
  have hI_indep : G.IsIndepSet I := fun u hu v hv hne hadj ↦ by
    rcases mem_iUnion.mp hu with ⟨m₁, hu₁⟩; rcases mem_iUnion.mp hv with ⟨m₂, hv₂⟩
    exact isIndepSet_clopenMISStage hC_indep (max m₁ m₂)
      (clopenMISStage_mono G C (le_max_left m₁ m₂) hu₁)
      (clopenMISStage_mono G C (le_max_right m₁ m₂) hv₂) hne hadj
  refine ⟨I, hI_clopen, hI_indep, fun x hxI ↦ ?_⟩
  have hx_mem : x ∈ C (d x) ∩ G.neighborSetUnion (S (d x)) := by
    rw [← hI_compl_inter (d x)]; exact ⟨hxI, rfl⟩
  rcases mem_neighborSetUnion.mp hx_mem.2 with ⟨y, hyS, hyx⟩
  exact ⟨y, mem_iUnion.mpr ⟨d x, hyS⟩, hyx.symm⟩

/-- Bounded-degree specialization of `exists_isClopen_maximal_isIndepSet`. -/
theorem IsContinuousGraph.exists_isClopen_maximal_isIndepSet_of_hasBoundedDegree
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {G : SimpleGraph X}
    (hG : G.IsContinuousGraph) {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) :
    ∃ I : Set X, IsClopen I ∧ G.IsIndepSet I ∧ ∀ x : X, x ∉ I → ∃ y ∈ I, G.Adj x y :=
  hG.exists_isClopen_maximal_isIndepSet hΔ.finite_neighborSet
end BernshteynColoringAndMIS

section ContinuousDegreeAndPowerGraphs
open Descriptive
variable {X : Type*}

/-- A graph `G` on `X` has **continuous degree** (`G.HasContinuousDegree`) if every vertex has
finite degree and `x ↦ (G.neighborSet x).ncard` is locally constant on `X`. -/
def HasContinuousDegree [TopologicalSpace X] (G : SimpleGraph X) : Prop :=
  (∀ x : X, (G.neighborSet x).Finite) ∧ IsLocallyConstant (fun x : X ↦ (G.neighborSet x).ncard)

lemma hasContinuousDegree_def [TopologicalSpace X] (G : SimpleGraph X) :
    G.HasContinuousDegree = ((∀ x : X, (G.neighborSet x).Finite) ∧
      IsLocallyConstant (fun x : X ↦ (G.neighborSet x).ncard)) := rfl

lemma hasContinuousDegree_iff [TopologicalSpace X] {G : SimpleGraph X} :
    G.HasContinuousDegree ↔ (∀ x : X, (G.neighborSet x).Finite) ∧
      IsLocallyConstant (fun x : X ↦ (G.neighborSet x).ncard) := Iff.rfl

lemma HasContinuousDegree.finite_neighborSet [TopologicalSpace X] {G : SimpleGraph X}
    (hdeg : G.HasContinuousDegree) (x : X) : (G.neighborSet x).Finite := hdeg.1 x

lemma HasContinuousDegree.isLocallyConstant_ncard [TopologicalSpace X] {G : SimpleGraph X}
    (hdeg : G.HasContinuousDegree) :
    IsLocallyConstant (fun x : X ↦ (G.neighborSet x).ncard) := hdeg.2

/-- Every `Δ`-regular locally finite graph has continuous degree. -/
theorem hasContinuousDegree_of_ncard_eq [TopologicalSpace X] {G : SimpleGraph X} {Δ : ℕ}
    (hreg : ∀ x : X, (G.neighborSet x).Finite ∧ (G.neighborSet x).ncard = Δ) :
    G.HasContinuousDegree :=
  ⟨fun x ↦ (hreg x).1,
    IsLocallyConstant.of_constant _ fun x y ↦ ((hreg x).2).trans ((hreg y).2).symm⟩

lemma hasContinuousDegree_bot [TopologicalSpace X] : (⊥ : SimpleGraph X).HasContinuousDegree :=
  hasContinuousDegree_of_ncard_eq (Δ := 0) fun _ ↦ ⟨by simp, by simp⟩

lemma hasContinuousDegree_of_discreteTopology [TopologicalSpace X] [DiscreteTopology X]
    {G : SimpleGraph X} (hfin : ∀ x : X, (G.neighborSet x).Finite) : G.HasContinuousDegree :=
  ⟨hfin, IsLocallyConstant.of_discrete _⟩

private lemma exists_pairwiseDisjoint_isClopen_of_injective [TopologicalSpace X] [T2Space X]
    [ZeroDimensionalSpace X] {ι : Type*} [Finite ι] {p : ι → X} (hp : Function.Injective p) :
    ∃ W : ι → Set X, (∀ i : ι, IsClopen (W i)) ∧ (∀ i : ι, p i ∈ W i) ∧
      Pairwise (Disjoint on W) := by
  classical
  cases nonempty_fintype ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  choose D hDc hpD hD_sub using fun i : ι ↦ exists_isClopen_mem_of_isOpen
    (((Set.toFinite _).image p).isClosed.isOpen_compl : IsOpen (p '' ({i}ᶜ : Set ι))ᶜ)
    (fun ⟨_, hj, hjp⟩ ↦ hj (hp hjp))
  let W : ι → Set X := fun i ↦ D i \ ⋃ (j : ι) (_ : e j < e i), D j
  have hWc (i : ι) : IsClopen (W i) := (hDc i).diff (isClopen_iUnion_of_finite fun j ↦ by
    by_cases h : e j < e i
    · simpa [h] using hDc j
    · simp [h, isClopen_empty])
  refine ⟨W, hWc, fun i ↦ ⟨hpD i, fun hx ↦ ?_⟩, fun i j hij ↦
    (lt_or_gt_of_ne (e.injective.ne hij)).elim
      (fun hlt ↦ Set.disjoint_left.mpr fun _ hzi hzj ↦ hzj.2 (mem_iUnion₂.mpr ⟨i, hlt, hzi.1⟩))
      (fun hgt ↦ Set.disjoint_left.mpr fun _ hzi hzj ↦ hzi.2 (mem_iUnion₂.mpr ⟨j, hgt, hzj.1⟩))⟩
  rcases mem_iUnion₂.mp hx with ⟨j, hji, hDj⟩
  exact hD_sub j hDj ⟨i, fun h ↦ (ne_of_lt hji) (h ▸ rfl), rfl⟩

private lemma existsUnique_mem_inter_of_ncard_eq {ι : Type*} [Fintype ι] {S : Set X}
    (hS_fin : S.Finite) (hcard : S.ncard = Fintype.card ι) {V : ι → Set X}
    (hdisj : Pairwise (Disjoint on V)) (hsub : S ⊆ ⋃ i : ι, V i)
    (hne : ∀ i : ι, (S ∩ V i).Nonempty) (i : ι) : ∃! y : X, y ∈ S ∧ y ∈ V i := by
  classical
  obtain ⟨y₀, hy₀⟩ := hne i
  refine ⟨y₀, hy₀, fun y₁ hy₁ ↦ by_contra fun hne_y ↦ ?_⟩
  let hfin_j : ∀ j : ι, (S ∩ V j).Finite := fun j ↦ hS_fin.subset inter_subset_left
  let F : ι → Finset X := fun j ↦ (hfin_j j).toFinset
  have hF_disj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint F :=
    fun j₁ _ j₂ _ hj ↦ Finset.disjoint_left.mpr fun _ hz₁ hz₂ ↦ Set.disjoint_left.mp (hdisj hj)
      (((hfin_j j₁).mem_toFinset.mp hz₁).2) (((hfin_j j₂).mem_toFinset.mp hz₂).2)
  have hbiU : Finset.univ.biUnion F = hS_fin.toFinset := by
    ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, Finite.mem_toFinset,
      mem_inter_iff]
    exact ⟨fun ⟨_, hzS, _⟩ ↦ hzS, fun hzS ↦ let ⟨j, hzj⟩ := mem_iUnion.mp (hsub hzS); ⟨j, hzS, hzj⟩⟩
  have hsum : ∑ j : ι, (F j).card = Fintype.card ι := by
    rw [← Finset.card_biUnion hF_disj, hbiU, ← Set.ncard_eq_toFinset_card S hS_fin, hcard]
  have hge1 : ∀ j : ι, 1 ≤ (F j).card := fun j ↦
    let ⟨w, hw⟩ := hne j; Finset.card_pos.mpr ⟨w, (hfin_j j).mem_toFinset.mpr hw⟩
  have hge2 : 2 ≤ (F i).card := (Finset.card_pair hne_y).symm.trans_le (Finset.card_le_card
    fun z hz ↦ (hfin_j i).mem_toFinset.mpr ((Finset.mem_insert.mp hz).elim (· ▸ hy₁)
      fun h ↦ Finset.mem_singleton.mp h ▸ hy₀))
  have hsplit := (Finset.add_sum_erase Finset.univ (fun j ↦ (F j).card) (Finset.mem_univ i)).symm
  have herase : Fintype.card ι - 1 ≤ ∑ j ∈ Finset.univ.erase i, (F j).card := by
    calc Fintype.card ι - 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by simp [Finset.card_erase_of_mem]
      _ ≤ ∑ j ∈ Finset.univ.erase i, (F j).card := Finset.sum_le_sum fun j _ ↦ hge1 j
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  omega

/-- **Local continuous neighbor parametrization**: around any `x` with `(G.neighborSet x).ncard = k`
in a continuous graph `G` of continuous degree on a Hausdorff space `X`, `G.neighborSet` is
parametrized on a clopen `U ∋ x` by `k` continuous maps `ν i : U → X` into pairwise disjoint
clopen sets `V i` disjoint from `U`. -/
theorem IsContinuousGraph.exists_local_continuous_neighbor_selectors [TopologicalSpace X]
    [T2Space X] {G : SimpleGraph X} (hG : G.IsContinuousGraph) (hdeg : G.HasContinuousDegree)
    (x : X) {k : ℕ} (hk : (G.neighborSet x).ncard = k) :
    ∃ (U : Set X) (V : Fin k → Set X) (ν : Fin k → U → X),
      IsClopen U ∧ x ∈ U ∧ (∀ i : Fin k, IsClopen (V i)) ∧ Pairwise (Disjoint on V) ∧
      (∀ i : Fin k, Disjoint U (V i)) ∧ (∀ i : Fin k, Continuous (ν i)) ∧
      ∀ u : U, (∀ i : Fin k, ν i u ∈ V i) ∧ Function.Injective (fun i : Fin k ↦ ν i u) ∧
        G.neighborSet u.val = Set.range (fun i : Fin k ↦ ν i u) := by
  classical
  have := hG.zeroDimensionalSpace
  let Nfin := hdeg.finite_neighborSet x
  let e : Fin k ≃ Nfin.toFinset :=
    (Finset.equivFinOfCardEq (by rw [← Set.ncard_eq_toFinset_card _ Nfin, hk])).symm
  let p : Option (Fin k) → X | none => x | some i => (e i).val
  have hp_inj : Function.Injective p := by
    rintro (_ | i) (_ | j) hpij
    exacts [rfl, False.elim ((Nfin.mem_toFinset.mp (e j).property).ne hpij),
      False.elim ((Nfin.mem_toFinset.mp (e i).property).ne' hpij),
      congrArg some (e.injective (Subtype.ext hpij))]
  obtain ⟨W, hWc, hpW, hW_disj⟩ := exists_pairwiseDisjoint_isClopen_of_injective hp_inj
  let V : Fin k → Set X := fun i ↦ W (some i)
  have hVc (i : Fin k) : IsClopen (V i) := hWc (some i)
  have hV_disj : Pairwise (Disjoint on V) :=
    fun _ _ hij ↦ hW_disj (Option.some_injective _ |>.ne hij)
  let U : Set X := W none ∩ {z : X | (G.neighborSet z).ncard = k} ∩
    {z : X | G.neighborSet z ⊆ ⋃ i : Fin k, V i} ∩ ⋂ i : Fin k, G.neighborSetUnion (V i)
  have hUc : IsClopen U :=
    (((hWc none).inter (hdeg.isLocallyConstant_ncard.isClopen_fiber k)).inter
      (hG.isClopen_setOf_neighborSet_subset (isClopen_iUnion_of_finite hVc))).inter
      (isClopen_iInter_of_finite fun i ↦ hG.isClopen_neighborSetUnion (hVc i))
  have hxU : x ∈ U := ⟨⟨⟨hpW none, hk⟩, fun y hy ↦ mem_iUnion.mpr
      ⟨e.symm ⟨y, Nfin.mem_toFinset.mpr hy⟩,
        by simpa [V, p] using hpW (some (e.symm ⟨y, Nfin.mem_toFinset.mpr hy⟩))⟩⟩,
    mem_iInter.mpr fun i ↦ ⟨p (some i), hpW (some i), (Nfin.mem_toFinset.mp (e i).property).symm⟩⟩
  have hUV_disj (i : Fin k) : Disjoint U (V i) :=
    (hW_disj (by simp)).mono_left
      (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))
  have hex_uniq (u : U) (i : Fin k) : ∃! y : X, y ∈ G.neighborSet u.val ∧ y ∈ V i :=
    existsUnique_mem_inter_of_ncard_eq (hdeg.finite_neighborSet u.val)
      (by rw [Fintype.card_fin]; exact u.property.1.1.2) hV_disj u.property.1.2
      (fun j ↦ let ⟨w, hwV, hwu⟩ := mem_neighborSetUnion.mp (mem_iInter.mp u.property.2 j);
        ⟨w, hwu.symm, hwV⟩) i
  let ν : Fin k → U → X := fun i u ↦ Classical.choose (hex_uniq u i)
  have hν_spec (i : Fin k) (u : U) : ν i u ∈ G.neighborSet u.val ∧ ν i u ∈ V i :=
    (Classical.choose_spec (hex_uniq u i)).1
  have hν_eq (i : Fin k) (u : U) {y : X} (hyN : y ∈ G.neighborSet u.val) (hyV : y ∈ V i) :
      y = ν i u := (Classical.choose_spec (hex_uniq u i)).2 y ⟨hyN, hyV⟩
  have hν_cont (i : Fin k) : Continuous (ν i) := by
    rw [continuous_def]; intro O hOo; rw [isOpen_iff_forall_mem_open]; intro u₀ hu₀O
    obtain ⟨C, hCc, hyC, hCO⟩ :=
      exists_isClopen_mem_of_isOpen (hOo.inter (hVc i).isOpen) ⟨hu₀O, (hν_spec i u₀).2⟩
    refine ⟨(Subtype.val : U → X) ⁻¹' G.neighborSetUnion C, fun u hu ↦ ?_,
      (hG.isClopen_neighborSetUnion hCc).isOpen.preimage continuous_subtypeVal,
      ⟨ν i u₀, hyC, (hν_spec i u₀).1.symm⟩⟩
    rcases mem_neighborSetUnion.mp hu with ⟨w, hwC, hwu⟩
    have hw_eq : w = ν i u := hν_eq i u hwu.symm (hCO hwC).2
    change ν i u ∈ O; exact hw_eq ▸ (hCO hwC).1
  refine ⟨U, V, ν, hUc, hxU, hVc, hV_disj, hUV_disj, hν_cont, fun u ↦ ⟨fun i ↦ (hν_spec i u).2,
    fun i j hij ↦ by_contra fun hne ↦ ?_,
    Set.ext fun y ↦ ⟨fun hy ↦ let ⟨i, hyVi⟩ := mem_iUnion.mp (u.property.1.2 hy);
      ⟨i, (hν_eq i u hy hyVi).symm⟩, fun ⟨i, hi⟩ ↦ hi ▸ (hν_spec i u).1⟩⟩⟩
  have hij' : ν i u = ν j u := hij
  exact Set.disjoint_left.mp (hV_disj hne) (hν_spec i u).2 (hij'.symm ▸ (hν_spec j u).2)

/-- **Global continuous neighbor selectors for `Δ`-regular continuous graphs**: on a
second-countable Hausdorff space `X`, any `Δ`-regular continuous graph `G` admits global continuous
maps `ν : Fin Δ → X → X` enumerating `G.neighborSet x` injectively at every `x : X`. -/
theorem IsContinuousGraph.exists_continuous_neighbor_selectors_of_regular [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] {G : SimpleGraph X} (hG : G.IsContinuousGraph)
    {Δ : ℕ} (hreg : ∀ x : X, (G.neighborSet x).Finite ∧ (G.neighborSet x).ncard = Δ) :
    ∃ ν : Fin Δ → X → X, (∀ i : Fin Δ, Continuous (ν i)) ∧
      ∀ x : X, Function.Injective (fun i : Fin Δ ↦ ν i x) ∧
        Set.range (fun i : Fin Δ ↦ ν i x) = G.neighborSet x := by
  classical
  have := hG.zeroDimensionalSpace
  obtain ⟨B, hBc, hB_basis, _⟩ := exists_countable_isClopen_basis X
  let hsto : IsStrictTotalOrder X (ClopenLexLT B) := isStrictTotalOrder_clopenLexLT hB_basis
  let lo : LinearOrder X := @linearOrderOfSTO X (ClopenLexLT B) hsto (Classical.decRel _)
  have hScard (x : X) : ((hreg x).1.toFinset).card = Δ := by
    rw [← Set.ncard_eq_toFinset_card _ (hreg x).1, (hreg x).2]
  let emb : ∀ x : X, @OrderEmbedding (Fin Δ) X _ lo.toLE :=
    fun x ↦ @Finset.orderEmbOfFin X lo ((hreg x).1.toFinset) Δ (hScard x)
  let ν : Fin Δ → X → X := fun i x ↦ emb x i
  have hν_range (x : X) : Set.range (fun i : Fin Δ ↦ ν i x) = G.neighborSet x := by
    change Set.range (emb x) = G.neighborSet x
    rw [@Finset.range_orderEmbOfFin X lo ((hreg x).1.toFinset) Δ (hScard x), Finite.coe_toFinset]
  have hν_lt (x : X) {i j : Fin Δ} (hij : i < j) : ClopenLexLT B (ν i x) (ν j x) :=
    @OrderEmbedding.strictMono (Fin Δ) X _ lo.toPreorder (emb x) i j hij
  have hν_cont (i : Fin Δ) : Continuous (ν i) := by
    rw [continuous_def]; intro O hOo; rw [isOpen_iff_forall_mem_open]; intro x₀ hx₀O
    obtain ⟨C₀, hC₀c, hyC₀, hC₀O⟩ := exists_isClopen_mem_of_isOpen hOo hx₀O
    choose A B' hAc hB'c hA_mem hB'_mem hAB_lt using fun p : {p : Fin Δ × Fin Δ // p.1 < p.2} ↦
      exists_isClopen_clopenLexLT hBc (hν_lt x₀ p.property)
    let V : Fin Δ → Set X := fun j ↦ (if j = i then C₀ else Set.univ) ∩
      (⋂ (j₂ : Fin Δ) (h : j < j₂), A ⟨(j, j₂), h⟩) ∩
      (⋂ (j₁ : Fin Δ) (h : j₁ < j), B' ⟨(j₁, j), h⟩)
    have hVc (j : Fin Δ) : IsClopen (V j) := by
      have h0 : IsClopen (if j = i then C₀ else Set.univ) := by
        by_cases hji : j = i <;> simp [hji, hC₀c, isClopen_univ]
      refine (h0.inter (isClopen_iInter_of_finite fun j₂ ↦ ?_)).inter
        (isClopen_iInter_of_finite fun j₁ ↦ ?_)
      · by_cases h : j < j₂
        · simpa [h] using hAc ⟨(j, j₂), h⟩
        · simp [h, isClopen_univ]
      · by_cases h : j₁ < j
        · simpa [h] using hB'c ⟨(j₁, j), h⟩
        · simp [h, isClopen_univ]
    have hV_mem (j : Fin Δ) : ν j x₀ ∈ V j :=
      ⟨⟨by by_cases hji : j = i <;> simp [hji, hyC₀],
        mem_iInter₂.mpr fun j₂ h ↦ hA_mem ⟨(j, j₂), h⟩⟩,
        mem_iInter₂.mpr fun j₁ h ↦ hB'_mem ⟨(j₁, j), h⟩⟩
    have hV_ord {j₁ j₂ : Fin Δ} (h : j₁ < j₂) {a b : X} (ha : a ∈ V j₁) (hb : b ∈ V j₂) :
        ClopenLexLT B a b :=
      hAB_lt ⟨(j₁, j₂), h⟩ a (mem_iInter₂.mp ha.1.2 j₂ h) b (mem_iInter₂.mp hb.2 j₁ h)
    have hV_disj : Pairwise (Disjoint on V) := fun j₁ j₂ hj ↦
      (lt_or_gt_of_ne hj).elim
        (fun h ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ clopenLexLT_irrefl B z (hV_ord h hz₁ hz₂))
        (fun h ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ clopenLexLT_irrefl B z (hV_ord h hz₂ hz₁))
    let U : Set X :=
      {x : X | G.neighborSet x ⊆ ⋃ j : Fin Δ, V j} ∩ ⋂ j : Fin Δ, G.neighborSetUnion (V j)
    have hUc : IsClopen U :=
      (hG.isClopen_setOf_neighborSet_subset (isClopen_iUnion_of_finite hVc)).inter
        (isClopen_iInter_of_finite fun j ↦ hG.isClopen_neighborSetUnion (hVc j))
    have hx₀U : x₀ ∈ U := ⟨fun y hy ↦ by
        rw [← hν_range x₀] at hy; rcases hy with ⟨j, rfl⟩; exact mem_iUnion.mpr ⟨j, hV_mem j⟩,
      mem_iInter.mpr fun j ↦ ⟨ν j x₀, hV_mem j,
        ((hν_range x₀ ▸ ⟨j, rfl⟩ : ν j x₀ ∈ G.neighborSet x₀)).symm⟩⟩
    refine ⟨U, fun x hxU ↦ ?_, hUc.isOpen, hx₀U⟩
    have hex_j (j : Fin Δ) : ∃! y : X, y ∈ G.neighborSet x ∧ y ∈ V j :=
      existsUnique_mem_inter_of_ncard_eq (hreg x).1 (by rw [Fintype.card_fin]; exact (hreg x).2)
        hV_disj hxU.1 (fun m ↦ let ⟨w, hwV, hwx⟩ := mem_neighborSetUnion.mp (mem_iInter.mp hxU.2 m);
          ⟨w, hwx.symm, hwV⟩) j
    choose w hw using fun j : Fin Δ ↦ (hex_j j).exists
    have hw_eq : w = emb x := @Finset.orderEmbOfFin_unique X lo ((hreg x).1.toFinset) Δ (hScard x) w
      (fun j ↦ (hreg x).1.mem_toFinset.mpr (hw j).1) (fun _ _ hj ↦ hV_ord hj (hw _).2 (hw _).2)
    have hνi_eq : ν i x = w i := (congr_fun hw_eq i).symm
    exact hC₀O (hνi_eq ▸ by simpa using (hw i).2.1.1)
  exact ⟨ν, hν_cont, fun x ↦ ⟨(emb x).injective, hν_range x⟩⟩

/-- **Clopen induced subgraph permanence (`IsContinuousGraph`)**: if `G` is continuous and `A` is
clopen, then `G.induce A` is a continuous graph on `A`. -/
theorem IsContinuousGraph.induce_of_isClopen [TopologicalSpace X] {G : SimpleGraph X}
    (hG : G.IsContinuousGraph) {A : Set X} (hA : IsClopen A) :
    (G.induce A).IsContinuousGraph := by
  have := hG.zeroDimensionalSpace
  refine ⟨inferInstance, fun U hU ↦ ?_⟩
  have hU_img : IsClopen ((Subtype.val : A → X) '' U) :=
    ⟨hA.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hU.isClosed,
      hA.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hU.isOpen⟩
  have heq : (G.induce A).neighborSetUnion U =
      (Subtype.val : A → X) ⁻¹' G.neighborSetUnion ((Subtype.val : A → X) '' U) := by
    ext y; simp only [mem_neighborSetUnion, mem_preimage, mem_image]
    exact ⟨fun ⟨x, hxU, hadj⟩ ↦ ⟨x.val, ⟨x, hxU, rfl⟩, hadj⟩,
      fun ⟨_, ⟨x, hxU, rfl⟩, hadj⟩ ↦ ⟨x, hxU, hadj⟩⟩
  exact heq ▸ (hG.isClopen_neighborSetUnion hU_img).preimage continuous_subtypeVal

/-- **Clopen induced subgraph permanence (`HasContinuousDegree`)**: if `G` is a continuous graph
with continuous degree on a Hausdorff space `X` and `A` is clopen, then `G.induce A` has continuous
degree on `A`. -/
theorem HasContinuousDegree.induce_of_isClopen [TopologicalSpace X] [T2Space X]
    {G : SimpleGraph X} (hdeg : G.HasContinuousDegree) (hG : G.IsContinuousGraph) {A : Set X}
    (hA : IsClopen A) : (G.induce A).HasContinuousDegree := by
  classical
  have hfin_ind (u : A) : ((G.induce A).neighborSet u).Finite :=
    (hdeg.finite_neighborSet u.val).preimage Subtype.coe_injective.injOn
  have hncard_ind (u : A) :
      ((G.induce A).neighborSet u).ncard = (G.neighborSet u.val ∩ A).ncard := by
    have himg : (Subtype.val : A → X) '' (G.induce A).neighborSet u = G.neighborSet u.val ∩ A := by
      ext y; simp only [mem_image, mem_neighborSet, comap_adj, Function.Embedding.coe_subtype,
        mem_inter_iff]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ ⟨hz, z.property⟩, fun ⟨hy, hyA⟩ ↦ ⟨⟨y, hyA⟩, hy, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective]
  have hlc_ambient : IsLocallyConstant (fun x : X ↦ (G.neighborSet x ∩ A).ncard) := by
    rw [IsLocallyConstant.iff_exists_open]; intro x₀
    obtain ⟨U, _, ν, hUc, hx₀U, -, -, -, hν_cont, hν_spec⟩ :=
      hG.exists_local_continuous_neighbor_selectors hdeg x₀ rfl
    let u₀ : U := ⟨x₀, hx₀U⟩
    let W : Set U := ⋂ i : Fin (G.neighborSet x₀).ncard,
      if ν i u₀ ∈ A then (ν i) ⁻¹' A else (ν i) ⁻¹' Aᶜ
    have hWo : IsOpen W := isOpen_iInter_of_finite fun i ↦ by
      by_cases hi : ν i u₀ ∈ A <;> simp only [hi, ↓reduceIte]
      exacts [hA.isOpen.preimage (hν_cont i), hA.compl.isOpen.preimage (hν_cont i)]
    have hu₀W : u₀ ∈ W := mem_iInter.mpr fun i ↦ by by_cases hi : ν i u₀ ∈ A <;> simp [hi]
    refine ⟨(Subtype.val : U → X) '' W,
      hUc.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hWo, ⟨u₀, hu₀W, rfl⟩, ?_⟩
    rintro _ ⟨u, huW, rfl⟩
    have hiff (i : Fin (G.neighborSet x₀).ncard) : ν i u ∈ A ↔ ν i u₀ ∈ A := by
      have hi := mem_iInter.mp huW i; by_cases h₀ : ν i u₀ ∈ A <;> simp_all
    have hset (z : U) : G.neighborSet z.val ∩ A =
        (fun i : Fin (G.neighborSet x₀).ncard ↦ ν i z) '' {i | ν i z ∈ A} := by
      ext y; rw [(hν_spec z).2.2]; simp only [mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨⟨i, hi⟩, hyA⟩ ↦ ⟨i, hi ▸ hyA, hi⟩, fun ⟨i, hiA, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ hiA⟩⟩
    have heq_idx : {i : Fin (G.neighborSet x₀).ncard | ν i u ∈ A} =
        {i : Fin (G.neighborSet x₀).ncard | ν i u₀ ∈ A} := by ext i; exact hiff i
    rw [hset u, Set.ncard_image_of_injective _ (hν_spec u).2.1, heq_idx,
      ← Set.ncard_image_of_injective _ (hν_spec u₀).2.1, ← hset u₀]
  exact ⟨hfin_ind, (funext hncard_ind : (fun u : A ↦ ((G.induce A).neighborSet u).ncard) =
    (fun x : X ↦ (G.neighborSet x ∩ A).ncard) ∘ Subtype.val) ▸
    hlc_ambient.comp_continuous continuous_subtypeVal⟩

private lemma exists_indexed_neighbor_selectors [TopologicalSpace X] [T2Space X]
    {G : SimpleGraph X} (hG : G.IsContinuousGraph) (hdeg : G.HasContinuousDegree) (x : X) :
    ∃ (O : Set X) (hxO : x ∈ O) (V : G.neighborSet x → Set X) (ψ : G.neighborSet x → O → X),
      IsClopen O ∧ (∀ y : G.neighborSet x, IsClopen (V y) ∧ y.val ∈ V y) ∧
      Pairwise (Disjoint on V) ∧ (∀ y : G.neighborSet x, Continuous (ψ y)) ∧
      (∀ y : G.neighborSet x, ψ y ⟨x, hxO⟩ = y.val) ∧
      (∀ (z : O) (y : G.neighborSet x), ψ y z ∈ V y) ∧
      (∀ z : O, G.neighborSet z.val = Set.range (fun y : G.neighborSet x ↦ ψ y z)) := by
  classical
  obtain ⟨O, V₀, ν₀, hOc, hxO, hV₀c, hV₀_disj, -, hν₀_cont, hν₀_spec⟩ :=
    hG.exists_local_continuous_neighbor_selectors hdeg x rfl
  let z₀ : O := ⟨x, hxO⟩
  choose idx hidx using fun y : G.neighborSet x ↦
    ((hν₀_spec z₀).2.2 ▸ y.property : y.val ∈ Set.range (fun i ↦ ν₀ i z₀))
  have hidx_inj : Function.Injective idx := fun y₁ y₂ h ↦
    Subtype.ext (((hidx y₁).symm.trans (congrArg (fun i ↦ ν₀ i z₀) h)).trans (hidx y₂))
  have hidx_surj : Function.Surjective idx := fun i ↦
    let hi : ν₀ i z₀ ∈ G.neighborSet x := (hν₀_spec z₀).2.2.symm ▸ ⟨i, rfl⟩
    ⟨⟨ν₀ i z₀, hi⟩, (hν₀_spec z₀).2.1 (hidx ⟨ν₀ i z₀, hi⟩)⟩
  refine ⟨O, hxO, fun y ↦ V₀ (idx y), fun y ↦ ν₀ (idx y), hOc,
    fun y ↦ ⟨hV₀c (idx y), hidx y ▸ (hν₀_spec z₀).1 (idx y)⟩,
    fun _ _ hy ↦ hV₀_disj (hidx_inj.ne hy), fun y ↦ hν₀_cont (idx y), hidx,
    fun z y ↦ (hν₀_spec z).1 (idx y), fun z ↦ ?_⟩
  rw [(hν₀_spec z).2.2]; ext w; simp only [mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ let ⟨y, hy⟩ := hidx_surj i; ⟨y, hy ▸ hi⟩, fun ⟨y, hy⟩ ↦ ⟨idx y, hy⟩⟩

private lemma isPath_of_edist_eq_coe_length {G : SimpleGraph X} {u v : X} {n : ℕ}
    (p : G.Walk u v) (hed : G.edist u v = (n : ℕ∞)) (hlen : p.length = n) : p.IsPath := by
  classical
  have hbp_le : (n : ℕ∞) ≤ p.bypass.length := hed ▸ p.bypass.edist_le
  exact (p.length_le_bypass_length_iff.mp (hlen.le.trans (Nat.cast_le.mp hbp_le))) ▸ p.bypass_isPath

private lemma not_adj_of_edist_eq_succ_of_isAcyclic {G : SimpleGraph X} (hacyc : G.IsAcyclic)
    {x₀ z₁ z₂ : X} {r : ℕ} (hz₁ : G.edist x₀ z₁ = ((r + 1 : ℕ) : ℕ∞))
    (hz₂ : G.edist x₀ z₂ = ((r + 1 : ℕ) : ℕ∞)) : ¬ G.Adj z₁ z₂ := by
  classical
  intro hadj
  obtain ⟨p₁, hp₁_len⟩ := G.exists_walk_of_edist_eq_coe hz₁
  obtain ⟨p₂, hp₂_len⟩ := G.exists_walk_of_edist_eq_coe hz₂
  have hp₁_path : p₁.IsPath := isPath_of_edist_eq_coe_length p₁ hz₁ hp₁_len
  have hp₂_path : p₂.IsPath := isPath_of_edist_eq_coe_length p₂ hz₂ hp₂_len
  have hz₂_notMem : z₂ ∉ p₁.support := fun hmem ↦ by
    have := p₁.length_takeUntil_lt_length hmem hadj.ne'
    have := Nat.cast_le.mp (hz₂ ▸ (p₁.takeUntil z₂ hmem).edist_le); omega
  have hlen_eq : (p₁.concat hadj).length = p₂.length :=
      congrArg (fun q : G.Path x₀ z₂ ↦ q.val.length)
    ((hacyc.subsingleton_path x₀ z₂).elim ⟨p₁.concat hadj, hp₁_path.concat hz₂_notMem hadj⟩
      ⟨p₂, hp₂_path⟩)
  rw [Walk.length_concat, hp₁_len, hp₂_len] at hlen_eq; omega

private lemma existsUnique_adj_in_ball_of_isAcyclic {G : SimpleGraph X} (hacyc : G.IsAcyclic)
    {x₀ w : X} {r : ℕ} (hw : G.edist x₀ w = ((r + 1 : ℕ) : ℕ∞)) :
    ∃! p : {v : X | G.edist x₀ v ≤ (r : ℕ)}, G.Adj p.val w := by
  classical
  obtain ⟨q, hq_len⟩ := G.exists_walk_of_edist_eq_coe hw
  have hq_path : q.IsPath := isPath_of_edist_eq_coe_length q hw hq_len
  have hq_not_nil : ¬ q.Nil := fun hnil ↦ by have := Walk.length_eq_zero_iff.mpr hnil; omega
  have hp₀_ball : G.edist x₀ q.penultimate ≤ (r : ℕ) := by
    have hdrop : q.dropLast.length = r := by have := q.length_dropLast_add_one hq_not_nil; omega
    exact q.dropLast.edist_le.trans (by simp [hdrop])
  refine ⟨⟨q.penultimate, hp₀_ball⟩, q.adj_penultimate hq_not_nil, ?_⟩
  rintro ⟨p₁, hp₁_ball⟩ hp₁_adj; apply Subtype.ext
  have hp₁_le : G.edist x₀ p₁ ≤ (r : ℕ) := hp₁_ball
  have hne_top : G.edist x₀ p₁ ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hp₁_le
  cases hed : G.edist x₀ p₁ with
  | top => exact False.elim (hne_top hed)
  | coe m =>
    rw [hed] at hp₁_le
    obtain ⟨qp₁, hqp₁_len⟩ := G.exists_walk_of_edist_eq_coe hed
    have hqp₁_path : qp₁.IsPath := isPath_of_edist_eq_coe_length qp₁ hed hqp₁_len
    have hw_notMem : w ∉ qp₁.support := fun hmem ↦ by
      have hle := (qp₁.takeUntil w hmem).edist_le.trans (Nat.cast_le.mpr
        ((qp₁.length_takeUntil_le_length hmem).trans (hqp₁_len.le.trans (Nat.cast_le.mp hp₁_le))))
      rw [hw, Nat.cast_le] at hle; omega
    exact hacyc.eq_penultimate_of_adj_end hq_path hp₁_adj.symm
      (hacyc.mem_support_of_ne_mem_support_of_adj_of_isPath hq_path hqp₁_path hp₁_adj.symm
        hw_notMem)

private lemma edist_le_zero_nat_iff {G : SimpleGraph X} {x y : X} :
    G.edist x y ≤ (0 : ℕ) ↔ x = y := by simp [nonpos_iff_eq_zero]

private lemma exists_local_ball_parametrization_step [TopologicalSpace X] [T2Space X]
    {G : SimpleGraph X} (hacyc : G.IsAcyclic) (hG : G.IsContinuousGraph)
    (hdeg : G.HasContinuousDegree) (x₀ : X) (r : ℕ)
    (ih : ∃ (U : Set X) (hx₀U : x₀ ∈ U) (μ : {v : X | G.edist x₀ v ≤ (r : ℕ)} → U → X),
      IsClopen U ∧ (∀ v, Continuous (μ v)) ∧ (∀ v, μ v ⟨x₀, hx₀U⟩ = v.val) ∧
      (∀ u : U, μ ⟨x₀, by simp⟩ u = u.val) ∧ (∀ u : U, Function.Injective (fun v ↦ μ v u)) ∧
      (∀ u : U, {y : X | G.edist u.val y ≤ (r : ℕ)} = Set.range (fun v ↦ μ v u)) ∧
      (∀ (u : U) (v₁ v₂ : {v : X | G.edist x₀ v ≤ (r : ℕ)}),
        G.Adj v₁.val v₂.val → G.Adj (μ v₁ u) (μ v₂ u))) :
    ∃ (U : Set X) (hx₀U : x₀ ∈ U) (μ : {v : X | G.edist x₀ v ≤ ((r + 1 : ℕ) : ℕ∞)} → U → X),
      IsClopen U ∧ (∀ v, Continuous (μ v)) ∧ (∀ v, μ v ⟨x₀, hx₀U⟩ = v.val) ∧
      (∀ u : U, μ ⟨x₀, by simp⟩ u = u.val) ∧ (∀ u : U, Function.Injective (fun v ↦ μ v u)) ∧
      (∀ u : U, {y : X | G.edist u.val y ≤ ((r + 1 : ℕ) : ℕ∞)} = Set.range (fun v ↦ μ v u)) ∧
      (∀ (u : U) (v₁ v₂ : {v : X | G.edist x₀ v ≤ ((r + 1 : ℕ) : ℕ∞)}),
        G.Adj v₁.val v₂.val → G.Adj (μ v₁ u) (μ v₂ u)) := by
  classical
  have := hG.zeroDimensionalSpace
  let Br : Set X := {v : X | G.edist x₀ v ≤ (r : ℕ)}
  let Br1 : Set X := {v : X | G.edist x₀ v ≤ ((r + 1 : ℕ) : ℕ∞)}
  have : Finite Br :=
    (G.finite_edist_le_of_finite_neighborSet hdeg.finite_neighborSet r x₀).to_subtype
  have : Finite Br1 :=
    (G.finite_edist_le_of_finite_neighborSet hdeg.finite_neighborSet (r + 1) x₀).to_subtype
  have hBr_sub (v : Br) : v.val ∈ Br1 := by
    have hv_le : G.edist x₀ v.val ≤ (r : ℕ) := v.property
    exact hv_le.trans (Nat.cast_le.mpr (Nat.le_succ r))
  have hstep_Br1 (v : Br) (y : G.neighborSet v.val) : y.val ∈ Br1 :=
    (G.edist_triangle (v := v.val)).trans
      ((add_le_add (v.property : G.edist x₀ v.val ≤ (r : ℕ))
        (G.edist_eq_one_iff_adj.mpr y.property).le).trans_eq (by push_cast; rfl))
  obtain ⟨W, hWc, hzW, hW_disj⟩ := exists_pairwiseDisjoint_isClopen_of_injective
    (Subtype.coe_injective : Function.Injective (Subtype.val : Br1 → X))
  obtain ⟨Ur, hx₀Ur, μr, hUrc, hμr_cont, hμr_base, hμr_root, -, hμr_range, hμr_adj⟩ := ih
  choose O hxO V ψ hOc hVc hV_disj hψ_cont hψ_base hψ_mem hψ_range using
    fun v : Br ↦ exists_indexed_neighbor_selectors hG hdeg v.val
  have hNfin (v : Br) : Finite (G.neighborSet v.val) := (hdeg.finite_neighborSet v.val).to_subtype
  let S₁ : Set Ur := (⋂ v : Br, (μr v) ⁻¹' (W ⟨v.val, hBr_sub v⟩ ∩ O v)) ∩
    (⋂ (v : Br) (w : Br) (hvw : G.Adj v.val w.val), (μr w) ⁻¹' V v ⟨w.val, hvw⟩)
  have hS₁c : IsClopen S₁ :=
    (isClopen_iInter_of_finite fun v : Br ↦
      ((hWc ⟨v.val, hBr_sub v⟩).inter (hOc v)).preimage (hμr_cont v)).inter
      (isClopen_iInter_of_finite fun v : Br ↦ isClopen_iInter_of_finite fun w : Br ↦ by
        by_cases hvw : G.Adj v.val w.val
        · simpa [hvw] using (hVc v ⟨w.val, hvw⟩).1.preimage (hμr_cont w)
        · simp [hvw, isClopen_univ])
  let u₀r : Ur := ⟨x₀, hx₀Ur⟩
  have hu₀S₁ : u₀r ∈ S₁ := ⟨mem_iInter.mpr fun v ↦ by
      change μr v u₀r ∈ W ⟨v.val, hBr_sub v⟩ ∩ O v; rw [hμr_base v]
      exact ⟨hzW ⟨v.val, hBr_sub v⟩, hxO v⟩,
    mem_iInter.mpr fun v ↦ mem_iInter.mpr fun w ↦ mem_iInter.mpr fun hvw ↦ by
      change μr w u₀r ∈ V v ⟨w.val, hvw⟩; rw [hμr_base w]; exact (hVc v ⟨w.val, hvw⟩).2⟩
  let θ : ∀ (v : Br), G.neighborSet v.val → S₁ → X :=
    fun v y s ↦ ψ v y ⟨μr v s.val, (mem_iInter.mp s.property.1 v).2⟩
  have hθ_cont (v : Br) (y : G.neighborSet v.val) : Continuous (θ v y) :=
    (hψ_cont v y).comp (((hμr_cont v).comp continuous_subtypeVal).subtype_mk _)
  have hθ_base (v : Br) (y : G.neighborSet v.val) : θ v y ⟨u₀r, hu₀S₁⟩ = y.val := by
    have hpt : (⟨μr v u₀r, (mem_iInter.mp hu₀S₁.1 v).2⟩ : O v) = ⟨v.val, hxO v⟩ :=
      Subtype.ext (hμr_base v)
    simpa [θ, hpt] using hψ_base v y
  have hθ_eq_μr (v w : Br) (hvw : G.Adj v.val w.val) (s : S₁) : θ v ⟨w.val, hvw⟩ s =
      μr w s.val := by
    let zO : O v := ⟨μr v s.val, (mem_iInter.mp s.property.1 v).2⟩
    have hw_in_N : μr w s.val ∈ G.neighborSet zO.val := hμr_adj s.val v w hvw
    rw [hψ_range v zO] at hw_in_N; rcases hw_in_N with ⟨y', hy'⟩
    have hy'_eq : y' = ⟨w.val, hvw⟩ := by_contra fun hne ↦ Set.disjoint_left.mp (hV_disj v hne)
      (hy' ▸ hψ_mem v zO y') (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp s.property.2 v) w) hvw)
    exact hy'_eq ▸ hy'
  let S₂ : Set S₁ := ⋂ (v : Br) (y : G.neighborSet v.val), (θ v y) ⁻¹' W ⟨y.val, hstep_Br1 v y⟩
  have hS₂c : IsClopen S₂ := isClopen_iInter_of_finite fun v ↦
    @isClopen_iInter_of_finite _ _ _ (hNfin v) _ fun y ↦
      (hWc ⟨y.val, hstep_Br1 v y⟩).preimage (hθ_cont v y)
  have hu₀S₂ : (⟨u₀r, hu₀S₁⟩ : S₁) ∈ S₂ := mem_iInter.mpr fun v ↦ mem_iInter.mpr fun y ↦ by
    change θ v y ⟨u₀r, hu₀S₁⟩ ∈ W ⟨y.val, hstep_Br1 v y⟩; rw [hθ_base v y]; exact hzW _
  let U : Set X := (Subtype.val : Ur → X) '' ((Subtype.val : S₁ → Ur) '' S₂)
  have hS₂_Ur : IsClopen ((Subtype.val : S₁ → Ur) '' S₂) :=
    ⟨hS₁c.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hS₂c.isClosed,
      hS₁c.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hS₂c.isOpen⟩
  have hUc : IsClopen U :=
    ⟨hUrc.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hS₂_Ur.isClosed,
      hUrc.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hS₂_Ur.isOpen⟩
  have hx₀U : x₀ ∈ U := ⟨u₀r, ⟨⟨u₀r, hu₀S₁⟩, hu₀S₂, rfl⟩, rfl⟩
  let toUr : U → Ur := fun u ↦ ⟨u.val, let ⟨ur, _, hur⟩ := u.property; hur ▸ ur.property⟩
  have htoUr_S₁ (u : U) : toUr u ∈ S₁ := match u.property with
    | ⟨_, ⟨s₁, _, rfl⟩, h⟩ => (Subtype.ext h.symm : toUr u = s₁.val) ▸ s₁.property
  let toS₁ : U → S₁ := fun u ↦ ⟨toUr u, htoUr_S₁ u⟩
  have htoS₁_S₂ (u : U) : toS₁ u ∈ S₂ := match u.property with
    | ⟨_, ⟨s₁, hs₂, rfl⟩, h⟩ => (Subtype.ext (Subtype.ext h.symm) : toS₁ u = s₁) ▸ hs₂
  have hedist_eq_succ {z : Br1} (hz : z.val ∉ Br) : G.edist x₀ z.val = ((r + 1 : ℕ) : ℕ∞) := by
    have hlt : (r : ℕ∞) < G.edist x₀ z.val := not_le.mp hz
    have hle : G.edist x₀ z.val ≤ ((r + 1 : ℕ) : ℕ∞) := z.property
    cases hed : G.edist x₀ z.val with
    | top => exact False.elim (ne_top_of_le_ne_top (ENat.natCast_ne_top (r + 1)) hle hed)
    | coe m =>
      rw [hed] at hlt hle
      have := Nat.cast_lt.mp hlt; have := Nat.cast_le.mp hle
      exact congrArg Nat.cast (by omega : m = r + 1)
  let μ : Br1 → U → X := fun z u ↦ if hz : z.val ∈ Br then μr ⟨z.val, hz⟩ (toUr u) else
    let hex := existsUnique_adj_in_ball_of_isAcyclic hacyc (hedist_eq_succ hz)
    θ (Classical.choose hex) ⟨z.val, (Classical.choose_spec hex).1⟩ (toS₁ u)
  have hμ_pos {z : Br1} (hz : z.val ∈ Br) (u : U) : μ z u = μr ⟨z.val, hz⟩ (toUr u) := by
    simp only [μ, hz, ↓reduceDIte]
  have hμ_neg {z : Br1} (hz : z.val ∉ Br) (u : U) : μ z u =
      let hex := existsUnique_adj_in_ball_of_isAcyclic hacyc (hedist_eq_succ hz)
      θ (Classical.choose hex) ⟨z.val, (Classical.choose_spec hex).1⟩ (toS₁ u) := by
    simp only [μ, hz, ↓reduceDIte]
  have hμ_cont (z : Br1) : Continuous (μ z) := by
    by_cases hz : z.val ∈ Br
    · exact (funext (hμ_pos hz)) ▸ (hμr_cont ⟨z.val, hz⟩).comp (continuous_subtypeVal.subtype_mk _)
    · exact (funext (hμ_neg hz)) ▸
        (hθ_cont _ _).comp ((continuous_subtypeVal.subtype_mk _).subtype_mk _)
  have hμ_W (z : Br1) (u : U) : μ z u ∈ W z := by
    by_cases hz : z.val ∈ Br
    · rw [hμ_pos hz u]; exact (mem_iInter.mp (htoUr_S₁ u).1 ⟨z.val, hz⟩).1
    · rw [hμ_neg hz u]
      let hex := existsUnique_adj_in_ball_of_isAcyclic hacyc (hedist_eq_succ hz)
      exact mem_iInter.mp (mem_iInter.mp (htoS₁_S₂ u) (Classical.choose hex))
        ⟨z.val, (Classical.choose_spec hex).1⟩
  have hμ_base (z : Br1) : μ z ⟨x₀, hx₀U⟩ = z.val := by
    by_cases hz : z.val ∈ Br
    exacts [(hμ_pos hz ⟨x₀, hx₀U⟩).trans (hμr_base ⟨z.val, hz⟩),
      (hμ_neg hz ⟨x₀, hx₀U⟩).trans (hθ_base _ _)]
  have hμ_root (u : U) : μ ⟨x₀, by simp [Br1]⟩ u = u.val :=
    (hμ_pos (by simp [Br] : x₀ ∈ Br) u).trans (hμr_root (toUr u))
  have hμ_inj (u : U) : Function.Injective (fun z : Br1 ↦ μ z u) := fun z₁ z₂ h ↦
    by_contra fun hne ↦ by
      have h' : μ z₁ u = μ z₂ u := h
      exact Set.disjoint_left.mp (hW_disj hne) (hμ_W z₁ u) (h'.symm ▸ hμ_W z₂ u)
  have hμ_adj_parent (v : Br) (z : Br1) (hz : z.val ∉ Br) (hadj : G.Adj v.val z.val) (u : U) :
      μ z u = θ v ⟨z.val, hadj⟩ (toS₁ u) := by
    let hex := existsUnique_adj_in_ball_of_isAcyclic hacyc (hedist_eq_succ hz)
    have hv_eq : v = Classical.choose hex := (Classical.choose_spec hex).2 v hadj
    have heq := hμ_neg hz u; subst hv_eq; exact heq
  have hμ_adj (u : U) (z₁ z₂ : Br1) (hadj : G.Adj z₁.val z₂.val) : G.Adj (μ z₁ u) (μ z₂ u) := by
    by_cases hz₁ : z₁.val ∈ Br <;> by_cases hz₂ : z₂.val ∈ Br
    · rw [hμ_pos hz₁ u, hμ_pos hz₂ u]; exact hμr_adj (toUr u) ⟨z₁.val, hz₁⟩ ⟨z₂.val, hz₂⟩ hadj
    · rw [hμ_pos hz₁ u, hμ_adj_parent ⟨z₁.val, hz₁⟩ z₂ hz₂ hadj u]
      let zO : O ⟨z₁.val, hz₁⟩ := ⟨μr ⟨z₁.val, hz₁⟩ (toUr u), (mem_iInter.mp (htoUr_S₁ u).1 _).2⟩
      change θ ⟨z₁.val, hz₁⟩ ⟨z₂.val, hadj⟩ (toS₁ u) ∈ G.neighborSet zO.val
      rw [hψ_range ⟨z₁.val, hz₁⟩ zO]; exact ⟨⟨z₂.val, hadj⟩, rfl⟩
    · rw [hμ_pos hz₂ u, hμ_adj_parent ⟨z₂.val, hz₂⟩ z₁ hz₁ hadj.symm u]
      let zO : O ⟨z₂.val, hz₂⟩ := ⟨μr ⟨z₂.val, hz₂⟩ (toUr u), (mem_iInter.mp (htoUr_S₁ u).1 _).2⟩
      have hmem : θ ⟨z₂.val, hz₂⟩ ⟨z₁.val, hadj.symm⟩ (toS₁ u) ∈ G.neighborSet zO.val := by
        rw [hψ_range ⟨z₂.val, hz₂⟩ zO]; exact ⟨⟨z₁.val, hadj.symm⟩, rfl⟩
      exact hmem.symm
    · exact False.elim (not_adj_of_edist_eq_succ_of_isAcyclic hacyc
        (hedist_eq_succ hz₁) (hedist_eq_succ hz₂) hadj)
  have hμ_range (u : U) :
      {y : X | G.edist u.val y ≤ ((r + 1 : ℕ) : ℕ∞)} = Set.range (fun z : Br1 ↦ μ z u) := by
    ext y; simp only [mem_ofPred_eq, mem_range]; refine ⟨fun hy ↦ ?_, ?_⟩
    · have hy' : G.edist y u.val ≤ ((r + 1 : ℕ) : ℕ∞) := by rw [G.edist_comm]; exact hy
      rcases (G.edist_le_add_one_iff y u.val r).mp hy' with hle | ⟨q, hqy, hqu⟩
      · have hle' : G.edist u.val y ≤ (r : ℕ) := by rw [G.edist_comm]; exact hle
        rcases (hμr_range (toUr u) ▸ hle' : y ∈ Set.range (fun v : Br ↦ μr v (toUr u))) with
          ⟨v, rfl⟩
        exact ⟨⟨v.val, hBr_sub v⟩, hμ_pos v.property u⟩
      · have hqu' : G.edist u.val q ≤ (r : ℕ) := by rw [G.edist_comm]; exact hqu
        rcases (hμr_range (toUr u) ▸ hqu' : q ∈ Set.range (fun v : Br ↦ μr v (toUr u))) with
          ⟨v, rfl⟩
        let zO : O v := ⟨μr v (toUr u), (mem_iInter.mp (htoUr_S₁ u).1 v).2⟩
        have hyN : y ∈ G.neighborSet zO.val := hqy.symm
        rw [hψ_range v zO] at hyN; rcases hyN with ⟨w₀, hw₀⟩
        let z₀ : Br1 := ⟨w₀.val, hstep_Br1 v w₀⟩
        refine ⟨z₀, ?_⟩
        by_cases hw₀_Br : w₀.val ∈ Br
        exacts [(hμ_pos hw₀_Br u).trans ((hθ_eq_μr v ⟨w₀.val, hw₀_Br⟩ w₀.property
            (toS₁ u)).symm.trans hw₀),
          (hμ_adj_parent v z₀ hw₀_Br w₀.property u).trans hw₀]
    · rintro ⟨z, rfl⟩
      have hmem_Br (v : Br) : G.edist u.val (μr v (toUr u)) ≤ (r : ℕ) := by
        change μr v (toUr u) ∈ {y : X | G.edist (toUr u).val y ≤ (r : ℕ)}
        rw [hμr_range (toUr u)]; exact ⟨v, rfl⟩
      by_cases hz : z.val ∈ Br
      · rw [hμ_pos hz u]; exact (hmem_Br ⟨z.val, hz⟩).trans (Nat.cast_le.mpr (Nat.le_succ r))
      · let hex := existsUnique_adj_in_ball_of_isAcyclic hacyc (hedist_eq_succ hz)
        let p := Classical.choose hex
        have hadj_u := hμ_adj u ⟨p.val, hBr_sub p⟩ z (Classical.choose_spec hex).1
        have hp_le : G.edist u.val (μ ⟨p.val, hBr_sub p⟩ u) ≤ (r : ℕ) := by
          rw [hμ_pos p.property u]; exact hmem_Br p
        exact (G.edist_triangle (v := μ ⟨p.val, hBr_sub p⟩ u)).trans
          ((add_le_add hp_le (G.edist_eq_one_iff_adj.mpr hadj_u).le).trans_eq (by push_cast; rfl))
  exact ⟨U, hx₀U, μ, hUc, hμ_cont, hμ_base, hμ_root, hμ_inj, hμ_range, hμ_adj⟩

private lemma exists_local_ball_parametrization_of_isAcyclic [TopologicalSpace X] [T2Space X]
    {G : SimpleGraph X} (hacyc : G.IsAcyclic) (hG : G.IsContinuousGraph)
    (hdeg : G.HasContinuousDegree) (x₀ : X) :
    ∀ r : ℕ, ∃ (U : Set X) (hx₀U : x₀ ∈ U) (μ : {v : X | G.edist x₀ v ≤ (r : ℕ)} → U → X),
      IsClopen U ∧ (∀ v, Continuous (μ v)) ∧ (∀ v, μ v ⟨x₀, hx₀U⟩ = v.val) ∧
      (∀ u : U, μ ⟨x₀, by simp⟩ u = u.val) ∧ (∀ u : U, Function.Injective (fun v ↦ μ v u)) ∧
      (∀ u : U, {y : X | G.edist u.val y ≤ (r : ℕ)} = Set.range (fun v ↦ μ v u)) ∧
      (∀ (u : U) (v₁ v₂ : {v : X | G.edist x₀ v ≤ (r : ℕ)}),
        G.Adj v₁.val v₂.val → G.Adj (μ v₁ u) (μ v₂ u))
  | 0 => ⟨Set.univ, mem_univ x₀, fun _ u ↦ u.val, isClopen_univ, fun _ ↦ continuous_subtypeVal,
      fun v ↦ edist_le_zero_nat_iff.mp v.property, fun _ ↦ rfl,
      fun _ v₁ v₂ _ ↦ Subtype.ext ((edist_le_zero_nat_iff.mp v₁.property).symm.trans
        (edist_le_zero_nat_iff.mp v₂.property)),
      fun u ↦ Set.ext fun y ↦ by
        simp only [mem_ofPred_eq, edist_le_zero_nat_iff, mem_range]
        exact ⟨fun hy ↦ ⟨⟨x₀, by simp⟩, hy⟩, fun ⟨_, hv⟩ ↦ hv⟩,
      fun _ v₁ v₂ hadj ↦ False.elim (hadj.ne ((edist_le_zero_nat_iff.mp v₁.property).symm.trans
        (edist_le_zero_nat_iff.mp v₂.property)))⟩
  | r + 1 => exists_local_ball_parametrization_step hacyc hG hdeg x₀ r
      (exists_local_ball_parametrization_of_isAcyclic hacyc hG hdeg x₀ r)

/-- **Power-graph permanence on forests (`IsContinuousGraph`)**: if `G` is an acyclic continuous
graph with continuous degree on a Hausdorff space `X`, then `G.powerGraph r` is continuous for all
`r : ℕ`. -/
theorem IsContinuousGraph.powerGraph [TopologicalSpace X] [T2Space X] {G : SimpleGraph X}
    (hG : G.IsContinuousGraph) (hacyc : G.IsAcyclic) (hdeg : G.HasContinuousDegree) (r : ℕ) :
    (G.powerGraph r).IsContinuousGraph := by
  classical
  refine ⟨hG.zeroDimensionalSpace, fun C hC ↦ ?_⟩
  let N := (G.powerGraph r).neighborSetUnion C
  have hlocal (x₀ : X) : ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      IsClopen ((Subtype.val : U → X) ⁻¹' N) := by
    obtain ⟨U, hx₀U, μ, hUc, hμ_cont, -, hμ_root, hμ_inj, hμ_range, -⟩ :=
      exists_local_ball_parametrization_of_isAcyclic hacyc hG hdeg x₀ r
    let B : Set X := {v : X | G.edist x₀ v ≤ (r : ℕ)}
    have : Finite B :=
      (G.finite_edist_le_of_finite_neighborSet hdeg.finite_neighborSet r x₀).to_subtype
    let v₀ : B := ⟨x₀, by simp [B]⟩
    have hpre : (Subtype.val : U → X) ⁻¹' N = ⋃ (v : B) (_ : v ≠ v₀), (μ v) ⁻¹' C := by
      ext u; simp only [N, mem_preimage, mem_neighborSetUnion, powerGraph_adj, mem_iUnion,
        exists_prop]
      refine ⟨fun ⟨y, hyC, hyu, hed⟩ ↦ ?_, fun ⟨v, hvv₀, hμC⟩ ↦ ?_⟩
      · have hy_ball : y ∈ {z : X | G.edist u.val z ≤ (r : ℕ)} := by simpa [G.edist_comm] using hed
        rw [hμ_range u] at hy_ball; rcases hy_ball with ⟨v, rfl⟩
        exact ⟨v, fun h ↦ hyu (h ▸ hμ_root u), hyC⟩
      · have hed : G.edist u.val (μ v u) ≤ (r : ℕ) := by
          change μ v u ∈ {z : X | G.edist u.val z ≤ (r : ℕ)}; rw [hμ_range u]; exact ⟨v, rfl⟩
        exact ⟨μ v u, hμC, fun h ↦ hvv₀ (hμ_inj u (h.trans (hμ_root u).symm)),
          by simpa [G.edist_comm] using hed⟩
    refine ⟨U, hUc.isOpen, hx₀U, hpre ▸ isClopen_iUnion_of_finite fun v ↦ ?_⟩
    by_cases hv : v ≠ v₀
    · simpa [hv] using hC.preimage (hμ_cont v)
    · simp [hv, isClopen_empty]
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x₀ hx₀ ↦ ?_),
    isOpen_iff_forall_mem_open.mpr fun x₀ hx₀ ↦ ?_⟩
  · obtain ⟨U, hUo, hx₀U, hN_clopen⟩ := hlocal x₀
    exact ⟨(Subtype.val : U → X) '' ((Subtype.val : U → X) ⁻¹' N)ᶜ,
      by rintro _ ⟨u, hu, rfl⟩; exact hu,
      hUo.isOpenEmbedding_subtypeVal.isOpenMap _ hN_clopen.compl.isOpen, ⟨⟨x₀, hx₀U⟩, hx₀, rfl⟩⟩
  · obtain ⟨U, hUo, hx₀U, hN_clopen⟩ := hlocal x₀
    exact ⟨(Subtype.val : U → X) '' ((Subtype.val : U → X) ⁻¹' N),
      by rintro _ ⟨u, hu, rfl⟩; exact hu,
      hUo.isOpenEmbedding_subtypeVal.isOpenMap _ hN_clopen.isOpen, ⟨⟨x₀, hx₀U⟩, hx₀, rfl⟩⟩

/-- **Power-graph permanence on forests (`HasContinuousDegree`)**: if `G` is an acyclic continuous
graph with continuous degree on a Hausdorff space `X`, then `G.powerGraph r` has continuous degree
for all `r : ℕ`. -/
theorem HasContinuousDegree.powerGraph [TopologicalSpace X] [T2Space X] {G : SimpleGraph X}
    (hdeg : G.HasContinuousDegree) (hacyc : G.IsAcyclic) (hG : G.IsContinuousGraph) (r : ℕ) :
    (G.powerGraph r).HasContinuousDegree := by
  refine ⟨fun x ↦ (G.finite_edist_le_of_finite_neighborSet hdeg.finite_neighborSet r x).subset
      fun _ hy ↦ hy.2, (IsLocallyConstant.iff_exists_open _).mpr fun x₀ ↦ ?_⟩
  obtain ⟨U, hx₀U, μ, hUc, -, -, hμ_root, hμ_inj, hμ_range, -⟩ :=
    exists_local_ball_parametrization_of_isAcyclic hacyc hG hdeg x₀ r
  let B : Set X := {v : X | G.edist x₀ v ≤ (r : ℕ)}
  let v₀ : B := ⟨x₀, by simp [B]⟩
  have hcard_u (u : U) :
      ((G.powerGraph r).neighborSet u.val).ncard = {v : B | v ≠ v₀}.ncard := by
    have hset : (G.powerGraph r).neighborSet u.val = (fun v : B ↦ μ v u) '' {v : B | v ≠ v₀} := by
      ext y; simp only [mem_neighborSet, powerGraph_adj, mem_image, mem_ofPred_eq]
      refine ⟨fun ⟨huy, hed⟩ ↦ ?_, fun ⟨v, hvv₀, hy⟩ ↦ hy ▸ ?_⟩
      · have hy_ball : y ∈ {z : X | G.edist u.val z ≤ (r : ℕ)} := hed
        rw [hμ_range u] at hy_ball; rcases hy_ball with ⟨v, rfl⟩
        exact ⟨v, fun h ↦ huy ((hμ_root u).symm.trans (h ▸ rfl)), rfl⟩
      · have hed : G.edist u.val (μ v u) ≤ (r : ℕ) := by
          change μ v u ∈ {z : X | G.edist u.val z ≤ (r : ℕ)}; rw [hμ_range u]; exact ⟨v, rfl⟩
        exact ⟨fun h ↦ hvv₀ (hμ_inj u (h.symm.trans (hμ_root u).symm)), hed⟩
    rw [hset, Set.ncard_image_of_injective _ (hμ_inj u)]
  exact ⟨U, hUc.isOpen, hx₀U, fun x hxU ↦ (hcard_u ⟨x, hxU⟩).trans (hcard_u ⟨x₀, hx₀U⟩).symm⟩

/-- **Clopen maximal `r`-discrete set on continuous forests**: every acyclic continuous graph `G`
with continuous degree on a second-countable Hausdorff space `X` admits a clopen `r`-discrete
`r`-covering subset `A ⊆ X`. -/
theorem IsContinuousGraph.exists_isClopen_maximal_rDiscrete [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] {G : SimpleGraph X} (hG : G.IsContinuousGraph)
    (hacyc : G.IsAcyclic) (hdeg : G.HasContinuousDegree) (r : ℕ) :
    ∃ A : Set X, IsClopen A ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → (r : ℕ∞) < G.edist x y) ∧
      ∀ x : X, ∃ a ∈ A, G.edist x a ≤ (r : ℕ) := by
  obtain ⟨A, hAc, hAi, hAmax⟩ := (hG.powerGraph hacyc hdeg r).exists_isClopen_maximal_isIndepSet
    (hdeg.powerGraph hacyc hG r).finite_neighborSet
  refine ⟨A, hAc, fun x hxA y hyA hxy ↦ by_contra fun hle ↦ hAi hxA hyA hxy ⟨hxy, not_lt.mp hle⟩,
    fun x ↦ ?_⟩
  by_cases hxA : x ∈ A
  · exact ⟨x, hxA, by simp⟩
  · obtain ⟨a, haA, hadj⟩ := hAmax x hxA; exact ⟨a, haA, hadj.2⟩

/-- **Locally constant `r`-discrete `ℕ`-coloring on continuous forests**: every acyclic continuous
graph `G` with continuous degree on a second-countable Hausdorff space `X` admits a locally constant
`ℕ`-coloring separating distinct vertices within graph distance `≤ r`. -/
theorem IsContinuousGraph.exists_locallyConstant_rDiscrete_coloring [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] {G : SimpleGraph X} (hG : G.IsContinuousGraph)
    (hacyc : G.IsAcyclic) (hdeg : G.HasContinuousDegree) (r : ℕ) :
    ∃ d : X → ℕ, IsLocallyConstant d ∧
      ∀ ⦃x y : X⦄, x ≠ y → G.edist x y ≤ (r : ℕ) → d x ≠ d y := by
  obtain ⟨d, hd_lc, hd_prop⟩ := (hG.powerGraph hacyc hdeg r).exists_locallyConstant_coloring_nat
    (hdeg.powerGraph hacyc hG r).finite_neighborSet
  exact ⟨d, hd_lc, fun _ _ hxy hed ↦ hd_prop ⟨hxy, hed⟩⟩
end ContinuousDegreeAndPowerGraphs
end SimpleGraph

namespace Descriptive
section WitnessesAndSharpness
open OnePoint SimpleGraph

/-- Positive witness: `Descriptive.intStepGraph` on discrete `ℤ` is a continuous graph. -/
theorem isContinuousGraph_intStepGraph : intStepGraph.IsContinuousGraph :=
  SimpleGraph.isContinuousGraph_of_discreteTopology intStepGraph

/-- Positive witness: `Descriptive.intStepGraph` on discrete `ℤ` has continuous degree. -/
theorem hasContinuousDegree_intStepGraph : intStepGraph.HasContinuousDegree :=
  SimpleGraph.hasContinuousDegree_of_discreteTopology
    hasBoundedDegree_intStepGraph.finite_neighborSet

/-- Positive witness: `Descriptive.intStepGraph` on `ℤ` is acyclic. -/
theorem isAcyclic_intStepGraph : intStepGraph.IsAcyclic := by
  classical
  intro v c hc
  let S : Finset ℤ := c.support.toFinset
  have hS_ne : S.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  let m : ℤ := S.max' hS_ne
  have hm_supp : m ∈ c.support := List.mem_toFinset.mp (S.max'_mem hS_ne)
  let c' := c.rotate m hm_supp
  have hc' : c'.IsCycle := hc.rotate hm_supp
  have hle_m (z : ℤ) (hz : z ∈ c'.support) : z ≤ m :=
    S.le_max' z (List.mem_toFinset.mpr ((c.mem_support_rotate_iff m hm_supp).mp hz))
  have hsnd_le : c'.snd ≤ m := hle_m c'.snd (c'.getVert_mem_support 1)
  have hpen_le : c'.penultimate ≤ m :=
    hle_m c'.penultimate (c'.getVert_mem_support (c'.length - 1))
  have hsnd_adj : (m - c'.snd).natAbs = 1 := intStepGraph_adj.mp (c'.adj_snd hc'.not_nil)
  have hpen_adj : (c'.penultimate - m).natAbs = 1 :=
    intStepGraph_adj.mp (c'.adj_penultimate hc'.not_nil)
  exact hc'.snd_ne_penultimate (by omega : c'.snd = c'.penultimate)

/-- Joint intended-domain non-vacuity on discrete `ℤ` for `exists_isClopen_maximal_rDiscrete`. -/
theorem exists_isClopen_maximal_rDiscrete_intStepGraph (r : ℕ) :
    ∃ A : Set ℤ, IsClopen A ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → (r : ℕ∞) < intStepGraph.edist x y) ∧
      ∀ x : ℤ, ∃ a ∈ A, intStepGraph.edist x a ≤ (r : ℕ) :=
  isContinuousGraph_intStepGraph.exists_isClopen_maximal_rDiscrete
    isAcyclic_intStepGraph hasContinuousDegree_intStepGraph r

/-- Directed half-edge relation on `OnePoint ℕ` joining `∞` to `∞` and `(n : ℕ)` to `(2 * n)` and
`(2 * n + 1)`. -/
def OnePointHalfEdge : OnePoint ℕ → OnePoint ℕ → Prop
  | ∞, y => y = ∞
  | (n : ℕ), y => y = ((2 * n : ℕ) : OnePoint ℕ) ∨ y = ((2 * n + 1 : ℕ) : OnePoint ℕ)

@[simp] lemma onePointHalfEdge_infty {y : OnePoint ℕ} : OnePointHalfEdge ∞ y ↔ y = ∞ := Iff.rfl

@[simp] lemma onePointHalfEdge_coe {n : ℕ} {y : OnePoint ℕ} : OnePointHalfEdge (n : OnePoint ℕ) y ↔
    y = ((2 * n : ℕ) : OnePoint ℕ) ∨ y = ((2 * n + 1 : ℕ) : OnePoint ℕ) := Iff.rfl

/-- Bipartite forest on `OnePoint ℕ ⊕ OnePoint ℕ` joining `Sum.inl ∞` to `Sum.inr ∞` and each
`Sum.inl (n : ℕ)` to `Sum.inr (2 * n)` and `Sum.inr (2 * n + 1)`. -/
def onePointDoubleTreeGraph : SimpleGraph (OnePoint ℕ ⊕ OnePoint ℕ) where
  Adj | Sum.inl x, Sum.inr y | Sum.inr y, Sum.inl x => OnePointHalfEdge x y | _, _ => False
  symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
  loopless := ⟨by rintro (x | y) h <;> exact h⟩

lemma onePointDoubleTreeGraph_def (u v : OnePoint ℕ ⊕ OnePoint ℕ) :
    onePointDoubleTreeGraph.Adj u v = match u, v with
      | Sum.inl x, Sum.inr y | Sum.inr y, Sum.inl x => OnePointHalfEdge x y | _, _ => False := rfl

@[simp] lemma onePointDoubleTreeGraph_adj_inl_inr {x y : OnePoint ℕ} :
    onePointDoubleTreeGraph.Adj (Sum.inl x) (Sum.inr y) ↔ OnePointHalfEdge x y := Iff.rfl

@[simp] lemma onePointDoubleTreeGraph_adj_inr_inl {x y : OnePoint ℕ} :
    onePointDoubleTreeGraph.Adj (Sum.inr y) (Sum.inl x) ↔ OnePointHalfEdge x y := Iff.rfl

@[simp] lemma onePointDoubleTreeGraph_adj_inl_inl {x₁ x₂ : OnePoint ℕ} :
    ¬ onePointDoubleTreeGraph.Adj (Sum.inl x₁) (Sum.inl x₂) := id

@[simp] lemma onePointDoubleTreeGraph_adj_inr_inr {y₁ y₂ : OnePoint ℕ} :
    ¬ onePointDoubleTreeGraph.Adj (Sum.inr y₁) (Sum.inr y₂) := id

private lemma onePointHalfEdge_unique_left {x₁ x₂ y : OnePoint ℕ}
    (h₁ : OnePointHalfEdge x₁ y) (h₂ : OnePointHalfEdge x₂ y) : x₁ = x₂ := by
  induction x₁ using OnePoint.rec <;> induction x₂ using OnePoint.rec
  · rfl
  · subst h₁; exact h₂.elim (False.elim ∘ OnePoint.infty_ne_coe _)
      (False.elim ∘ OnePoint.infty_ne_coe _)
  · subst h₂; exact h₁.elim (False.elim ∘ OnePoint.infty_ne_coe _)
      (False.elim ∘ OnePoint.infty_ne_coe _)
  · rename_i n₁ n₂; rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      { have := OnePoint.coe_injective (h₁.symm.trans h₂); congr; omega }

/-- `Descriptive.onePointDoubleTreeGraph` is acyclic (`SimpleGraph.IsAcyclic`). -/
theorem isAcyclic_onePointDoubleTreeGraph : onePointDoubleTreeGraph.IsAcyclic := by
  classical
  intro u c hc
  obtain ⟨y, hy⟩ : ∃ y : OnePoint ℕ, Sum.inr y ∈ c.support := by
    cases u with
    | inr y => exact ⟨y, c.start_mem_support⟩
    | inl _ =>
      have hadj := c.adj_snd hc.not_nil
      cases hsnd : c.snd with
      | inl _ => rw [hsnd] at hadj; exact False.elim hadj
      | inr y => exact ⟨y, hsnd ▸ c.getVert_mem_support 1⟩
  let c' := c.rotate (Sum.inr y) hy
  have hc' : c'.IsCycle := hc.rotate hy
  have hsnd := c'.adj_snd hc'.not_nil; have hpen := c'.adj_penultimate hc'.not_nil
  cases h₁ : c'.snd with
  | inr _ => rw [h₁] at hsnd; exact False.elim hsnd
  | inl x₁ =>
    cases h₂ : c'.penultimate with
    | inr _ => rw [h₂] at hpen; exact False.elim hpen
    | inl x₂ =>
      rw [h₁] at hsnd; rw [h₂] at hpen
      exact hc'.snd_ne_penultimate
        (h₁.trans (congrArg Sum.inl (onePointHalfEdge_unique_left hsnd hpen) |>.trans h₂.symm))

private lemma neighborSet_onePointDoubleTreeGraph_inl_infty :
    onePointDoubleTreeGraph.neighborSet (Sum.inl ∞) = {Sum.inr ∞} := by ext z; cases z <;> simp

private lemma neighborSet_onePointDoubleTreeGraph_inl_coe (n : ℕ) :
    onePointDoubleTreeGraph.neighborSet (Sum.inl (n : OnePoint ℕ)) =
      {Sum.inr ((2 * n : ℕ) : OnePoint ℕ), Sum.inr ((2 * n + 1 : ℕ) : OnePoint ℕ)} := by
  ext z; cases z <;> simp

/-- `Descriptive.onePointDoubleTreeGraph` has bounded degree `2`. -/
theorem hasBoundedDegree_onePointDoubleTreeGraph :
    onePointDoubleTreeGraph.HasBoundedDegree 2 := by
  rw [SimpleGraph.hasBoundedDegree_iff_finite_ncard_le]; rintro (x | y)
  · induction x using OnePoint.rec with
    | infty =>
      rw [neighborSet_onePointDoubleTreeGraph_inl_infty]
      exact ⟨finite_singleton _, (ncard_singleton _).trans_le (by norm_num)⟩
    | coe n =>
      rw [neighborSet_onePointDoubleTreeGraph_inl_coe n]
      exact ⟨(finite_singleton _).insert _, (ncard_insert_le _ _).trans (by simp)⟩
  · induction y using OnePoint.rec with
    | infty =>
      rw [show onePointDoubleTreeGraph.neighborSet (Sum.inr ∞) = {Sum.inl ∞} by
        ext z; cases z with | inr _ => simp | inl x => induction x using OnePoint.rec <;> simp]
      exact ⟨finite_singleton _, (ncard_singleton _).trans_le (by norm_num)⟩
    | coe m =>
      rw [show onePointDoubleTreeGraph.neighborSet (Sum.inr (m : OnePoint ℕ)) =
          {Sum.inl ((m / 2 : ℕ) : OnePoint ℕ)} by
        ext z; cases z with
        | inr _ => simp
        | inl x =>
          induction x using OnePoint.rec with
          | infty => simp
          | coe n =>
            simp only [mem_neighborSet, onePointDoubleTreeGraph_adj_inr_inl, onePointHalfEdge_coe,
              OnePoint.coe_eq_coe, mem_singleton_iff, Sum.inl.injEq]; omega]
      exact ⟨finite_singleton _, (ncard_singleton _).trans_le (by norm_num)⟩

private lemma isClopen_onePoint_nat_iff {S : Set (OnePoint ℕ)} :
    IsClopen S ↔ (∞ ∈ S ∧ (((↑) : ℕ → OnePoint ℕ) ⁻¹' S)ᶜ.Finite) ∨
      (∞ ∉ S ∧ (((↑) : ℕ → OnePoint ℕ) ⁻¹' S).Finite) := by
  by_cases hinf : ∞ ∈ S
  · simp only [hinf, true_and, not_true_eq_false, false_and, or_false, IsClopen,
      OnePoint.isClosed_iff_of_mem hinf, OnePoint.isOpen_iff_of_mem hinf]
    exact ⟨fun ⟨_, _, hcomp⟩ ↦ hcomp.finite_of_discrete,
      fun hfin ↦ ⟨isClosed_discrete _, isClosed_discrete _, hfin.isCompact⟩⟩
  · simp only [hinf, false_and, not_false_eq_true, true_and, false_or, IsClopen,
      OnePoint.isClosed_iff_of_notMem hinf, OnePoint.isOpen_iff_of_notMem hinf]
    exact ⟨fun ⟨⟨_, hcomp⟩, _⟩ ↦ hcomp.finite_of_discrete,
      fun hfin ↦ ⟨⟨isClosed_discrete _, hfin.isCompact⟩, isOpen_discrete _⟩⟩

private instance instZeroDimensionalSpaceOnePointNat : ZeroDimensionalSpace (OnePoint ℕ) := by
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]; intro x
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_,
    fun ⟨s, ⟨hsc, hxs⟩, hsU⟩ ↦ Filter.mem_of_superset (hsc.isOpen.mem_nhds hxs) hsU⟩⟩
  obtain ⟨O, hOU, hOo, hxO⟩ := mem_nhds_iff.mp hU
  induction x using OnePoint.rec with
  | infty =>
    exact ⟨O, ⟨isClopen_onePoint_nat_iff.mpr
      (Or.inl ⟨hxO, ((OnePoint.isOpen_iff_of_mem hxO).mp hOo).2.finite_of_discrete⟩), hxO⟩, hOU⟩
  | coe n =>
    exact ⟨{(n : OnePoint ℕ)}, ⟨isClopen_onePoint_nat_iff.mpr (Or.inr ⟨OnePoint.infty_ne_coe n,
      (finite_singleton n).subset fun _ hm ↦ OnePoint.coe_injective hm⟩), rfl⟩,
      singleton_subset_iff.mpr (hOU hxO)⟩

private instance instZeroDimensionalSpaceSum {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [ZeroDimensionalSpace α] [ZeroDimensionalSpace β] :
    ZeroDimensionalSpace (α ⊕ β) := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis
    (u := {W : Set (α ⊕ β) | IsClopen W}) (fun _ h ↦ h)
    (isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.isOpen) ?_)
  rintro (a | b) U hxU hU
  · obtain ⟨V, hVc, haV, hVU⟩ := exists_isClopen_mem_of_isOpen (hU.preimage continuous_inl) hxU
    exact ⟨Sum.inl '' V, ⟨isClosedMap_inl _ hVc.isClosed, isOpenMap_inl _ hVc.isOpen⟩,
      ⟨a, haV, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hVU hx⟩
  · obtain ⟨V, hVc, hbV, hVU⟩ := exists_isClopen_mem_of_isOpen (hU.preimage continuous_inr) hxU
    exact ⟨Sum.inr '' V, ⟨isClosedMap_inr _ hVc.isClosed, isOpenMap_inr _ hVc.isOpen⟩,
      ⟨b, hbV, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hVU hy⟩

/-- `Descriptive.onePointDoubleTreeGraph` is a continuous graph on `OnePoint ℕ ⊕ OnePoint ℕ`. -/
theorem isContinuousGraph_onePointDoubleTreeGraph :
    onePointDoubleTreeGraph.IsContinuousGraph := by
  refine ⟨inferInstance, fun U hU ↦ ?_⟩
  have hUa : IsClopen (Sum.inl ⁻¹' U) := hU.preimage continuous_inl
  have hUb : IsClopen (Sum.inr ⁻¹' U) := hU.preimage continuous_inr
  let A₀ : Set ℕ := ((↑) : ℕ → OnePoint ℕ) ⁻¹' (Sum.inl ⁻¹' U)
  let B₀ : Set ℕ := ((↑) : ℕ → OnePoint ℕ) ⁻¹' (Sum.inr ⁻¹' U)
  let N := onePointDoubleTreeGraph.neighborSetUnion U
  have hN_inl_infty : ∞ ∈ Sum.inl ⁻¹' N ↔ ∞ ∈ Sum.inr ⁻¹' U := by
    simp only [N, mem_preimage, mem_neighborSetUnion]
    refine ⟨?_, fun h ↦ ⟨Sum.inr ∞, h, onePointHalfEdge_infty.mpr rfl⟩⟩
    rintro ⟨z, hzU, hadj⟩; cases z with
    | inl _ => exact False.elim hadj
    | inr y =>
      rw [onePointDoubleTreeGraph_adj_inr_inl, onePointHalfEdge_infty] at hadj
      exact hadj ▸ hzU
  have hN_inl_coe : ((↑) : ℕ → OnePoint ℕ) ⁻¹' (Sum.inl ⁻¹' N) =
      {n : ℕ | 2 * n ∈ B₀ ∨ 2 * n + 1 ∈ B₀} := by
    ext n; simp only [N, B₀, mem_preimage, mem_neighborSetUnion, mem_ofPred_eq]
    refine ⟨?_, fun h ↦ h.elim
      (fun h0 ↦ ⟨Sum.inr ((2 * n : ℕ) : OnePoint ℕ), h0, onePointHalfEdge_coe.mpr (Or.inl rfl)⟩)
      (fun h1 ↦ ⟨Sum.inr ((2 * n + 1 : ℕ) : OnePoint ℕ), h1,
        onePointHalfEdge_coe.mpr (Or.inr rfl)⟩)⟩
    rintro ⟨z, hzU, hadj⟩; cases z with
    | inl _ => exact False.elim hadj
    | inr y =>
      rw [onePointDoubleTreeGraph_adj_inr_inl, onePointHalfEdge_coe] at hadj
      exact hadj.elim (fun h ↦ Or.inl (h ▸ hzU)) (fun h ↦ Or.inr (h ▸ hzU))
  have hN_inr_infty : ∞ ∈ Sum.inr ⁻¹' N ↔ ∞ ∈ Sum.inl ⁻¹' U := by
    simp only [N, mem_preimage, mem_neighborSetUnion]
    refine ⟨?_, fun h ↦ ⟨Sum.inl ∞, h, onePointHalfEdge_infty.mpr rfl⟩⟩
    rintro ⟨z, hzU, hadj⟩; cases z with
    | inr _ => exact False.elim hadj
    | inl x =>
      induction x using OnePoint.rec with
      | infty => exact hzU
      | coe n =>
        rw [onePointDoubleTreeGraph_adj_inl_inr, onePointHalfEdge_coe] at hadj
        exact hadj.elim (False.elim ∘ OnePoint.infty_ne_coe _)
          (False.elim ∘ OnePoint.infty_ne_coe _)
  have hN_inr_coe : ((↑) : ℕ → OnePoint ℕ) ⁻¹' (Sum.inr ⁻¹' N) = {m : ℕ | m / 2 ∈ A₀} := by
    ext m; simp only [N, A₀, mem_preimage, mem_neighborSetUnion, mem_ofPred_eq]
    refine ⟨?_, fun hm ↦ ⟨Sum.inl ((m / 2 : ℕ) : OnePoint ℕ), hm, ?_⟩⟩
    · rintro ⟨z, hzU, hadj⟩; cases z with
      | inr _ => exact False.elim hadj
      | inl x =>
        induction x using OnePoint.rec with
        | infty =>
          rw [onePointDoubleTreeGraph_adj_inl_inr, onePointHalfEdge_infty] at hadj
          exact False.elim (OnePoint.coe_ne_infty m hadj)
        | coe n =>
          rw [onePointDoubleTreeGraph_adj_inl_inr, onePointHalfEdge_coe] at hadj
          rcases hadj with h | h <;>
            { have := OnePoint.coe_injective h; exact (by omega : m / 2 = n) ▸ hzU }
    · simp only [onePointDoubleTreeGraph_adj_inl_inr, onePointHalfEdge_coe, OnePoint.coe_eq_coe]
      omega
  have hdiv_fin {F : Set ℕ} (hF : F.Finite) : {n : ℕ | 2 * n ∈ F ∨ 2 * n + 1 ∈ F}.Finite :=
    (hF.image (fun k : ℕ ↦ k / 2)).subset fun n hn ↦
      hn.elim (fun h ↦ ⟨2 * n, h, by dsimp; omega⟩) (fun h ↦ ⟨2 * n + 1, h, by dsimp; omega⟩)
  have hmul_fin {F : Set ℕ} (hF : F.Finite) : {m : ℕ | m / 2 ∈ F}.Finite :=
    ((hF.image (fun k : ℕ ↦ 2 * k)).union (hF.image (fun k : ℕ ↦ 2 * k + 1))).subset fun m hm ↦
      (Nat.mod_two_eq_zero_or_one m).elim (fun _ ↦ Or.inl ⟨m / 2, hm, by dsimp; omega⟩)
        (fun _ ↦ Or.inr ⟨m / 2, hm, by dsimp; omega⟩)
  have hN_inl : IsClopen (Sum.inl ⁻¹' N) := by
    rw [isClopen_onePoint_nat_iff, hN_inl_infty, hN_inl_coe]
    exact (isClopen_onePoint_nat_iff.mp hUb).imp
      (fun ⟨hinf, hBfin⟩ ↦
        ⟨hinf, (hdiv_fin hBfin).subset fun _ hn ↦ Or.inl fun h2n ↦ hn (Or.inl h2n)⟩)
      (fun ⟨hinf, hBfin⟩ ↦ ⟨hinf, hdiv_fin hBfin⟩)
  have hN_inr : IsClopen (Sum.inr ⁻¹' N) := by
    rw [isClopen_onePoint_nat_iff, hN_inr_infty, hN_inr_coe]
    exact (isClopen_onePoint_nat_iff.mp hUa).imp
      (fun ⟨hinf, hAfin⟩ ↦ ⟨hinf, (hmul_fin hAfin).subset fun _ hm ↦ hm⟩)
      (fun ⟨hinf, hAfin⟩ ↦ ⟨hinf, hmul_fin hAfin⟩)
  change IsClopen N; rw [show N = Sum.inl '' (Sum.inl ⁻¹' N) ∪ Sum.inr '' (Sum.inr ⁻¹' N) by
    ext z; cases z <;> simp]
  exact ⟨(isClosedMap_inl _ hN_inl.isClosed).union (isClosedMap_inr _ hN_inr.isClosed),
    (isOpenMap_inl _ hN_inl.isOpen).union (isOpenMap_inr _ hN_inr.isOpen)⟩

/-- `Descriptive.onePointDoubleTreeGraph` fails `HasContinuousDegree`. -/
theorem not_hasContinuousDegree_onePointDoubleTreeGraph :
    ¬ onePointDoubleTreeGraph.HasContinuousDegree := by
  intro hdeg
  have hlc := hdeg.isLocallyConstant_ncard.comp_continuous continuous_inl
  have hdeg_infty : (onePointDoubleTreeGraph.neighborSet (Sum.inl ∞)).ncard = 1 := by
    rw [neighborSet_onePointDoubleTreeGraph_inl_infty, ncard_singleton]
  have hdeg_coe (n : ℕ) :
      (onePointDoubleTreeGraph.neighborSet (Sum.inl (n : OnePoint ℕ))).ncard = 2 := by
    rw [neighborSet_onePointDoubleTreeGraph_inl_coe n, ncard_pair fun h ↦ by
      have := OnePoint.coe_injective (Sum.inr.inj h); omega]
  have hcomp := ((OnePoint.isOpen_iff_of_mem (s := {x : OnePoint ℕ |
    (onePointDoubleTreeGraph.neighborSet (Sum.inl x)).ncard = 1}) hdeg_infty).mp
      (hlc.isOpen_fiber 1)).2
  have hpre_empty : ((↑) : ℕ → OnePoint ℕ) ⁻¹'
      {x : OnePoint ℕ | (onePointDoubleTreeGraph.neighborSet (Sum.inl x)).ncard = 1} = ∅ := by
    ext n; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rw [hdeg_coe n]; omega
  rw [hpre_empty, compl_empty] at hcomp
  exact infinite_univ hcomp.finite_of_discrete

/-- **Sharpness of `HasContinuousDegree` in power-graph permanence**: although
`Descriptive.onePointDoubleTreeGraph` is a compact Hausdorff zero-dimensional acyclic continuous
graph of bounded degree `2`, `onePointDoubleTreeGraph.powerGraph 2` fails to preserve clopen
neighborhoods. -/
theorem not_isClopenNeighborPreserving_powerGraph_two_onePointDoubleTreeGraph :
    ¬ (onePointDoubleTreeGraph.powerGraph 2).IsClopenNeighborPreserving := by
  intro hpres
  let U : Set (OnePoint ℕ ⊕ OnePoint ℕ) := Set.range Sum.inr
  have hNc : IsClopen (Sum.inr ⁻¹' ((onePointDoubleTreeGraph.powerGraph 2).neighborSetUnion U)) :=
    (hpres ⟨isClosed_range_inr, isOpen_range_inr⟩).preimage continuous_inr
  have hinf_notMem : (∞ : OnePoint ℕ) ∉
      Sum.inr ⁻¹' ((onePointDoubleTreeGraph.powerGraph 2).neighborSetUnion U) := by
    rintro ⟨_, ⟨y, rfl⟩, hy_ne, hed⟩
    obtain ⟨p, hp⟩ := onePointDoubleTreeGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hed)
    have hp_le : p.length ≤ 2 := Nat.cast_le.mp (hp ▸ hed)
    cases p with
    | nil => exact hy_ne rfl
    | @cons _ w _ hadj₁ p₁ =>
      cases p₁ with
      | nil => exact hadj₁
      | @cons _ _ _ hadj₂ p₂ =>
        cases p₂ with
        | nil =>
          cases w with
          | inr _ => exact hadj₁
          | inl x =>
            have hxinf : x = ∞ := by
              induction x using OnePoint.rec with
              | infty => rfl
              | coe n =>
                rw [onePointDoubleTreeGraph_adj_inl_inr, onePointHalfEdge_coe] at hadj₂
                exact hadj₂.elim (False.elim ∘ OnePoint.infty_ne_coe _)
                  (False.elim ∘ OnePoint.infty_ne_coe _)
            subst hxinf; rw [onePointDoubleTreeGraph_adj_inr_inl, onePointHalfEdge_infty] at hadj₁
            exact hy_ne (congrArg Sum.inr hadj₁)
        | @cons _ _ _ _ _ => simp only [Walk.length_cons] at hp_le; omega
  have hcoe_mem (m : ℕ) : (m : OnePoint ℕ) ∈
      Sum.inr ⁻¹' ((onePointDoubleTreeGraph.powerGraph 2).neighborSetUnion U) := by
    let sib : ℕ := if m % 2 = 0 then m + 1 else m - 1
    have hsib_ne : (Sum.inr (sib : OnePoint ℕ) : OnePoint ℕ ⊕ OnePoint ℕ) ≠
        Sum.inr (m : OnePoint ℕ) := fun h ↦ by
      have hm_eq := OnePoint.coe_injective (Sum.inr.inj h)
      dsimp only [sib] at hm_eq; split_ifs at hm_eq <;> omega
    have hadj₁ : onePointDoubleTreeGraph.Adj (Sum.inr (sib : OnePoint ℕ))
        (Sum.inl ((m / 2 : ℕ) : OnePoint ℕ)) := by
      simp only [onePointDoubleTreeGraph_adj_inr_inl, onePointHalfEdge_coe, OnePoint.coe_eq_coe,
        sib]; split_ifs <;> omega
    have hadj₂ : onePointDoubleTreeGraph.Adj (Sum.inl ((m / 2 : ℕ) : OnePoint ℕ))
        (Sum.inr (m : OnePoint ℕ)) := by
      simp only [onePointDoubleTreeGraph_adj_inl_inr, onePointHalfEdge_coe, OnePoint.coe_eq_coe]
      omega
    exact ⟨Sum.inr (sib : OnePoint ℕ), ⟨(sib : OnePoint ℕ), rfl⟩, hsib_ne,
      (onePointDoubleTreeGraph.edist_triangle (v := Sum.inl ((m / 2 : ℕ) : OnePoint ℕ))).trans
        ((add_le_add (onePointDoubleTreeGraph.edist_eq_one_iff_adj.mpr hadj₁).le
          (onePointDoubleTreeGraph.edist_eq_one_iff_adj.mpr hadj₂).le).trans_eq (by norm_num))⟩
  rcases isClopen_onePoint_nat_iff.mp hNc with ⟨hinf, _⟩ | ⟨_, hfin⟩
  · exact hinf_notMem hinf
  · exact infinite_univ ((eq_univ_of_forall hcoe_mem : ((↑) : ℕ → OnePoint ℕ) ⁻¹'
      (Sum.inr ⁻¹' ((onePointDoubleTreeGraph.powerGraph 2).neighborSetUnion U)) = Set.univ) ▸ hfin)

/-- `onePointDoubleTreeGraph.powerGraph 2` is not a continuous graph. -/
theorem not_isContinuousGraph_powerGraph_two_onePointDoubleTreeGraph :
    ¬ (onePointDoubleTreeGraph.powerGraph 2).IsContinuousGraph :=
  fun h ↦ not_isClopenNeighborPreserving_powerGraph_two_onePointDoubleTreeGraph
    h.isClopenNeighborPreserving
end WitnessesAndSharpness
end Descriptive
