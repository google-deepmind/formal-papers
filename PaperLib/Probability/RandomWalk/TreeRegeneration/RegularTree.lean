module

public import PaperLib.Probability.RandomWalk.GraphGreenKernel
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Edge Regenerations and Canonical `d`-Regular Trees on Reduced Words

This module develops finite-horizon undirected edge regeneration functionals for discrete-time
trajectories and simple symmetric random walks on locally finite graphs and trees, constructs the
canonical `d`-regular tree `SimpleGraph.regularTree d` on reduced words without adjacent equal
letters, and proves graph-isomorphism invariance and rooted uniqueness of `d`-regular trees.

## Main declarations

* **Undirected step edges, traversal counts, and regenerations**:
  `SimpleGraph.stepEdge`, `SimpleGraph.stepEdge_def`, `SimpleGraph.stepEdge_apply`,
  `SimpleGraph.stepEdge_comp`, `SimpleGraph.edgeTraversalCount`,
  `SimpleGraph.edgeTraversalCount_def`, `SimpleGraph.edgeTraversalCount_zero`,
  `SimpleGraph.edgeTraversalCount_succ`, `SimpleGraph.edgeTraversalCount_congr`,
  `SimpleGraph.edgeTraversalCount_comp_injective`,
  `SimpleGraph.edgeTraversalCount_eq_one_iff_existsUnique`,
  `SimpleGraph.regenerationEdges`, `SimpleGraph.regenerationEdges_def`,
  `SimpleGraph.mem_regenerationEdges_iff`, `SimpleGraph.mem_regenerationEdges_iff_existsUnique`,
  `SimpleGraph.regenerationEdges_zero`, `SimpleGraph.regenerationEdges_congr`,
  `SimpleGraph.regenerationCount`, `SimpleGraph.regenerationCount_def`,
  `SimpleGraph.regenerationCount_zero`, `SimpleGraph.regenerationCount_one`,
  `SimpleGraph.regenerationCount_two_of_eq`, `SimpleGraph.regenerationCount_two_of_ne`,
  `SimpleGraph.regenerationCount_two`, `SimpleGraph.regenerationCount_le`,
  `SimpleGraph.regenerationCount_congr`, `SimpleGraph.regenerationCount_comp_injective`,
  `SimpleGraph.HasRegeneration`, `SimpleGraph.hasRegeneration_def`,
  `SimpleGraph.hasRegeneration_iff_pos`, `SimpleGraph.hasRegeneration_iff_one_le_cast`,
  `SimpleGraph.hasRegeneration_iff_existsUnique`, `SimpleGraph.not_hasRegeneration_zero`,
  `SimpleGraph.hasRegeneration_one`, `SimpleGraph.hasRegeneration_two_iff`,
  `SimpleGraph.measurable_regenerationCount`, `SimpleGraph.measurable_coe_regenerationCount`,
  `SimpleGraph.measurableSet_hasRegeneration`, `SimpleGraph.measurableSet_le_regenerationCount`.
* **Canonical `d`-regular tree on reduced words**:
  `SimpleGraph.ReducedTreeWord`, `SimpleGraph.ReducedTreeWord.ext`,
  `SimpleGraph.reducedTreeRoot`, `SimpleGraph.reducedTreeRoot_def`,
  `SimpleGraph.word_reducedTreeRoot`, `SimpleGraph.regularTree`,
  `SimpleGraph.regularTree_def`, `SimpleGraph.regularTree_adj`,
  `SimpleGraph.instLocallyFiniteRegularTree`, `SimpleGraph.degree_regularTree`,
  `SimpleGraph.isRegularOfDegree_regularTree`, `SimpleGraph.connected_regularTree`,
  `SimpleGraph.isAcyclic_regularTree`, `SimpleGraph.isTree_regularTree`,
  `SimpleGraph.isStochasticMatrix_srwMatrix_regularTree`,
  `SimpleGraph.not_isStochasticMatrix_srwMatrix_regularTree_zero`.
* **Graph-isomorphism invariance and rooted uniqueness of `d`-regular trees**:
  `SimpleGraph.Iso.srwMatrix_apply`, `SimpleGraph.Iso.isStochasticMatrix_srwMatrix_iff`,
  `SimpleGraph.Iso.map_pathLaw_srwMatrix`,
  `SimpleGraph.Iso.map_regenerationCount_pathLaw_srwMatrix`,
  `SimpleGraph.Iso.measureReal_le_regenerationCount_pathLaw_srwMatrix`,
  `SimpleGraph.Iso.measureReal_hasRegeneration_pathLaw_srwMatrix`,
  `SimpleGraph.IsTree.exists_iso_regularTree`,
  `SimpleGraph.IsTree.map_regenerationCount_pathLaw_eq_regularTree`,
  `SimpleGraph.map_regenerationCount_pathLaw_eq_regularTree_three`,
  `SimpleGraph.measureReal_le_regenerationCount_eq_regularTree_three`,
  `SimpleGraph.measureReal_hasRegeneration_eq_regularTree_three`.

## References

* Imre Péter Tóth, *Lonely passenger problem: the more buses there are, the more lonely
  passengers there will be*, arXiv:2501.05758 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
open TauCeti.Probability
open scoped BigOperators ENNReal Finset

namespace SimpleGraph

/-! ### 1. Undirected Step Edges, Edge Traversal Counts, and Regenerations -/

section EdgeRegenerations

/-- The `i`-th undirected step edge `s(ω i, ω (i + 1))` of a trajectory `ω : ℕ → V`. -/
def stepEdge {V : Type*} (ω : ℕ → V) (i : ℕ) : Sym2 V := s(ω i, ω (i + 1))

/-- Definitional expansion of `SimpleGraph.stepEdge`. -/
theorem stepEdge_def {V : Type*} (ω : ℕ → V) (i : ℕ) : stepEdge ω i = s(ω i, ω (i + 1)) := rfl

@[simp, grind =]
theorem stepEdge_apply {V : Type*} (ω : ℕ → V) (i : ℕ) : stepEdge ω i = s(ω i, ω (i + 1)) := rfl

/-- Composing a trajectory with `f : V → V'` maps each undirected step edge via `Sym2.map f`. -/
theorem stepEdge_comp {V V' : Type*} (f : V → V') (ω : ℕ → V) (i : ℕ) :
    stepEdge (fun k ↦ f (ω k)) i = Sym2.map f (stepEdge ω i) := rfl

/-- Number of step indices `i ∈ {0, ..., n - 1}` at which `ω` traverses the unordered pair `e`. -/
noncomputable def edgeTraversalCount {V : Type*} (n : ℕ) (ω : ℕ → V) (e : Sym2 V) : ℕ := by
  classical
  exact #((Finset.range n).filter fun i ↦ stepEdge ω i = e)

/-- Definitional expansion of `SimpleGraph.edgeTraversalCount`. -/
theorem edgeTraversalCount_def {V : Type*} (n : ℕ) (ω : ℕ → V) (e : Sym2 V)
    [DecidablePred fun i ↦ stepEdge ω i = e] :
    edgeTraversalCount n ω e = #((Finset.range n).filter fun i ↦ stepEdge ω i = e) := by
  unfold edgeTraversalCount; convert rfl

@[simp, grind =]
theorem edgeTraversalCount_zero {V : Type*} (ω : ℕ → V) (e : Sym2 V) :
    edgeTraversalCount 0 ω e = 0 := by
  classical
  rw [edgeTraversalCount_def, Finset.range_zero, Finset.filter_empty, Finset.card_empty]

/-- One-step recursion for `SimpleGraph.edgeTraversalCount`. -/
theorem edgeTraversalCount_succ {V : Type*} (n : ℕ) (ω : ℕ → V) (e : Sym2 V)
    [Decidable (stepEdge ω n = e)] :
    edgeTraversalCount (n + 1) ω e =
      edgeTraversalCount n ω e + if stepEdge ω n = e then 1 else 0 := by
  classical
  rw [edgeTraversalCount_def, edgeTraversalCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem, add_comm]
    rw [Finset.mem_filter, Finset.mem_range]
    exact fun hn ↦ Nat.lt_irrefl n hn.1
  · simp

/-- `edgeTraversalCount n ω e` depends only on `ω 0, ..., ω n`. -/
theorem edgeTraversalCount_congr {V : Type*} {n : ℕ} {ω₁ ω₂ : ℕ → V}
    (h : ∀ k ≤ n, ω₁ k = ω₂ k) (e : Sym2 V) :
    edgeTraversalCount n ω₁ e = edgeTraversalCount n ω₂ e := by
  classical
  rw [edgeTraversalCount_def, edgeTraversalCount_def]; congr 1; ext i
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hi ↦ ?_
  rw [stepEdge_apply, stepEdge_apply, h i (Nat.le_of_lt hi), h (i + 1) (Nat.succ_le_of_lt hi)]

/-- Injective vertex relabeling preserves undirected edge traversal counts. -/
theorem edgeTraversalCount_comp_injective {V V' : Type*} {f : V → V'} (hf : Function.Injective f)
    (n : ℕ) (ω : ℕ → V) (e : Sym2 V) :
    edgeTraversalCount n (fun k ↦ f (ω k)) (Sym2.map f e) = edgeTraversalCount n ω e := by
  classical
  rw [edgeTraversalCount_def, edgeTraversalCount_def]; congr 1; ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  exact and_congr_right fun _ ↦ by rw [stepEdge_comp, (Sym2.map.injective hf).eq_iff]

/-- An unordered pair `e` has traversal count `1` up to horizon `n` if and only if there exists a
unique step index `i : Fin n` with `s(ω i.1, ω (i.1 + 1)) = e`. -/
theorem edgeTraversalCount_eq_one_iff_existsUnique {V : Type*} (n : ℕ) (ω : ℕ → V) (e : Sym2 V) :
    edgeTraversalCount n ω e = 1 ↔ ∃! i : Fin n, s(ω i.val, ω (i.val + 1)) = e := by
  classical
  rw [edgeTraversalCount_def, Finset.card_eq_one]
  constructor
  · rintro ⟨k, hk⟩
    have hmem : k ∈ (Finset.range n).filter (fun i ↦ stepEdge ω i = e) := by
      rw [hk]; exact Finset.mem_singleton_self k
    rw [Finset.mem_filter, Finset.mem_range, stepEdge_apply] at hmem
    refine ⟨⟨k, hmem.1⟩, hmem.2, fun j hj ↦ Fin.ext ?_⟩
    have hjmem : j.val ∈ (Finset.range n).filter (fun i ↦ stepEdge ω i = e) := by
      rw [Finset.mem_filter, Finset.mem_range, stepEdge_apply]; exact ⟨j.isLt, hj⟩
    rwa [hk, Finset.mem_singleton] at hjmem
  · rintro ⟨j, hj, hunique⟩
    refine ⟨j.val, ?_⟩; ext k
    rw [Finset.mem_filter, Finset.mem_range, stepEdge_apply, Finset.mem_singleton]
    exact ⟨fun ⟨hk, hke⟩ ↦ congrArg Fin.val (hunique ⟨k, hk⟩ hke), fun h ↦ h ▸ ⟨j.isLt, hj⟩⟩

/-- Finite set of undirected regeneration edges up to horizon `n`: unordered pairs traversed
exactly once during steps `0, ..., n - 1`. -/
noncomputable def regenerationEdges {V : Type*} (n : ℕ) (ω : ℕ → V) : Finset (Sym2 V) := by
  classical
  exact ((Finset.range n).image (stepEdge ω)).filter fun e ↦ edgeTraversalCount n ω e = 1

/-- Definitional expansion of `SimpleGraph.regenerationEdges`. -/
theorem regenerationEdges_def {V : Type*} [DecidableEq (Sym2 V)] (n : ℕ) (ω : ℕ → V)
    [DecidablePred fun e ↦ edgeTraversalCount n ω e = 1] :
    regenerationEdges n ω =
      ((Finset.range n).image (stepEdge ω)).filter fun e ↦ edgeTraversalCount n ω e = 1 := by
  unfold regenerationEdges; convert rfl

@[simp, grind =]
theorem mem_regenerationEdges_iff {V : Type*} {n : ℕ} {ω : ℕ → V} {e : Sym2 V} :
    e ∈ regenerationEdges n ω ↔ edgeTraversalCount n ω e = 1 := by
  classical
  rw [regenerationEdges_def, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hpos : 0 < #((Finset.range n).filter fun i ↦ stepEdge ω i = e) := by
    rw [← edgeTraversalCount_def, h]; exact Nat.zero_lt_one
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hi
  exact ⟨i, hi.1, hi.2⟩

/-- Membership in `regenerationEdges n ω` is equivalent to unique traversal during `Fin n`. -/
theorem mem_regenerationEdges_iff_existsUnique {V : Type*} {n : ℕ} {ω : ℕ → V} {e : Sym2 V} :
    e ∈ regenerationEdges n ω ↔ ∃! i : Fin n, s(ω i.val, ω (i.val + 1)) = e := by
  rw [mem_regenerationEdges_iff, edgeTraversalCount_eq_one_iff_existsUnique]

@[simp]
theorem regenerationEdges_zero {V : Type*} (ω : ℕ → V) : regenerationEdges 0 ω = ∅ := by
  ext e; simp

/-- `regenerationEdges n ω` depends only on `ω 0, ..., ω n`. -/
theorem regenerationEdges_congr {V : Type*} {n : ℕ} {ω₁ ω₂ : ℕ → V}
    (h : ∀ k ≤ n, ω₁ k = ω₂ k) : regenerationEdges n ω₁ = regenerationEdges n ω₂ := by
  ext e; rw [mem_regenerationEdges_iff, mem_regenerationEdges_iff, edgeTraversalCount_congr h]

/-- Number of undirected regeneration edges (edges traversed exactly once) in the first `n` steps
of `ω`. -/
noncomputable def regenerationCount {V : Type*} (n : ℕ) (ω : ℕ → V) : ℕ :=
  #(regenerationEdges n ω)

/-- Definitional expansion of `SimpleGraph.regenerationCount`. -/
theorem regenerationCount_def {V : Type*} (n : ℕ) (ω : ℕ → V) :
    regenerationCount n ω = #(regenerationEdges n ω) := rfl

@[simp, grind =]
theorem regenerationCount_zero {V : Type*} (ω : ℕ → V) : regenerationCount 0 ω = 0 := by
  rw [regenerationCount_def, regenerationEdges_zero, Finset.card_empty]

/-- At horizon `1`, the single step edge `s(ω 0, ω 1)` is traversed once
(`regenerationCount 1 ω = 1`). -/
@[simp, grind =]
theorem regenerationCount_one {V : Type*} (ω : ℕ → V) : regenerationCount 1 ω = 1 := by
  have heq : regenerationEdges 1 ω = {s(ω 0, ω 1)} := by
    ext e; rw [mem_regenerationEdges_iff_existsUnique, Finset.mem_singleton]
    refine ⟨fun ⟨i, hi, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨0, rfl, fun j _ ↦ Fin.ext (Nat.lt_one_iff.mp j.isLt)⟩⟩
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi0; exact hi.symm
  rw [regenerationCount_def, heq, Finset.card_singleton]

/-- When the first two step edges coincide, no edge is traversed once
(`regenerationCount 2 ω = 0`). -/
theorem regenerationCount_two_of_eq {V : Type*} {ω : ℕ → V} (h : s(ω 0, ω 1) = s(ω 1, ω 2)) :
    regenerationCount 2 ω = 0 := by
  have hempty : regenerationEdges 2 ω = ∅ := by
    ext e; rw [mem_regenerationEdges_iff_existsUnique]; simp only [Finset.notMem_empty, iff_false]
    rintro ⟨i, hi, hunique⟩
    have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · exact h01 (hunique 1 (h.symm.trans hi)).symm
    · exact h01 (hunique 0 (h.trans hi))
  rw [regenerationCount_def, hempty, Finset.card_empty]

/-- When the first two step edges are distinct, each is traversed once
(`regenerationCount 2 ω = 2`). -/
theorem regenerationCount_two_of_ne {V : Type*} {ω : ℕ → V} (h : s(ω 0, ω 1) ≠ s(ω 1, ω 2)) :
    regenerationCount 2 ω = 2 := by
  classical
  have hpair : regenerationEdges 2 ω = {s(ω 0, ω 1), s(ω 1, ω 2)} := by
    ext e; rw [mem_regenerationEdges_iff_existsUnique, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, _⟩
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · exact Or.inl hi.symm
      · exact Or.inr hi.symm
    · rintro (rfl | rfl)
      · refine ⟨0, rfl, fun j hj ↦ ?_⟩
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> [rfl; exact (h hj.symm).elim]
      · refine ⟨1, rfl, fun j hj ↦ ?_⟩
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> [exact (h hj).elim; rfl]
  rw [regenerationCount_def, hpair, Finset.card_pair h]

/-- Closed-form evaluation of `regenerationCount 2 ω`: `0` when the second step backtracks along
the first undirected edge, and `2` otherwise. -/
theorem regenerationCount_two {V : Type*} (ω : ℕ → V) [Decidable (s(ω 0, ω 1) = s(ω 1, ω 2))] :
    regenerationCount 2 ω = if s(ω 0, ω 1) = s(ω 1, ω 2) then 0 else 2 := by
  split_ifs with h <;> [exact regenerationCount_two_of_eq h; exact regenerationCount_two_of_ne h]

/-- At horizon `n`, a trajectory can have at most `n` regeneration edges. -/
theorem regenerationCount_le {V : Type*} (n : ℕ) (ω : ℕ → V) : regenerationCount n ω ≤ n := by
  classical
  rw [regenerationCount_def, regenerationEdges_def]
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))

/-- `regenerationCount n ω` depends only on `ω 0, ..., ω n`. -/
theorem regenerationCount_congr {V : Type*} {n : ℕ} {ω₁ ω₂ : ℕ → V}
    (h : ∀ k ≤ n, ω₁ k = ω₂ k) : regenerationCount n ω₁ = regenerationCount n ω₂ := by
  rw [regenerationCount_def, regenerationCount_def, regenerationEdges_congr h]

/-- Injective vertex relabeling preserves `regenerationCount n`. -/
theorem regenerationCount_comp_injective {V V' : Type*} {f : V → V'} (hf : Function.Injective f)
    (n : ℕ) (ω : ℕ → V) :
    regenerationCount n (fun k ↦ f (ω k)) = regenerationCount n ω := by
  classical
  rw [regenerationCount_def, regenerationCount_def]
  have himg : regenerationEdges n (fun k ↦ f (ω k)) =
      (regenerationEdges n ω).image (Sym2.map f) := by
    ext e'; rw [mem_regenerationEdges_iff, Finset.mem_image]
    constructor
    · intro h1
      have hmem : e' ∈ regenerationEdges n (fun k ↦ f (ω k)) := mem_regenerationEdges_iff.mpr h1
      rw [regenerationEdges_def, Finset.mem_filter, Finset.mem_image] at hmem
      obtain ⟨⟨i, _, rfl⟩, _⟩ := hmem
      rw [stepEdge_comp] at h1 ⊢
      refine ⟨stepEdge ω i, mem_regenerationEdges_iff.mpr ?_, rfl⟩
      rwa [edgeTraversalCount_comp_injective hf] at h1
    · rintro ⟨e, he, rfl⟩
      rw [edgeTraversalCount_comp_injective hf]
      exact mem_regenerationEdges_iff.mp he
  rw [himg, Finset.card_image_of_injective _ (Sym2.map.injective hf)]

/-- Predicate asserting that a regeneration occurs by step `n`: at least one undirected step edge
among steps `0, ..., n - 1` is traversed exactly once. -/
def HasRegeneration {V : Type*} (n : ℕ) (ω : ℕ → V) : Prop := 0 < regenerationCount n ω

/-- Definitional expansion of `SimpleGraph.HasRegeneration`. -/
theorem hasRegeneration_def {V : Type*} (n : ℕ) (ω : ℕ → V) :
    HasRegeneration n ω = (0 < regenerationCount n ω) := rfl

/-- Positivity characterization of `SimpleGraph.HasRegeneration`. -/
theorem hasRegeneration_iff_pos {V : Type*} {n : ℕ} {ω : ℕ → V} :
    HasRegeneration n ω ↔ 0 < regenerationCount n ω := Iff.rfl

/-- Real threshold characterization:
`HasRegeneration n ω ↔ (1 : ℝ) ≤ (regenerationCount n ω : ℝ)`. -/
theorem hasRegeneration_iff_one_le_cast {V : Type*} {n : ℕ} {ω : ℕ → V} :
    HasRegeneration n ω ↔ (1 : ℝ) ≤ (regenerationCount n ω : ℝ) := by
  rw [hasRegeneration_iff_pos, Nat.one_le_cast, Nat.succ_le_iff]

@[simp, grind =]
theorem hasRegeneration_iff_existsUnique {V : Type*} {n : ℕ} {ω : ℕ → V} :
    HasRegeneration n ω ↔ ∃ e : Sym2 V, ∃! i : Fin n, s(ω i.val, ω (i.val + 1)) = e := by
  rw [hasRegeneration_iff_pos, regenerationCount_def, Finset.card_pos]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨e, mem_regenerationEdges_iff_existsUnique.mp he⟩,
    fun ⟨e, he⟩ ↦ ⟨e, mem_regenerationEdges_iff_existsUnique.mpr he⟩⟩

theorem not_hasRegeneration_zero {V : Type*} (ω : ℕ → V) : ¬ HasRegeneration 0 ω := by
  rw [hasRegeneration_iff_pos, regenerationCount_zero]; exact Nat.lt_irrefl 0

theorem hasRegeneration_one {V : Type*} (ω : ℕ → V) : HasRegeneration 1 ω := by
  rw [hasRegeneration_iff_pos, regenerationCount_one]; exact Nat.zero_lt_one

/-- At horizon `2`, a regeneration occurs if and only if the first two step edges are distinct. -/
theorem hasRegeneration_two_iff {V : Type*} {ω : ℕ → V} :
    HasRegeneration 2 ω ↔ s(ω 0, ω 1) ≠ s(ω 1, ω 2) := by
  classical
  rw [hasRegeneration_iff_pos, regenerationCount_two]; split_ifs with h <;> simp [h]

/-- On a countable measurable vertex space with measurable singletons, `regenerationCount n` is
measurable on `(ℕ → V)`. -/
theorem measurable_regenerationCount {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
    [Countable V] (n : ℕ) : Measurable (regenerationCount n : (ℕ → V) → ℕ) := by
  rcases isEmpty_or_nonempty V with hEmpty | hNe
  · intro s _; convert MeasurableSet.empty; exact Set.eq_empty_of_isEmpty _
  · obtain ⟨v₀⟩ := hNe
    let proj : (ℕ → V) → (Fin (n + 1) → V) := fun ω k ↦ ω k.val
    let extW : (Fin (n + 1) → V) → (ℕ → V) :=
      fun w k ↦ if hk : k ≤ n then w ⟨k, Nat.lt_succ_of_le hk⟩ else v₀
    have hproj : Measurable proj := by fun_prop
    have hfin : Measurable (fun w : Fin (n + 1) → V ↦ regenerationCount n (extW w)) :=
      measurable_of_countable _
    have heq : (regenerationCount n : (ℕ → V) → ℕ) =
        (fun w : Fin (n + 1) → V ↦ regenerationCount n (extW w)) ∘ proj := by
      ext ω; exact regenerationCount_congr fun k hk ↦ by simp [extW, proj, hk]
    rw [heq]; exact hfin.comp hproj

/-- Real-valued cast of `regenerationCount n` is measurable on `(ℕ → V)`. -/
theorem measurable_coe_regenerationCount {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] [Countable V] (n : ℕ) :
    Measurable (fun ω : ℕ → V ↦ (regenerationCount n ω : ℝ)) :=
  measurable_from_top.comp (measurable_regenerationCount n)

/-- The regeneration event `{ω : ℕ → V | HasRegeneration n ω}` is measurable in `(ℕ → V)`. -/
theorem measurableSet_hasRegeneration {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] [Countable V] (n : ℕ) :
    MeasurableSet {ω : ℕ → V | HasRegeneration n ω} :=
  (measurable_regenerationCount n) (t := {k : ℕ | 0 < k}) trivial

/-- Upper-tail events `{ω : ℕ → V | u ≤ (regenerationCount n ω : ℝ)}` are measurable in
`(ℕ → V)`. -/
theorem measurableSet_le_regenerationCount {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] [Countable V] (n : ℕ) (u : ℝ) :
    MeasurableSet {ω : ℕ → V | u ≤ (regenerationCount n ω : ℝ)} :=
  measurableSet_Ici.preimage (measurable_coe_regenerationCount n)

end EdgeRegenerations

/-! ### 2. Canonical `d`-Regular Tree on Reduced Words -/

section RegularTree

/-- Reduced words over `Fin d`: lists containing no equal adjacent letters.
Vertices of the canonical `d`-regular tree `SimpleGraph.regularTree d`. -/
structure ReducedTreeWord (d : ℕ) : Type where
  /-- Underlying list of letters in `Fin d`. -/
  word : List (Fin d)
  /-- Adjacency reduction invariant: consecutive letters are distinct. -/
  isChain : word.IsChain (· ≠ ·)
  deriving DecidableEq

/-- Extensionality for `ReducedTreeWord d` via its underlying word list. -/
@[ext]
theorem ReducedTreeWord.ext {d : ℕ} {u v : ReducedTreeWord d} (h : u.word = v.word) : u = v := by
  cases u; cases v; simp only at h; subst h; rfl

/-- Countability of `ReducedTreeWord d`. -/
instance instCountableReducedTreeWord (d : ℕ) : Countable (ReducedTreeWord d) :=
  Function.Injective.countable (f := ReducedTreeWord.word) fun _ _ h ↦ ReducedTreeWord.ext h

/-- Designated empty-word root of `ReducedTreeWord d`. -/
def reducedTreeRoot (d : ℕ) : ReducedTreeWord d := ⟨[], List.IsChain.nil⟩

/-- Definitional expansion of `SimpleGraph.reducedTreeRoot`. -/
theorem reducedTreeRoot_def (d : ℕ) : reducedTreeRoot d = ⟨[], List.IsChain.nil⟩ := rfl

@[simp, grind =]
theorem word_reducedTreeRoot (d : ℕ) : (reducedTreeRoot d).word = [] := rfl

/-- `ReducedTreeWord d` is inhabited by `reducedTreeRoot d`. -/
instance instInhabitedReducedTreeWord (d : ℕ) : Inhabited (ReducedTreeWord d) :=
  ⟨reducedTreeRoot d⟩

/-- Discrete measurable space structure on `ReducedTreeWord d`. -/
instance instMeasurableSpaceReducedTreeWord (d : ℕ) : MeasurableSpace (ReducedTreeWord d) := ⊤

/-- `ReducedTreeWord d` carries the discrete measurable structure. -/
instance instDiscreteMeasurableSpaceReducedTreeWord (d : ℕ) :
    DiscreteMeasurableSpace (ReducedTreeWord d) := ⟨fun _ ↦ trivial⟩

/-- All singletons in `ReducedTreeWord d` are measurable. -/
instance instMeasurableSingletonClassReducedTreeWord (d : ℕ) :
    MeasurableSingletonClass (ReducedTreeWord d) :=
  DiscreteMeasurableSpace.toMeasurableSingletonClass

/-- Canonical `d`-regular tree on `ReducedTreeWord d`: two reduced words are adjacent if and only
if one is obtained by prepending a single letter `a : Fin d` to the other. -/
def regularTree (d : ℕ) : SimpleGraph (ReducedTreeWord d) where
  Adj u v := (∃ a : Fin d, v.word = a :: u.word) ∨ (∃ a : Fin d, u.word = a :: v.word)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by
    rintro ⟨w, _⟩ (⟨a, h⟩ | ⟨a, h⟩) <;>
    · have hlen := congrArg List.length h; simp at hlen⟩

/-- Definitional expansion of adjacency in `SimpleGraph.regularTree`. -/
theorem regularTree_def (d : ℕ) (u v : ReducedTreeWord d) :
    (regularTree d).Adj u v =
      ((∃ a : Fin d, v.word = a :: u.word) ∨ (∃ a : Fin d, u.word = a :: v.word)) := rfl

@[simp, grind =]
theorem regularTree_adj (d : ℕ) (u v : ReducedTreeWord d) :
    (regularTree d).Adj u v ↔
      (∃ a : Fin d, v.word = a :: u.word) ∨ (∃ a : Fin d, u.word = a :: v.word) := Iff.rfl

/-- Finite neighbor finset of `u : ReducedTreeWord d` in `regularTree d`. -/
def regularTreeNeighbors (d : ℕ) : ReducedTreeWord d → Finset (ReducedTreeWord d)
  | ⟨[], _⟩ =>
      (Finset.univ : Finset (Fin d)).image fun a ↦
        (⟨[a], List.isChain_singleton a⟩ : ReducedTreeWord d)
  | ⟨a :: w, hw⟩ =>
      insert (⟨w, (List.isChain_cons.mp hw).2⟩ : ReducedTreeWord d)
        (((Finset.univ : Finset (Fin d)).erase a).attach.image fun b ↦
          (⟨b.val :: a :: w, List.isChain_cons_cons.mpr ⟨(Finset.mem_erase.mp b.property).1, hw⟩⟩ :
            ReducedTreeWord d))

theorem mem_regularTreeNeighbors (d : ℕ) (u v : ReducedTreeWord d) :
    v ∈ regularTreeNeighbors d u ↔ (regularTree d).Adj u v := by
  rcases u with ⟨_ | ⟨a, w⟩, hu⟩
  · simp only [regularTreeNeighbors, Finset.mem_image, Finset.mem_univ, true_and, regularTree_adj]
    constructor
    · rintro ⟨b, rfl⟩; exact Or.inl ⟨b, rfl⟩
    · rintro (⟨b, hb⟩ | ⟨b, hb⟩)
      · exact ⟨b, ReducedTreeWord.ext hb.symm⟩
      · simp at hb
  · simp only [regularTreeNeighbors, Finset.mem_insert, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists, Finset.mem_erase, Finset.mem_univ, and_true, regularTree_adj]
    constructor
    · rintro (rfl | ⟨b, _, rfl⟩)
      · exact Or.inr ⟨a, rfl⟩
      · exact Or.inl ⟨b, rfl⟩
    · rintro (⟨b, hb⟩ | ⟨b, hb⟩)
      · have hchain : (b :: a :: w).IsChain (· ≠ ·) := hb ▸ v.isChain
        exact Or.inr ⟨b, (List.isChain_cons_cons.mp hchain).1, ReducedTreeWord.ext hb.symm⟩
      · exact Or.inl (ReducedTreeWord.ext (List.cons.inj hb).2.symm)

/-- Explicit finite neighborhood witness showing `regularTree d` is locally finite for every
`d : ℕ`. -/
instance instLocallyFiniteRegularTree (d : ℕ) : (regularTree d).LocallyFinite :=
  fun u ↦ Fintype.ofFinset (regularTreeNeighbors d u) (mem_regularTreeNeighbors d u)

/-- Every vertex of `regularTree d` has exact degree `d` (in particular for `1 ≤ d`, and equal to
`0` on the single-vertex tree `regularTree 0`). -/
@[simp, grind =]
theorem degree_regularTree (d : ℕ) (v : ReducedTreeWord d) :
    (regularTree d).degree v = d := by
  rw [← (regularTree d).card_neighborFinset_eq_degree]
  have heq : (regularTree d).neighborFinset v = regularTreeNeighbors d v := by
    ext x; rw [mem_neighborFinset, mem_regularTreeNeighbors]
  rw [heq]
  rcases v with ⟨_ | ⟨a, w⟩, hv⟩
  · simp only [regularTreeNeighbors]
    rw [Finset.card_image_of_injective]
    · simp
    · intro b₁ b₂ h; exact (List.cons.inj (congrArg ReducedTreeWord.word h)).1
  · simp only [regularTreeNeighbors]
    have hnotmem : (⟨w, (List.isChain_cons.mp hv).2⟩ : ReducedTreeWord d) ∉
        (((Finset.univ : Finset (Fin d)).erase a).attach.image fun b ↦
          (⟨b.val :: a :: w, List.isChain_cons_cons.mpr ⟨(Finset.mem_erase.mp b.property).1, hv⟩⟩ :
            ReducedTreeWord d)) := by
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      rintro ⟨b, _, hEq⟩
      have hlen := congrArg (fun x : ReducedTreeWord d ↦ x.word.length) hEq
      simp only [List.length_cons] at hlen; omega
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
      have hd : 1 ≤ d := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
      omega
    · intro b₁ b₂ h; exact Subtype.ext (List.cons.inj (congrArg ReducedTreeWord.word h)).1

/-- `regularTree d` is regular of degree `d` for every `d : ℕ`. -/
theorem isRegularOfDegree_regularTree (d : ℕ) : (regularTree d).IsRegularOfDegree d :=
  degree_regularTree d

private theorem reachable_reducedTreeRoot_aux (d : ℕ) :
    ∀ (w : List (Fin d)) (hw : w.IsChain (· ≠ ·)),
      (regularTree d).Reachable ⟨w, hw⟩ (reducedTreeRoot d)
  | [], _ => Reachable.refl _
  | a :: w, hw =>
      have hadj : (regularTree d).Adj ⟨a :: w, hw⟩ ⟨w, (List.isChain_cons.mp hw).2⟩ :=
        Or.inr ⟨a, rfl⟩
      hadj.reachable.trans (reachable_reducedTreeRoot_aux d w (List.isChain_cons.mp hw).2)

/-- `regularTree d` is connected for every `d : ℕ`. -/
theorem connected_regularTree (d : ℕ) : (regularTree d).Connected :=
  ⟨fun u v ↦ (reachable_reducedTreeRoot_aux d u.word u.isChain).trans
    (reachable_reducedTreeRoot_aux d v.word v.isChain).symm⟩

private theorem length_lt_of_cons_edges_nodup {d : ℕ} {x y z : ReducedTreeWord d}
    (hxy : (regularTree d).Adj x y) (q : (regularTree d).Walk y z)
    (hlt : x.word.length < y.word.length) (hnodup : (Walk.cons hxy q).edges.Nodup) :
    x.word.length < z.word.length := by
  induction q generalizing x with
  | nil => exact hlt
  | @cons y w z hyw r ih =>
    have hcons : (s(x, y) :: (Walk.cons hyw r).edges).Nodup := hnodup
    obtain ⟨hnotmem, hnodup_rest⟩ := List.nodup_cons.mp hcons
    have hne_edge : s(x, y) ≠ s(y, w) := fun heq ↦ hnotmem (heq ▸ List.mem_cons_self)
    have hx_up : ∃ a : Fin d, y.word = a :: x.word := by
      rcases hxy with hup | ⟨a, hdown⟩
      · exact hup
      · exfalso; have hlen := congrArg List.length hdown; simp at hlen; omega
    obtain ⟨a, ha⟩ := hx_up
    have hyw_lt : y.word.length < w.word.length := by
      rcases hyw with ⟨b, hup⟩ | ⟨b, hdown⟩
      · rw [hup]; simp
      · exfalso
        have hxw : x = w := ReducedTreeWord.ext (List.cons.inj (ha.symm.trans hdown)).2
        subst hxw; exact hne_edge Sym2.eq_swap
    exact hlt.trans (ih hyw hyw_lt hnodup_rest)

/-- `regularTree d` is acyclic for every `d : ℕ`. -/
theorem isAcyclic_regularTree (d : ℕ) : (regularTree d).IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.not_nil Walk.Nil.nil
  | @cons _ y _ hvy q =>
    have hnodup : (Walk.cons hvy q).edges.Nodup := hc.edges_nodup
    rcases hvy with ⟨a, hup⟩ | ⟨a, hdown⟩
    · have hlt : v.word.length < y.word.length := by rw [hup]; simp
      exact Nat.lt_irrefl _ (length_lt_of_cons_edges_nodup (Or.inl ⟨a, hup⟩) q hlt hnodup)
    · have hlt : y.word.length < v.word.length := by rw [hdown]; simp
      have hvy' : (regularTree d).Adj y v := Or.inl ⟨a, hdown⟩
      obtain ⟨hnotmem, hq_nodup⟩ := List.nodup_cons.mp hnodup
      have hnodup' : (Walk.cons hvy' q.reverse).edges.Nodup := by
        rw [Walk.edges_cons, Walk.edges_reverse, List.nodup_cons, List.mem_reverse, Sym2.eq_swap]
        exact ⟨hnotmem, List.nodup_reverse.mpr hq_nodup⟩
      exact Nat.lt_irrefl _ (length_lt_of_cons_edges_nodup hvy' q.reverse hlt hnodup')

/-- `regularTree d` is a tree (connected and acyclic) for every `d : ℕ`. -/
theorem isTree_regularTree (d : ℕ) : (regularTree d).IsTree :=
  ⟨connected_regularTree d, isAcyclic_regularTree d⟩

/-- Whenever `1 ≤ d`, the simple random walk transition matrix `(regularTree d).srwMatrix` is
row-stochastic. -/
theorem isStochasticMatrix_srwMatrix_regularTree {d : ℕ} (hd : 1 ≤ d) :
    IsStochasticMatrix (regularTree d).srwMatrix :=
  (regularTree d).isStochasticMatrix_srwMatrix fun v ↦ by rw [degree_regularTree]; exact hd

/-- Sharpness at `d = 0`: `(regularTree 0).srwMatrix` is the zero matrix on the isolated root and
is therefore not row-stochastic. -/
theorem not_isStochasticMatrix_srwMatrix_regularTree_zero :
    ¬ IsStochasticMatrix (regularTree 0).srwMatrix := by
  intro hP
  have h1 := hP.tsum_eq_one (reducedTreeRoot 0)
  have h0 : ∀ v : ReducedTreeWord 0, (regularTree 0).srwMatrix (reducedTreeRoot 0) v = 0 := fun v ↦
    (regularTree 0).srwMatrix_of_not_adj (by rintro (⟨a, _⟩ | ⟨a, _⟩) <;> exact Fin.elim0 a)
  simp only [h0, tsum_zero] at h1
  norm_num at h1

end RegularTree

/-! ### 3. Graph-Isomorphism Invariance and Rooted Uniqueness of `d`-Regular Trees -/

section IsoAndRootedUniqueness

/-- Any graph isomorphism preserves simple random walk transition probabilities. -/
theorem Iso.srwMatrix_apply {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] (e : G₁ ≃g G₂) (x y : V₁) :
    G₂.srwMatrix (e x) (e y) = G₁.srwMatrix x y := by
  by_cases hxy : G₁.Adj x y
  · rw [G₁.srwMatrix_of_adj hxy, G₂.srwMatrix_of_adj (e.map_adj_iff.mpr hxy), e.degree_eq x]
  · rw [G₁.srwMatrix_of_not_adj hxy,
      G₂.srwMatrix_of_not_adj (fun h ↦ hxy (e.map_adj_iff.mp h))]

private theorem iso_isStochasticMatrix_srwMatrix_imp {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (e : G₁ ≃g G₂) (hP : IsStochasticMatrix G₁.srwMatrix) :
    IsStochasticMatrix G₂.srwMatrix := by
  refine ⟨G₂.srwMatrix_nonneg, fun u ↦ ?_⟩
  have hcomp : G₂.srwMatrix u = G₁.srwMatrix (e.symm u) ∘ e.symm.toEquiv := by
    ext v; have h := e.srwMatrix_apply (e.symm u) (e.symm v); simpa using h
  rw [hcomp]
  exact ⟨e.symm.toEquiv.summable_iff.mpr (hP.summable (e.symm u)),
    (Equiv.tsum_eq e.symm.toEquiv (G₁.srwMatrix (e.symm u))).trans (hP.tsum_eq_one (e.symm u))⟩

/-- Row-stochasticity of `srwMatrix` is preserved by graph isomorphisms. -/
theorem Iso.isStochasticMatrix_srwMatrix_iff {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (e : G₁ ≃g G₂) : IsStochasticMatrix G₁.srwMatrix ↔ IsStochasticMatrix G₂.srwMatrix :=
  ⟨iso_isStochasticMatrix_srwMatrix_imp e, iso_isStochasticMatrix_srwMatrix_imp e.symm⟩

/-- Pushing `pathLaw G₁.srwMatrix x₀` forward coordinatewise along a graph isomorphism
`e : G₁ ≃g G₂` yields `pathLaw G₂.srwMatrix (e x₀)`. -/
theorem Iso.map_pathLaw_srwMatrix {V₁ V₂ : Type*}
    [Countable V₁] [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
    [Countable V₂] [MeasurableSpace V₂] [MeasurableSingletonClass V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (e : G₁ ≃g G₂) (x₀ : V₁) :
    (pathLaw G₁.srwMatrix x₀).map (fun ω k ↦ e (ω k)) = pathLaw G₂.srwMatrix (e x₀) := by
  classical
  have he_meas : Measurable (e : V₁ → V₂) := measurable_of_countable _
  by_cases hP₁ : IsStochasticMatrix G₁.srwMatrix
  · have hP₂ : IsStochasticMatrix G₂.srwMatrix := (e.isStochasticMatrix_srwMatrix_iff).mp hP₁
    let _ := isProbabilityMeasure_pathLaw hP₁ x₀
    let _ := isMarkovKernel_transitionKernelOfMatrix hP₂
    rw [pathLaw_eq_markovChainLaw hP₂ (e x₀)]
    have hlaw : ProbabilityTheory.HasLaw (fun (ω : ℕ → V₁) (k : ℕ) ↦ e (ω k))
        (markovChainLaw (Measure.dirac (e x₀)) (transitionKernelOfMatrix G₂.srwMatrix))
        (pathLaw G₁.srwMatrix x₀) := by
      have hX : ∀ k : ℕ, AEMeasurable (fun ω : ℕ → V₁ ↦ e (ω k)) (pathLaw G₁.srwMatrix x₀) :=
        fun k ↦ (he_meas.comp (measurable_pi_apply k)).aemeasurable
      refine (hasLaw_markovChainLaw_iff_prefixLaw_singleton
        (X := fun k (ω : ℕ → V₁) ↦ e (ω k)) (ν := Measure.dirac (e x₀))
        (κ := transitionKernelOfMatrix G₂.srwMatrix) hX).mpr ?_
      intro n w
      have hw : prefixLaw (pathLaw G₁.srwMatrix x₀) (fun k ω ↦ e (ω k)) (n + 1) {w} =
          (pathLaw G₁.srwMatrix x₀) {ω | ∀ i : Fin (n + 1), e (ω i.val) = w i} :=
        prefixLaw_singleton_eq_measure (fun i ↦ hX i.val) w
      rw [hw]
      have hset : {ω : ℕ → V₁ | ∀ i : Fin (n + 1), e (ω i.val) = w i} =
          {ω : ℕ → V₁ | ∀ i : Fin (n + 1), ω i.val = e.symm (w i)} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        exact forall_congr' fun i ↦ e.toEquiv.eq_symm_apply.symm
      rw [hset, pathLaw_cylinder_eq_prod hP₁ n x₀ (fun i ↦ e.symm (w i))]
      have h0 : (if x₀ = e.symm (w 0) then (1 : ℝ≥0∞) else 0) =
          (Measure.dirac (e x₀) : Measure V₂) {w 0} := by
        rw [Measure.dirac_apply' _ (measurableSet_singleton (w 0)), Set.indicator_singleton,
          Pi.single_apply]
        change (if x₀ = e.symm (w 0) then (1 : ℝ≥0∞) else 0) = if e x₀ = w 0 then 1 else 0
        exact if_congr e.toEquiv.eq_symm_apply rfl rfl
      rw [h0]; congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [transitionKernelOfMatrix_apply_singleton]
      have hmat := e.srwMatrix_apply (e.symm (w i.castSucc)) (e.symm (w i.succ))
      simpa using congrArg ENNReal.ofReal hmat.symm
    exact hlaw.map_eq
  · have hP₂ : ¬ IsStochasticMatrix G₂.srwMatrix :=
      fun h ↦ hP₁ ((e.isStochasticMatrix_srwMatrix_iff).mpr h)
    rw [pathLaw_eq_zero_of_not_isStochasticMatrix hP₁,
      pathLaw_eq_zero_of_not_isStochasticMatrix hP₂, Measure.map_zero]

/-- Any graph isomorphism `e : G₁ ≃g G₂` preserves the distribution of `regenerationCount n` under
the simple random walk path measure. -/
theorem Iso.map_regenerationCount_pathLaw_srwMatrix {V₁ V₂ : Type*}
    [Countable V₁] [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
    [Countable V₂] [MeasurableSpace V₂] [MeasurableSingletonClass V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (e : G₁ ≃g G₂) (x₀ : V₁) (n : ℕ) :
    (pathLaw G₁.srwMatrix x₀).map (regenerationCount n) =
      (pathLaw G₂.srwMatrix (e x₀)).map (regenerationCount n) := by
  have he_meas : Measurable (e : V₁ → V₂) := measurable_of_countable _
  have hpath_meas : Measurable (fun (ω : ℕ → V₁) (k : ℕ) ↦ e (ω k)) := by fun_prop
  rw [← e.map_pathLaw_srwMatrix x₀, Measure.map_map (measurable_regenerationCount n) hpath_meas]
  have hcomp : (regenerationCount n ∘ fun (ω : ℕ → V₁) (k : ℕ) ↦ e (ω k)) =
      regenerationCount n := by ext ω; exact regenerationCount_comp_injective e.injective n ω
  rw [hcomp]

/-- Any graph isomorphism `e : G₁ ≃g G₂` preserves real upper-tail probabilities of
`regenerationCount n`. -/
theorem Iso.measureReal_le_regenerationCount_pathLaw_srwMatrix {V₁ V₂ : Type*}
    [Countable V₁] [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
    [Countable V₂] [MeasurableSpace V₂] [MeasurableSingletonClass V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (e : G₁ ≃g G₂) (x₀ : V₁) (n : ℕ) (u : ℝ) :
    (pathLaw G₁.srwMatrix x₀).real {ω | u ≤ (regenerationCount n ω : ℝ)} =
      (pathLaw G₂.srwMatrix (e x₀)).real {ω | u ≤ (regenerationCount n ω : ℝ)} := by
  have hs : MeasurableSet {k : ℕ | u ≤ (k : ℝ)} := trivial
  have h1 := map_measureReal_apply (μ := pathLaw G₁.srwMatrix x₀)
    (measurable_regenerationCount n) hs
  have h2 := map_measureReal_apply (μ := pathLaw G₂.srwMatrix (e x₀))
    (measurable_regenerationCount n) hs
  exact h1.symm.trans ((congrArg (fun ν : Measure ℕ ↦ ν.real {k : ℕ | u ≤ (k : ℝ)})
    (e.map_regenerationCount_pathLaw_srwMatrix x₀ n)).trans h2)

/-- Any graph isomorphism `e : G₁ ≃g G₂` preserves the real probability of `HasRegeneration n`. -/
theorem Iso.measureReal_hasRegeneration_pathLaw_srwMatrix {V₁ V₂ : Type*}
    [Countable V₁] [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
    [Countable V₂] [MeasurableSpace V₂] [MeasurableSingletonClass V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (e : G₁ ≃g G₂) (x₀ : V₁) (n : ℕ) :
    (pathLaw G₁.srwMatrix x₀).real {ω | HasRegeneration n ω} =
      (pathLaw G₂.srwMatrix (e x₀)).real {ω | HasRegeneration n ω} := by
  simp_rw [hasRegeneration_iff_one_le_cast]
  exact e.measureReal_le_regenerationCount_pathLaw_srwMatrix x₀ n 1

private noncomputable def regularTreeRootStep {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (x₀ : V) : Fin d ≃ G.neighborSet x₀ :=
  (Fintype.equivFinOfCardEq ((G.card_neighborSet_eq_degree x₀).trans (hreg x₀))).symm

private noncomputable def regularTreeChildStep {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (u p : V) (hup : G.Adj u p) (a : Fin d) :
    {b : Fin d // b ≠ a} ≃ {z : V // G.Adj u z ∧ z ≠ p} := by
  classical
  let sL : Finset (Fin d) := (Finset.univ : Finset (Fin d)).erase a
  let sR : Finset V := (G.neighborFinset u).erase p
  have hcard : Fintype.card sL = Fintype.card sR := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_erase_of_mem ((G.mem_neighborFinset u p).mpr hup), Finset.card_fin,
      G.card_neighborFinset_eq_degree, hreg u]
  have eL : {b : Fin d // b ≠ a} ≃ sL :=
    { toFun := fun b ↦ ⟨b.val, Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ b.val⟩⟩
      invFun := fun b ↦ ⟨b.val, (Finset.mem_erase.mp b.property).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have eR : sR ≃ {z : V // G.Adj u z ∧ z ≠ p} :=
    { toFun := fun z ↦
        ⟨z.val, (G.mem_neighborFinset u z.val).mp (Finset.mem_erase.mp z.property).2,
          (Finset.mem_erase.mp z.property).1⟩
      invFun := fun z ↦
        ⟨z.val, Finset.mem_erase.mpr ⟨z.property.2,
            (G.mem_neighborFinset u z.val).mpr z.property.1⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (eL.trans (Fintype.equivOfCardEq hcard)).trans eR

private noncomputable def wordToEdge {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (x₀ : V) :
    (a : Fin d) → (rest : List (Fin d)) → (a :: rest).IsChain (· ≠ ·) →
      {q : V × V // G.Adj q.1 q.2}
  | a, [], _ =>
      let z := regularTreeRootStep hreg x₀ a
      ⟨(z.val, x₀), z.property.symm⟩
  | a, b :: rest', hchain =>
      have hab : a ≠ b := (List.isChain_cons_cons.mp hchain).1
      have hrest : (b :: rest').IsChain (· ≠ ·) := (List.isChain_cons_cons.mp hchain).2
      let prev := wordToEdge hreg x₀ b rest' hrest
      let z := regularTreeChildStep hreg prev.val.1 prev.val.2 prev.property b ⟨a, hab⟩
      ⟨(z.val, prev.val.1), z.property.1.symm⟩

private noncomputable def wordToVert {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (x₀ : V) : ReducedTreeWord d → V
  | ⟨[], _⟩ => x₀
  | ⟨a :: rest, h⟩ => (wordToEdge hreg x₀ a rest h).val.1

private theorem wordToEdge_snd {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (x₀ : V) (u : ReducedTreeWord d) (a : Fin d)
    (h : (a :: u.word).IsChain (· ≠ ·)) :
    (wordToEdge hreg x₀ a u.word h).val.2 = wordToVert hreg x₀ u := by
  rcases u with ⟨_ | ⟨b, rest'⟩, _⟩ <;> rfl

private theorem wordToVert_adj {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (x₀ : V) {u v : ReducedTreeWord d}
    (huv : (regularTree d).Adj u v) :
    G.Adj (wordToVert hreg x₀ u) (wordToVert hreg x₀ v) := by
  rcases huv with ⟨a, hv⟩ | ⟨a, hu⟩
  · rcases v with ⟨w, hw⟩; dsimp only at hv; subst hv
    have hadj := (wordToEdge hreg x₀ a u.word hw).property
    rw [wordToEdge_snd hreg x₀ u a hw] at hadj; exact hadj.symm
  · rcases u with ⟨w, hw⟩; dsimp only at hu; subst hu
    have hadj := (wordToEdge hreg x₀ a v.word hw).property
    rwa [wordToEdge_snd hreg x₀ v a hw] at hadj

private theorem wordToVert_local_inj {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (x₀ : V) {u v₁ v₂ : ReducedTreeWord d}
    (h₁ : (regularTree d).Adj u v₁) (h₂ : (regularTree d).Adj u v₂)
    (heq : wordToVert hreg x₀ v₁ = wordToVert hreg x₀ v₂) :
    v₁ = v₂ := by
  rcases u with ⟨_ | ⟨b, rest⟩, hu⟩
  · rcases h₁ with ⟨a₁, hv₁⟩ | ⟨_, hv₁⟩ <;> rcases h₂ with ⟨a₂, hv₂⟩ | ⟨_, hv₂⟩
    · rcases v₁ with ⟨_, hw₁⟩; rcases v₂ with ⟨_, hw₂⟩
      dsimp only at hv₁ hv₂; subst hv₁; subst hv₂
      have ha : a₁ = a₂ := (regularTreeRootStep hreg x₀).injective (Subtype.ext heq)
      subst ha; rfl
    · simp at hv₂
    · simp at hv₁
    · simp at hv₁
  · let prev := wordToEdge hreg x₀ b rest hu
    have hpar_val : prev.val.2 = wordToVert hreg x₀ ⟨rest, (List.isChain_cons.mp hu).2⟩ :=
      wordToEdge_snd hreg x₀ ⟨rest, (List.isChain_cons.mp hu).2⟩ b hu
    rcases h₁ with ⟨a₁, hv₁⟩ | ⟨_, hv₁⟩ <;> rcases h₂ with ⟨a₂, hv₂⟩ | ⟨_, hv₂⟩
    · rcases v₁ with ⟨_, hw₁⟩; rcases v₂ with ⟨_, hw₂⟩
      dsimp only at hv₁ hv₂; subst hv₁; subst hv₂
      have hab₁ : a₁ ≠ b := (List.isChain_cons_cons.mp hw₁).1
      have hab₂ : a₂ ≠ b := (List.isChain_cons_cons.mp hw₂).1
      have hchild :
          regularTreeChildStep hreg prev.val.1 prev.val.2 prev.property b ⟨a₁, hab₁⟩ =
          regularTreeChildStep hreg prev.val.1 prev.val.2 prev.property b ⟨a₂, hab₂⟩ :=
              Subtype.ext heq
      have ha : a₁ = a₂ :=
        congrArg Subtype.val ((regularTreeChildStep hreg _ _ _ b).injective hchild)
      subst ha; rfl
    · rcases v₁ with ⟨_, hw₁⟩; dsimp only at hv₁ hv₂; subst hv₁
      have hv₂_eq : v₂ = ⟨rest, (List.isChain_cons.mp hu).2⟩ :=
        ReducedTreeWord.ext (List.cons.inj hv₂).2.symm
      subst hv₂_eq
      have hne := (regularTreeChildStep hreg prev.val.1 prev.val.2 prev.property b
        ⟨a₁, (List.isChain_cons_cons.mp hw₁).1⟩).property.2
      exact (hne (heq.trans hpar_val.symm)).elim
    · rcases v₂ with ⟨_, hw₂⟩; dsimp only at hv₁ hv₂; subst hv₂
      have hv₁_eq : v₁ = ⟨rest, (List.isChain_cons.mp hu).2⟩ :=
        ReducedTreeWord.ext (List.cons.inj hv₁).2.symm
      subst hv₁_eq
      have hne := (regularTreeChildStep hreg prev.val.1 prev.val.2 prev.property b
        ⟨a₂, (List.isChain_cons_cons.mp hw₂).1⟩).property.2
      exact (hne (heq.symm.trans hpar_val.symm)).elim
    · exact ReducedTreeWord.ext ((List.cons.inj hv₁).2.symm.trans (List.cons.inj hv₂).2)

private theorem wordToVert_local_surj {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (x₀ : V) (u : ReducedTreeWord d) {z : V}
    (hz : G.Adj (wordToVert hreg x₀ u) z) :
    ∃ v : ReducedTreeWord d, (regularTree d).Adj u v ∧ wordToVert hreg x₀ v = z := by
  rcases u with ⟨_ | ⟨b, rest⟩, hu⟩
  · let a := (regularTreeRootStep hreg x₀).symm ⟨z, hz⟩
    refine ⟨⟨[a], List.isChain_singleton a⟩, Or.inl ⟨a, rfl⟩, ?_⟩
    exact congrArg Subtype.val ((regularTreeRootStep hreg x₀).apply_symm_apply ⟨z, hz⟩)
  · let prev := wordToEdge hreg x₀ b rest hu
    have hpar_val : prev.val.2 = wordToVert hreg x₀ ⟨rest, (List.isChain_cons.mp hu).2⟩ :=
      wordToEdge_snd hreg x₀ ⟨rest, (List.isChain_cons.mp hu).2⟩ b hu
    by_cases hzp : z = prev.val.2
    · refine ⟨⟨rest, (List.isChain_cons.mp hu).2⟩, Or.inr ⟨b, rfl⟩, ?_⟩; rw [hzp, hpar_val]
    · let a := (regularTreeChildStep hreg prev.val.1 prev.val.2 prev.property b).symm ⟨z, hz, hzp⟩
      refine ⟨⟨a.val :: b :: rest, List.isChain_cons_cons.mpr ⟨a.property, hu⟩⟩, Or.inl ⟨a.val,
          rfl⟩, ?_⟩
      exact congrArg Subtype.val
        ((regularTreeChildStep hreg prev.val.1 prev.val.2 prev.property b).apply_symm_apply ⟨z,
            hz, hzp⟩)

private theorem isChain_edges_map_of_local_inj {V₁ V₂ : Type*}
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (φ : T₁ →g T₂)
    (hloc : ∀ u v₁ v₂, T₁.Adj u v₁ → T₁.Adj u v₂ → φ v₁ = φ v₂ → v₁ = v₂) :
    ∀ {u v : V₁} (p : T₁.Walk u v), p.IsPath → List.IsChain (· ≠ ·) (p.map φ).edges
  | _, _, .nil, _ => .nil
  | _, _, .cons _ .nil, _ => .singleton _
  | u, _, @Walk.cons _ _ _ y _ huv (@Walk.cons _ _ _ w _ hvw r), hp => by
      have hp_rest : (Walk.cons hvw r).IsPath := hp.of_cons
      have hu_not_mem : u ∉ (Walk.cons hvw r).support := (Walk.cons_isPath_iff huv _).mp hp |>.2
      have hne_edge : s(φ u, φ y) ≠ s(φ y, φ w) := by
        intro heq
        have hne_uv : φ u ≠ φ y := T₂.ne_of_adj (φ.map_adj huv)
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hne_uv h1
        · have huw : u = w := hloc y u w huv.symm hvw h1
          have hw_mem : w ∈ (Walk.cons hvw r).support := by
            rw [Walk.support_cons]; exact List.mem_cons_of_mem y (Walk.start_mem_support r)
          exact hu_not_mem (huw ▸ hw_mem)
      simp only [Walk.map_cons, Walk.edges_cons]
      exact List.isChain_cons_cons.mpr ⟨hne_edge, isChain_edges_map_of_local_inj φ hloc _ hp_rest⟩

/-- **Rooted uniqueness of `d`-regular trees**: for every locally finite `d`-regular tree `G` and
every vertex `x₀ : V`, there exists a graph isomorphism `e : G ≃g regularTree d` satisfying
`e x₀ = reducedTreeRoot d`. -/
theorem IsTree.exists_iso_regularTree {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hT : G.IsTree) (hreg : G.IsRegularOfDegree d) (x₀ : V) :
    ∃ e : G ≃g regularTree d, e x₀ = reducedTreeRoot d := by
  let φ : regularTree d →g G := ⟨wordToVert hreg x₀, fun huv ↦ wordToVert_adj hreg x₀ huv⟩
  have hroot : φ (reducedTreeRoot d) = x₀ := rfl
  have hinj : Function.Injective φ := by
    intro w₁ w₂ hφ
    obtain ⟨p, hp⟩ := (connected_regularTree d w₁ w₂).exists_isPath
    have hchain := isChain_edges_map_of_local_inj φ
      (fun u v₁ v₂ h₁ h₂ heq ↦ wordToVert_local_inj hreg x₀ h₁ h₂ heq) p hp
    have hpath_map : (p.map φ).IsPath := (hT.isAcyclic.isPath_iff_isChain (p.map φ)).mpr hchain
    have hnil_map : (p.map φ).Nil := hpath_map.nil_iff_eq.mpr hφ
    have hlen : p.length = 0 := by
      have hm : (p.map φ).length = 0 := Walk.length_eq_zero_iff.mpr hnil_map
      rwa [Walk.length_map] at hm
    exact Walk.eq_of_length_eq_zero hlen
  have hsurj : Function.Surjective φ := by
    intro y; obtain ⟨p⟩ := hT.connected x₀ y
    have hwalk : ∀ {z y : V} (q : G.Walk z y), z ∈ Set.range φ → y ∈ Set.range φ := by
      intro z y q hz; induction q with
      | nil => exact hz
      | @cons z v y hzv r ih =>
        obtain ⟨w, rfl⟩ := hz
        obtain ⟨w', _, hw'⟩ := wordToVert_local_surj hreg x₀ w hzv
        exact ih ⟨w', hw'⟩
    exact hwalk p ⟨reducedTreeRoot d, hroot⟩
  let eRev : regularTree d ≃g G :=
    { toEquiv := Equiv.ofBijective φ ⟨hinj, hsurj⟩
      map_rel_iff' := fun {w₁ w₂} ↦ by
        change G.Adj (φ w₁) (φ w₂) ↔ (regularTree d).Adj w₁ w₂
        refine ⟨fun hadj ↦ ?_, fun hadj ↦ φ.map_adj hadj⟩
        obtain ⟨w₂', _, hw₂'_eq⟩ := wordToVert_local_surj hreg x₀ w₁ hadj
        rwa [← hinj hw₂'_eq] }
  exact ⟨eRev.symm, (eRev.toEquiv.symm_apply_eq).mpr hroot.symm⟩

/-- **Rooted regularity invariance of `regenerationCount`**: for every `d : ℕ`, every locally
finite `d`-regular tree `G` on a countable measurable vertex space with measurable singletons, and
every starting vertex `x₀ : V`, the law of `regenerationCount n` under `pathLaw G.srwMatrix x₀`
coincides with the law of `regenerationCount n` under
`pathLaw (regularTree d).srwMatrix (reducedTreeRoot d)`. -/
theorem IsTree.map_regenerationCount_pathLaw_eq_regularTree {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hT : G.IsTree) (hreg : G.IsRegularOfDegree d) (x₀ : V) (n : ℕ) :
    (pathLaw G.srwMatrix x₀).map (regenerationCount n) =
      (pathLaw (regularTree d).srwMatrix (reducedTreeRoot d)).map (regenerationCount n) := by
  obtain ⟨e, he⟩ := hT.exists_iso_regularTree hreg x₀
  rw [← he]; exact e.map_regenerationCount_pathLaw_srwMatrix x₀ n

/-- Specialization of `IsTree.map_regenerationCount_pathLaw_eq_regularTree` to `3`-regular trees. -/
theorem map_regenerationCount_pathLaw_eq_regularTree_three {V₃ : Type*}
    [Countable V₃] [MeasurableSpace V₃] [MeasurableSingletonClass V₃]
    (G₃ : SimpleGraph V₃) [G₃.LocallyFinite]
    (hT₃ : G₃.IsTree) (hreg₃ : G₃.IsRegularOfDegree 3) (x₀ : V₃) (n : ℕ) :
    (pathLaw G₃.srwMatrix x₀).map (regenerationCount n) =
      (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).map (regenerationCount n) :=
  hT₃.map_regenerationCount_pathLaw_eq_regularTree hreg₃ x₀ n

/-- Real upper-tail invariance of `regenerationCount n` across all locally finite `3`-regular
trees and starting vertices. -/
theorem measureReal_le_regenerationCount_eq_regularTree_three {V₃ : Type*}
    [Countable V₃] [MeasurableSpace V₃] [MeasurableSingletonClass V₃]
    (G₃ : SimpleGraph V₃) [G₃.LocallyFinite]
    (hT₃ : G₃.IsTree) (hreg₃ : G₃.IsRegularOfDegree 3) (x₀ : V₃) (n : ℕ) (u : ℝ) :
    (pathLaw G₃.srwMatrix x₀).real {ω | u ≤ (regenerationCount n ω : ℝ)} =
      (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real
        {ω | u ≤ (regenerationCount n ω : ℝ)} := by
  obtain ⟨e, he⟩ := hT₃.exists_iso_regularTree hreg₃ x₀
  rw [← he]; exact e.measureReal_le_regenerationCount_pathLaw_srwMatrix x₀ n u

/-- Real event-probability invariance of `HasRegeneration n` across all locally finite `3`-regular
trees and starting vertices. -/
theorem measureReal_hasRegeneration_eq_regularTree_three {V₃ : Type*}
    [Countable V₃] [MeasurableSpace V₃] [MeasurableSingletonClass V₃]
    (G₃ : SimpleGraph V₃) [G₃.LocallyFinite]
    (hT₃ : G₃.IsTree) (hreg₃ : G₃.IsRegularOfDegree 3) (x₀ : V₃) (n : ℕ) :
    (pathLaw G₃.srwMatrix x₀).real {ω | HasRegeneration n ω} =
      (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real
        {ω | HasRegeneration n ω} := by
  obtain ⟨e, he⟩ := hT₃.exists_iso_regularTree hreg₃ x₀
  rw [← he]; exact e.measureReal_hasRegeneration_pathLaw_srwMatrix x₀ n

end IsoAndRootedUniqueness

end SimpleGraph
