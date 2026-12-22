/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomWalk.TreeRegeneration.RegularTree

import Mathlib.Logic.Small.Defs

/-!
# Tree Regeneration Conjectures and Unconditional Small-Horizon Theorems

This module states László Márton Tóth's (2023) open Tree Regeneration Conjectures (in both event
and stochastic-dominance forms, as formulated in Imre Péter Tóth, *"Lonely passenger problem: the
more buses there are, the more lonely passengers there will be"*, 2025, Appendix A.1) strictly as
canonical `Prop` predicates, proves the unconditional dominance-to-event reduction and
universe-polymorphic comparison eliminators, establishes the exact horizon-`2` regeneration
probability on every positive-degree locally finite graph, proves unconditional stochastic
dominance and event inequalities for all horizons `n ≤ 2`, and evaluates the strict witness
`2 / 3 < 3 / 4` comparing `regularTree 3` against `regularTree 4` at `n = 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `SimpleGraph.TreeRegenerationEventConjecture`: event form of the Tree Regeneration Conjecture.
* `SimpleGraph.TreeRegenerationDominanceConjecture`: stochastic-dominance form of the Tree
  Regeneration Conjecture.

## Main results

* `SimpleGraph.TreeRegenerationDominanceConjecture.treeRegenerationEventConjecture`,
  `SimpleGraph.TreeRegenerationDominanceConjecture.measureReal_le_of_isRegularOfDegree_three`,
  `SimpleGraph.TreeRegenerationEventConjecture.measureReal_le_of_isRegularOfDegree_three`:
  unconditional dominance-to-event reduction and universe-polymorphic comparison eliminators.
* `SimpleGraph.measureReal_hasRegeneration_zero_eq_zero`,
  `SimpleGraph.measureReal_le_regenerationCount_zero`,
  `SimpleGraph.measureReal_hasRegeneration_one_eq_one`,
  `SimpleGraph.measureReal_le_regenerationCount_one`,
  `SimpleGraph.measureReal_regenerationCount_two_eq_zero`,
  `SimpleGraph.measureReal_regenerationCount_two_eq_two`,
  `SimpleGraph.measureReal_hasRegeneration_two`,
  `SimpleGraph.measureReal_le_regenerationCount_two`,
  `SimpleGraph.measureReal_hasRegeneration_two_of_isRegularOfDegree`,
  `SimpleGraph.measureReal_hasRegeneration_two_regularTree`:
  exact regeneration probabilities and upper-tail distributions for horizons `n ≤ 2`.
* `SimpleGraph.treeRegeneration_dominance_zero`, `SimpleGraph.treeRegeneration_event_zero`,
  `SimpleGraph.treeRegeneration_dominance_one`, `SimpleGraph.treeRegeneration_event_one`,
  `SimpleGraph.treeRegeneration_dominance_two`, `SimpleGraph.treeRegeneration_event_two`,
  `SimpleGraph.treeRegeneration_dominance_of_le_two`,
  `SimpleGraph.treeRegeneration_event_of_le_two`,
  `SimpleGraph.measureReal_hasRegeneration_two_regularTree_three`,
  `SimpleGraph.measureReal_hasRegeneration_two_regularTree_four`,
  `SimpleGraph.measureReal_hasRegeneration_two_regularTree_three_lt_four`:
  unconditional small-horizon (`n ≤ 2`) bounds and strict `regularTree 3` vs. `regularTree 4`
  witness at `n = 2`.

## References

* Imre Péter Tóth, *Lonely passenger problem: the more buses there are, the more lonely passengers
  there will be*, 2025, Appendix A.1 (formulating László Márton Tóth's 2023 open Tree
  Regeneration Conjectures).
-/

public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
open TauCeti.Probability
open scoped BigOperators ENNReal Finset

namespace SimpleGraph

/-! ### 1. Open Tree Regeneration Conjectures and Reductions -/

section Conjectures

/-- **László Márton Tóth's Tree Regeneration Event Conjecture** (open problem, 2023; formulated in
Imre Péter Tóth, *"Lonely passenger problem: the more buses there are, the more lonely passengers
there will be"*, 2025, Appendix A.1; strictly a `Prop` definition, never a `megatheorem`): for
every locally finite tree `T` on a countable measurable vertex space with measurable singletons in
which every vertex has degree at least `3`, every starting vertex `y₀ : V`, and every horizon
`n : ℕ`, the probability that a simple symmetric random walk on `T` experiences an edge
regeneration by step `n` is at least the corresponding probability on the `3`-regular tree
`regularTree 3`. -/
@[expose] def TreeRegenerationEventConjecture : Prop :=
  ∀ (V : Type) [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (T : SimpleGraph V) [T.LocallyFinite],
    T.IsTree → (∀ v : V, 3 ≤ T.degree v) → ∀ (y₀ : V) (n : ℕ),
      (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real {ω | HasRegeneration n ω} ≤
        (pathLaw T.srwMatrix y₀).real {ω | HasRegeneration n ω}

/-- Definitional unfolding of `SimpleGraph.TreeRegenerationEventConjecture`. -/
theorem treeRegenerationEventConjecture_def :
    TreeRegenerationEventConjecture =
      ∀ (V : Type) [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
        (T : SimpleGraph V) [T.LocallyFinite],
        T.IsTree → (∀ v : V, 3 ≤ T.degree v) → ∀ (y₀ : V) (n : ℕ),
          (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real {ω | HasRegeneration n ω} ≤
            (pathLaw T.srwMatrix y₀).real {ω | HasRegeneration n ω} := rfl

@[simp, grind =]
theorem treeRegenerationEventConjecture_iff :
    TreeRegenerationEventConjecture ↔
      ∀ (V : Type) [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
        (T : SimpleGraph V) [T.LocallyFinite],
        T.IsTree → (∀ v : V, 3 ≤ T.degree v) → ∀ (y₀ : V) (n : ℕ),
          (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real {ω | HasRegeneration n ω} ≤
            (pathLaw T.srwMatrix y₀).real {ω | HasRegeneration n ω} := Iff.rfl

/-- **László Márton Tóth's Tree Regeneration Stochastic-Dominance Conjecture** (open problem,
2023; formulated in Imre Péter Tóth, *"Lonely passenger problem: the more buses there are, the
more lonely passengers there will be"*, 2025, Appendix A.1; strictly a `Prop` definition, never a
`megatheorem`): for every locally finite tree `T` on a countable measurable vertex space with
measurable singletons in which every vertex has degree at least `3`, every starting vertex
`y₀ : V`, every horizon `n : ℕ`, and every real threshold `u : ℝ`, the upper-tail probability
`P(regenerationCount n ≥ u)` for the simple symmetric random walk on `T` is at least the
corresponding upper-tail probability on `regularTree 3`. -/
@[expose] def TreeRegenerationDominanceConjecture : Prop :=
  ∀ (V : Type) [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (T : SimpleGraph V) [T.LocallyFinite],
    T.IsTree → (∀ v : V, 3 ≤ T.degree v) → ∀ (y₀ : V) (n : ℕ) (u : ℝ),
      (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real
        {ω | u ≤ (regenerationCount n ω : ℝ)} ≤
      (pathLaw T.srwMatrix y₀).real
        {ω | u ≤ (regenerationCount n ω : ℝ)}

/-- Definitional unfolding of `SimpleGraph.TreeRegenerationDominanceConjecture`. -/
theorem treeRegenerationDominanceConjecture_def :
    TreeRegenerationDominanceConjecture =
      ∀ (V : Type) [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
        (T : SimpleGraph V) [T.LocallyFinite],
        T.IsTree → (∀ v : V, 3 ≤ T.degree v) → ∀ (y₀ : V) (n : ℕ) (u : ℝ),
          (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real
            {ω | u ≤ (regenerationCount n ω : ℝ)} ≤
          (pathLaw T.srwMatrix y₀).real {ω | u ≤ (regenerationCount n ω : ℝ)} := rfl

@[simp, grind =]
theorem treeRegenerationDominanceConjecture_iff :
    TreeRegenerationDominanceConjecture ↔
      ∀ (V : Type) [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
        (T : SimpleGraph V) [T.LocallyFinite],
        T.IsTree → (∀ v : V, 3 ≤ T.degree v) → ∀ (y₀ : V) (n : ℕ) (u : ℝ),
          (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real
            {ω | u ≤ (regenerationCount n ω : ℝ)} ≤
          (pathLaw T.srwMatrix y₀).real {ω | u ≤ (regenerationCount n ω : ℝ)} := Iff.rfl

/-- **Dominance-to-event reduction**: the Tree Regeneration Stochastic-Dominance Conjecture
unconditionally implies the Tree Regeneration Event Conjecture by specializing the threshold to
`u = 1`. -/
theorem TreeRegenerationDominanceConjecture.treeRegenerationEventConjecture
    (h : TreeRegenerationDominanceConjecture) :
    TreeRegenerationEventConjecture := by
  intro V _ _ _ T _ hT hdeg y₀ n
  simp_rw [hasRegeneration_iff_one_le_cast]
  exact h V T hT hdeg y₀ n 1

private theorem exists_small_tree_copy {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (T : SimpleGraph V) [T.LocallyFinite] (hT : T.IsTree) (hdeg : ∀ v : V, 3 ≤ T.degree v)
    (y₀ : V) (n : ℕ) :
    ∃ (W : Type) (_ : Countable W) (_ : MeasurableSpace W) (_ : MeasurableSingletonClass W)
      (T₀ : SimpleGraph W) (_ : T₀.LocallyFinite) (z₀ : W),
      T₀.IsTree ∧ (∀ w : W, 3 ≤ T₀.degree w) ∧
        (pathLaw T.srwMatrix y₀).map (regenerationCount n) =
          (pathLaw T₀.srwMatrix z₀).map (regenerationCount n) := by
  obtain ⟨f, hf⟩ := exists_injective_nat V
  have _ : Small.{0} V := small_of_injective hf
  let eV : V ≃ Shrink.{0} V := equivShrink V
  let iso : T ≃g T.map eV.toEmbedding := Iso.map eV T
  let T₀ : SimpleGraph (Shrink.{0} V) := T.map eV.toEmbedding
  let hc : Countable (Shrink.{0} V) := eV.symm.injective.countable
  let hm : MeasurableSpace (Shrink.{0} V) := ⊤
  let _ : DiscreteMeasurableSpace (Shrink.{0} V) := ⟨fun _ ↦ trivial⟩
  let hms : MeasurableSingletonClass (Shrink.{0} V) :=
    DiscreteMeasurableSpace.toMeasurableSingletonClass
  let hlf : T₀.LocallyFinite := fun v ↦
    Fintype.ofEquiv (T.neighborSet (eV.symm v))
      { toFun := fun z ↦ ⟨eV z.val, by simpa [T₀, iso] using iso.map_adj_iff.mpr z.property⟩
        invFun := fun z ↦
          ⟨eV.symm z.val, by simpa [T₀, iso] using iso.symm.map_adj_iff.mpr z.property⟩
        left_inv := fun z ↦ Subtype.ext (eV.symm_apply_apply z.val)
        right_inv := fun z ↦ Subtype.ext (eV.apply_symm_apply z.val) }
  refine ⟨Shrink.{0} V, hc, hm, hms, T₀, hlf, iso y₀, iso.isTree_iff.mp hT, fun v ↦ ?_,
    iso.map_regenerationCount_pathLaw_srwMatrix y₀ n⟩
  have hd : T₀.degree (iso (eV.symm v)) = T.degree (eV.symm v) := iso.degree_eq (eV.symm v)
  have hiv : iso (eV.symm v) = v := eV.apply_symm_apply v
  rw [hiv] at hd
  exact hd.symm ▸ hdeg (eV.symm v)

private theorem measureReal_regenerationCount_pred_eq_of_map_eq
    {V W : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Countable W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {μ : Measure (ℕ → V)} {ν : Measure (ℕ → W)} {n : ℕ}
    (hmap : μ.map (regenerationCount n) = ν.map (regenerationCount n)) (p : ℕ → Prop) :
    μ.real {ω | p (regenerationCount n ω)} = ν.real {ω | p (regenerationCount n ω)} := by
  have hs : MeasurableSet {k : ℕ | p k} := trivial
  have h1 := map_measureReal_apply (μ := μ) (measurable_regenerationCount n) hs
  have h2 := map_measureReal_apply (μ := ν) (measurable_regenerationCount n) hs
  exact h1.symm.trans ((congrArg (fun m : Measure ℕ ↦ m.real {k : ℕ | p k}) hmap).trans h2)

/-- Conditional elimination of `TreeRegenerationDominanceConjecture` for an arbitrary universe
`V : Type*` and an arbitrary locally finite `3`-regular comparison tree `(G₃, x₀)`. -/
theorem TreeRegenerationDominanceConjecture.measureReal_le_of_isRegularOfDegree_three
    (h : TreeRegenerationDominanceConjecture)
    {V₃ : Type*} [Countable V₃] [MeasurableSpace V₃] [MeasurableSingletonClass V₃]
    {G₃ : SimpleGraph V₃} [G₃.LocallyFinite] (hT₃ : G₃.IsTree) (hreg₃ : G₃.IsRegularOfDegree 3)
    (x₀ : V₃)
    {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (hdeg : ∀ v : V, 3 ≤ T.degree v)
    (y₀ : V) (n : ℕ) (u : ℝ) :
    (pathLaw G₃.srwMatrix x₀).real {ω | u ≤ (regenerationCount n ω : ℝ)} ≤
      (pathLaw T.srwMatrix y₀).real {ω | u ≤ (regenerationCount n ω : ℝ)} := by
  rw [measureReal_le_regenerationCount_eq_regularTree_three G₃ hT₃ hreg₃ x₀ n u]
  obtain ⟨W, _, _, _, T₀, _, z₀, hT₀, hdeg₀, hmap⟩ := exists_small_tree_copy T hT hdeg y₀ n
  rw [measureReal_regenerationCount_pred_eq_of_map_eq hmap (fun k ↦ u ≤ (k : ℝ))]
  exact h W T₀ hT₀ hdeg₀ z₀ n u

/-- Conditional elimination of `TreeRegenerationEventConjecture` for an arbitrary universe
`V : Type*` and an arbitrary locally finite `3`-regular comparison tree `(G₃, x₀)`. -/
theorem TreeRegenerationEventConjecture.measureReal_le_of_isRegularOfDegree_three
    (h : TreeRegenerationEventConjecture)
    {V₃ : Type*} [Countable V₃] [MeasurableSpace V₃] [MeasurableSingletonClass V₃]
    {G₃ : SimpleGraph V₃} [G₃.LocallyFinite] (hT₃ : G₃.IsTree) (hreg₃ : G₃.IsRegularOfDegree 3)
    (x₀ : V₃)
    {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (hdeg : ∀ v : V, 3 ≤ T.degree v)
    (y₀ : V) (n : ℕ) :
    (pathLaw G₃.srwMatrix x₀).real {ω | HasRegeneration n ω} ≤
      (pathLaw T.srwMatrix y₀).real {ω | HasRegeneration n ω} := by
  rw [measureReal_hasRegeneration_eq_regularTree_three G₃ hT₃ hreg₃ x₀ n]
  obtain ⟨W, _, _, _, T₀, _, z₀, hT₀, hdeg₀, hmap⟩ := exists_small_tree_copy T hT hdeg y₀ n
  simp_rw [hasRegeneration_iff_pos]
  rw [measureReal_regenerationCount_pred_eq_of_map_eq hmap (fun k ↦ 0 < k)]
  exact h W T₀ hT₀ hdeg₀ z₀ n

end Conjectures

/-! ### 2. Exact Horizon-`0, 1, 2` Distributions, Unconditional Bounds, and Strict Witness -/

section SmallHorizons

/-- At horizon `0`, `HasRegeneration 0` has probability `0` under every measure. -/
theorem measureReal_hasRegeneration_zero_eq_zero {V : Type*} [MeasurableSpace V]
    (μ : Measure (ℕ → V)) : μ.real {ω | HasRegeneration 0 ω} = 0 := by
  have hempty : {ω : ℕ → V | HasRegeneration 0 ω} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω ↦ not_hasRegeneration_zero ω
  rw [hempty, measureReal_empty]

/-- At horizon `0`, `regenerationCount 0 = 0` identically, so under any probability measure the
upper-tail probability equals `1` for `u ≤ 0` and `0` for `0 < u`. -/
theorem measureReal_le_regenerationCount_zero {V : Type*} [MeasurableSpace V]
    (μ : Measure (ℕ → V)) [IsProbabilityMeasure μ] (u : ℝ) [Decidable (u ≤ 0)] :
    μ.real {ω | u ≤ (regenerationCount 0 ω : ℝ)} = if u ≤ 0 then 1 else 0 := by
  split_ifs with hu
  · have huniv : {ω : ℕ → V | u ≤ (regenerationCount 0 ω : ℝ)} = Set.univ := by ext ω; simp [hu]
    rw [huniv, probReal_univ]
  · have hempty : {ω : ℕ → V | u ≤ (regenerationCount 0 ω : ℝ)} = ∅ := by ext ω; simp [hu]
    rw [hempty, measureReal_empty]

/-- At horizon `1`, `HasRegeneration 1` has probability `1` under every probability measure. -/
theorem measureReal_hasRegeneration_one_eq_one {V : Type*} [MeasurableSpace V]
    (μ : Measure (ℕ → V)) [IsProbabilityMeasure μ] : μ.real {ω | HasRegeneration 1 ω} = 1 := by
  have huniv : {ω : ℕ → V | HasRegeneration 1 ω} = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ hasRegeneration_one ω
  rw [huniv, probReal_univ]

/-- At horizon `1`, `regenerationCount 1 = 1` identically, so under any probability measure the
upper-tail probability equals `1` for `u ≤ 1` and `0` for `1 < u`. -/
theorem measureReal_le_regenerationCount_one {V : Type*} [MeasurableSpace V]
    (μ : Measure (ℕ → V)) [IsProbabilityMeasure μ] (u : ℝ) [Decidable (u ≤ 1)] :
    μ.real {ω | u ≤ (regenerationCount 1 ω : ℝ)} = if u ≤ 1 then 1 else 0 := by
  split_ifs with hu
  · have huniv : {ω : ℕ → V | u ≤ (regenerationCount 1 ω : ℝ)} = Set.univ := by ext ω; simp [hu]
    rw [huniv, probReal_univ]
  · have hempty : {ω : ℕ → V | u ≤ (regenerationCount 1 ω : ℝ)} = ∅ := by ext ω; simp [hu]
    rw [hempty, measureReal_empty]

private def twoStepWord {V : Type*} (y₀ z x : V) : Fin 3 → V
  | 0 => y₀
  | 1 => z
  | 2 => x

private def twoStepCyl {V : Type*} (y₀ z x : V) : Set (ℕ → V) :=
  {ω : ℕ → V | ∀ i : Fin 3, ω i.val = twoStepWord y₀ z x i}

private theorem measurableSet_twoStepCyl {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (y₀ z x : V) :
    MeasurableSet (twoStepCyl y₀ z x) := by
  have heq : twoStepCyl y₀ z x =
      ⋂ i : Fin 3, (fun ω : ℕ → V ↦ ω i.val) ⁻¹' {twoStepWord y₀ z x i} := by
    ext ω; simp [twoStepCyl]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.val) (measurableSet_singleton _)

private theorem pairwiseDisjoint_twoStepCyl {V : Type*} (y₀ : V) (s : Set (V × V)) :
    s.PairwiseDisjoint (fun p : V × V ↦ twoStepCyl y₀ p.1 p.2) := fun _ _ _ _ hpne ↦
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hpne
    (Prod.ext ((h₁ 1).symm.trans (h₂ 1)) ((h₁ 2).symm.trans (h₂ 2)))

private theorem pathLaw_twoStepCyl {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v : V, 0 < G.degree v) (y₀ z x : V) :
    pathLaw G.srwMatrix y₀ (twoStepCyl y₀ z x) =
      ENNReal.ofReal (G.srwMatrix y₀ z * G.srwMatrix z x) := by
  classical
  have hP : IsStochasticMatrix G.srwMatrix := G.isStochasticMatrix_srwMatrix hdeg
  rw [twoStepCyl, pathLaw_cylinder_eq_prod hP 2 y₀ (twoStepWord y₀ z x)]
  simp only [twoStepWord, ↓reduceIte, one_mul, Fin.prod_univ_two, Fin.isValue]
  exact (ENNReal.ofReal_mul (G.srwMatrix_nonneg y₀ z)).symm

private def twoStepNeighborEmb {V : Type*} (z : V) : V ↪ V × V :=
  ⟨fun x ↦ (z, x), fun _ _ h ↦ (Prod.mk.inj h).2⟩

private def twoStepNeighborPairs {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (y₀ : V) : Finset (V × V) :=
  (G.neighborFinset y₀).biUnion fun z ↦ (G.neighborFinset z).map (twoStepNeighborEmb z)

private theorem measure_biUnion_twoStepCyl_eq_one {V : Type*} [DecidableEq V] [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v : V, 0 < G.degree v) (y₀ : V) :
    pathLaw G.srwMatrix y₀ (⋃ p ∈ twoStepNeighborPairs G y₀, twoStepCyl y₀ p.1 p.2) = 1 := by
  let pairs := twoStepNeighborPairs G y₀
  change pathLaw G.srwMatrix y₀ (⋃ p ∈ pairs, twoStepCyl y₀ p.1 p.2) = 1
  rw [measure_biUnion_finset (pairwiseDisjoint_twoStepCyl y₀ _)
    (fun p _ ↦ measurableSet_twoStepCyl y₀ p.1 p.2)]
  have hterm : ∀ p ∈ pairs, pathLaw G.srwMatrix y₀ (twoStepCyl y₀ p.1 p.2) =
      ENNReal.ofReal (G.srwMatrix y₀ p.1 * G.srwMatrix p.1 p.2) :=
    fun p _ ↦ pathLaw_twoStepCyl G hdeg y₀ p.1 p.2
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg
    (fun p _ ↦ mul_nonneg (G.srwMatrix_nonneg y₀ p.1) (G.srwMatrix_nonneg p.1 p.2))]
  have hsum : ∑ p ∈ pairs, G.srwMatrix y₀ p.1 * G.srwMatrix p.1 p.2 = 1 := by
    have hdisj_bi : ∀ z₁ ∈ G.neighborFinset y₀, ∀ z₂ ∈ G.neighborFinset y₀, z₁ ≠ z₂ →
        Disjoint ((G.neighborFinset z₁).map (twoStepNeighborEmb z₁))
          ((G.neighborFinset z₂).map (twoStepNeighborEmb z₂)) := by
      intro z₁ _ z₂ _ hne
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_map] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, heq⟩ := hp₂
      exact hne (Prod.mk.inj heq).1.symm
    change ∑ p ∈ (G.neighborFinset y₀).biUnion
        (fun z ↦ (G.neighborFinset z).map (twoStepNeighborEmb z)),
        G.srwMatrix y₀ p.1 * G.srwMatrix p.1 p.2 = 1
    rw [Finset.sum_biUnion hdisj_bi]
    calc ∑ z ∈ G.neighborFinset y₀,
          ∑ p ∈ (G.neighborFinset z).map (twoStepNeighborEmb z),
            G.srwMatrix y₀ p.1 * G.srwMatrix p.1 p.2
        = ∑ z ∈ G.neighborFinset y₀,
            ∑ _x ∈ G.neighborFinset z, (G.degree y₀ : ℝ)⁻¹ * (G.degree z : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          change G.srwMatrix y₀ z * G.srwMatrix z x = _
          rw [G.srwMatrix_of_adj ((G.mem_neighborFinset y₀ z).mp hz),
            G.srwMatrix_of_adj ((G.mem_neighborFinset z x).mp hx)]
      _ = ∑ _z ∈ G.neighborFinset y₀, (G.degree y₀ : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
            mul_left_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hdeg z).ne'), mul_one]
      _ = 1 := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hdeg y₀).ne')]
  rw [hsum, ENNReal.ofReal_one]

private theorem regenerationCount_two_eq_zero_inter_twoStepCyl {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (y₀ : V) :
    {ω : ℕ → V | regenerationCount 2 ω = 0} ∩
        (⋃ p ∈ twoStepNeighborPairs G y₀, twoStepCyl y₀ p.1 p.2) =
      ⋃ z ∈ G.neighborFinset y₀, twoStepCyl y₀ z y₀ := by
  ext ω
  simp only [twoStepNeighborPairs, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
    Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨hR, p, ⟨z, hz, x, _, rfl⟩, hω⟩
    have h0 : ω 0 = y₀ := hω 0
    have h1 : ω 1 = z := hω 1
    have h2 : ω 2 = x := hω 2
    have hne_yz : y₀ ≠ z := G.ne_of_adj ((G.mem_neighborFinset y₀ z).mp hz)
    have hxy₀ : x = y₀ := by
      by_contra hxne
      have hne_sym : s(ω 0, ω 1) ≠ s(ω 1, ω 2) := by
        rw [h0, h1, h2, ne_eq, Sym2.eq_iff]
        rintro (⟨hyz, _⟩ | ⟨hyx, _⟩)
        · exact hne_yz hyz
        · exact hxne hyx.symm
      have hR2 := regenerationCount_two_of_ne hne_sym
      omega
    subst hxy₀
    exact ⟨z, hz, hω⟩
  · rintro ⟨z, hz, hω⟩
    have hsym : s(ω 0, ω 1) = s(ω 1, ω 2) := by
      have h0 : ω 0 = y₀ := hω 0
      have h1 : ω 1 = z := hω 1
      have h2 : ω 2 = y₀ := hω 2
      rw [h0, h1, h2]
      exact Sym2.eq_swap
    refine ⟨regenerationCount_two_of_eq hsym, (z, y₀), ⟨z, hz, y₀, ?_, rfl⟩, hω⟩
    exact (G.mem_neighborFinset z y₀).mpr (((G.mem_neighborFinset y₀ z).mp hz).symm)

/-- Exact probability of zero regenerations (immediate backtracking) at horizon `2` for the simple
symmetric random walk on any locally finite graph `G` with positive degrees:
`P_{G, y₀}(R_2 = 0) = (deg_G y₀)⁻¹ * ∑ z ∈ N_G(y₀), (deg_G z)⁻¹`. -/
theorem measureReal_regenerationCount_two_eq_zero {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v : V, 0 < G.degree v) (y₀ : V) :
    (pathLaw G.srwMatrix y₀).real {ω | regenerationCount 2 ω = 0} =
      (G.degree y₀ : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset y₀, (G.degree z : ℝ)⁻¹ := by
  classical
  have hP : IsStochasticMatrix G.srwMatrix := G.isStochasticMatrix_srwMatrix hdeg
  let μ := pathLaw G.srwMatrix y₀
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_pathLaw hP y₀
  -- Step 1: restrict to the full-measure union of admissible 2-step neighbor cylinders.
  set pairs := twoStepNeighborPairs G y₀
  set Good : Set (ℕ → V) := ⋃ p ∈ pairs, twoStepCyl y₀ p.1 p.2
  have hGood_meas : MeasurableSet Good :=
    pairs.measurableSet_biUnion fun p _ ↦ measurableSet_twoStepCyl y₀ p.1 p.2
  have hGood_one : μ Good = 1 := measure_biUnion_twoStepCyl_eq_one G hdeg y₀
  have hGood_compl : μ Goodᶜ = 0 := by
    rw [measure_compl hGood_meas (measure_ne_top μ Good), measure_univ, hGood_one, tsub_self]
  let E : Set (ℕ → V) := {ω | regenerationCount 2 ω = 0}
  have hμE : μ E = μ (E ∩ Good) := by
    have hsub : E \ Good ⊆ Goodᶜ := fun _ h ↦ h.2
    have hdiff : μ (E \ Good) = 0 := le_antisymm ((measure_mono hsub).trans hGood_compl.le) bot_le
    rw [← measure_inter_add_sdiff E hGood_meas, hdiff, add_zero]
  -- Step 2: on `Good`, `R_2 = 0` holds iff the walk immediately backtracks (`ω 2 = y₀`).
  have hE_eq : E ∩ Good = ⋃ z ∈ G.neighborFinset y₀, twoStepCyl y₀ z y₀ :=
    regenerationCount_two_eq_zero_inter_twoStepCyl G y₀
  have hdisj : (G.neighborFinset y₀ : Set V).PairwiseDisjoint (fun z ↦ twoStepCyl y₀ z y₀) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne ((h₁ 1).symm.trans (h₂ 1))
  -- Step 3: sum the disjoint backtracking cylinder probabilities.
  rw [measureReal_def, hμE, hE_eq,
    measure_biUnion_finset hdisj (fun z _ ↦ measurableSet_twoStepCyl y₀ z y₀)]
  have hterm : ∀ z ∈ G.neighborFinset y₀,
      μ (twoStepCyl y₀ z y₀) = ENNReal.ofReal (G.srwMatrix y₀ z * G.srwMatrix z y₀) :=
    fun z _ ↦ pathLaw_twoStepCyl G hdeg y₀ z y₀
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg
    (fun z _ ↦ mul_nonneg (G.srwMatrix_nonneg y₀ z) (G.srwMatrix_nonneg z y₀)),
    ENNReal.toReal_ofReal (Finset.sum_nonneg
      (fun z _ ↦ mul_nonneg (G.srwMatrix_nonneg y₀ z) (G.srwMatrix_nonneg z y₀))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hadj : G.Adj y₀ z := (G.mem_neighborFinset y₀ z).mp hz
  rw [G.srwMatrix_of_adj hadj, G.srwMatrix_of_adj hadj.symm]

/-- Exact probability of two regenerations at horizon `2` on any locally finite graph `G` with
positive degrees: `P_{G, y₀}(R_2 = 2) = 1 - (deg_G y₀)⁻¹ * ∑ z ∈ N_G(y₀), (deg_G z)⁻¹`. -/
theorem measureReal_regenerationCount_two_eq_two {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v : V, 0 < G.degree v) (y₀ : V) :
    (pathLaw G.srwMatrix y₀).real {ω | regenerationCount 2 ω = 2} =
      1 - (G.degree y₀ : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset y₀, (G.degree z : ℝ)⁻¹ := by
  have hP : IsStochasticMatrix G.srwMatrix := G.isStochasticMatrix_srwMatrix hdeg
  let μ := pathLaw G.srwMatrix y₀
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_pathLaw hP y₀
  have hpart : {ω : ℕ → V | regenerationCount 2 ω = 2} =
      ({ω : ℕ → V | regenerationCount 2 ω = 0})ᶜ := by
    ext ω; classical
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, regenerationCount_two]; split_ifs <;> simp
  have hmeas0 : MeasurableSet {ω : ℕ → V | regenerationCount 2 ω = 0} :=
    measurable_regenerationCount 2 (measurableSet_singleton 0)
  rw [hpart, probReal_compl_eq_one_sub hmeas0, measureReal_regenerationCount_two_eq_zero G hdeg y₀]

/-- Exact probability of `HasRegeneration 2` on any locally finite graph `G` with positive degrees:
`P_{G, y₀}(HasRegeneration 2) = 1 - (deg_G y₀)⁻¹ * ∑ z ∈ N_G(y₀), (deg_G z)⁻¹`. -/
theorem measureReal_hasRegeneration_two {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v : V, 0 < G.degree v) (y₀ : V) :
    (pathLaw G.srwMatrix y₀).real {ω | HasRegeneration 2 ω} =
      1 - (G.degree y₀ : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset y₀, (G.degree z : ℝ)⁻¹ := by
  have heq : {ω : ℕ → V | HasRegeneration 2 ω} = {ω : ℕ → V | regenerationCount 2 ω = 2} := by
    ext ω; classical
    simp only [Set.mem_ofPred_eq, hasRegeneration_iff_pos, regenerationCount_two]
    split_ifs <;> simp
  rw [heq, measureReal_regenerationCount_two_eq_two G hdeg y₀]

/-- Exact upper-tail distribution of `regenerationCount 2` on any locally finite graph `G` with
positive degrees. -/
theorem measureReal_le_regenerationCount_two {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v : V, 0 < G.degree v)
    (y₀ : V) (u : ℝ) [Decidable (u ≤ 0)] [Decidable (u ≤ 2)] :
    (pathLaw G.srwMatrix y₀).real {ω | u ≤ (regenerationCount 2 ω : ℝ)} =
      if u ≤ 0 then 1
      else if u ≤ 2 then
        1 - (G.degree y₀ : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset y₀, (G.degree z : ℝ)⁻¹
      else 0 := by
  have hP : IsStochasticMatrix G.srwMatrix := G.isStochasticMatrix_srwMatrix hdeg
  let μ := pathLaw G.srwMatrix y₀
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_pathLaw hP y₀
  split_ifs with hu0 hu2
  · have huniv : {ω : ℕ → V | u ≤ (regenerationCount 2 ω : ℝ)} = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ hu0.trans (Nat.cast_nonneg _)
    rw [huniv, probReal_univ]
  · have hset : {ω : ℕ → V | u ≤ (regenerationCount 2 ω : ℝ)} =
        {ω : ℕ → V | regenerationCount 2 ω = 2} := by
      ext ω; classical
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, regenerationCount_two]; split_ifs
      · simp only [Nat.cast_zero, iff_false]; linarith
      · simp [hu2]
    rw [hset, measureReal_regenerationCount_two_eq_two G hdeg y₀]
  · have hempty : {ω : ℕ → V | u ≤ (regenerationCount 2 ω : ℝ)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
      have hle : (regenerationCount 2 ω : ℝ) ≤ 2 := by exact_mod_cast regenerationCount_le 2 ω
      have hgt : 2 < u := lt_of_not_ge hu2
      have hge : u ≤ (regenerationCount 2 ω : ℝ) := hω
      linarith
    rw [hempty, measureReal_empty]

/-- On any `d`-regular locally finite graph with `1 ≤ d`, `HasRegeneration 2` occurs with exact
probability `1 - (d : ℝ)⁻¹`. -/
theorem measureReal_hasRegeneration_two_of_isRegularOfDegree {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) (y₀ : V) :
    (pathLaw G.srwMatrix y₀).real {ω | HasRegeneration 2 ω} = 1 - (d : ℝ)⁻¹ := by
  have hpos : ∀ v : V, 0 < G.degree v := fun v ↦ by rw [hreg v]; exact hd
  rw [measureReal_hasRegeneration_two G hpos y₀]
  have hsum : ∑ z ∈ G.neighborFinset y₀, (G.degree z : ℝ)⁻¹ = (d : ℝ) * (d : ℝ)⁻¹ := by
    calc ∑ z ∈ G.neighborFinset y₀, (G.degree z : ℝ)⁻¹
        = ∑ _z ∈ G.neighborFinset y₀, (d : ℝ)⁻¹ := Finset.sum_congr rfl fun z _ ↦ by rw [hreg z]
      _ = (d : ℝ) * (d : ℝ)⁻¹ := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hreg y₀, nsmul_eq_mul]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hreg y₀, hsum, mul_inv_cancel₀ hd_ne, mul_one]

/-- On `regularTree d` (`1 ≤ d`), `HasRegeneration 2` occurs with exact probability
`1 - (d : ℝ)⁻¹`. -/
theorem measureReal_hasRegeneration_two_regularTree {d : ℕ} (hd : 1 ≤ d)
    (x₀ : ReducedTreeWord d) :
    (pathLaw (regularTree d).srwMatrix x₀).real {ω | HasRegeneration 2 ω} = 1 - (d : ℝ)⁻¹ :=
  measureReal_hasRegeneration_two_of_isRegularOfDegree (regularTree d) hd
    (isRegularOfDegree_regularTree d) x₀

/-- **Unconditional horizon-`0` stochastic dominance**: for every locally finite graph `T` with
minimum degree at least `3`, every `y₀ : V`, and every `u : ℝ`. -/
theorem treeRegeneration_dominance_zero {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v : V, 3 ≤ T.degree v)
    (y₀ : V) (u : ℝ) :
    (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real
      {ω | u ≤ (regenerationCount 0 ω : ℝ)} ≤
    (pathLaw T.srwMatrix y₀).real {ω | u ≤ (regenerationCount 0 ω : ℝ)} := by
  classical
  let _ := isProbabilityMeasure_pathLaw
    (isStochasticMatrix_srwMatrix_regularTree (d := 3) (by decide)) (reducedTreeRoot 3)
  let _ := isProbabilityMeasure_pathLaw
    (T.isStochasticMatrix_srwMatrix fun v ↦ by have := hdeg v; omega) y₀
  rw [measureReal_le_regenerationCount_zero, measureReal_le_regenerationCount_zero]

/-- **Unconditional horizon-`0` event inequality**: at `n = 0`, both probabilities equal `0`. -/
theorem treeRegeneration_event_zero {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v : V, 3 ≤ T.degree v) (y₀ : V) :
    (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real {ω | HasRegeneration 0 ω} ≤
      (pathLaw T.srwMatrix y₀).real {ω | HasRegeneration 0 ω} := by
  simp_rw [hasRegeneration_iff_one_le_cast]
  exact treeRegeneration_dominance_zero T hdeg y₀ 1

/-- **Unconditional horizon-`1` stochastic dominance**: for every locally finite graph `T` with
minimum degree at least `3`, every `y₀ : V`, and every `u : ℝ`. -/
theorem treeRegeneration_dominance_one {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v : V, 3 ≤ T.degree v)
    (y₀ : V) (u : ℝ) :
    (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real
      {ω | u ≤ (regenerationCount 1 ω : ℝ)} ≤
    (pathLaw T.srwMatrix y₀).real {ω | u ≤ (regenerationCount 1 ω : ℝ)} := by
  classical
  let _ := isProbabilityMeasure_pathLaw
    (isStochasticMatrix_srwMatrix_regularTree (d := 3) (by decide)) (reducedTreeRoot 3)
  let _ := isProbabilityMeasure_pathLaw
    (T.isStochasticMatrix_srwMatrix fun v ↦ by have := hdeg v; omega) y₀
  rw [measureReal_le_regenerationCount_one, measureReal_le_regenerationCount_one]

/-- **Unconditional horizon-`1` event inequality**: at `n = 1`, both probabilities equal `1`. -/
theorem treeRegeneration_event_one {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v : V, 3 ≤ T.degree v) (y₀ : V) :
    (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real {ω | HasRegeneration 1 ω} ≤
      (pathLaw T.srwMatrix y₀).real {ω | HasRegeneration 1 ω} := by
  simp_rw [hasRegeneration_iff_one_le_cast]
  exact treeRegeneration_dominance_one T hdeg y₀ 1

/-- **Unconditional horizon-`2` stochastic dominance**: for every locally finite graph `T` with
`∀ v : V, 3 ≤ T.degree v`, every `y₀ : V`, and every `u : ℝ`. -/
theorem treeRegeneration_dominance_two {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v : V, 3 ≤ T.degree v)
    (y₀ : V) (u : ℝ) :
    (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real
      {ω | u ≤ (regenerationCount 2 ω : ℝ)} ≤
    (pathLaw T.srwMatrix y₀).real {ω | u ≤ (regenerationCount 2 ω : ℝ)} := by
  classical
  have hpos₃ : ∀ v : ReducedTreeWord 3, 0 < (regularTree 3).degree v := fun v ↦ by
    rw [degree_regularTree]; decide
  have hposT : ∀ v : V, 0 < T.degree v := fun v ↦ by have := hdeg v; omega
  rw [measureReal_le_regenerationCount_two (regularTree 3) hpos₃ (reducedTreeRoot 3) u,
    measureReal_le_regenerationCount_two T hposT y₀ u]
  split_ifs with hu0 hu2
  · exact le_rfl
  · have h₃ : ((regularTree 3).degree (reducedTreeRoot 3) : ℝ)⁻¹ *
        ∑ z ∈ (regularTree 3).neighborFinset (reducedTreeRoot 3),
          ((regularTree 3).degree z : ℝ)⁻¹ = (3 : ℝ)⁻¹ := by
      simp [degree_regularTree, Finset.sum_const, nsmul_eq_mul]
    have hT_le : (T.degree y₀ : ℝ)⁻¹ * ∑ z ∈ T.neighborFinset y₀, (T.degree z : ℝ)⁻¹ ≤
        (3 : ℝ)⁻¹ := by
      have hsum_le : ∑ z ∈ T.neighborFinset y₀, (T.degree z : ℝ)⁻¹ ≤
          ∑ _z ∈ T.neighborFinset y₀, (3 : ℝ)⁻¹ :=
        Finset.sum_le_sum fun z _ ↦ inv_anti₀ (by norm_num) (by exact_mod_cast hdeg z)
      rw [Finset.sum_const, T.card_neighborFinset_eq_degree, nsmul_eq_mul] at hsum_le
      have hdy₀_pos : (0 : ℝ) < T.degree y₀ := Nat.cast_pos.mpr (hposT y₀)
      calc (T.degree y₀ : ℝ)⁻¹ * ∑ z ∈ T.neighborFinset y₀, (T.degree z : ℝ)⁻¹
          ≤ (T.degree y₀ : ℝ)⁻¹ * ((T.degree y₀ : ℝ) * (3 : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hdy₀_pos.le)
        _ = (3 : ℝ)⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hdy₀_pos.ne', one_mul]
    linarith
  · exact le_rfl

/-- **Unconditional horizon-`2` event inequality**: for every locally finite graph `T` with
`∀ v : V, 3 ≤ T.degree v` and every `y₀ : V`, `HasRegeneration 2` occurs on `T` with probability at
least that on `regularTree 3` (`2 / 3`). -/
theorem treeRegeneration_event_two {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v : V, 3 ≤ T.degree v) (y₀ : V) :
    (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real {ω | HasRegeneration 2 ω} ≤
      (pathLaw T.srwMatrix y₀).real {ω | HasRegeneration 2 ω} := by
  simp_rw [hasRegeneration_iff_one_le_cast]
  exact treeRegeneration_dominance_two T hdeg y₀ 1

/-- Combined unconditional stochastic-dominance theorem for all small horizons `n ≤ 2`. -/
theorem treeRegeneration_dominance_of_le_two {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v : V, 3 ≤ T.degree v)
    (y₀ : V) {n : ℕ} (hn : n ≤ 2) (u : ℝ) :
    (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real
      {ω | u ≤ (regenerationCount n ω : ℝ)} ≤
    (pathLaw T.srwMatrix y₀).real {ω | u ≤ (regenerationCount n ω : ℝ)} := by
  rcases Nat.le_succ_iff.mp hn with hn1 | rfl
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
    · exact treeRegeneration_dominance_zero T hdeg y₀ u
    · exact treeRegeneration_dominance_one T hdeg y₀ u
  · exact treeRegeneration_dominance_two T hdeg y₀ u

/-- Combined unconditional event inequality for all small horizons `n ≤ 2`. -/
theorem treeRegeneration_event_of_le_two {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v : V, 3 ≤ T.degree v)
    (y₀ : V) {n : ℕ} (hn : n ≤ 2) :
    (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real {ω | HasRegeneration n ω} ≤
      (pathLaw T.srwMatrix y₀).real {ω | HasRegeneration n ω} := by
  simp_rw [hasRegeneration_iff_one_le_cast]
  exact treeRegeneration_dominance_of_le_two T hdeg y₀ hn 1

/-- On `regularTree 3` at horizon `2`, the regeneration probability equals `2 / 3`. -/
theorem measureReal_hasRegeneration_two_regularTree_three :
    (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real {ω | HasRegeneration 2 ω} =
      2 / 3 := by
  rw [measureReal_hasRegeneration_two_regularTree (d := 3) (by decide)]; norm_num

/-- On `regularTree 4` at horizon `2`, the regeneration probability equals `3 / 4`. -/
theorem measureReal_hasRegeneration_two_regularTree_four :
    (pathLaw (regularTree 4).srwMatrix (reducedTreeRoot 4)).real {ω | HasRegeneration 2 ω} =
      3 / 4 := by
  rw [measureReal_hasRegeneration_two_regularTree (d := 4) (by decide)]; norm_num

/-- **Strict inequality witness at `n = 2`**: the `4`-regular tree `regularTree 4` has strictly
higher regeneration probability (`3 / 4`) than the `3`-regular tree `regularTree 3` (`2 / 3`). -/
theorem measureReal_hasRegeneration_two_regularTree_three_lt_four :
    (pathLaw (regularTree 3).srwMatrix (reducedTreeRoot 3)).real {ω | HasRegeneration 2 ω} <
      (pathLaw (regularTree 4).srwMatrix (reducedTreeRoot 4)).real {ω | HasRegeneration 2 ω} := by
  rw [measureReal_hasRegeneration_two_regularTree_three,
    measureReal_hasRegeneration_two_regularTree_four]
  norm_num

end SmallHorizons

end SimpleGraph
