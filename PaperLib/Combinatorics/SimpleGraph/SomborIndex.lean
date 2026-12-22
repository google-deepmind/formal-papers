module

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted, Ordinary, Reduced, and Average Sombor Indices of Simple Graphs

This module develops Gutman's shifted Euclidean degree-based Sombor invariants for finite simple
graphs, building on `SimpleGraph.somborIndex` from
`PaperLib.Combinatorics.TopologicalIndex.Degree`: the shifted Sombor index
`SimpleGraph.shiftedSomborIndex G a`, its bridge `SimpleGraph.shiftedSomborIndex_zero` to the
ordinary Sombor index `SimpleGraph.somborIndex G` (`a = 0`), the reduced Sombor index
`SimpleGraph.reducedSomborIndex G` (`a = 1`), and the average Sombor index
`SimpleGraph.averageSomborIndex G` (`a = 2 * #G.edgeFinset / Fintype.card V`), together with
nonnegativity, graph-isomorphism invariance, closed forms on empty and cycle graphs, an edge-degree
bucket formula for graphs whose degrees lie in `{2, 3}`, and concrete `[Nontrivial]` witnesses.

## Main declarations

* `SimpleGraph.shiftedSomborIndex`, `SimpleGraph.shiftedSomborIndex_def`,
  `SimpleGraph.shiftedSomborIndex_eq_sum_neighborFinset`,
  `SimpleGraph.shiftedSomborIndex_eq_sum_edgeFinset`, `SimpleGraph.shiftedSomborIndex_zero`,
  `SimpleGraph.shiftedSomborIndex_nonneg`, `SimpleGraph.Iso.shiftedSomborIndex_eq`,
  `SimpleGraph.shiftedSomborIndex_bot`, `SimpleGraph.shiftedSomborIndex_cycleGraph`: general
  `a`-shifted Sombor index and basic properties.
* `SimpleGraph.somborIndex_cycleGraph`: closed form for `SimpleGraph.somborIndex (cycleGraph n)`.
* `SimpleGraph.reducedSomborIndex`, `SimpleGraph.reducedSomborIndex_def`,
  `SimpleGraph.reducedSomborIndex_nonneg`, `SimpleGraph.Iso.reducedSomborIndex_eq`,
  `SimpleGraph.reducedSomborIndex_bot`, `SimpleGraph.reducedSomborIndex_cycleGraph`: reduced
  Sombor index (`a = 1`).
* `SimpleGraph.averageSomborIndex`, `SimpleGraph.averageSomborIndex_def`,
  `SimpleGraph.averageSomborIndex_eq`, `SimpleGraph.averageSomborIndex_nonneg`,
  `SimpleGraph.Iso.averageSomborIndex_eq`, `SimpleGraph.averageSomborIndex_bot`,
  `SimpleGraph.averageSomborIndex_cycleGraph`: average Sombor index (`a = 2 |E(G)| / |V(G)|`).
* `SimpleGraph.shiftedSomborIndex_eq_of_degree_mem_two_three`: degree-pair decomposition for
  subcubic graphs with minimum degree at least `2`.
* `SimpleGraph.somborIndex_cycleGraph_four_witness`,
  `SimpleGraph.reducedSomborIndex_cycleGraph_four_witness`,
  `SimpleGraph.averageSomborIndex_cycleGraph_four_witness`: concrete `[Nontrivial]` witnesses on
  `cycleGraph 4`.

## References

* Jia-Bao Liu, Ya-Qian Zheng, Xin-Bei Peng, *The statistical analysis for Sombor indices in a
  random polygonal chain networks*, arXiv:2210.12726 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

section Definitions

variable {V W : Type*}

/-- The *shifted Sombor index* `SO_a(G)` of a finite simple graph `G` with parameter `a : ℝ`,
defined as half the sum over ordered adjacent vertex pairs `(u, v)` of the Euclidean distance
`√((deg(u) - a)² + (deg(v) - a)²)` (equivalently, the sum over all unordered edges `{u, v}` of
`G`). -/
noncomputable def shiftedSomborIndex (G : SimpleGraph V) [Fintype V] (a : ℝ) : ℝ := by
  classical
  exact (∑ u : V, ∑ v ∈ G.neighborFinset u,
    Real.sqrt (((G.degree u : ℝ) - a) ^ 2 + ((G.degree v : ℝ) - a) ^ 2)) / 2

/-- Definitional unfolding of `SimpleGraph.shiftedSomborIndex`. -/
theorem shiftedSomborIndex_def (G : SimpleGraph V) [Fintype V] (a : ℝ) :
    G.shiftedSomborIndex a = by
      classical
      exact (∑ u : V, ∑ v ∈ G.neighborFinset u,
        Real.sqrt (((G.degree u : ℝ) - a) ^ 2 + ((G.degree v : ℝ) - a) ^ 2)) / 2 :=
  rfl

/-- The *reduced Sombor index* `SO_red(G) = SO_1(G)` of a finite simple graph `G`. -/
noncomputable def reducedSomborIndex (G : SimpleGraph V) [Fintype V] : ℝ :=
  G.shiftedSomborIndex 1

/-- Definitional unfolding of `SimpleGraph.reducedSomborIndex`. -/
theorem reducedSomborIndex_def (G : SimpleGraph V) [Fintype V] :
    G.reducedSomborIndex = G.shiftedSomborIndex 1 :=
  rfl

/-- The *average Sombor index* `SO_avr(G) = SO_{2|E(G)|/|V(G)|}(G)` of a finite simple graph `G`
(defaulting to `a = 0` when `V` is empty via division by `0`). -/
noncomputable def averageSomborIndex (G : SimpleGraph V) [Fintype V] : ℝ := by
  classical
  exact G.shiftedSomborIndex (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ))

/-- Definitional unfolding of `SimpleGraph.averageSomborIndex`. -/
theorem averageSomborIndex_def (G : SimpleGraph V) [Fintype V] :
    G.averageSomborIndex = by
      classical
      exact G.shiftedSomborIndex (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) :=
  rfl

/-! ### 1. Basic Properties and Isomorphism Invariance -/

/-- Explicit formula for `SimpleGraph.shiftedSomborIndex` using an available `DecidableRel G.Adj`
instance. -/
theorem shiftedSomborIndex_eq_sum_neighborFinset (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (a : ℝ) :
    G.shiftedSomborIndex a = (∑ u : V, ∑ v ∈ G.neighborFinset u,
      Real.sqrt (((G.degree u : ℝ) - a) ^ 2 + ((G.degree v : ℝ) - a) ^ 2)) / 2 := by
  rw [shiftedSomborIndex_def]
  congr!

/-- Explicit formula for `SimpleGraph.averageSomborIndex` using an available `DecidableRel G.Adj`
instance. -/
theorem averageSomborIndex_eq (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.averageSomborIndex =
      G.shiftedSomborIndex (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) := by
  rw [averageSomborIndex_def]
  congr!

/-- The shifted Sombor index equals the sum over unordered edges in `G.edgeFinset`. -/
theorem shiftedSomborIndex_eq_sum_edgeFinset (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (a : ℝ) :
    G.shiftedSomborIndex a = ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ Real.sqrt (((G.degree u : ℝ) - a) ^ 2 + ((G.degree v : ℝ) - a) ^ 2),
        fun u v ↦ by dsimp only; rw [add_comm]⟩ e := by
  rw [shiftedSomborIndex_eq_sum_neighborFinset]
  have hcongr : (∑ u : V, ∑ v ∈ G.neighborFinset u,
      Real.sqrt (((G.degree u : ℝ) - a) ^ 2 + ((G.degree v : ℝ) - a) ^ 2)) =
      ∑ d : G.Dart, Real.sqrt (((G.degree d.fst : ℝ) - a) ^ 2 +
        ((G.degree d.snd : ℝ) - a) ^ 2) := by
    have hite : ∀ u : V,
        (∑ v ∈ G.neighborFinset u,
          Real.sqrt (((G.degree u : ℝ) - a) ^ 2 + ((G.degree v : ℝ) - a) ^ 2)) =
        ∑ v : V, if G.Adj u v then
          Real.sqrt (((G.degree u : ℝ) - a) ^ 2 + ((G.degree v : ℝ) - a) ^ 2) else 0 := by
      intro u
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v
      simp [mem_neighborFinset]
    simp_rw [hite, ← Fintype.sum_prod_type', ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun d : G.Dart ↦ d.toProd)
      (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
      (fun d₁ _ d₂ _ h ↦ Dart.ext _ _ h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hcongr]
  classical
  let f : Sym2 V → ℝ := Sym2.lift
    ⟨fun u v ↦ Real.sqrt (((G.degree u : ℝ) - a) ^ 2 + ((G.degree v : ℝ) - a) ^ 2),
      fun u v ↦ by dsimp only; rw [add_comm]⟩
  have hdart : (∑ d : G.Dart, Real.sqrt (((G.degree d.fst : ℝ) - a) ^ 2 +
      ((G.degree d.snd : ℝ) - a) ^ 2)) = ∑ d : G.Dart, f d.edge := rfl
  have hedge_congr : (∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ Real.sqrt (((G.degree u : ℝ) - a) ^ 2 + ((G.degree v : ℝ) - a) ^ 2),
        fun u v ↦ by dsimp only; rw [add_comm]⟩ e) = ∑ e ∈ G.edgeFinset, f e := by
    congr!
  rw [hdart, hedge_congr, ← Finset.sum_fiberwise_of_maps_to (t := G.edgeFinset)
    (g := fun d : G.Dart ↦ d.edge) (fun d _ ↦ mem_edgeFinset.mpr d.adj)]
  have hfib : ∀ e ∈ G.edgeFinset,
      (∑ d ∈ Finset.univ.filter fun d : G.Dart ↦ d.edge = e, f d.edge) = 2 * f e := by
    intro e he
    have hadj : e ∈ G.edgeSet := mem_edgeFinset.mp he
    rw [Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2],
      Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun d : G.Dart ↦ d.edge = e).card = 2 := by
      induction e with
      | mk u v =>
        have huv : G.Adj u v := hadj
        have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := by
          intro h
          have hp := congrArg Dart.toProd h
          exact G.ne_of_adj huv (Prod.mk.inj hp).1
        have hset : (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) =
            {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Dart.edge, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Dart.ext_iff, Prod.ext_iff]
        rw [hset, Finset.card_pair hne]
    rw [hcard]
    norm_num
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, mul_div_cancel_left₀ _ two_ne_zero]

/-- At `a = 0`, `SimpleGraph.shiftedSomborIndex` coincides with `SimpleGraph.somborIndex`. -/
theorem shiftedSomborIndex_zero (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.shiftedSomborIndex 0 = G.somborIndex := by
  rw [shiftedSomborIndex_eq_sum_edgeFinset, somborIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => simp

/-- For every `a : ℝ`, `G.shiftedSomborIndex a` is nonnegative. -/
theorem shiftedSomborIndex_nonneg (G : SimpleGraph V) [Fintype V] (a : ℝ) :
    0 ≤ G.shiftedSomborIndex a := by
  classical
  rw [shiftedSomborIndex_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Real.sqrt_nonneg _) zero_le_two

/-- The reduced Sombor index is nonnegative. -/
theorem reducedSomborIndex_nonneg (G : SimpleGraph V) [Fintype V] : 0 ≤ G.reducedSomborIndex :=
  G.shiftedSomborIndex_nonneg 1

/-- The average Sombor index is nonnegative. -/
theorem averageSomborIndex_nonneg (G : SimpleGraph V) [Fintype V] : 0 ≤ G.averageSomborIndex :=
  G.shiftedSomborIndex_nonneg _

/-- Graph isomorphisms preserve `SimpleGraph.shiftedSomborIndex`. -/
theorem Iso.shiftedSomborIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (a : ℝ) : G.shiftedSomborIndex a = H.shiftedSomborIndex a := by
  classical
  rw [shiftedSomborIndex_def, shiftedSomborIndex_def]
  congr 1
  refine Fintype.sum_equiv e.toEquiv _ _ fun u ↦ ?_
  refine Finset.sum_nbij e.toEquiv ?_ e.injective.injOn ?_ ?_
  · intro v hv
    rw [mem_neighborFinset] at hv ⊢
    exact e.map_adj_iff.mpr hv
  · intro w hw
    rw [Finset.mem_coe, mem_neighborFinset] at hw
    refine ⟨e.symm w, Finset.mem_coe.mpr ((mem_neighborFinset G u (e.symm w)).mpr ?_),
      e.apply_symm_apply w⟩
    exact e.map_adj_iff.mp (by simpa using hw)
  · intro v _
    simp [e.degree_eq]

/-- Graph isomorphisms preserve `SimpleGraph.reducedSomborIndex`. -/
theorem Iso.reducedSomborIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.reducedSomborIndex = H.reducedSomborIndex :=
  e.shiftedSomborIndex_eq 1

/-- Graph isomorphisms preserve `SimpleGraph.averageSomborIndex`. -/
theorem Iso.averageSomborIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.averageSomborIndex = H.averageSomborIndex := by
  classical
  rw [averageSomborIndex_def, averageSomborIndex_def, e.shiftedSomborIndex_eq]
  congr 1
  have hedge : G.edgeFinset.card = H.edgeFinset.card :=
    Finset.card_bij (fun s _ ↦ s.map e)
      (fun s hs ↦ mem_edgeFinset.mpr <| by
        induction s with
        | mk u v => exact e.map_adj_iff.mpr (mem_edgeFinset.mp hs))
      (fun s₁ _ s₂ _ h ↦ Sym2.map.injective e.injective h)
      (fun t ht ↦ by
        induction t with
        | mk x y =>
          refine ⟨s(e.symm x, e.symm y), mem_edgeFinset.mpr ?_, by simp⟩
          exact e.map_adj_iff.mp (by simpa using mem_edgeFinset.mp ht))
  rw [hedge, Fintype.card_congr e.toEquiv]

/-- The empty simple graph has shifted Sombor index `0` for all `a`. -/
@[simp, grind =]
theorem shiftedSomborIndex_bot [Fintype V] (a : ℝ) :
    (⊥ : SimpleGraph V).shiftedSomborIndex a = 0 := by
  classical
  rw [shiftedSomborIndex_def]
  simp

/-- The empty simple graph has reduced Sombor index `0`. -/
@[simp, grind =]
theorem reducedSomborIndex_bot [Fintype V] : (⊥ : SimpleGraph V).reducedSomborIndex = 0 :=
  shiftedSomborIndex_bot 1

/-- The empty simple graph has average Sombor index `0`. -/
@[simp, grind =]
theorem averageSomborIndex_bot [Fintype V] : (⊥ : SimpleGraph V).averageSomborIndex = 0 :=
  shiftedSomborIndex_bot _

/-! ### 2. Cycle Graphs -/

/-- For `n ≥ 3`, the cycle graph `cycleGraph n` has shifted Sombor index
`n * (√2 * |2 - a|)`. -/
theorem shiftedSomborIndex_cycleGraph (n : ℕ) (hn : 3 ≤ n) (a : ℝ) :
    (cycleGraph n).shiftedSomborIndex a = (n : ℝ) * (Real.sqrt 2 * |2 - a|) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [shiftedSomborIndex_eq_sum_neighborFinset]
  have hdeg : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 :=
    fun v ↦ cycleGraph_degree_three_le
  have hterm : ∀ u : Fin (m + 3),
      (∑ v ∈ (cycleGraph (m + 3)).neighborFinset u,
        Real.sqrt ((((cycleGraph (m + 3)).degree u : ℝ) - a) ^ 2 +
          (((cycleGraph (m + 3)).degree v : ℝ) - a) ^ 2)) =
      2 * (Real.sqrt 2 * |2 - a|) := by
    intro u
    simp_rw [hdeg]
    rw [Finset.sum_const]
    have hcard : ((cycleGraph (m + 3)).neighborFinset u).card = 2 := hdeg u
    rw [hcard, nsmul_eq_mul]
    have hsq : Real.sqrt (((2 : ℝ) - a) ^ 2 + ((2 : ℝ) - a) ^ 2) = Real.sqrt 2 * |2 - a| := by
      have h2 : ((2 : ℝ) - a) ^ 2 + ((2 : ℝ) - a) ^ 2 = 2 * (2 - a) ^ 2 := by ring
      rw [h2, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]
    rw [Nat.cast_ofNat, hsq]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For `n ≥ 3`, `somborIndex (cycleGraph n) = 2 * √2 * n`. -/
theorem somborIndex_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraph n).somborIndex = 2 * Real.sqrt 2 * (n : ℝ) := by
  rw [← shiftedSomborIndex_zero, shiftedSomborIndex_cycleGraph n hn 0]
  norm_num
  ring

/-- For `n ≥ 3`, `reducedSomborIndex (cycleGraph n) = √2 * n`. -/
theorem reducedSomborIndex_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraph n).reducedSomborIndex = Real.sqrt 2 * (n : ℝ) := by
  rw [reducedSomborIndex_def, shiftedSomborIndex_cycleGraph n hn 1]
  norm_num
  ring

/-- For `n ≥ 3`, `averageSomborIndex (cycleGraph n) = 0` because every vertex has degree `2`. -/
theorem averageSomborIndex_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraph n).averageSomborIndex = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [averageSomborIndex_eq]
  have hsum : ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 * (m + 3) := by
    simp [cycleGraph_degree_three_le, mul_comm]
  have hhand : 2 * (cycleGraph (m + 3)).edgeFinset.card = 2 * (m + 3) := by
    rw [← (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges, hsum]
  have hhandr : 2 * ((cycleGraph (m + 3)).edgeFinset.card : ℝ) =
      2 * (Fintype.card (Fin (m + 3)) : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast hhand
  have hcard : (Fintype.card (Fin (m + 3)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    positivity
  have havg : 2 * ((cycleGraph (m + 3)).edgeFinset.card : ℝ) /
      (Fintype.card (Fin (m + 3)) : ℝ) = 2 := by
    rw [hhandr]
    exact mul_div_cancel_right₀ 2 hcard
  rw [havg, shiftedSomborIndex_cycleGraph (m + 3) (by omega) 2]
  simp

/-! ### 3. Edge-Degree Decomposition for `{2, 3}`-Degree Graphs -/

/-- If every vertex of `G` has degree `2` or `3`, then `G.shiftedSomborIndex a` decomposes into the
ordered-arc counts of `(2, 2)`-, `(2, 3)`-, and `(3, 3)`-adjacent vertex pairs. -/
theorem shiftedSomborIndex_eq_of_degree_mem_two_three (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3) (a : ℝ) :
    G.shiftedSomborIndex a =
      (((∑ u : V, ((G.neighborFinset u).filter
            fun v ↦ G.degree u = 2 ∧ G.degree v = 2).card : ℕ) : ℝ) *
          (Real.sqrt 2 * |2 - a|) +
        ((∑ u : V, ((G.neighborFinset u).filter
            fun v ↦ (G.degree u = 2 ∧ G.degree v = 3) ∨
              (G.degree u = 3 ∧ G.degree v = 2)).card : ℕ) : ℝ) *
          Real.sqrt (2 * a ^ 2 - 10 * a + 13) +
        ((∑ u : V, ((G.neighborFinset u).filter
            fun v ↦ G.degree u = 3 ∧ G.degree v = 3).card : ℕ) : ℝ) *
          (Real.sqrt 2 * |3 - a|)) / 2 := by
  rw [shiftedSomborIndex_eq_sum_neighborFinset]
  congr 1
  have hw22 : Real.sqrt (((2 : ℝ) - a) ^ 2 + ((2 : ℝ) - a) ^ 2) = Real.sqrt 2 * |2 - a| := by
    have h2 : ((2 : ℝ) - a) ^ 2 + ((2 : ℝ) - a) ^ 2 = 2 * (2 - a) ^ 2 := by ring
    rw [h2, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]
  have hw23 : Real.sqrt (((2 : ℝ) - a) ^ 2 + ((3 : ℝ) - a) ^ 2) =
      Real.sqrt (2 * a ^ 2 - 10 * a + 13) := by
    congr 1; ring
  have hw32 : Real.sqrt (((3 : ℝ) - a) ^ 2 + ((2 : ℝ) - a) ^ 2) =
      Real.sqrt (2 * a ^ 2 - 10 * a + 13) := by
    congr 1; ring
  have hw33 : Real.sqrt (((3 : ℝ) - a) ^ 2 + ((3 : ℝ) - a) ^ 2) = Real.sqrt 2 * |3 - a| := by
    have h2 : ((3 : ℝ) - a) ^ 2 + ((3 : ℝ) - a) ^ 2 = 2 * (3 - a) ^ 2 := by ring
    rw [h2, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]
  have hpoint : ∀ u v : V,
      Real.sqrt (((G.degree u : ℝ) - a) ^ 2 + ((G.degree v : ℝ) - a) ^ 2) =
        (if G.degree u = 2 ∧ G.degree v = 2 then Real.sqrt 2 * |2 - a| else 0) +
        (if (G.degree u = 2 ∧ G.degree v = 3) ∨ (G.degree u = 3 ∧ G.degree v = 2)
          then Real.sqrt (2 * a ^ 2 - 10 * a + 13) else 0) +
        (if G.degree u = 3 ∧ G.degree v = 3 then Real.sqrt 2 * |3 - a| else 0) := by
    intro u v
    rcases hdeg u with hu | hu <;> rcases hdeg v with hv | hv <;>
      simp [hu, hv, hw22, hw23, hw32, hw33]
  have hsum_u : ∀ u : V,
      (∑ v ∈ G.neighborFinset u,
        Real.sqrt (((G.degree u : ℝ) - a) ^ 2 + ((G.degree v : ℝ) - a) ^ 2)) =
      (((G.neighborFinset u).filter (fun v ↦ G.degree u = 2 ∧ G.degree v = 2)).card : ℝ) *
        (Real.sqrt 2 * |2 - a|) +
      (((G.neighborFinset u).filter
        (fun v ↦ (G.degree u = 2 ∧ G.degree v = 3) ∨ (G.degree u = 3 ∧ G.degree v = 2))).card : ℝ) *
        Real.sqrt (2 * a ^ 2 - 10 * a + 13) +
      (((G.neighborFinset u).filter (fun v ↦ G.degree u = 3 ∧ G.degree v = 3)).card : ℝ) *
        (Real.sqrt 2 * |3 - a|) := by
    intro u
    simp_rw [hpoint u, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
  simp_rw [hsum_u, Finset.sum_add_distrib, ← Finset.sum_mul]
  push_cast
  rfl

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

/-- Concrete `[Nontrivial]` witness: `cycleGraph 4` has ordinary Sombor index `8 * √2`. -/
theorem somborIndex_cycleGraph_four_witness :
    Nontrivial (Fin 4) ∧ (cycleGraph 4).somborIndex = 8 * Real.sqrt 2 := by
  refine ⟨inferInstance, ?_⟩
  rw [somborIndex_cycleGraph 4 (by omega)]
  norm_num
  ring

/-- Concrete `[Nontrivial]` witness: `cycleGraph 4` has reduced Sombor index `4 * √2`. -/
theorem reducedSomborIndex_cycleGraph_four_witness :
    Nontrivial (Fin 4) ∧ (cycleGraph 4).reducedSomborIndex = 4 * Real.sqrt 2 := by
  refine ⟨inferInstance, ?_⟩
  rw [reducedSomborIndex_cycleGraph 4 (by omega)]
  norm_num
  ring

/-- Concrete `[Nontrivial]` witness: `cycleGraph 4` has average Sombor index `0`. -/
theorem averageSomborIndex_cycleGraph_four_witness :
    Nontrivial (Fin 4) ∧ (cycleGraph 4).averageSomborIndex = 0 :=
  ⟨inferInstance, averageSomborIndex_cycleGraph 4 (by omega)⟩

end Definitions

end SimpleGraph
