/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.OrderedGraph.Basic
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# First Hyper-Zagreb and Reduced Second Zagreb Indices

Theory (under standard Lean axioms) of the first hyper-Zagreb index $HM_1(G)$ and the reduced second
Zagreb index $RM_2(G)$ on finite simple graphs `G : SimpleGraph V`
(`[Fintype V] [DecidableRel G.Adj]`), together with closed-form degree and topological-index
evaluations on path graphs `pathGraph l` and cycle graphs `cycleGraph m`:

1. **First hyper-Zagreb index** (`SimpleGraph.firstHyperZagrebIndex`,
   $HM_1(G) = \sum_{\{u, v\} \in E(G)} (d_u + d_v)^2$, Shirdel–Rezapour–Sayadi 2013):
   nonnegativity, exact expansion $HM_1(G) = F(G) + 2 M_2(G)$, bridge to
   `SimpleGraph.degreeTopologicalIndex`, edgewise Cauchy–Schwarz inequality
   $M_1(G)^2 \le |E(G)|\,HM_1(G)$, `[δ, Δ]` sandwich bounds
   $4|E|\,\delta(G)^2 \le HM_1(G) \le 4|E|\,\Delta(G)^2$, global quartic bound
   $HM_1(G) \le 4|V|^4$, regular/`⊤`/`⊥` evaluations, spanning-subgraph monotonicity, and graph
   isomorphism invariance.
2. **Reduced second Zagreb index** (`SimpleGraph.reducedSecondZagrebIndex`,
   $RM_2(G) = \sum_{\{u, v\} \in E(G)} (d_u - 1)(d_v - 1)$, Furtula–Gutman–Ediz 2014; Abdussakir
   2019): unconditional nonnegativity, exact Zagreb expansion
   $RM_2(G) = M_2(G) - M_1(G) + |E(G)|$, comparison $RM_2(G) \le M_2(G)$, bridge to
   `SimpleGraph.degreeTopologicalIndex`, guarded `[δ, Δ]` bounds under $1 \le \delta(G)$ and
   $1 \le \Delta(G)$, global quartic bound $RM_2(G) \le |V|^4$, regular/`⊤`/`⊥` formulas,
   unconditional star-graph vanishing $RM_2(S(r)) = 0$, spanning-subgraph monotonicity, and graph
   isomorphism invariance.
3. **Path and cycle evaluations and sharpness witnesses**: `2`-regularity and exact formulas for
   $M_1, M_2, F, HM_1, RM_2$ on `cycleGraph m` (`3 ≤ m`), exact endpoint and interior vertex degrees
   on `pathGraph l`, closed-form evaluations of $M_1, F$ (`2 ≤ l`) and $M_2, HM_1, RM_2$ (`3 ≤ l`)
   on `pathGraph l`, and concrete boundary benchmarks at `l ≤ 1` and `l = 2` (`pathGraph 2`)
   establishing sharpness of the threshold `3 ≤ l`.

## Main declarations

- **First hyper-Zagreb index**: `SimpleGraph.firstHyperZagrebIndex`,
  `SimpleGraph.firstHyperZagrebIndex_def`, `SimpleGraph.firstHyperZagrebIndex_bot`,
  `SimpleGraph.firstHyperZagrebIndex_nonneg`,
  `SimpleGraph.firstHyperZagrebIndex_eq_forgottenIndex_add_two_mul_secondZagrebIndex`,
  `SimpleGraph.firstHyperZagrebIndex_eq_degreeTopologicalIndex`,
  `SimpleGraph.sq_firstZagrebIndex_le_card_edgeFinset_mul_firstHyperZagrebIndex`,
  `SimpleGraph.card_mul_four_mul_minDegree_sq_le_firstHyperZagrebIndex`,
  `SimpleGraph.firstHyperZagrebIndex_le_card_mul_four_mul_maxDegree_sq`,
  `SimpleGraph.firstHyperZagrebIndex_le_four_mul_card_pow_four`,
  `SimpleGraph.IsRegularOfDegree.firstHyperZagrebIndex_eq`,
  `SimpleGraph.IsRegular.firstHyperZagrebIndex_eq_minDegree`,
  `SimpleGraph.firstHyperZagrebIndex_top`, `SimpleGraph.firstHyperZagrebIndex_mono`,
  `SimpleGraph.Iso.firstHyperZagrebIndex_eq`.
- **Reduced second Zagreb index**: `SimpleGraph.reducedSecondZagrebIndex`,
  `SimpleGraph.reducedSecondZagrebIndex_def`, `SimpleGraph.reducedSecondZagrebIndex_bot`,
  `SimpleGraph.reducedSecondZagrebIndex_nonneg`, `SimpleGraph.reducedSecondZagrebIndex_eq`,
  `SimpleGraph.reducedSecondZagrebIndex_le_secondZagrebIndex`,
  `SimpleGraph.reducedSecondZagrebIndex_eq_degreeTopologicalIndex`,
  `SimpleGraph.card_mul_minDegree_sub_one_sq_le_reducedSecondZagrebIndex`,
  `SimpleGraph.reducedSecondZagrebIndex_le_card_mul_maxDegree_sub_one_sq`,
  `SimpleGraph.reducedSecondZagrebIndex_le_card_pow_four`,
  `SimpleGraph.IsRegularOfDegree.reducedSecondZagrebIndex_eq`,
  `SimpleGraph.IsRegular.reducedSecondZagrebIndex_eq_minDegree`,
  `SimpleGraph.reducedSecondZagrebIndex_top`, `SimpleGraph.reducedSecondZagrebIndex_starGraph`,
  `SimpleGraph.reducedSecondZagrebIndex_mono`, `SimpleGraph.Iso.reducedSecondZagrebIndex_eq`.
- **Cycle and path evaluations**: `SimpleGraph.firstZagrebIndex_cycleGraph`,
  `SimpleGraph.secondZagrebIndex_cycleGraph`, `SimpleGraph.forgottenIndex_cycleGraph`,
  `SimpleGraph.firstHyperZagrebIndex_cycleGraph`,
  `SimpleGraph.reducedSecondZagrebIndex_cycleGraph`, `SimpleGraph.degree_pathGraph_of_le_one`,
  `SimpleGraph.degree_pathGraph_zero`, `SimpleGraph.degree_pathGraph_last`,
  `SimpleGraph.degree_pathGraph_of_interior`, `SimpleGraph.firstZagrebIndex_pathGraph`,
  `SimpleGraph.forgottenIndex_pathGraph`, `SimpleGraph.secondZagrebIndex_pathGraph`,
  `SimpleGraph.firstHyperZagrebIndex_pathGraph`, `SimpleGraph.reducedSecondZagrebIndex_pathGraph`,
  `SimpleGraph.firstZagrebIndex_pathGraph_of_le_one`,
  `SimpleGraph.secondZagrebIndex_pathGraph_of_le_one`,
  `SimpleGraph.forgottenIndex_pathGraph_of_le_one`,
  `SimpleGraph.firstHyperZagrebIndex_pathGraph_of_le_one`,
  `SimpleGraph.reducedSecondZagrebIndex_pathGraph_of_le_one`,
  `SimpleGraph.secondZagrebIndex_pathGraph_two`,
  `SimpleGraph.firstHyperZagrebIndex_pathGraph_two`,
  `SimpleGraph.reducedSecondZagrebIndex_pathGraph_two`.

## References

* Rao Tabish, Muhammad Kamran Jamil, Muhammad Waheed, *Further Results on Topological Indices of
  Two Corona Variants of Graph Products*, arXiv:2111.11006 (2021) (source licensed under CC0
  1.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 0. Shared Private Helpers -/

section Helpers

private lemma mono_add_sq (x : ℕ) : Monotone fun y : ℕ ↦ ((x : ℝ) + (y : ℝ)) ^ 2 :=
  fun a _ hab ↦ pow_le_pow_left₀ (by positivity)
    (add_le_add_right (Nat.cast_le.mpr hab) (x : ℝ)) 2

private lemma one_le_degree_of_adj_real {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : (1 : ℝ) ≤ (G.degree u : ℝ) := by
  have h1 : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩
  exact_mod_cast h1

private lemma degree_sub_one_nonneg_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 0 ≤ (G.degree u : ℝ) - 1 :=
  sub_nonneg.mpr (one_le_degree_of_adj_real h)

private lemma sum_fin_add_two {α : Type*} [AddCommMonoid α] (k : ℕ) (f : Fin (k + 2) → α) :
    ∑ i : Fin (k + 2), f i =
      f ⟨0, by omega⟩ + (∑ j : Fin k, f ⟨j.val + 1, by omega⟩) + f ⟨k + 1, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← add_assoc]
  rfl

end Helpers

/-! ### 1. First Hyper-Zagreb Index ($HM_1$) -/

section FirstHyperZagreb

section Defs
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **first hyper-Zagreb index** $HM_1(G) = \sum_{\{u, v\} \in E(G)} (d_u + d_v)^2$ of a
finite simple graph `G`. -/
def firstHyperZagrebIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ ((x : ℝ) + (y : ℝ)) ^ 2) (fun _ _ ↦ by rw [add_comm])

/-- Definitional expansion of `SimpleGraph.firstHyperZagrebIndex` via `SimpleGraph.edgeDegreeSum`.
-/
theorem firstHyperZagrebIndex_def :
    G.firstHyperZagrebIndex =
      G.edgeDegreeSum (fun x y ↦ ((x : ℝ) + (y : ℝ)) ^ 2) (fun _ _ ↦ by rw [add_comm]) := rfl

/-- The first hyper-Zagreb index of the edgeless graph `⊥` is `0`. -/
@[simp, grind =] theorem firstHyperZagrebIndex_bot :
    (⊥ : SimpleGraph V).firstHyperZagrebIndex = 0 :=
  edgeDegreeSum_bot _ _

/-- The first hyper-Zagreb index of any finite simple graph is nonnegative. -/
theorem firstHyperZagrebIndex_nonneg : 0 ≤ G.firstHyperZagrebIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ sq_nonneg _

/-- Exact algebraic decomposition $HM_1(G) = F(G) + 2\,M_2(G)$ expressing the first hyper-Zagreb
index in terms of the forgotten topological index and the second Zagreb index. -/
theorem firstHyperZagrebIndex_eq_forgottenIndex_add_two_mul_secondZagrebIndex :
    G.firstHyperZagrebIndex = G.forgottenIndex + 2 * G.secondZagrebIndex := by
  rw [firstHyperZagrebIndex_def, forgottenIndex_def, secondZagrebIndex_def,
    ← G.edgeDegreeSum_mul_left 2, ← G.edgeDegreeSum_add]
  exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ by ring

/-- Bridge expressing `SimpleGraph.firstHyperZagrebIndex` via `SimpleGraph.degreeTopologicalIndex`.
-/
theorem firstHyperZagrebIndex_eq_degreeTopologicalIndex :
    G.firstHyperZagrebIndex = G.degreeTopologicalIndex (fun x y ↦ (x + y) ^ 2) := by
  rw [firstHyperZagrebIndex_def,
    G.degreeTopologicalIndex_eq_edgeDegreeSum (fun x y ↦ (x + y) ^ 2) (fun _ _ ↦ by rw [add_comm])]

/-- Cauchy–Schwarz inequality over `G.edgeFinset` relating the first Zagreb index and the first
hyper-Zagreb index: $M_1(G)^2 \le |E(G)|\,HM_1(G)$. -/
theorem sq_firstZagrebIndex_le_card_edgeFinset_mul_firstHyperZagrebIndex :
    G.firstZagrebIndex ^ 2 ≤ (#G.edgeFinset : ℝ) * G.firstHyperZagrebIndex := by
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) + (G.degree v : ℝ), fun _ _ ↦ add_comm _ _⟩
  have hcs : (∑ e ∈ G.edgeFinset, f e) ^ 2 ≤ (#G.edgeFinset : ℝ) * ∑ e ∈ G.edgeFinset, f e ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsq : ∑ e ∈ G.edgeFinset, f e ^ 2 = G.firstHyperZagrebIndex := by
    rw [firstHyperZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
    exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ u v => rfl
  rw [firstZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def, ← hsq]
  exact hcs

/-- Minimum-degree lower bound $4|E(G)|\,\delta(G)^2 \le HM_1(G)$. -/
theorem card_mul_four_mul_minDegree_sq_le_firstHyperZagrebIndex :
    (#G.edgeFinset : ℝ) * (4 * (G.minDegree : ℝ) ^ 2) ≤ G.firstHyperZagrebIndex := by
  have h := G.card_mul_minDegree_le_edgeDegreeSum_of_monotone
    (w := fun x y ↦ ((x : ℝ) + (y : ℝ)) ^ 2) (fun _ _ ↦ by rw [add_comm]) mono_add_sq
  rw [← firstHyperZagrebIndex_def] at h
  exact (le_of_eq (by ring)).trans h

/-- Maximum-degree upper bound $HM_1(G) \le 4|E(G)|\,\Delta(G)^2$. -/
theorem firstHyperZagrebIndex_le_card_mul_four_mul_maxDegree_sq :
    G.firstHyperZagrebIndex ≤ (#G.edgeFinset : ℝ) * (4 * (G.maxDegree : ℝ) ^ 2) := by
  have h := G.edgeDegreeSum_le_card_mul_maxDegree_of_monotone
    (w := fun x y ↦ ((x : ℝ) + (y : ℝ)) ^ 2) (fun _ _ ↦ by rw [add_comm]) mono_add_sq
  rw [← firstHyperZagrebIndex_def] at h
  exact h.trans (le_of_eq (by ring))

/-- Unconditional global quartic upper bound $HM_1(G) \le 4|V|^4$. -/
theorem firstHyperZagrebIndex_le_four_mul_card_pow_four :
    G.firstHyperZagrebIndex ≤ 4 * (Fintype.card V : ℝ) ^ 4 := by
  rw [G.firstHyperZagrebIndex_eq_forgottenIndex_add_two_mul_secondZagrebIndex]
  have hF := G.forgottenIndex_le_card_pow_four
  have hM := G.secondZagrebIndex_le_card_pow_four
  have h0 : 0 ≤ (Fintype.card V : ℝ) ^ 4 := by positivity
  linarith

end Defs

section RegularMonoIso
variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a `d`-regular finite simple graph, $HM_1(G) = 4|E(G)|\,d^2$. -/
theorem IsRegularOfDegree.firstHyperZagrebIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.firstHyperZagrebIndex = (#G.edgeFinset : ℝ) * (4 * (d : ℝ) ^ 2) := by
  rw [firstHyperZagrebIndex_def, h.edgeDegreeSum_eq]
  ring

/-- On any regular finite simple graph, $HM_1(G) = 4|E(G)|\,\delta(G)^2$. -/
theorem IsRegular.firstHyperZagrebIndex_eq_minDegree (h : G.IsRegular) :
    G.firstHyperZagrebIndex = (#G.edgeFinset : ℝ) * (4 * (G.minDegree : ℝ) ^ 2) :=
  h.isRegularOfDegree_minDegree.firstHyperZagrebIndex_eq

/-- Exact first hyper-Zagreb index of the complete graph `⊤` on `V`. -/
theorem firstHyperZagrebIndex_top [DecidableEq V] :
    (⊤ : SimpleGraph V).firstHyperZagrebIndex =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) * (4 * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2) := by
  rw [IsRegularOfDegree.top.firstHyperZagrebIndex_eq, card_edgeFinset_top_eq_card_choose_two]

/-- Spanning-subgraph monotonicity of `SimpleGraph.firstHyperZagrebIndex`. -/
theorem firstHyperZagrebIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    H.firstHyperZagrebIndex ≤ G.firstHyperZagrebIndex :=
  edgeDegreeSum_mono hHG _ mono_add_sq fun _ _ _ ↦ sq_nonneg _

/-- Graph isomorphisms preserve `SimpleGraph.firstHyperZagrebIndex`. -/
theorem Iso.firstHyperZagrebIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.firstHyperZagrebIndex = H.firstHyperZagrebIndex :=
  e.edgeDegreeSum_eq _ _

end RegularMonoIso

end FirstHyperZagreb

/-! ### 2. Reduced Second Zagreb Index ($RM_2$) -/

section ReducedSecondZagreb

section Defs
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **reduced second Zagreb index** $RM_2(G) = \sum_{\{u, v\} \in E(G)} (d_u - 1)(d_v - 1)$
of a finite simple graph `G`. -/
def reducedSecondZagrebIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ ((x : ℝ) - 1) * ((y : ℝ) - 1)) (fun _ _ ↦ mul_comm _ _)

/-- Definitional expansion of `SimpleGraph.reducedSecondZagrebIndex` via
`SimpleGraph.edgeDegreeSum`. -/
theorem reducedSecondZagrebIndex_def :
    G.reducedSecondZagrebIndex =
      G.edgeDegreeSum (fun x y ↦ ((x : ℝ) - 1) * ((y : ℝ) - 1)) (fun _ _ ↦ mul_comm _ _) := rfl

/-- The reduced second Zagreb index of the edgeless graph `⊥` is `0`. -/
@[simp, grind =] theorem reducedSecondZagrebIndex_bot :
    (⊥ : SimpleGraph V).reducedSecondZagrebIndex = 0 :=
  edgeDegreeSum_bot _ _

/-- The reduced second Zagreb index of any finite simple graph is unconditionally nonnegative. -/
theorem reducedSecondZagrebIndex_nonneg : 0 ≤ G.reducedSecondZagrebIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ h ↦
    mul_nonneg (degree_sub_one_nonneg_of_adj h) (degree_sub_one_nonneg_of_adj h.symm)

/-- Exact identity $RM_2(G) = M_2(G) - M_1(G) + |E(G)|$ expressing the reduced second Zagreb index
in terms of the first and second Zagreb indices and the edge count. -/
theorem reducedSecondZagrebIndex_eq :
    G.reducedSecondZagrebIndex =
      G.secondZagrebIndex - G.firstZagrebIndex + (#G.edgeFinset : ℝ) := by
  have h : G.reducedSecondZagrebIndex + G.firstZagrebIndex =
      G.secondZagrebIndex + (#G.edgeFinset : ℝ) := by
    rw [reducedSecondZagrebIndex_def, firstZagrebIndex_def, secondZagrebIndex_def,
      ← G.edgeDegreeSum_add, ← mul_one (#G.edgeFinset : ℝ), ← G.edgeDegreeSum_const 1,
      ← G.edgeDegreeSum_add]
    exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ by ring
  linarith

/-- Unconditional upper comparison $RM_2(G) \le M_2(G)$. -/
theorem reducedSecondZagrebIndex_le_secondZagrebIndex :
    G.reducedSecondZagrebIndex ≤ G.secondZagrebIndex := by
  rw [reducedSecondZagrebIndex_def, secondZagrebIndex_def]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v h ↦
    mul_le_mul (sub_le_self _ zero_le_one) (sub_le_self _ zero_le_one)
      (degree_sub_one_nonneg_of_adj h.symm) (Nat.cast_nonneg (G.degree u))

/-- Bridge expressing `SimpleGraph.reducedSecondZagrebIndex` via
`SimpleGraph.degreeTopologicalIndex`. -/
theorem reducedSecondZagrebIndex_eq_degreeTopologicalIndex :
    G.reducedSecondZagrebIndex = G.degreeTopologicalIndex (fun x y ↦ (x - 1) * (y - 1)) := by
  rw [reducedSecondZagrebIndex_def,
    G.degreeTopologicalIndex_eq_edgeDegreeSum (fun x y ↦ (x - 1) * (y - 1))
      (fun _ _ ↦ mul_comm _ _)]

/-- Guarded minimum-degree lower bound $|E(G)|\,(\delta(G) - 1)^2 \le RM_2(G)$ when
$1 \le \delta(G)$. -/
theorem card_mul_minDegree_sub_one_sq_le_reducedSecondZagrebIndex (hδ : 1 ≤ G.minDegree) :
    (#G.edgeFinset : ℝ) * ((G.minDegree : ℝ) - 1) ^ 2 ≤ G.reducedSecondZagrebIndex := by
  rw [reducedSecondZagrebIndex_def, sq]
  have hδ0 : 0 ≤ (G.minDegree : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hδ)
  exact G.card_mul_le_edgeDegreeSum _ fun u v h ↦
    mul_le_mul (sub_le_sub_right (Nat.cast_le.mpr (G.minDegree_le_degree u)) 1)
      (sub_le_sub_right (Nat.cast_le.mpr (G.minDegree_le_degree v)) 1) hδ0
      (degree_sub_one_nonneg_of_adj h)

/-- Guarded maximum-degree upper bound $RM_2(G) \le |E(G)|\,(\Delta(G) - 1)^2$ when
$1 \le \Delta(G)$. -/
theorem reducedSecondZagrebIndex_le_card_mul_maxDegree_sub_one_sq (hΔ : 1 ≤ G.maxDegree) :
    G.reducedSecondZagrebIndex ≤ (#G.edgeFinset : ℝ) * ((G.maxDegree : ℝ) - 1) ^ 2 := by
  rw [reducedSecondZagrebIndex_def, sq]
  have hΔ0 : 0 ≤ (G.maxDegree : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hΔ)
  exact G.edgeDegreeSum_le_card_mul _ fun u v h ↦
    mul_le_mul (sub_le_sub_right (Nat.cast_le.mpr (G.degree_le_maxDegree u)) 1)
      (sub_le_sub_right (Nat.cast_le.mpr (G.degree_le_maxDegree v)) 1)
      (degree_sub_one_nonneg_of_adj h.symm) hΔ0

/-- Unconditional global quartic upper bound $RM_2(G) \le |V|^4$. -/
theorem reducedSecondZagrebIndex_le_card_pow_four :
    G.reducedSecondZagrebIndex ≤ (Fintype.card V : ℝ) ^ 4 :=
  G.reducedSecondZagrebIndex_le_secondZagrebIndex.trans G.secondZagrebIndex_le_card_pow_four

end Defs

section RegularMonoIso
variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a `d`-regular finite simple graph, $RM_2(G) = |E(G)|\,(d - 1)^2$. -/
theorem IsRegularOfDegree.reducedSecondZagrebIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.reducedSecondZagrebIndex = (#G.edgeFinset : ℝ) * ((d : ℝ) - 1) ^ 2 := by
  rw [reducedSecondZagrebIndex_def, h.edgeDegreeSum_eq, sq]

/-- On any regular finite simple graph, $RM_2(G) = |E(G)|\,(\delta(G) - 1)^2$. -/
theorem IsRegular.reducedSecondZagrebIndex_eq_minDegree (h : G.IsRegular) :
    G.reducedSecondZagrebIndex = (#G.edgeFinset : ℝ) * ((G.minDegree : ℝ) - 1) ^ 2 :=
  h.isRegularOfDegree_minDegree.reducedSecondZagrebIndex_eq

/-- Exact reduced second Zagreb index of the complete graph `⊤` on `V`. -/
theorem reducedSecondZagrebIndex_top [DecidableEq V] :
    (⊤ : SimpleGraph V).reducedSecondZagrebIndex =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) * (((Fintype.card V - 1 : ℕ) : ℝ) - 1) ^ 2 := by
  rw [IsRegularOfDegree.top.reducedSecondZagrebIndex_eq, card_edgeFinset_top_eq_card_choose_two]

/-- Every star graph `starGraph r` has reduced second Zagreb index `0`, unconditionally over any
finite vertex type `V`. -/
theorem reducedSecondZagrebIndex_starGraph [DecidableEq V] (r : V) :
    (starGraph r).reducedSecondZagrebIndex = 0 := by
  rw [reducedSecondZagrebIndex_def,
    (starGraph r).edgeDegreeSum_congr _ (fun _ _ ↦ rfl) (w₂ := fun _ _ ↦ 0) fun u v h ↦ by
      obtain ⟨hne, rfl | rfl⟩ := starGraph_adj.mp h
      · rw [degree_starGraph_of_ne_center hne.symm]; ring
      · rw [degree_starGraph_of_ne_center hne]; ring]
  simp

/-- Spanning-subgraph monotonicity of `SimpleGraph.reducedSecondZagrebIndex`. -/
theorem reducedSecondZagrebIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    H.reducedSecondZagrebIndex ≤ G.reducedSecondZagrebIndex := by
  let g : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ ((G.degree u : ℝ) - 1) * ((G.degree v : ℝ) - 1), fun _ _ ↦ mul_comm _ _⟩
  calc H.reducedSecondZagrebIndex
      ≤ ∑ e ∈ H.edgeFinset, g e := Finset.sum_le_sum fun e he ↦ by
        induction e using Sym2.ind with | _ u v =>
          have huv : H.Adj u v := H.mem_edgeFinset.mp he
          have hGu : (1 : ℝ) ≤ (G.degree u : ℝ) := one_le_degree_of_adj_real (hHG huv)
          exact mul_le_mul (sub_le_sub_right (Nat.cast_le.mpr (H.degree_le_of_le hHG)) 1)
            (sub_le_sub_right (Nat.cast_le.mpr (H.degree_le_of_le hHG)) 1)
            (degree_sub_one_nonneg_of_adj huv.symm) (sub_nonneg.mpr hGu)
    _ ≤ G.reducedSecondZagrebIndex :=
        Finset.sum_le_sum_of_subset_of_nonneg (edgeFinset_mono hHG) fun e he _ ↦ by
          induction e using Sym2.ind with | _ u v =>
            have huv : G.Adj u v := G.mem_edgeFinset.mp he
            exact mul_nonneg (degree_sub_one_nonneg_of_adj huv)
              (degree_sub_one_nonneg_of_adj huv.symm)

/-- Graph isomorphisms preserve `SimpleGraph.reducedSecondZagrebIndex`. -/
theorem Iso.reducedSecondZagrebIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.reducedSecondZagrebIndex = H.reducedSecondZagrebIndex :=
  e.edgeDegreeSum_eq _ _

end RegularMonoIso

end ReducedSecondZagreb

/-! ### 3. Cycle and Path Evaluations and Sharpness Witnesses -/

section CycleEvaluations

/-- For `3 ≤ m`, the first Zagreb index of `cycleGraph m` is `4 * m`. -/
theorem firstZagrebIndex_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).firstZagrebIndex = 4 * (m : ℝ) := by
  rw [(isRegularOfDegree_cycleGraph hm).firstZagrebIndex_eq, card_edgeFinset_cycleGraph hm]
  ring

/-- For `3 ≤ m`, the second Zagreb index of `cycleGraph m` is `4 * m`. -/
theorem secondZagrebIndex_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).secondZagrebIndex = 4 * (m : ℝ) := by
  rw [(isRegularOfDegree_cycleGraph hm).secondZagrebIndex_eq, card_edgeFinset_cycleGraph hm]
  ring

/-- For `3 ≤ m`, the forgotten topological index of `cycleGraph m` is `8 * m`. -/
theorem forgottenIndex_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).forgottenIndex = 8 * (m : ℝ) := by
  rw [(isRegularOfDegree_cycleGraph hm).forgottenIndex_eq, card_edgeFinset_cycleGraph hm]
  ring

/-- For `3 ≤ m`, the first hyper-Zagreb index of `cycleGraph m` is `16 * m`. -/
theorem firstHyperZagrebIndex_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).firstHyperZagrebIndex = 16 * (m : ℝ) := by
  rw [(isRegularOfDegree_cycleGraph hm).firstHyperZagrebIndex_eq, card_edgeFinset_cycleGraph hm]
  ring

/-- For `3 ≤ m`, the reduced second Zagreb index of `cycleGraph m` is `m`. -/
theorem reducedSecondZagrebIndex_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).reducedSecondZagrebIndex = (m : ℝ) := by
  rw [(isRegularOfDegree_cycleGraph hm).reducedSecondZagrebIndex_eq, card_edgeFinset_cycleGraph hm]
  ring

end CycleEvaluations

section PathEvaluations

/-- For `l ≤ 1`, every vertex of `pathGraph l` has degree `0`. -/
theorem degree_pathGraph_of_le_one {l : ℕ} (hl : l ≤ 1) (i : Fin l) :
    (pathGraph l).degree i = 0 := by
  have hi : i.val < l := i.isLt
  rw [← leftDegree_add_rightDegree, leftDegree_pathGraph, rightDegree_pathGraph]
  split_ifs <;> omega

/-- For `2 ≤ l`, the initial endpoint `0` of `pathGraph l` has degree `1`. -/
theorem degree_pathGraph_zero {l : ℕ} (hl : 2 ≤ l) :
    (pathGraph l).degree ⟨0, by omega⟩ = 1 := by
  rw [← leftDegree_add_rightDegree, leftDegree_pathGraph, rightDegree_pathGraph]
  split_ifs with h0 hlast <;> dsimp at * <;> omega

/-- For `2 ≤ l`, the terminal endpoint `l - 1` of `pathGraph l` has degree `1`. -/
theorem degree_pathGraph_last {l : ℕ} (hl : 2 ≤ l) :
    (pathGraph l).degree ⟨l - 1, by omega⟩ = 1 := by
  rw [← leftDegree_add_rightDegree, leftDegree_pathGraph, rightDegree_pathGraph]
  split_ifs with h0 hlast <;> dsimp at * <;> omega

/-- Every interior vertex `i` of `pathGraph l` (`0 < i` and `i + 1 < l`) has degree `2`. -/
theorem degree_pathGraph_of_interior {l : ℕ} {i : Fin l} (h0 : 0 < i.val) (hl : i.val + 1 < l) :
    (pathGraph l).degree i = 2 := by
  rw [← leftDegree_add_rightDegree, leftDegree_pathGraph, rightDegree_pathGraph]
  split_ifs <;> omega

/-- For `2 ≤ l`, the first Zagreb index of `pathGraph l` is `4 * l - 6`. -/
theorem firstZagrebIndex_pathGraph {l : ℕ} (hl : 2 ≤ l) :
    (pathGraph l).firstZagrebIndex = 4 * (l : ℝ) - 6 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
  have hk2 : 2 ≤ k + 2 := by omega
  rw [firstZagrebIndex_eq_sum_degree_sq, sum_fin_add_two, degree_pathGraph_zero hk2,
    show (⟨k + 1, by omega⟩ : Fin (k + 2)) = ⟨k + 2 - 1, by omega⟩ from rfl,
    degree_pathGraph_last hk2,
    Finset.sum_congr rfl fun j _ ↦ by
      rw [degree_pathGraph_of_interior (by dsimp; omega) (by dsimp; omega)],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- For `2 ≤ l`, the forgotten topological index of `pathGraph l` is `8 * l - 14`. -/
theorem forgottenIndex_pathGraph {l : ℕ} (hl : 2 ≤ l) :
    (pathGraph l).forgottenIndex = 8 * (l : ℝ) - 14 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
  have hk2 : 2 ≤ k + 2 := by omega
  rw [forgottenIndex_eq_sum_degree_cube, sum_fin_add_two, degree_pathGraph_zero hk2,
    show (⟨k + 1, by omega⟩ : Fin (k + 2)) = ⟨k + 2 - 1, by omega⟩ from rfl,
    degree_pathGraph_last hk2,
    Finset.sum_congr rfl fun j _ ↦ by
      rw [degree_pathGraph_of_interior (by dsimp; omega) (by dsimp; omega)],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- For `3 ≤ l`, the second Zagreb index of `pathGraph l` is `4 * l - 8`. -/
theorem secondZagrebIndex_pathGraph {l : ℕ} (hl : 3 ≤ l) :
    (pathGraph l).secondZagrebIndex = 4 * (l : ℝ) - 8 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 3 := ⟨l - 3, by omega⟩
  have hk2 : 2 ≤ k + 3 := by omega
  rw [secondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def, edgeFinset_pathGraph,
    Finset.sum_map]
  have hsimp : ∑ i : Fin (k + 3 - 1),
      Sym2.lift ⟨fun u v ↦ ((pathGraph (k + 3)).degree u : ℝ) * ((pathGraph (k + 3)).degree v : ℝ),
        fun _ _ ↦ mul_comm _ _⟩ (pathGraphEdgeEmb (k + 3) i) =
      ∑ i : Fin (k + 2),
        ((pathGraph (k + 3)).degree ⟨i.val, by omega⟩ : ℝ) *
          ((pathGraph (k + 3)).degree ⟨i.val + 1, by omega⟩ : ℝ) := rfl
  rw [hsimp, sum_fin_add_two, degree_pathGraph_zero hk2,
    degree_pathGraph_of_interior (l := k + 3) (i := ⟨1, by omega⟩)
      (show 0 < 1 by omega) (show 1 + 1 < k + 3 by omega),
    degree_pathGraph_of_interior (l := k + 3) (i := ⟨k + 1, by omega⟩)
      (by dsimp; omega) (by dsimp; omega),
    show (⟨k + 1 + 1, by omega⟩ : Fin (k + 3)) = ⟨k + 3 - 1, by omega⟩ from rfl,
    degree_pathGraph_last hk2,
    Finset.sum_congr rfl fun j _ ↦ by
      rw [degree_pathGraph_of_interior (i := ⟨j.val + 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega),
        degree_pathGraph_of_interior (i := ⟨j.val + 1 + 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- For `3 ≤ l`, the first hyper-Zagreb index of `pathGraph l` is `16 * l - 30`. -/
theorem firstHyperZagrebIndex_pathGraph {l : ℕ} (hl : 3 ≤ l) :
    (pathGraph l).firstHyperZagrebIndex = 16 * (l : ℝ) - 30 := by
  rw [(pathGraph l).firstHyperZagrebIndex_eq_forgottenIndex_add_two_mul_secondZagrebIndex,
    forgottenIndex_pathGraph (by omega), secondZagrebIndex_pathGraph hl]
  ring

/-- For `3 ≤ l`, the reduced second Zagreb index of `pathGraph l` is `l - 3`. -/
theorem reducedSecondZagrebIndex_pathGraph {l : ℕ} (hl : 3 ≤ l) :
    (pathGraph l).reducedSecondZagrebIndex = (l : ℝ) - 3 := by
  rw [(pathGraph l).reducedSecondZagrebIndex_eq, secondZagrebIndex_pathGraph hl,
    firstZagrebIndex_pathGraph (by omega), card_edgeFinset_pathGraph,
    Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
  ring

/-! #### Degenerate `l ≤ 1` and Sharpness `l = 2` Path Benchmarks -/

/-- For `l ≤ 1`, the first Zagreb index of `pathGraph l` vanishes, showing `2 ≤ l` is sharp for
`4 * l - 6`. -/
theorem firstZagrebIndex_pathGraph_of_le_one {l : ℕ} (hl : l ≤ 1) :
    (pathGraph l).firstZagrebIndex = 0 := by
  have : Subsingleton (Fin l) := Fin.subsingleton_iff_le_one.mpr hl
  rw [firstZagrebIndex_def, edgeDegreeSum_eq_zero_of_subsingleton]

/-- For `l ≤ 1`, the second Zagreb index of `pathGraph l` vanishes. -/
theorem secondZagrebIndex_pathGraph_of_le_one {l : ℕ} (hl : l ≤ 1) :
    (pathGraph l).secondZagrebIndex = 0 := by
  have : Subsingleton (Fin l) := Fin.subsingleton_iff_le_one.mpr hl
  rw [secondZagrebIndex_def, edgeDegreeSum_eq_zero_of_subsingleton]

/-- For `l ≤ 1`, the forgotten topological index of `pathGraph l` vanishes, showing `2 ≤ l` is
sharp for `8 * l - 14`. -/
theorem forgottenIndex_pathGraph_of_le_one {l : ℕ} (hl : l ≤ 1) :
    (pathGraph l).forgottenIndex = 0 := by
  have : Subsingleton (Fin l) := Fin.subsingleton_iff_le_one.mpr hl
  rw [forgottenIndex_def, edgeDegreeSum_eq_zero_of_subsingleton]

/-- For `l ≤ 1`, the first hyper-Zagreb index of `pathGraph l` vanishes. -/
theorem firstHyperZagrebIndex_pathGraph_of_le_one {l : ℕ} (hl : l ≤ 1) :
    (pathGraph l).firstHyperZagrebIndex = 0 := by
  have : Subsingleton (Fin l) := Fin.subsingleton_iff_le_one.mpr hl
  rw [firstHyperZagrebIndex_def, edgeDegreeSum_eq_zero_of_subsingleton]

/-- For `l ≤ 1`, the reduced second Zagreb index of `pathGraph l` vanishes. -/
theorem reducedSecondZagrebIndex_pathGraph_of_le_one {l : ℕ} (hl : l ≤ 1) :
    (pathGraph l).reducedSecondZagrebIndex = 0 := by
  have : Subsingleton (Fin l) := Fin.subsingleton_iff_le_one.mpr hl
  rw [reducedSecondZagrebIndex_def, edgeDegreeSum_eq_zero_of_subsingleton]

private def pathGraphTwoIsoTop : pathGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' := by simp [pathGraph_two_eq_top]

/-- Sharpness benchmark on `pathGraph 2` ($P_2 \cong K_2$): $M_2(P_2) = 1 \ne 0 = 4 \cdot 2 - 8$.
-/
theorem secondZagrebIndex_pathGraph_two : (pathGraph 2).secondZagrebIndex = 1 := by
  rw [pathGraphTwoIsoTop.secondZagrebIndex_eq, secondZagrebIndex_top]
  norm_num

/-- Sharpness benchmark on `pathGraph 2` ($P_2 \cong K_2$):
$HM_1(P_2) = 4 \ne 2 = 16 \cdot 2 - 30$. -/
theorem firstHyperZagrebIndex_pathGraph_two : (pathGraph 2).firstHyperZagrebIndex = 4 := by
  rw [pathGraphTwoIsoTop.firstHyperZagrebIndex_eq, firstHyperZagrebIndex_top]
  norm_num

/-- Sharpness benchmark on `pathGraph 2` ($P_2 \cong K_2$): $RM_2(P_2) = 0 \ne -1 = 2 - 3$. -/
theorem reducedSecondZagrebIndex_pathGraph_two : (pathGraph 2).reducedSecondZagrebIndex = 0 := by
  rw [pathGraphTwoIsoTop.reducedSecondZagrebIndex_eq, reducedSecondZagrebIndex_top]
  norm_num

end PathEvaluations

end SimpleGraph
