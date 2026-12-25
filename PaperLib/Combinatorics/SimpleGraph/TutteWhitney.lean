/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.BasePolytope
public import PaperLib.Combinatorics.Matroid.GraphicTutte
public import PaperLib.Combinatorics.Matroid.TutteEval
public import PaperLib.Combinatorics.Matroid.WhitneyPolynomial
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic.Linarith

/-!
# Graphic Tutte and Whitney Polynomials and Potts--Ising Partition Functions

This module specializes the Tutte polynomial and Whitney rank generating function to multigraphs
via the graphic cycle matroid (`Graph.tuttePoly`, `Graph.whitneyPoly`), develops multigraph
deletion--contraction recurrences and multiplicativity over disjoint unions and vertex `1`-sums,
and establishes the Fortuin--Kasteleyn random-cluster expansion and Ising--Potts bridge on finite
multigraphs (`Graph.badEdges`, `Graph.goodEdges`, `PaperLib.Combinatorics.pottsPartition`,
`Graph.edgeSpinProd`,
`Graph.isingPartition`).

## Main declarations

* `Graph.tuttePoly`, `Graph.tuttePoly_def`, `Graph.whitneyPoly`, `Graph.whitneyPoly_def`,
  `Graph.Iso.tuttePoly_eq`, `Graph.Iso.whitneyPoly_eq`,
  `Graph.tuttePoly_eq_aeval_whitneyPoly`, `Graph.whitneyPoly_eq_aeval_tuttePoly`: graphic Tutte and
  Whitney polynomials, isomorphism invariance, and coordinate translations.
* `Graph.tuttePoly_of_edgeSet_eq_empty`, `Graph.noEdge_tuttePoly`, `Graph.bot_tuttePoly`,
  `Graph.whitneyPoly_of_edgeSet_eq_empty`, `Graph.noEdge_whitneyPoly`, `Graph.bot_whitneyPoly`,
  `Graph.tuttePoly_of_isColoop`, `Graph.tuttePoly_contractEdges_of_isColoop`,
  `Graph.tuttePoly_of_isBridge`, `Graph.tuttePoly_contractEdges_of_isBridge`,
  `Graph.tuttePoly_of_isLoop`, `Graph.tuttePoly_deleteEdges_of_isLoop`,
  `Graph.tuttePoly_of_isLoopAt`, `Graph.tuttePoly_of_not_isLoop_of_not_isColoop`,
  `Graph.tuttePoly_of_not_isLoopAt_of_not_isBridge`, `Graph.disjointUnion_tuttePoly`,
  `Graph.oneSum_tuttePoly`, `Graph.disjointUnion_whitneyPoly`, `Graph.oneSum_whitneyPoly`:
  graphic deletion--contraction recurrences and block multiplicativity.
* `Graph.badEdges`, `Graph.goodEdges`, `PaperLib.Combinatorics.pottsPartition`,
  `Graph.edgeSpinProd`,
  `Graph.isingPartition`, `Graph.pottsPartition_eq_finsum_powerset`,
  `Graph.pottsPartition_eq_whitneyPoly_eval`, `Graph.isingPartition_eq_finsum_bad_sub_good`,
  `Graph.isingPartition_eq_exp_mul_finsum_good`, `Graph.isingPartition_eq_exp_mul_pottsPartition`:
  Fortuin--Kasteleyn expansion, Whitney evaluation, and the Ising--Potts partition bridge.
* `Graph.banana_univ_tuttePoly`, `Graph.banana_univ_whitneyPoly`,
  `Graph.banana_univ_pottsPartition`, `Graph.banana_univ_isingPartition`: concrete evaluations on
  the two-edge loopless digon `Graph.banana false true (Set.univ : Set Bool)`.

## References

* Graham Farr, Kerri Morgan, *Graph polynomials: some questions on the edge*, arXiv:2406.15746
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped Graph Matroid

namespace Graph

/-! ### 1. Graphic Tutte and Whitney Polynomials on Multigraphs -/

section GraphicTutteWhitney

variable {α β α' β' V₁ V₂ E₁ E₂ : Type*} {G : Graph α β} {G' : Graph α' β'} {e : β}

/-- The graphic Tutte polynomial $T_G(x, y) \in \mathbb{Z}[x, y]$ of a multigraph `G`, defined as
the Tutte polynomial of its graphic cycle matroid `G.cycleMatroid`. -/
noncomputable def tuttePoly (G : Graph α β) : MvPolynomial (Fin 2) ℤ :=
  G.cycleMatroid.tuttePoly

/-- Unfolded definition of `Graph.tuttePoly`. -/
theorem tuttePoly_def (G : Graph α β) : G.tuttePoly = G.cycleMatroid.tuttePoly := by rfl

/-- The graphic Whitney rank generating function $R_G(u, v) \in \mathbb{Z}[u, v]$ of a multigraph
`G`, defined as `G.cycleMatroid.whitneyPoly`. -/
noncomputable def whitneyPoly (G : Graph α β) : MvPolynomial (Fin 2) ℤ :=
  G.cycleMatroid.whitneyPoly

/-- Unfolded definition of `Graph.whitneyPoly`. -/
theorem whitneyPoly_def (G : Graph α β) : G.whitneyPoly = G.cycleMatroid.whitneyPoly := by rfl

/-- Isomorphic multigraphs have identical graphic Tutte polynomials. -/
theorem Iso.tuttePoly_eq (f : G.Iso G') : G.tuttePoly = G'.tuttePoly :=
  f.cycleMatroidIso.tuttePoly_eq

/-- Isomorphic multigraphs have identical graphic Whitney rank generating functions. -/
theorem Iso.whitneyPoly_eq (f : G.Iso G') : G.whitneyPoly = G'.whitneyPoly :=
  f.cycleMatroidIso.whitneyPoly_eq

/-- Coordinate translation $T_G(x, y) = R_G(x - 1, y - 1)$ on a multigraph with finite edge set. -/
theorem tuttePoly_eq_aeval_whitneyPoly [Finite E(G)] :
    G.tuttePoly =
      MvPolynomial.aeval ![MvPolynomial.X 0 - 1, MvPolynomial.X 1 - 1] G.whitneyPoly :=
  G.cycleMatroid.tuttePoly_eq_aeval_whitneyPoly

/-- Coordinate translation $R_G(u, v) = T_G(u + 1, v + 1)$ on a multigraph with finite edge set. -/
theorem whitneyPoly_eq_aeval_tuttePoly [Finite E(G)] :
    G.whitneyPoly =
      MvPolynomial.aeval ![MvPolynomial.X 0 + 1, MvPolynomial.X 1 + 1] G.tuttePoly :=
  G.cycleMatroid.whitneyPoly_eq_aeval_tuttePoly

/-- Any multigraph with no edges has graphic Tutte polynomial `1`. -/
theorem tuttePoly_of_edgeSet_eq_empty (h : E(G) = ∅) : G.tuttePoly = 1 := by
  rw [tuttePoly_def, Matroid.ground_eq_empty_iff.mp (G.cycleMatroid_ground.trans h),
    Matroid.emptyOn_tuttePoly]

/-- Any edgeless multigraph `Graph.noEdge V β` has graphic Tutte polynomial `1`. -/
@[simp, grind =]
theorem noEdge_tuttePoly (V : Set α) : (Graph.noEdge V β).tuttePoly = 1 :=
  tuttePoly_of_edgeSet_eq_empty (edgeSet_noEdge V β)

/-- The empty multigraph `⊥` has graphic Tutte polynomial `1`. -/
@[simp, grind =]
theorem bot_tuttePoly : (⊥ : Graph α β).tuttePoly = 1 :=
  tuttePoly_of_edgeSet_eq_empty edgeSet_bot

/-- Any multigraph with no edges has graphic Whitney rank generating function `1`. -/
theorem whitneyPoly_of_edgeSet_eq_empty (h : E(G) = ∅) : G.whitneyPoly = 1 := by
  rw [whitneyPoly_def, Matroid.ground_eq_empty_iff.mp (G.cycleMatroid_ground.trans h),
    Matroid.emptyOn_whitneyPoly]

/-- Any edgeless multigraph `Graph.noEdge V β` has graphic Whitney polynomial `1`. -/
@[simp, grind =]
theorem noEdge_whitneyPoly (V : Set α) : (Graph.noEdge V β).whitneyPoly = 1 :=
  whitneyPoly_of_edgeSet_eq_empty (edgeSet_noEdge V β)

/-- The empty multigraph `⊥` has graphic Whitney polynomial `1`. -/
@[simp, grind =]
theorem bot_whitneyPoly : (⊥ : Graph α β).whitneyPoly = 1 :=
  whitneyPoly_of_edgeSet_eq_empty edgeSet_bot

/-- Coloop deletion recurrence for `Graph.tuttePoly`: if `e` is a coloop of `G.cycleMatroid`, then
$T_G(x, y) = x \, T_{G \setminus \{e\}}(x, y)$. -/
theorem tuttePoly_of_isColoop [Finite E(G)] (he : G.cycleMatroid.IsColoop e) :
    G.tuttePoly = MvPolynomial.X 0 * (G.deleteEdges {e}).tuttePoly := by
  rw [tuttePoly_def, he.tuttePoly_eq_deleteElem, ← cycleMatroid_deleteEdges, ← tuttePoly_def]

/-- Coloop contraction recurrence for `Graph.tuttePoly`: if `e` is a coloop of `G.cycleMatroid`,
then $T_G(x, y) = x \, T_{G / \{e\}}(x, y)$. -/
theorem tuttePoly_contractEdges_of_isColoop [Finite E(G)] (he : G.cycleMatroid.IsColoop e) :
    G.tuttePoly = MvPolynomial.X 0 * (G.contractEdges {e}).tuttePoly := by
  rw [tuttePoly_def, he.tuttePoly_eq, ← cycleMatroid_contractEdges, ← tuttePoly_def]

/-- Bridge deletion recurrence for `Graph.tuttePoly`: if `e` is a bridge of `G`, then
$T_G(x, y) = x \, T_{G \setminus \{e\}}(x, y)$. -/
theorem tuttePoly_of_isBridge [Finite E(G)] (he : G.IsBridge e) :
    G.tuttePoly = MvPolynomial.X 0 * (G.deleteEdges {e}).tuttePoly :=
  tuttePoly_of_isColoop (G.cycleMatroid_isColoop_iff.mpr he)

/-- Bridge contraction recurrence for `Graph.tuttePoly`: if `e` is a bridge of `G`, then
$T_G(x, y) = x \, T_{G / \{e\}}(x, y)$. -/
theorem tuttePoly_contractEdges_of_isBridge [Finite E(G)] (he : G.IsBridge e) :
    G.tuttePoly = MvPolynomial.X 0 * (G.contractEdges {e}).tuttePoly :=
  tuttePoly_contractEdges_of_isColoop (G.cycleMatroid_isColoop_iff.mpr he)

/-- Loop contraction recurrence for `Graph.tuttePoly`: if `e` is a loop of `G.cycleMatroid`, then
$T_G(x, y) = y \, T_{G / \{e\}}(x, y)$. -/
theorem tuttePoly_of_isLoop [Finite E(G)] (he : G.cycleMatroid.IsLoop e) :
    G.tuttePoly = MvPolynomial.X 1 * (G.contractEdges {e}).tuttePoly := by
  rw [tuttePoly_def, he.tuttePoly_eq,
    ← Matroid.contract_eq_delete_of_subset_loops (singleton_subset_iff.mpr he),
    ← cycleMatroid_contractEdges, ← tuttePoly_def]

/-- Loop deletion recurrence for `Graph.tuttePoly`: if `e` is a loop of `G.cycleMatroid`, then
$T_G(x, y) = y \, T_{G \setminus \{e\}}(x, y)$. -/
theorem tuttePoly_deleteEdges_of_isLoop [Finite E(G)] (he : G.cycleMatroid.IsLoop e) :
    G.tuttePoly = MvPolynomial.X 1 * (G.deleteEdges {e}).tuttePoly := by
  rw [tuttePoly_def, he.tuttePoly_eq, ← cycleMatroid_deleteEdges, ← tuttePoly_def]

/-- Graph-loop recurrence for `Graph.tuttePoly`: if `G.IsLoopAt e x`, then
$T_G(x, y) = y \, T_{G \setminus \{e\}}(x, y)$. -/
theorem tuttePoly_of_isLoopAt [Finite E(G)] {x : α} (he : G.IsLoopAt e x) :
    G.tuttePoly = MvPolynomial.X 1 * (G.deleteEdges {e}).tuttePoly :=
  tuttePoly_deleteEdges_of_isLoop (G.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨x, he⟩)

/-- Graphic Tutte deletion--contraction recurrence at an ordinary edge `e ∈ E(G)` that is neither a
loop nor a coloop of `G.cycleMatroid`. -/
theorem tuttePoly_of_not_isLoop_of_not_isColoop [Finite E(G)] (he : e ∈ E(G))
    (hl : ¬ G.cycleMatroid.IsLoop e) (hc : ¬ G.cycleMatroid.IsColoop e) :
    G.tuttePoly = (G.deleteEdges {e}).tuttePoly + (G.contractEdges {e}).tuttePoly := by
  rw [tuttePoly_def,
    Matroid.tuttePoly_eq_add_of_not_isLoop_of_not_isColoop
      (G.cycleMatroid_ground.symm ▸ he) hl hc,
    ← cycleMatroid_deleteEdges, ← cycleMatroid_contractEdges, ← tuttePoly_def, ← tuttePoly_def]

/-- Pure-multigraph Tutte deletion--contraction recurrence at an edge `e ∈ E(G)` that is neither a
graph loop nor a bridge of `G`. -/
theorem tuttePoly_of_not_isLoopAt_of_not_isBridge [Finite E(G)] (he : e ∈ E(G))
    (hl : ∀ x, ¬ G.IsLoopAt e x) (hb : ¬ G.IsBridge e) :
    G.tuttePoly = (G.deleteEdges {e}).tuttePoly + (G.contractEdges {e}).tuttePoly :=
  tuttePoly_of_not_isLoop_of_not_isColoop he
    (fun h ↦ let ⟨x, hx⟩ := G.cycleMatroid_isLoop_iff_exists_isLoopAt.mp h; hl x hx)
    (G.cycleMatroid_isColoop_iff.not.mpr hb)

/-- Multiplicativity of `Graph.tuttePoly` across multigraph disjoint unions. -/
@[simp, grind =]
theorem disjointUnion_tuttePoly {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    [Finite E(G₁)] [Finite E(G₂)] :
    (G₁.disjointUnion G₂).tuttePoly = G₁.tuttePoly * G₂.tuttePoly := by
  rw [tuttePoly_def, cycleMatroid_disjointUnion, Matroid.sum_tuttePoly,
    ← tuttePoly_def, ← tuttePoly_def]

/-- Multiplicativity of `Graph.tuttePoly` across vertex `1`-sums `G₁.oneSum G₂ v₁ v₂`. -/
@[simp, grind =]
theorem oneSum_tuttePoly {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    [Finite E(G₁)] [Finite E(G₂)] (v₁ : V₁) (v₂ : V₂) :
    (G₁.oneSum G₂ v₁ v₂).tuttePoly = G₁.tuttePoly * G₂.tuttePoly := by
  rw [tuttePoly_def, cycleMatroid_oneSum, Matroid.sum_tuttePoly, ← tuttePoly_def, ← tuttePoly_def]

/-- Multiplicativity of `Graph.whitneyPoly` across multigraph disjoint unions. -/
@[simp, grind =]
theorem disjointUnion_whitneyPoly {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    [Finite E(G₁)] [Finite E(G₂)] :
    (G₁.disjointUnion G₂).whitneyPoly = G₁.whitneyPoly * G₂.whitneyPoly := by
  rw [whitneyPoly_def, cycleMatroid_disjointUnion, Matroid.sum_whitneyPoly,
    ← whitneyPoly_def, ← whitneyPoly_def]

/-- Multiplicativity of `Graph.whitneyPoly` across vertex `1`-sums `G₁.oneSum G₂ v₁ v₂`. -/
@[simp, grind =]
theorem oneSum_whitneyPoly {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    [Finite E(G₁)] [Finite E(G₂)] (v₁ : V₁) (v₂ : V₂) :
    (G₁.oneSum G₂ v₁ v₂).whitneyPoly = G₁.whitneyPoly * G₂.whitneyPoly := by
  rw [whitneyPoly_def, cycleMatroid_oneSum, Matroid.sum_whitneyPoly,
    ← whitneyPoly_def, ← whitneyPoly_def]

end GraphicTutteWhitney

/-! ### 2. Potts and Ising Partition Functions on Multigraphs -/

section PottsAndIsing

variable {α β C : Type*} {G : Graph α β} {e : β}

/-- The set of monochromatic (bad) edges of `G` under a vertex coloring `f : V(G) → C`. -/
def badEdges (G : Graph α β) (f : V(G) → C) : Set β :=
  {e ∈ E(G) |
    ∃ x y, G.IsLink e x y ∧ ∃ hx : x ∈ V(G), ∃ hy : y ∈ V(G), f ⟨x, hx⟩ = f ⟨y, hy⟩}

/-- Unfolded definition of `Graph.badEdges`. -/
theorem badEdges_def (G : Graph α β) (f : V(G) → C) :
    G.badEdges f = {e ∈ E(G) | ∃ x y, G.IsLink e x y ∧
      ∃ hx : x ∈ V(G), ∃ hy : y ∈ V(G), f ⟨x, hx⟩ = f ⟨y, hy⟩} := by rfl

/-- Membership characterization for `Graph.badEdges`. -/
@[simp, grind =]
theorem mem_badEdges_iff {f : V(G) → C} :
    e ∈ G.badEdges f ↔ e ∈ E(G) ∧ ∃ x y, G.IsLink e x y ∧
      ∃ hx : x ∈ V(G), ∃ hy : y ∈ V(G), f ⟨x, hx⟩ = f ⟨y, hy⟩ := by rfl

/-- Every monochromatic edge belongs to `E(G)`. -/
theorem badEdges_subset_edgeSet (G : Graph α β) (f : V(G) → C) : G.badEdges f ⊆ E(G) :=
  fun _ he ↦ he.1

/-- Along `G.IsLink e x y`, `e ∈ G.badEdges f` iff `f` assigns equal values to `x` and `y`. -/
theorem IsLink.mem_badEdges_iff {x y : α} (h : G.IsLink e x y) {f : V(G) → C} :
    e ∈ G.badEdges f ↔ f ⟨x, h.left_mem⟩ = f ⟨y, h.right_mem⟩ := by
  refine ⟨fun ⟨_, x', y', h', _, _, heq⟩ ↦ ?_,
    fun heq ↦ ⟨h.edge_mem, x, y, h, h.left_mem, h.right_mem, heq⟩⟩
  rcases h.eq_and_eq_or_eq_and_eq h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact heq; exact heq.symm]

/-- The set of dichromatic (good) edges of `G` under a vertex coloring `f : V(G) → C`. -/
def goodEdges (G : Graph α β) (f : V(G) → C) : Set β :=
  {e ∈ E(G) |
    ∃ x y, G.IsLink e x y ∧ ∃ hx : x ∈ V(G), ∃ hy : y ∈ V(G), f ⟨x, hx⟩ ≠ f ⟨y, hy⟩}

/-- Unfolded definition of `Graph.goodEdges`. -/
theorem goodEdges_def (G : Graph α β) (f : V(G) → C) :
    G.goodEdges f = {e ∈ E(G) | ∃ x y, G.IsLink e x y ∧
      ∃ hx : x ∈ V(G), ∃ hy : y ∈ V(G), f ⟨x, hx⟩ ≠ f ⟨y, hy⟩} := by rfl

/-- Membership characterization for `Graph.goodEdges`. -/
@[simp, grind =]
theorem mem_goodEdges_iff {f : V(G) → C} :
    e ∈ G.goodEdges f ↔ e ∈ E(G) ∧ ∃ x y, G.IsLink e x y ∧
      ∃ hx : x ∈ V(G), ∃ hy : y ∈ V(G), f ⟨x, hx⟩ ≠ f ⟨y, hy⟩ := by rfl

/-- Every dichromatic edge belongs to `E(G)`. -/
theorem goodEdges_subset_edgeSet (G : Graph α β) (f : V(G) → C) : G.goodEdges f ⊆ E(G) :=
  fun _ he ↦ he.1

/-- Along `G.IsLink e x y`, `e ∈ G.goodEdges f` iff `f` assigns distinct values to `x` and `y`. -/
theorem IsLink.mem_goodEdges_iff {x y : α} (h : G.IsLink e x y) {f : V(G) → C} :
    e ∈ G.goodEdges f ↔ f ⟨x, h.left_mem⟩ ≠ f ⟨y, h.right_mem⟩ := by
  refine ⟨fun ⟨_, x', y', h', _, _, hne⟩ ↦ ?_,
    fun hne ↦ ⟨h.edge_mem, x, y, h, h.left_mem, h.right_mem, hne⟩⟩
  rcases h.eq_and_eq_or_eq_and_eq h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact hne.symm]

/-- Monochromatic and dichromatic edges partition `E(G)`: their union is `E(G)`. -/
@[simp, grind =]
theorem badEdges_union_goodEdges (G : Graph α β) (f : V(G) → C) :
    G.badEdges f ∪ G.goodEdges f = E(G) := by
  refine Subset.antisymm
    (union_subset (G.badEdges_subset_edgeSet f) (G.goodEdges_subset_edgeSet f)) fun d hd ↦ ?_
  obtain ⟨x, y, h⟩ := G.exists_isLink_of_mem_edgeSet hd
  exact (Classical.em (f ⟨x, h.left_mem⟩ = f ⟨y, h.right_mem⟩)).imp
    h.mem_badEdges_iff.mpr h.mem_goodEdges_iff.mpr

/-- Monochromatic and dichromatic edge sets are disjoint. -/
theorem disjoint_badEdges_goodEdges (G : Graph α β) (f : V(G) → C) :
    Disjoint (G.badEdges f) (G.goodEdges f) :=
  disjoint_left.mpr fun d hbad hgood ↦ by
    obtain ⟨x, y, h⟩ := G.exists_isLink_of_mem_edgeSet hbad.1
    exact h.mem_goodEdges_iff.mp hgood (h.mem_badEdges_iff.mp hbad)

/-- Monochromatic and dichromatic edge counts sum to `E(G).ncard`. -/
theorem ncard_badEdges_add_ncard_goodEdges [Finite E(G)] (f : V(G) → C) :
    (G.badEdges f).ncard + (G.goodEdges f).ncard = E(G).ncard := by
  rw [← ncard_union_eq (G.disjoint_badEdges_goodEdges f)
      ((Set.toFinite E(G)).subset (G.badEdges_subset_edgeSet f))
      ((Set.toFinite E(G)).subset (G.goodEdges_subset_edgeSet f)),
    G.badEdges_union_goodEdges f]

private lemma goodEdges_comp_injective {C' : Type*} {φ : C → C'} (hφ : Injective φ)
    (f : V(G) → C) : G.goodEdges (φ ∘ f) = G.goodEdges f := by
  ext d; by_cases hd : d ∈ E(G)
  · obtain ⟨x, y, h⟩ := G.exists_isLink_of_mem_edgeSet hd
    rw [h.mem_goodEdges_iff, h.mem_goodEdges_iff, comp_apply, comp_apply, hφ.ne_iff]
  · exact iff_of_false (fun h ↦ hd h.1) (fun h ↦ hd h.1)

/-- The `q`-state Potts partition function $Z_{\mathrm{Potts}}(G; K, q)$ at coupling `K : ℝ`. -/
noncomputable def _root_.PaperLib.Combinatorics.pottsPartition (G : Graph α β) (K : ℝ) (q : ℕ) : ℝ
  :=
  ∑ᶠ f : V(G) → Fin q, Real.exp (-K * ((G.goodEdges f).ncard : ℝ))

/-- Unfolded definition of `PaperLib.Combinatorics.pottsPartition`. -/
theorem _root_.PaperLib.Combinatorics.pottsPartition_def (G : Graph α β) (K : ℝ) (q : ℕ) :
    (PaperLib.Combinatorics.pottsPartition G) K q =
      ∑ᶠ f : V(G) → Fin q, Real.exp (-K * ((G.goodEdges f).ncard : ℝ)) := by rfl

private lemma add_one_pow_ncard_eq_sum_powerset {S : Set β} (hS : S.Finite) (x : ℝ) :
    (x + 1) ^ S.ncard = ∑ A ∈ hS.powerset.toFinset, x ^ A.ncard := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => simp
  | @insert b T hbT hT ih =>
    have hpow : (hT.insert b).powerset.toFinset =
        hT.powerset.toFinset ∪ hT.powerset.toFinset.image (insert b) := by
      ext A
      simp only [Finite.mem_toFinset, mem_powerset_iff, Finset.mem_union, Finset.mem_image]
      refine ⟨fun hA ↦ ?_, ?_⟩
      · by_cases hbA : b ∈ A
        · refine Or.inr ⟨A \ {b}, fun y hy ↦ (hA hy.1).resolve_left hy.2,
            insert_sdiff_singleton.trans (insert_eq_of_mem hbA)⟩
        · exact Or.inl fun y hy ↦ (hA hy).resolve_left fun hEq ↦ hbA (hEq ▸ hy)
      · rintro (hA | ⟨B, hB, rfl⟩)
        · exact hA.trans (subset_insert b T)
        · exact insert_subset_insert hB
    have hdisj : Disjoint hT.powerset.toFinset (hT.powerset.toFinset.image (insert b)) := by
      rw [Finset.disjoint_left]
      rintro A hA hA'
      rw [Finset.mem_image] at hA'
      obtain ⟨B, -, rfl⟩ := hA'
      exact hbT ((Finite.mem_toFinset _).mp hA (mem_insert b B))
    have hinj : InjOn (insert b) (hT.powerset.toFinset : Set (Set β)) :=
      fun B₁ hB₁ B₂ hB₂ hEq ↦ by
        have hb₁ : b ∉ B₁ := fun h ↦ hbT ((Finite.mem_toFinset _).mp hB₁ h)
        have hb₂ : b ∉ B₂ := fun h ↦ hbT ((Finite.mem_toFinset _).mp hB₂ h)
        have h' := congrArg (· \ {b}) hEq
        simpa [sdiff_singleton_eq_self hb₁, sdiff_singleton_eq_self hb₂] using h'
    rw [ncard_insert_of_notMem hbT hT, pow_succ', hpow, Finset.sum_union hdisj,
      Finset.sum_image hinj]
    have himg : ∑ B ∈ hT.powerset.toFinset, x ^ (insert b B).ncard =
        x * ∑ B ∈ hT.powerset.toFinset, x ^ B.ncard := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hBT : B ⊆ T := (Finite.mem_toFinset _).mp hB
      rw [ncard_insert_of_notMem (fun h ↦ hbT (hBT h)) (hT.subset hBT), pow_succ']
    rw [himg, ← ih]
    ring

private lemma subset_badEdges_iff_forall_reachable {A : Set β} (hA : A ⊆ E(G)) (f : V(G) → C) :
    A ⊆ G.badEdges f ↔
      ∀ ⦃x y : α⦄ (hx : x ∈ V(G)) (hy : y ∈ V(G)),
        (G.restrict A).Reachable x y → f ⟨x, hx⟩ = f ⟨y, hy⟩ := by
  constructor
  · intro hsub x y hx hy hr
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
    induction p with
    | nil => rfl
    | @cons a b z d hd p' ih =>
      have hb : b ∈ V(G) := hd.2.right_mem
      exact (hd.2.mem_badEdges_iff.mp (hsub hd.1)).trans (ih hb hy)
  · intro hreach d hdA
    obtain ⟨x, y, hdG⟩ := G.exists_isLink_of_mem_edgeSet (hA hdA)
    exact hdG.mem_badEdges_iff.mpr
      (hreach hdG.left_mem hdG.right_mem (IsLink.reachable (e := d) ⟨hdA, hdG⟩))

private noncomputable def subsetBadEdgesEquiv {A : Set β} (hA : A ⊆ E(G)) (q : ℕ) :
    ((G.restrict A).toSimpleGraph.ConnectedComponent → Fin q) ≃
      {f : V(G) → Fin q // A ⊆ G.badEdges f} := by
  let H := G.restrict A
  let π : V(G) → H.toSimpleGraph.ConnectedComponent :=
    fun u ↦ H.toSimpleGraph.connectedComponentMk ⟨u.val,
        (vertexSet_restrict G A).symm.subset u.property⟩
  refine
    { toFun := fun g ↦ ⟨g ∘ π, (subset_badEdges_iff_forall_reachable hA (g ∘ π)).mpr
        fun _ _ _ _ hr ↦ congrArg g (toSimpleGraph_connectedComponentMk_eq_iff.mpr hr)⟩
      invFun := fun f ↦ SimpleGraph.ConnectedComponent.lift
        (fun z ↦ f.val ⟨z.val, (vertexSet_restrict G A).subset z.property⟩)
        (fun z w p _ ↦ (subset_badEdges_iff_forall_reachable hA f.val).mp f.property
          ((vertexSet_restrict G A).subset z.property) ((vertexSet_restrict G A).subset w.property)
          (toSimpleGraph_reachable_iff.mp p.reachable))
      left_inv := fun g ↦ funext fun C ↦ C.ind fun _ ↦ rfl
      right_inv := fun f ↦ Subtype.ext (funext fun _ ↦ rfl) }

/-- **Fortuin--Kasteleyn Random-Cluster Expansion**: for every finite multigraph `G`, coupling
`K : ℝ`, and number of states `q : ℕ`,
$Z_{\mathrm{Potts}}(G; K, q) = e^{-K |E(G)|} \sum_{A \subseteq E(G)} q^{c(G \upharpoonright A)}
(e^K - 1)^{|A|}$. -/
theorem pottsPartition_eq_finsum_powerset [Finite V(G)] [Finite E(G)] (K : ℝ) (q : ℕ) :
    (PaperLib.Combinatorics.pottsPartition G) K q =
      Real.exp (-K * (E(G).ncard : ℝ)) *
        ∑ᶠ A ∈ 𝒫 E(G),
          (q : ℝ) ^ (G.restrict A).componentCount * (Real.exp K - 1) ^ A.ncard := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  have hE : E(G).Finite := Set.toFinite E(G)
  rw [PaperLib.Combinatorics.pottsPartition_def, finsum_eq_sum_of_fintype,
    finsum_mem_eq_finite_toFinset_sum _ hE.powerset]
  have hexp : ∀ f : V(G) → Fin q,
      Real.exp (-K * ((G.goodEdges f).ncard : ℝ)) =
        Real.exp (-K * (E(G).ncard : ℝ)) * ∑ A ∈ hE.powerset.toFinset,
          (if A ⊆ G.badEdges f then (1 : ℝ) else 0) * (Real.exp K - 1) ^ A.ncard := by
    intro f
    have hcard : (E(G).ncard : ℝ) =
        ((G.badEdges f).ncard : ℝ) + ((G.goodEdges f).ncard : ℝ) := by
      exact_mod_cast (G.ncard_badEdges_add_ncard_goodEdges f).symm
    have hsplit : -K * ((G.goodEdges f).ncard : ℝ) =
        -K * (E(G).ncard : ℝ) + ((G.badEdges f).ncard : ℝ) * K := by rw [hcard]; ring
    rw [hsplit, Real.exp_add, Real.exp_natCast_mul]; congr 1
    have hBf : (G.badEdges f).Finite := hE.subset (G.badEdges_subset_edgeSet f)
    have hpow := add_one_pow_ncard_eq_sum_powerset hBf (Real.exp K - 1)
    rw [sub_add_cancel] at hpow; rw [hpow]
    have hsub : hBf.powerset.toFinset ⊆ hE.powerset.toFinset := fun A hA ↦
      ((Finite.mem_toFinset _).mp hA).trans (G.badEdges_subset_edgeSet f) |>
        (Finite.mem_toFinset _).mpr
    rw [← Finset.sum_subset hsub (fun A _ hnot ↦ by
      simp [show ¬ A ⊆ G.badEdges f from fun h ↦ hnot ((Finite.mem_toFinset _).mpr h)])]
    exact Finset.sum_congr rfl fun A hA ↦ by
      simp [show A ⊆ G.badEdges f from (Finite.mem_toFinset _).mp hA]
  simp_rw [hexp, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [← Finset.sum_mul]; congr 1
  have hAE : A ⊆ E(G) := (Finite.mem_toFinset _).mp hA
  have _ : Finite V(G.restrict A) := by rw [vertexSet_restrict]; infer_instance
  let _ : Fintype (G.restrict A).toSimpleGraph.ConnectedComponent :=
    Fintype.ofFinite (G.restrict A).toSimpleGraph.ConnectedComponent
  have hsum_card : (∑ f : V(G) → Fin q, if A ⊆ G.badEdges f then (1 : ℝ) else 0) =
      (Fintype.card {f : V(G) → Fin q // A ⊆ G.badEdges f} : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_subtype]
  rw [hsum_card, ← Fintype.card_congr (subsetBadEdgesEquiv hAE q), Fintype.card_fun,
    Fintype.card_fin, (G.restrict A).componentCount_eq_natCard_toSimpleGraph,
    Nat.card_eq_fintype_card, Nat.cast_pow]

private lemma map_finsum_mem_of_finite' {γ R S F : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S] (g : F) {s : Set γ} (hs : s.Finite) (f : γ → R) :
    g (∑ᶠ x ∈ s, f x) = ∑ᶠ x ∈ s, g (f x) :=
  (AddMonoidHom.ofClass g).map_finsum_mem f hs

/-- **Potts--Whitney Evaluation Formula**: for every finite multigraph `G`, nonzero coupling
`K ≠ 0`, and state count `q : ℕ`,
$Z_{\mathrm{Potts}}(G; K, q) = q^{c(G)} (e^K - 1)^{r(M(G))} e^{-K |E(G)|}
R_G\bigl(q / (e^K - 1),\, e^K - 1\bigr)$. -/
theorem pottsPartition_eq_whitneyPoly_eval [Finite V(G)] [Finite E(G)] {K : ℝ} (hK : K ≠ 0)
    (q : ℕ) :
    (PaperLib.Combinatorics.pottsPartition G) K q =
      (q : ℝ) ^ G.componentCount * (Real.exp K - 1) ^ G.cycleMatroid.rank *
        Real.exp (-K * (E(G).ncard : ℝ)) *
        MvPolynomial.aeval ![(q : ℝ) / (Real.exp K - 1), Real.exp K - 1] G.whitneyPoly := by
  let v : ℝ := Real.exp K - 1
  have hv : v ≠ 0 := sub_ne_zero.mpr (by simp [hK])
  have hE : (𝒫 E(G)).Finite := (Set.toFinite E(G)).powerset
  rw [G.pottsPartition_eq_finsum_powerset K q, whitneyPoly_def,
    Matroid.whitneyPoly_eq_finsum_powerset, G.cycleMatroid_ground]
  change Real.exp (-K * (E(G).ncard : ℝ)) *
      (∑ᶠ A ∈ 𝒫 E(G), (q : ℝ) ^ (G.restrict A).componentCount * v ^ A.ncard) =
    (q : ℝ) ^ G.componentCount * v ^ G.cycleMatroid.rank * Real.exp (-K * (E(G).ncard : ℝ)) *
      MvPolynomial.aeval ![(q : ℝ) / v, v]
        (∑ᶠ A ∈ 𝒫 E(G), MvPolynomial.X 0 ^ G.cycleMatroid.corank A *
          MvPolynomial.X 1 ^ G.cycleMatroid.nullity A)
  have hreorder (S : ℝ) :
      (q : ℝ) ^ G.componentCount * v ^ G.cycleMatroid.rank *
          Real.exp (-K * (E(G).ncard : ℝ)) * S =
        Real.exp (-K * (E(G).ncard : ℝ)) *
          (((q : ℝ) ^ G.componentCount * v ^ G.cycleMatroid.rank) * S) := by ring
  rw [map_finsum_mem_of_finite' (MvPolynomial.aeval ![(q : ℝ) / v, v]) hE, hreorder]
  congr 1
  rw [mul_finsum_mem]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  have hAE : A ⊆ E(G) := hA
  have _ : Finite V(G.restrict A) := by rw [vertexSet_restrict]; infer_instance
  have hcomp : (G.restrict A).componentCount =
      G.componentCount + G.cycleMatroid.corank A := by
    have h1 := G.cycleMatroid_rank_add_componentCount
    have h2 := (G.restrict A).cycleMatroid_rank_eq
    rw [vertexSet_restrict, G.cycleMatroid_restrict_eq_restrict_inter A] at h2
    have hrk : (G.cycleMatroid ↾ (E(G) ∩ A)).rank = G.cycleMatroid.rk A := by
      rw [← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Subset.rfl,
        inter_comm, ← G.cycleMatroid_ground, Matroid.rk_inter_ground]
    rw [hrk] at h2
    have h3 : (G.restrict A).componentCount ≤ V(G).ncard := by
      simpa [vertexSet_restrict] using (G.restrict A).componentCount_le_ncard_vertexSet
    have h4 := G.cycleMatroid.rk_add_corank A
    omega
  have hnull : G.cycleMatroid.rk A + G.cycleMatroid.nullity A = A.ncard := by
    have h := G.cycleMatroid.rk_add_nullity (X := A)
      (by simpa [G.cycleMatroid_ground, inter_eq_self_of_subset_left hAE] using
        (Set.toFinite E(G)).subset hAE)
    rwa [G.cycleMatroid_ground, inter_eq_self_of_subset_left hAE] at h
  have hrk_corank : G.cycleMatroid.rank = G.cycleMatroid.rk A + G.cycleMatroid.corank A :=
    (G.cycleMatroid.rk_add_corank A).symm
  have hcancel :
      v ^ G.cycleMatroid.corank A * ((q : ℝ) / v) ^ G.cycleMatroid.corank A =
        (q : ℝ) ^ G.cycleMatroid.corank A := by
    rw [← mul_pow, mul_div_cancel₀ (q : ℝ) hv]
  simp only [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hcomp, ← hnull, hrk_corank, pow_add, pow_add, pow_add, ← hcancel]
  ring

/-- The Ising edge spin product $\sigma_x \sigma_y \in \{+1, -1, 0\}$ of `σ : V(G) → ℤˣ` at `e`,
equal to `1` on `G.badEdges σ`, `-1` on `G.goodEdges σ`, and `0` outside `E(G)`. -/
noncomputable def edgeSpinProd (G : Graph α β) (σ : V(G) → ℤˣ) (e : β) : ℤ :=
  Set.indicator (G.badEdges σ) (1 : β → ℤ) e - Set.indicator (G.goodEdges σ) (1 : β → ℤ) e

/-- Unfolded definition of `Graph.edgeSpinProd`. -/
theorem edgeSpinProd_def (G : Graph α β) (σ : V(G) → ℤˣ) (e : β) :
    G.edgeSpinProd σ e =
      Set.indicator (G.badEdges σ) (1 : β → ℤ) e -
        Set.indicator (G.goodEdges σ) (1 : β → ℤ) e := by rfl

/-- On a monochromatic edge `e ∈ G.badEdges σ`, `G.edgeSpinProd σ e = 1`. -/
@[simp, grind =]
theorem edgeSpinProd_of_mem_badEdges {σ : V(G) → ℤˣ} (he : e ∈ G.badEdges σ) :
    G.edgeSpinProd σ e = 1 := by
  have hng : e ∉ G.goodEdges σ := disjoint_left.mp (G.disjoint_badEdges_goodEdges σ) he
  simp [edgeSpinProd_def, Set.indicator_of_mem he, Set.indicator_of_notMem hng]

/-- On a dichromatic edge `e ∈ G.goodEdges σ`, `G.edgeSpinProd σ e = -1`. -/
@[simp, grind =]
theorem edgeSpinProd_of_mem_goodEdges {σ : V(G) → ℤˣ} (he : e ∈ G.goodEdges σ) :
    G.edgeSpinProd σ e = -1 := by
  have hnb : e ∉ G.badEdges σ := disjoint_right.mp (G.disjoint_badEdges_goodEdges σ) he
  simp [edgeSpinProd_def, Set.indicator_of_notMem hnb, Set.indicator_of_mem he]

/-- Outside `E(G)`, `G.edgeSpinProd σ e = 0`. -/
@[simp, grind =]
theorem edgeSpinProd_of_notMem_edgeSet {σ : V(G) → ℤˣ} (he : e ∉ E(G)) :
    G.edgeSpinProd σ e = 0 := by
  have hnb : e ∉ G.badEdges σ := fun h ↦ he h.1
  have hng : e ∉ G.goodEdges σ := fun h ↦ he h.1
  simp [edgeSpinProd_def, Set.indicator_of_notMem hnb, Set.indicator_of_notMem hng]

/-- Along any link `G.IsLink e x y`, `G.edgeSpinProd σ e` equals the product of the endpoint spins
`σ ⟨x, h.left_mem⟩ * σ ⟨y, h.right_mem⟩` in `ℤˣ` coerced to `ℤ`. -/
theorem edgeSpinProd_of_isLink {x y : α} {σ : V(G) → ℤˣ} (h : G.IsLink e x y) :
    G.edgeSpinProd σ e = ((σ ⟨x, h.left_mem⟩ * σ ⟨y, h.right_mem⟩ : ℤˣ) : ℤ) := by
  by_cases heq : σ ⟨x, h.left_mem⟩ = σ ⟨y, h.right_mem⟩
  · rw [edgeSpinProd_of_mem_badEdges (h.mem_badEdges_iff.mpr heq), ← heq]
    rcases Int.units_eq_one_or (σ ⟨x, h.left_mem⟩) with h1 | h1 <;> simp [h1]
  · rw [edgeSpinProd_of_mem_goodEdges (h.mem_goodEdges_iff.mpr heq)]
    rcases Int.units_eq_one_or (σ ⟨x, h.left_mem⟩) with h1 | h1 <;>
      rcases Int.units_eq_one_or (σ ⟨y, h.right_mem⟩) with h2 | h2
    · exact (heq (h1.trans h2.symm)).elim
    · simp [h1, h2]
    · simp [h1, h2]
    · exact (heq (h1.trans h2.symm)).elim

/-- The zero-field Ising partition function $Z_{\mathrm{Ising}}(G; K)$ on `V(G) → ℤˣ` at coupling
`K : ℝ`, summing $\exp(K \sum_{e \in E(G)} \sigma_x \sigma_y)$ over all `σ : V(G) → ℤˣ`. -/
noncomputable def isingPartition (G : Graph α β) (K : ℝ) : ℝ :=
  ∑ᶠ σ : V(G) → ℤˣ, Real.exp (K * ∑ᶠ e ∈ E(G), (G.edgeSpinProd σ e : ℝ))

/-- Unfolded definition of `Graph.isingPartition`. -/
theorem isingPartition_def (G : Graph α β) (K : ℝ) :
    G.isingPartition K =
      ∑ᶠ σ : V(G) → ℤˣ, Real.exp (K * ∑ᶠ e ∈ E(G), (G.edgeSpinProd σ e : ℝ)) := by rfl

private lemma finsum_edgeSpinProd_eq [Finite E(G)] (σ : V(G) → ℤˣ) :
    (∑ᶠ d ∈ E(G), (G.edgeSpinProd σ d : ℝ)) =
      ((G.badEdges σ).ncard : ℝ) - ((G.goodEdges σ).ncard : ℝ) := by
  have hE : E(G).Finite := Set.toFinite E(G)
  have hB : (G.badEdges σ).Finite := hE.subset (G.badEdges_subset_edgeSet σ)
  have hG : (G.goodEdges σ).Finite := hE.subset (G.goodEdges_subset_edgeSet σ)
  rw [← G.badEdges_union_goodEdges σ, finsum_mem_union (G.disjoint_badEdges_goodEdges σ) hB hG]
  have h1 :
      (∑ᶠ d ∈ G.badEdges σ, (G.edgeSpinProd σ d : ℝ)) = ((G.badEdges σ).ncard : ℝ) := by
    rw [finsum_mem_congr rfl (g := fun _ ↦ (1 : ℝ))
        (fun d hd ↦ by simp [edgeSpinProd_of_mem_badEdges hd]),
      finsum_mem_eq_finite_toFinset_sum _ hB, Finset.sum_const, nsmul_eq_mul, mul_one,
      ncard_eq_toFinset_card _ hB]
  have h2 :
      (∑ᶠ d ∈ G.goodEdges σ, (G.edgeSpinProd σ d : ℝ)) = -((G.goodEdges σ).ncard : ℝ) := by
    rw [finsum_mem_congr rfl (g := fun _ ↦ (-1 : ℝ))
        (fun d hd ↦ by simp [edgeSpinProd_of_mem_goodEdges hd]),
      finsum_mem_eq_finite_toFinset_sum _ hG, Finset.sum_const, nsmul_eq_mul, mul_neg_one,
      ncard_eq_toFinset_card _ hG]
  rw [h1, h2, sub_eq_add_neg]

/-- Monochromatic-minus-dichromatic expansion of `Graph.isingPartition` on a finite-edge graph. -/
theorem isingPartition_eq_finsum_bad_sub_good [Finite E(G)] (K : ℝ) :
    G.isingPartition K = ∑ᶠ σ : V(G) → ℤˣ,
      Real.exp (K * ((G.badEdges σ).ncard : ℝ) - K * ((G.goodEdges σ).ncard : ℝ)) := by
  rw [isingPartition_def]; exact finsum_congr fun σ ↦ by rw [finsum_edgeSpinProd_eq σ, mul_sub]

/-- Dichromatic-count factorization of `Graph.isingPartition` on a finite multigraph. -/
theorem isingPartition_eq_exp_mul_finsum_good [Finite V(G)] [Finite E(G)] (K : ℝ) :
    G.isingPartition K = Real.exp (K * (E(G).ncard : ℝ)) *
      ∑ᶠ σ : V(G) → ℤˣ, Real.exp (-2 * K * ((G.goodEdges σ).ncard : ℝ)) := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  rw [G.isingPartition_eq_finsum_bad_sub_good K, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcard :
      ((G.badEdges σ).ncard : ℝ) = (E(G).ncard : ℝ) - ((G.goodEdges σ).ncard : ℝ) := by
    have h' :
        ((G.badEdges σ).ncard : ℝ) + ((G.goodEdges σ).ncard : ℝ) = (E(G).ncard : ℝ) := by
      exact_mod_cast G.ncard_badEdges_add_ncard_goodEdges σ
    linarith
  rw [← Real.exp_add, hcard]; congr 1; ring

private def unitsIntEquivFinTwo : ℤˣ ≃ Fin 2 where
  toFun u := if u = 1 then 0 else 1
  invFun i := if i = 0 then 1 else -1
  left_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv i := by fin_cases i <;> decide

/-- **Ising--Potts Bridge**: for every finite multigraph `G` and coupling `K : ℝ`,
$Z_{\mathrm{Ising}}(G; K) = e^{K |E(G)|} Z_{\mathrm{Potts}}(G; 2K, 2)$. -/
theorem isingPartition_eq_exp_mul_pottsPartition [Finite V(G)] [Finite E(G)] (K : ℝ) :
    G.isingPartition K = Real.exp (K * (E(G).ncard : ℝ)) * (PaperLib.Combinatorics.pottsPartition G)
      (2 * K) 2 := by
  rw [G.isingPartition_eq_exp_mul_finsum_good K, PaperLib.Combinatorics.pottsPartition_def]
  congr 1
  let φ : (V(G) → ℤˣ) ≃ (V(G) → Fin 2) :=
    Equiv.arrowCongr (Equiv.refl V(G)) unitsIntEquivFinTwo
  rw [← finsum_comp_equiv φ]
  refine finsum_congr fun σ ↦ ?_
  have hgood : G.goodEdges (φ σ) = G.goodEdges σ :=
    goodEdges_comp_injective unitsIntEquivFinTwo.injective σ
  rw [hgood]; ring_nf

end PottsAndIsing

/-! ### 3. Concrete Witnesses on the Two-Edge Loopless Digon -/

section Witnesses

private lemma banana_univ_edgeSet_ncard :
    E(Graph.banana false true (Set.univ : Set Bool)).ncard = 2 := by
  rw [edgeSet_banana]
  have huniv : (Set.univ : Set Bool) = {false, true} := by ext b; cases b <;> simp
  rw [huniv, ncard_pair Bool.false_ne_true]

/-- Concrete benchmark on `Bool`: the 2-vertex, 2-edge loopless digon
`Graph.banana false true (Set.univ : Set Bool)` has Tutte polynomial $T_G(x, y) = x + y$. -/
theorem banana_univ_tuttePoly :
    (Graph.banana false true (Set.univ : Set Bool)).tuttePoly =
      MvPolynomial.X 0 + MvPolynomial.X 1 := by
  let G : Graph Bool Bool := Graph.banana false true Set.univ
  have hf_mem : false ∈ E(G) := by simp [G]
  have hf_nloop : ∀ x, ¬ G.IsLoopAt false x := fun x hx ↦ by simp [G] at hx
  have hdel_eq : G.deleteEdges {false} = Graph.banana false true {true} := by
    refine Graph.ext (by simp [G]) fun e u w ↦ ?_
    cases e <;> simp [G]
  have hf_nbridge : ¬ G.IsBridge false := by
    intro hb
    have hconn : (G.deleteEdges {false}).Connected := by
      rw [hdel_eq, ← componentCount_eq_one_iff]
      exact componentCount_banana (singleton_nonempty true)
    have hnr : ¬ (G.deleteEdges {false}).Reachable false true := by
      obtain ⟨S, hS⟩ := isEdgeCut_iff.mp hb
      have hmem : false ∈ G.edgeCut S := hS ▸ mem_singleton false
      have hlink : G.IsLink false false true := by simp [G]
      rw [hlink.mem_edgeCut_iff] at hmem
      intro hr; rcases hmem with ⟨hxS, hyS⟩ | ⟨hyS, hxS⟩
      · exact G.not_reachable_deleteEdges_edgeCut hxS hyS (hS ▸ hr)
      · exact G.not_reachable_deleteEdges_edgeCut hyS hxS (hS ▸ hr.symm)
    exact hnr (hconn.reachable (by simp [G]) (by simp [G]))
  rw [G.tuttePoly_of_not_isLoopAt_of_not_isBridge hf_mem hf_nloop hf_nbridge]
  have h1 : (G.deleteEdges {false}).tuttePoly = MvPolynomial.X 0 := by
    rw [hdel_eq, tuttePoly_of_isBridge (isForest_iff_forall_isBridge.mp
        (isTree_banana_singleton Bool.false_ne_true true).isForest (by simp : true ∈ E(_))),
      tuttePoly_of_edgeSet_eq_empty (by ext b; cases b <;> simp), mul_one]
  have h2 : (G.contractEdges {false}).tuttePoly = MvPolynomial.X 1 := by
    have hlink : G.IsLink false false true := by simp [G]
    have hproj : G.contractProj {false} false = G.contractProj {false} true :=
      (G.contractProj_eq_iff_reachable_restrict (by simp [G])).mpr
        (IsLink.reachable (e := false) ⟨mem_singleton false, hlink⟩)
    have hloop : (G.contractEdges {false}).IsLoopAt true (G.contractProj {false} false) :=
      isLink_self_iff.mp ((G.contractEdges_isLink {false} true _ _).mpr
        ⟨false, true, hlink, Bool.false_ne_true.symm, rfl, hproj.symm⟩)
    rw [tuttePoly_of_isLoopAt hloop,
      tuttePoly_of_edgeSet_eq_empty (by ext b; cases b <;> simp [G]), mul_one]
  rw [h1, h2]

/-- Concrete benchmark on `Bool`: the 2-vertex, 2-edge loopless digon
`Graph.banana false true (Set.univ : Set Bool)` has Whitney polynomial $u + v + 2$. -/
theorem banana_univ_whitneyPoly :
    (Graph.banana false true (Set.univ : Set Bool)).whitneyPoly =
      MvPolynomial.X 0 + MvPolynomial.X 1 + 2 := by
  rw [whitneyPoly_eq_aeval_tuttePoly, banana_univ_tuttePoly]
  simp only [map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; ring

/-- Concrete benchmark on `Bool`: the `q`-state Potts partition function of the 2-edge digon
`Graph.banana false true (Set.univ : Set Bool)` equals $q + q(q - 1) e^{-2K}$. -/
theorem banana_univ_pottsPartition (K : ℝ) (q : ℕ) :
    (PaperLib.Combinatorics.pottsPartition (Graph.banana false true (Set.univ : Set Bool))) K q =
      (q : ℝ) + (q : ℝ) * ((q : ℝ) - 1) * Real.exp (-2 * K) := by
  let G : Graph Bool Bool := Graph.banana false true Set.univ
  have hv_card : V(G).ncard = 2 := by
    rw [show V(G) = {false, true} by simp [G], ncard_pair Bool.false_ne_true]
  by_cases hK : K = 0
  · classical
    subst hK; let _ : Fintype V(G) := Fintype.ofFinite V(G)
    have hfcard : Fintype.card V(G) = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hv_card]
    change
      (PaperLib.Combinatorics.pottsPartition
      G) 0 q = _; rw [(PaperLib.Combinatorics.pottsPartition_def G), finsum_eq_sum_of_fintype]
    simp only [neg_zero, zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, hfcard, nsmul_eq_mul, mul_one, mul_zero, Nat.cast_pow]
    ring
  · have hcomp : G.componentCount = 1 := componentCount_banana univ_nonempty
    have hrk : G.cycleMatroid.rank = 1 := by
      have := G.cycleMatroid_rank_add_componentCount; omega
    have hv_ne : Real.exp K - 1 ≠ 0 := sub_ne_zero.mpr (by simp [hK])
    rw [G.pottsPartition_eq_whitneyPoly_eval hK q, banana_univ_whitneyPoly, hcomp, hrk,
      banana_univ_edgeSet_ncard]
    simp only [pow_one, map_add, map_ofNat, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_ofNat]
    have hexp2 : Real.exp (-2 * K) * (Real.exp K) ^ 2 = 1 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      rw [show -2 * K + (2 : ℕ) * K = 0 by push_cast; ring, Real.exp_zero]
    rw [show Real.exp (-K * 2) = Real.exp (-2 * K) by ring_nf]
    linear_combination (q : ℝ) * Real.exp (-2 * K) * mul_div_cancel₀ (q : ℝ) hv_ne +
      (q : ℝ) * hexp2

/-- Concrete benchmark on `Bool`: the Ising partition function of the 2-edge loopless digon
`Graph.banana false true (Set.univ : Set Bool)` equals $2 e^{2K} + 2 e^{-2K}$. -/
theorem banana_univ_isingPartition (K : ℝ) :
    (Graph.banana false true (Set.univ : Set Bool)).isingPartition K =
      2 * Real.exp (2 * K) + 2 * Real.exp (-2 * K) := by
  rw [(Graph.banana false true (Set.univ : Set Bool)).isingPartition_eq_exp_mul_pottsPartition K,
    banana_univ_pottsPartition (2 * K) 2, banana_univ_edgeSet_ncard,
    show Real.exp (K * ((2 : ℕ) : ℝ)) = Real.exp (2 * K) by push_cast; ring_nf, Nat.cast_ofNat]
  have h2 : Real.exp (2 * K) * Real.exp (-2 * (2 * K)) = Real.exp (-2 * K) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination 2 * h2

end Witnesses
end Graph
