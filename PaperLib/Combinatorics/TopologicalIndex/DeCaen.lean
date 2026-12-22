/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# De Caen's Upper Bound for the First Zagreb Index

Proof under standard Lean axioms of de Caen's upper bound on the first Zagreb index $M_1(G)$
(D. de Caen, *An upper bound on the sum of squares of degrees in a graph*, Discrete Mathematics
**185** (1998), 245–248) and its complete equality classification on finite simple graphs
`G : SimpleGraph V` (`[Fintype V] [DecidableRel G.Adj]`):

1. **De Caen slack and structural identities**: `SimpleGraph.deCaenSlack`, defined by
   $2m^2 + m(n - 1)(n - 2) - (n - 1) M_1(G)$, with `deCaenSlack_def`, isomorphism invariance
   `Iso.deCaenSlack_eq`, exact vanishing on `⊥`, `⊤`, and `SimpleGraph.starGraph`, and complement
   invariance `deCaenSlack_compl`.
2. **Exact vertex-deletion recursions**: `sum_firstZagrebIndex_induce_compl_singleton`
   ($\sum_v M_1(G - v) = (n - 3) M_1(G) + 2m$) and `sum_deCaenSlack_induce_compl_singleton`
   ($\sum_v \Delta_{\mathrm{dC}}(G - v) = (n - 4) \Delta_{\mathrm{dC}}(G)$).
3. **De Caen's inequality and equality classification**: unconditional nonnegativity
   `deCaenSlack_nonneg`, the denominator-free bound `mul_firstZagrebIndex_le_deCaen`, the guarded
   upper bound `firstZagrebIndex_le_deCaen` ($M_1(G) \le \frac{2m^2}{n - 1} + mn - 2m$ for
   $2 \le n$), full equality characterizations `deCaenSlack_eq_zero_iff` and
   `firstZagrebIndex_eq_deCaen_iff` (equality holds iff $G$ is $\bot$, $\top$, a star, or a star
   complement), and the connected classification `Connected.firstZagrebIndex_eq_deCaen_iff` (stars
   and complete graphs only).
4. **Concrete `[Nontrivial]` and sharpness witnesses on `Fin 4`**: exact equality on `starGraph 0`
   and `⊤`, strict inequality on `pathGraph 4` ($10 < 12$), and a disconnected equality witness
   `(starGraph (0 : Fin 4))ᶜ` showing sharpness of the connectedness hypothesis.

## Main declarations

- `SimpleGraph.deCaenSlack`, `SimpleGraph.deCaenSlack_def`, `SimpleGraph.Iso.deCaenSlack_eq`,
  `SimpleGraph.deCaenSlack_bot`, `SimpleGraph.deCaenSlack_top`,
  `SimpleGraph.deCaenSlack_starGraph`, `SimpleGraph.deCaenSlack_compl`.
- `SimpleGraph.sum_firstZagrebIndex_induce_compl_singleton`,
  `SimpleGraph.sum_deCaenSlack_induce_compl_singleton`.
- `SimpleGraph.deCaenSlack_nonneg`, `SimpleGraph.mul_firstZagrebIndex_le_deCaen`,
  `SimpleGraph.firstZagrebIndex_le_deCaen`, `SimpleGraph.deCaenSlack_eq_zero_iff`,
  `SimpleGraph.firstZagrebIndex_eq_deCaen_iff`,
  `SimpleGraph.Connected.firstZagrebIndex_eq_deCaen_iff`.
- `SimpleGraph.firstZagrebIndex_starGraph_fin_four`, `SimpleGraph.firstZagrebIndex_top_fin_four`,
  `SimpleGraph.firstZagrebIndex_pathGraph_four`,
  `SimpleGraph.firstZagrebIndex_pathGraph_four_lt_deCaen`,
  `SimpleGraph.firstZagrebIndex_compl_starGraph_fin_four`.

## References

* Slobodan Filipovski, *A partial proof of the Brouwer's conjecture*, arXiv:2412.12952 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. De Caen Slack and Structural Identities -/

section DeCaenSlack

private lemma card_edgeFinset_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.edgeFinset + #Gᶜ.edgeFinset = (Fintype.card V).choose 2 := by
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e; induction e using Sym2.ind with | _ u v =>
    by_cases hadj : G.Adj u v <;> [simp [compl_adj, hadj, hadj.ne]; simp [compl_adj, hadj]]
  rw [← Finset.card_union_of_disjoint (disjoint_edgeFinset.mpr disjoint_compl_right), hunion,
    card_edgeFinset_top_eq_card_choose_two]

private lemma card_edgeFinset_compl_cast {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (#Gᶜ.edgeFinset : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 - (#G.edgeFinset : ℝ) := by
  have hsum : (#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ) = ((Fintype.card V).choose 2 : ℝ) :=
    mod_cast G.card_edgeFinset_compl
  rw [Nat.cast_choose_two] at hsum; linarith

private lemma firstZagrebIndex_compl {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Gᶜ.firstZagrebIndex = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 -
      4 * ((Fintype.card V : ℝ) - 1) * (#G.edgeFinset : ℝ) + G.firstZagrebIndex := by
  rw [firstZagrebIndex_eq_sum_degree_sq, firstZagrebIndex_eq_sum_degree_sq]
  have hdeg : ∀ u : V, (Gᶜ.degree u : ℝ) = (Fintype.card V : ℝ) - 1 - (G.degree u : ℝ) := fun u ↦ by
    rw [G.degree_compl, Nat.cast_sub (Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)),
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hsum : (∑ u : V, (G.degree u : ℝ)) = 2 * (#G.edgeFinset : ℝ) :=
    mod_cast G.sum_degrees_eq_twice_card_edges
  calc ∑ u : V, (Gᶜ.degree u : ℝ) ^ 2
      = ∑ u : V, (((Fintype.card V : ℝ) - 1) ^ 2 -
          2 * ((Fintype.card V : ℝ) - 1) * (G.degree u : ℝ) + (G.degree u : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun u _ ↦ by rw [hdeg u]; ring
    _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 -
          4 * ((Fintype.card V : ℝ) - 1) * (#G.edgeFinset : ℝ) + ∑ u : V, (G.degree u : ℝ) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]; ring

private lemma card_edgeFinset_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    #(starGraph r).edgeFinset = Fintype.card V - 1 := by
  have hsum := (starGraph r).sum_degrees_eq_twice_card_edges
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), degree_starGraph_center,
    Finset.sum_congr rfl (fun v hv ↦ degree_starGraph_of_ne_center (Finset.ne_of_mem_erase hv)),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
    smul_eq_mul, mul_one] at hsum; omega

private lemma firstZagrebIndex_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    (starGraph r).firstZagrebIndex = ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) := by
  rw [firstZagrebIndex_eq_sum_degree_sq,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), degree_starGraph_center,
    Finset.sum_congr rfl (fun v hv ↦ by
      rw [degree_starGraph_of_ne_center (Finset.ne_of_mem_erase hv)]),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨r⟩), Nat.cast_one]; norm_num; ring

/-- The **de Caen slack** of a finite simple graph `G` with $n = |V|$ and $m = |E(G)|$:
$2m^2 + m(n - 1)(n - 2) - (n - 1) M_1(G)$. -/
def deCaenSlack {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  2 * (#G.edgeFinset : ℝ) ^ 2 +
    (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) -
    ((Fintype.card V : ℝ) - 1) * G.firstZagrebIndex

/-- Definitional expansion of `SimpleGraph.deCaenSlack`. -/
theorem deCaenSlack_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.deCaenSlack = 2 * (#G.edgeFinset : ℝ) ^ 2 +
      (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) -
      ((Fintype.card V : ℝ) - 1) * G.firstZagrebIndex := rfl

private lemma deCaenSlack_eq_of_eq {V : Type*} [Fintype V] {H₁ H₂ : SimpleGraph V}
    [d₁ : DecidableRel H₁.Adj] [d₂ : DecidableRel H₂.Adj] (h : H₁ = H₂) :
    @deCaenSlack V _ H₁ d₁ = @deCaenSlack V _ H₂ d₂ := by
  subst h; obtain rfl : d₁ = d₂ := Subsingleton.elim _ _; rfl

/-- Graph isomorphisms preserve `SimpleGraph.deCaenSlack`. -/
theorem Iso.deCaenSlack_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.deCaenSlack = H.deCaenSlack := by
  rw [deCaenSlack_def, deCaenSlack_def, e.card_edgeFinset_eq, Fintype.card_congr e.toEquiv,
    e.firstZagrebIndex_eq]

/-- The edgeless graph `⊥` has zero de Caen slack. -/
@[simp, grind =]
theorem deCaenSlack_bot {V : Type*} [Fintype V] : (⊥ : SimpleGraph V).deCaenSlack = 0 := by
  rw [deCaenSlack_def, firstZagrebIndex_bot]; simp [edgeFinset]

/-- The complete graph `⊤` has zero de Caen slack. -/
@[simp, grind =]
theorem deCaenSlack_top {V : Type*} [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).deCaenSlack = 0 := by
  rw [deCaenSlack_def, card_edgeFinset_top_eq_card_choose_two, firstZagrebIndex_top]
  cases isEmpty_or_nonempty V <;>
    [simp; (rw [Nat.cast_choose_two, Nat.cast_sub Fintype.card_pos, Nat.cast_one]; ring)]

/-- Every star graph `starGraph r` has zero de Caen slack. -/
@[simp, grind =]
theorem deCaenSlack_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    (starGraph r).deCaenSlack = 0 := by
  rw [deCaenSlack_def, card_edgeFinset_starGraph, firstZagrebIndex_starGraph,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨r⟩), Nat.cast_one]; ring

/-- Complement invariance of the de Caen slack: `Gᶜ.deCaenSlack = G.deCaenSlack`. -/
theorem deCaenSlack_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Gᶜ.deCaenSlack = G.deCaenSlack := by
  cases isEmpty_or_nonempty V
  · exact (deCaenSlack_eq_of_eq (Subsingleton.elim Gᶜ ⊥)).trans
      (deCaenSlack_eq_of_eq (Subsingleton.elim ⊥ G))
  · rw [deCaenSlack_def, deCaenSlack_def, card_edgeFinset_compl_cast, firstZagrebIndex_compl]; ring

end DeCaenSlack

/-! ### 2. Exact Vertex-Deletion Recursions -/

section VertexDeletion

private lemma degree_induce_compl_singleton_cast {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (u : ↑({v}ᶜ : Set V)) :
    ((G.induce ({v}ᶜ : Set V)).degree u : ℝ) =
      (G.degree u.val : ℝ) - if G.Adj v u.val then 1 else 0 := by
  rw [G.degree_induce_compl_singleton u]
  by_cases hadj : G.Adj v u.val
  · simp only [hadj, hadj.symm, ↓reduceIte]
    rw [Nat.cast_sub hadj.symm.degree_pos_left, Nat.cast_one]
  · have hadj' : ¬ G.Adj u.val v := fun h ↦ hadj h.symm
    simp [hadj, hadj']

private lemma sum_compl_singleton_coe {V : Type*} [Fintype V] [DecidableEq V] (v : V) (f : V → ℝ) :
    ∑ u : ↑({v}ᶜ : Set V), f u.val = (∑ w : V, f w) - f v := by
  have hsub : ∑ w ∈ ({v} : Finset V)ᶜ, f w = ∑ u : ↑({v}ᶜ : Set V), f u.val :=
    Finset.sum_subtype ({v} : Finset V)ᶜ (fun _ ↦ by simp) f
  linarith [Fintype.sum_eq_add_sum_compl v f]

private lemma sum_adj_indicator {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : (∑ w : V, if G.Adj v w then (1 : ℝ) else 0) = (G.degree v : ℝ) := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1; rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]

private lemma card_compl_singleton_nat {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card ↑({v}ᶜ : Set V) = Fintype.card V - 1 :=
  (Fintype.card_subtype_compl (fun x : V ↦ x = v)).trans
    (congrArg (Fintype.card V - ·) (Fintype.card_unique : Fintype.card {x : V // x = v} = 1))

private lemma card_compl_singleton_cast {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    (Fintype.card ↑({v}ᶜ : Set V) : ℝ) = (Fintype.card V : ℝ) - 1 := by
  rw [card_compl_singleton_nat, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨v⟩), Nat.cast_one]

private lemma card_edgeFinset_induce_compl_singleton_cast {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (#(G.induce ({v}ᶜ : Set V)).edgeFinset : ℝ) = (#G.edgeFinset : ℝ) - (G.degree v : ℝ) := by
  rw [G.card_edgeFinset_induce_compl_singleton v, G.card_edgeFinset_deleteIncidenceSet v,
    Nat.cast_sub (G.degree_le_card_edgeFinset v)]

/-- Exact vertex-deletion identity for the first Zagreb index:
$\sum_{v \in V} M_1(G - v) = (|V| - 3) M_1(G) + 2 |E(G)|$. -/
theorem sum_firstZagrebIndex_induce_compl_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, (G.induce ({v}ᶜ : Set V)).firstZagrebIndex =
      ((Fintype.card V : ℝ) - 3) * G.firstZagrebIndex + 2 * (#G.edgeFinset : ℝ) := by
  let a : V → V → ℝ := fun v w ↦ if G.Adj v w then 1 else 0
  have ha_sq : ∀ v w : V, a v w ^ 2 = a v w := fun v w ↦ by by_cases h : G.Adj v w <;> simp [a, h]
  have ha_sum : ∀ v : V, ∑ w : V, a v w = (G.degree v : ℝ) := fun v ↦ G.sum_adj_indicator v
  have ha_symm : ∀ v w : V, a v w = a w v := fun v w ↦ by simp [a, G.adj_comm]
  have hsingle : ∀ v : V, (G.induce ({v}ᶜ : Set V)).firstZagrebIndex =
      G.firstZagrebIndex - 2 * ∑ w : V, (G.degree w : ℝ) * a v w +
        (G.degree v : ℝ) - (G.degree v : ℝ) ^ 2 := fun v ↦ by
    rw [firstZagrebIndex_eq_sum_degree_sq,
      Finset.sum_congr rfl (fun u _ ↦ by rw [degree_induce_compl_singleton_cast]),
      sum_compl_singleton_coe v (fun w ↦ ((G.degree w : ℝ) - a v w) ^ 2),
      Finset.sum_congr rfl (fun w _ ↦ by rw [sub_sq, mul_assoc, ha_sq]),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ha_sum v,
      ← G.firstZagrebIndex_eq_sum_degree_sq, (by simp [a] : a v v = 0), sub_zero]
  rw [Finset.sum_congr rfl fun v _ ↦ hsingle v]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap : ∑ v : V, ∑ w : V, (G.degree w : ℝ) * a v w = G.firstZagrebIndex := by
    rw [Finset.sum_comm, G.firstZagrebIndex_eq_sum_degree_sq]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_congr rfl (fun v _ ↦ ha_symm v w), ha_sum w, sq]
  have hdeg_sum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hswap, hdeg_sum,
    ← G.firstZagrebIndex_eq_sum_degree_sq]; ring

/-- Exact vertex-deletion identity for the de Caen slack:
$\sum_{v \in V} \Delta_{\mathrm{dC}}(G - v) = (|V| - 4)\,\Delta_{\mathrm{dC}}(G)$. -/
theorem sum_deCaenSlack_induce_compl_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, (G.induce ({v}ᶜ : Set V)).deCaenSlack =
      ((Fintype.card V : ℝ) - 4) * G.deCaenSlack := by
  let c1 : ℝ := 2 * (#G.edgeFinset : ℝ) ^ 2 +
    (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 2) * ((Fintype.card V : ℝ) - 3)
  let c2 : ℝ := 4 * (#G.edgeFinset : ℝ) + ((Fintype.card V : ℝ) - 2) * ((Fintype.card V : ℝ) - 3)
  let c3 : ℝ := (Fintype.card V : ℝ) - 2
  have hsingle : ∀ v : V, (G.induce ({v}ᶜ : Set V)).deCaenSlack = c1 - c2 * (G.degree v : ℝ) +
      2 * (G.degree v : ℝ) ^ 2 - c3 * (G.induce ({v}ᶜ : Set V)).firstZagrebIndex := fun v ↦ by
    rw [deCaenSlack_def, card_edgeFinset_induce_compl_singleton_cast, card_compl_singleton_cast]
    dsimp only [c1, c2, c3]; ring
  rw [Finset.sum_congr rfl fun v _ ↦ hsingle v]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hdeg_sum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hdeg_sum, ← G.firstZagrebIndex_eq_sum_degree_sq,
    sum_firstZagrebIndex_induce_compl_singleton, deCaenSlack_def]
  dsimp only [c1, c2, c3]; ring

end VertexDeletion

/-! ### 3. De Caen's Inequality and Complete Equality Classification -/

section DeCaenBound

private lemma eq_bot_or_top_of_card_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 2) : G = ⊥ ∨ G = ⊤ := by
  classical
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have huniv : ∀ x : V, x = u ∨ x = v := fun x ↦ by
    by_contra hx; push Not at hx
    have hlt : ({u, v, x} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    have h3 : ({u, v, x} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hx.1.symm]), Finset.card_pair hx.2.symm]
    omega
  by_cases hadj : G.Adj u v
  · right; ext x y; rcases huniv x with hxu | hxv <;> rcases huniv y with hyu | hyv <;>
      [simp [hxu, hyu]; simp [hxu, hyv, huv, hadj]; simp [hxv, hyu, huv.symm, hadj.symm];
        simp [hxv, hyv]]
  · left; ext x y; rcases huniv x with hxu | hxv <;> rcases huniv y with hyu | hyv <;>
      [simp [hxu, hyu]; simp [hxu, hyv, hadj]; simp [hxv, hyu, hadj, G.adj_comm];
        simp [hxv, hyv]]

private lemma card_three_classification {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 3) :
    G = ⊥ ∨ G = ⊤ ∨ (∃ r : V, G = starGraph r) ∨ (∃ r : V, Gᶜ = starGraph r) := by
  classical
  have hcompl_eq : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      #H.edgeFinset = 1 → ∃ r : V, Hᶜ = starGraph r := by
    intro H _ hm; obtain ⟨e, he⟩ := Finset.card_eq_one.mp hm
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v :=
      (H.mem_edgeSet.mp (H.mem_edgeFinset.mp (he ▸ Finset.mem_singleton_self _))).ne
    have hrem : (Finset.univ \ {u, v} : Finset V).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_pair huv]
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hrem
    have hmem : r ∈ Finset.univ \ {u, v} := hr ▸ Finset.mem_singleton_self r
    obtain ⟨hru, hrv⟩ : r ≠ u ∧ r ≠ v := by simpa using hmem
    have huniv : ∀ x : V, x = u ∨ x = v ∨ x = r := fun x ↦ by
      by_cases hxu : x = u; · exact Or.inl hxu
      · by_cases hxv : x = v; · exact Or.inr (Or.inl hxv)
        · exact Or.inr (Or.inr (Finset.mem_singleton.mp (hr ▸ by simp [hxu, hxv])))
    refine ⟨r, ?_⟩; ext x y
    have hadj_iff : H.Adj x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
      rw [← H.mem_edgeSet, ← H.mem_edgeFinset, he, Finset.mem_singleton, Sym2.eq_iff]
    rw [compl_adj, starGraph_adj, hadj_iff]
    rcases huniv x with rfl | rfl | rfl <;> rcases huniv y with rfl | rfl | rfl <;>
      simp [huv, huv.symm, hru, hru.symm, hrv, hrv.symm]
  have hch : (Fintype.card V).choose 2 = 3 := by rw [hcard]; decide
  have hle : #G.edgeFinset ≤ 3 := hch ▸ G.card_edgeFinset_le_card_choose_two
  have hm0123 : #G.edgeFinset = 0 ∨ #G.edgeFinset = 1 ∨
      #G.edgeFinset = 2 ∨ #G.edgeFinset = 3 := by omega
  rcases hm0123 with hm | hm | hm | hm
  · exact Or.inl (G.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hm))
  · exact Or.inr (Or.inr (Or.inr (hcompl_eq G hm)))
  · have hcm : #Gᶜ.edgeFinset = 1 := by have hs := G.card_edgeFinset_compl; rw [hch] at hs; omega
    obtain ⟨r, hr⟩ := hcompl_eq Gᶜ hcm
    rw [compl_compl] at hr; exact Or.inr (Or.inr (Or.inl ⟨r, hr⟩))
  · exact Or.inr (Or.inl (edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le
      (edgeFinset_mono le_top) (by rw [hm, card_edgeFinset_top_eq_card_choose_two, hch]))))

private lemma deCaenSlack_card_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : Fintype.card V = 3) : G.deCaenSlack = 0 := by
  classical
  rcases card_three_classification G hcard with hbot | htop | ⟨r, hstar⟩ | ⟨r, hr⟩ <;>
    [exact (deCaenSlack_eq_of_eq hbot).trans deCaenSlack_bot;
      exact (deCaenSlack_eq_of_eq htop).trans deCaenSlack_top;
      exact (deCaenSlack_eq_of_eq hstar).trans (deCaenSlack_starGraph r);
      exact (deCaenSlack_compl G).symm.trans ((deCaenSlack_eq_of_eq hr).trans
        (deCaenSlack_starGraph r))]

private lemma deCaenSlack_card_four_le_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 4)
    (hm : #G.edgeFinset ≤ 3) :
    0 ≤ G.deCaenSlack ∧
      (G.deCaenSlack = 0 → G = ⊥ ∨ (∃ r : V, G = starGraph r) ∨ (∃ r : V, Gᶜ = starGraph r)) := by
  classical
  have hslack : G.deCaenSlack = 2 * (#G.edgeFinset : ℝ) ^ 2 + 6 * (#G.edgeFinset : ℝ) -
      3 * G.firstZagrebIndex := by rw [deCaenSlack_def, hcard]; norm_num; ring
  have hdeg_sum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) :=
    mod_cast G.sum_degrees_eq_twice_card_edges
  have hsum_sq_le : ∀ (s : Finset V) (k : ℕ), (∀ v ∈ s, G.degree v ≤ k) →
      ∑ v ∈ s, (G.degree v : ℝ) ^ 2 ≤ (k : ℝ) * ∑ v ∈ s, (G.degree v : ℝ) := fun s k hk ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v hv ↦ ?_
    have hvk : (G.degree v : ℝ) ≤ k := Nat.cast_le.mpr (hk v hv)
    nlinarith [(Nat.cast_nonneg (G.degree v) : (0 : ℝ) ≤ _)]
  rcases (by omega : #G.edgeFinset = 0 ∨ #G.edgeFinset = 1 ∨
      #G.edgeFinset = 2 ∨ #G.edgeFinset = 3) with hm0 | hm1 | hm2 | hm3
  · have hbot : G = ⊥ := G.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hm0)
    exact ⟨(deCaenSlack_eq_of_eq hbot).trans deCaenSlack_bot |>.ge, fun _ ↦ Or.inl hbot⟩
  · have hM1 : G.firstZagrebIndex ≤ 2 := by
      rw [firstZagrebIndex_eq_sum_degree_sq]
      have h1 := hsum_sq_le Finset.univ 1 fun v _ ↦ hm1 ▸ G.degree_le_card_edgeFinset v
      rw [hdeg_sum, hm1] at h1; norm_num at h1; exact h1
    exact ⟨by rw [hslack, hm1]; norm_num; linarith,
      fun h0 ↦ by rw [hslack, hm1] at h0; norm_num at h0; linarith⟩
  · have hM1 : G.firstZagrebIndex ≤ 6 := by
      rw [firstZagrebIndex_eq_sum_degree_sq]
      by_cases hex : ∃ r : V, G.degree r = 2
      · obtain ⟨r, hr⟩ := hex
        have hinc_eq : G.incidenceFinset r = G.edgeFinset := Finset.eq_of_subset_of_card_le
          (G.incidenceFinset_subset r) (by rw [card_incidenceFinset_eq_degree, hr, hm2])
        have hle_er := hsum_sq_le (Finset.univ.erase r) 1 fun v hv ↦ by
          have hsub : G.neighborFinset v ⊆ {r} := fun w hw ↦ by
            have hemem : s(v, w) ∈ G.incidenceFinset r :=
              hinc_eq ▸ G.mem_edgeFinset.mpr ((G.mem_neighborFinset v w).mp hw)
            rcases Sym2.mem_iff.mp (G.mem_incidenceFinset.mp hemem).2 with rfl | rfl <;>
              [exact absurd rfl (Finset.ne_of_mem_erase hv); exact Finset.mem_singleton_self _]
          simpa [card_neighborFinset_eq_degree] using Finset.card_le_card hsub
        rw [← Finset.add_sum_erase Finset.univ (fun v ↦ (G.degree v : ℝ) ^ 2) (Finset.mem_univ r),
          hr]
        rw [← Finset.add_sum_erase Finset.univ (fun v ↦ (G.degree v : ℝ)) (Finset.mem_univ r),
          hr, hm2] at hdeg_sum
        norm_num at hdeg_sum hle_er ⊢; linarith
      · have h1 := hsum_sq_le Finset.univ 1 fun v _ ↦ by
          have := G.degree_le_card_edgeFinset v; have : G.degree v ≠ 2 := fun h ↦ hex ⟨v, h⟩; omega
        rw [hdeg_sum, hm2] at h1; norm_num at h1; linarith
    exact ⟨by rw [hslack, hm2]; norm_num; linarith,
      fun h0 ↦ by rw [hslack, hm2] at h0; norm_num at h0; linarith⟩
  · by_cases hex3 : ∃ r : V, G.degree r = 3
    · obtain ⟨r, hr⟩ := hex3
      have heq : G = starGraph r := edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le
        (edgeFinset_mono (starGraph_le_iff.mpr ((G.degree_eq_card_sub_one r).mp (by omega))))
        (by rw [hm3, card_edgeFinset_starGraph, hcard])).symm
      exact ⟨(deCaenSlack_eq_of_eq heq).trans (deCaenSlack_starGraph r) |>.ge,
        fun _ ↦ Or.inr (Or.inl ⟨r, heq⟩)⟩
    · have hle2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
        have := G.degree_lt_card_verts v; have : G.degree v ≠ 3 := fun h ↦ hex3 ⟨v, h⟩; omega
      have hM1 : G.firstZagrebIndex ≤ 12 := by
        rw [firstZagrebIndex_eq_sum_degree_sq]
        have h1 := hsum_sq_le Finset.univ 2 fun v _ ↦ hle2 v
        rw [hdeg_sum, hm3] at h1; norm_num at h1; exact h1
      refine ⟨by rw [hslack, hm3]; norm_num; linarith, fun h0 ↦ ?_⟩
      have hM1_eq : G.firstZagrebIndex = 12 := by rw [hslack, hm3] at h0; norm_num at h0; linarith
      have hex0 : ∃ r : V, G.degree r = 0 := by
        by_contra hno; push Not at hno
        have hdiff0 : ∑ v : V, (2 * (G.degree v : ℝ) - (G.degree v : ℝ) ^ 2) = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdeg_sum, hm3,
            ← G.firstZagrebIndex_eq_sum_degree_sq, hM1_eq]; norm_num
        have hall2 : ∀ v : V, G.degree v = 2 := fun v ↦ by
          have ht : 2 * (G.degree v : ℝ) - (G.degree v : ℝ) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ by
              have hvr : (G.degree w : ℝ) ≤ 2 := Nat.cast_le.mpr (hle2 w)
              nlinarith [(Nat.cast_nonneg (G.degree w) : (0 : ℝ) ≤ _)]).mp
              hdiff0 v (Finset.mem_univ v)
          rcases mul_eq_zero.mp (by linarith : (G.degree v : ℝ) * (2 - (G.degree v : ℝ)) = 0)
            with h | h <;> [exact absurd (by exact_mod_cast h) (hno v);
              exact_mod_cast (by linarith : (G.degree v : ℝ) = 2)]
        have hsum8 : ∑ v : V, (G.degree v : ℝ) = 8 := by
          rw [Finset.sum_congr rfl fun v _ ↦ by rw [hall2 v],
            Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; norm_num
        rw [hdeg_sum, hm3] at hsum8; norm_num at hsum8
      obtain ⟨r, hr0⟩ := hex0
      have hm_c : #Gᶜ.edgeFinset = 3 := by
        have hch : (Fintype.card V).choose 2 = 6 := by rw [hcard]; decide
        have hs := G.card_edgeFinset_compl; rw [hch, hm3] at hs; omega
      exact Or.inr (Or.inr ⟨r, edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le
        (edgeFinset_mono (starGraph_le_iff.mpr
          ((Gᶜ.degree_eq_card_sub_one r).mp (by rw [G.degree_compl, hcard, hr0]))))
        (by rw [hm_c, card_edgeFinset_starGraph, hcard])).symm⟩)

private lemma deCaenSlack_card_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : Fintype.card V = 4) :
    0 ≤ G.deCaenSlack ∧ (G.deCaenSlack = 0 →
      G = ⊥ ∨ G = ⊤ ∨ (∃ r : V, G = starGraph r) ∨ (∃ r : V, Gᶜ = starGraph r)) := by
  classical
  by_cases hm : #G.edgeFinset ≤ 3
  · obtain ⟨hge, heq⟩ := deCaenSlack_card_four_le_three G hcard hm
    refine ⟨hge, fun h0 ↦ ?_⟩
    rcases heq h0 with h | h | h <;>
      [exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]
  · have hch : (Fintype.card V).choose 2 = 6 := by rw [hcard]; decide
    have hcm : #Gᶜ.edgeFinset ≤ 3 := by have hs := G.card_edgeFinset_compl; rw [hch] at hs; omega
    obtain ⟨hge, heq⟩ := deCaenSlack_card_four_le_three Gᶜ hcard hcm
    rw [deCaenSlack_compl] at hge heq
    refine ⟨hge, fun h0 ↦ ?_⟩
    rcases heq h0 with h | h | h <;>
      [exact Or.inr (Or.inl (compl_eq_bot.mp h)); exact Or.inr (Or.inr (Or.inr h));
        exact Or.inr (Or.inr (Or.inl (by rwa [compl_compl] at h)))]

private lemma deCaenSlack_nonneg_aux : ∀ n : ℕ, ∀ {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n → 0 ≤ G.deCaenSlack := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hcard; classical
    rcases le_or_gt n 1 with hn1 | hn2
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact ((deCaenSlack_eq_of_eq (Subsingleton.elim G ⊥)).trans deCaenSlack_bot).ge
    · rcases eq_or_ne n 2 with rfl | hn2ne
      · rcases eq_bot_or_top_of_card_two G hcard with h | h <;>
          [exact ((deCaenSlack_eq_of_eq h).trans deCaenSlack_bot).ge;
            exact ((deCaenSlack_eq_of_eq h).trans deCaenSlack_top).ge]
      · rcases eq_or_ne n 3 with rfl | hn3ne
        · exact (deCaenSlack_card_three G hcard).ge
        · rcases eq_or_ne n 4 with rfl | hn4ne
          · exact (deCaenSlack_card_four G hcard).1
          · have hsum_nonneg : 0 ≤ ∑ v : V, (G.induce ({v}ᶜ : Set V)).deCaenSlack :=
              Finset.sum_nonneg fun v _ ↦ ih (n - 1) (by omega) _
                (by rw [card_compl_singleton_nat, hcard])
            rw [sum_deCaenSlack_induce_compl_singleton, hcard] at hsum_nonneg
            have hpos : (0 : ℝ) < (n : ℝ) - 4 := by
              have hnr : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
              linarith
            exact nonneg_of_mul_nonneg_right hsum_nonneg hpos

/-- **De Caen's inequality (1998)** in slack form: `0 ≤ G.deCaenSlack` unconditionally for every
finite simple graph. -/
theorem deCaenSlack_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.deCaenSlack := deCaenSlack_nonneg_aux (Fintype.card V) G rfl

/-- Denominator-free form of de Caen's inequality, unconditional for every finite simple graph. -/
theorem mul_firstZagrebIndex_le_deCaen {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ((Fintype.card V : ℝ) - 1) * G.firstZagrebIndex ≤
      2 * (#G.edgeFinset : ℝ) ^ 2 +
        (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) := by
  have h := G.deCaenSlack_nonneg; rw [deCaenSlack_def] at h; linarith

private lemma card_sub_one_pos {V : Type*} [Fintype V] (hn : 2 ≤ Fintype.card V) :
    (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
  have hnr : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  linarith

/-- **De Caen's upper bound** on the first Zagreb index for graphs on $n \ge 2$ vertices:
$M_1(G) \le \frac{2 |E(G)|^2}{n - 1} + |E(G)| n - 2 |E(G)|$. -/
theorem firstZagrebIndex_le_deCaen {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    G.firstZagrebIndex ≤
      2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
        (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) - 2 * (#G.edgeFinset : ℝ) := by
  have hpos := card_sub_one_pos hn
  have hle : ((Fintype.card V : ℝ) - 1) * G.firstZagrebIndex ≤ ((Fintype.card V : ℝ) - 1) *
      (2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
        (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) - 2 * (#G.edgeFinset : ℝ)) := by
    have hmul := G.mul_firstZagrebIndex_le_deCaen
    field_simp [hpos.ne'] at hmul ⊢; linarith
  exact le_of_mul_le_mul_left hle hpos

private lemma not_degree_zero_and_one_in_extremal {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hcard : 4 ≤ Fintype.card W)
    (hExt : H = ⊥ ∨ H = ⊤ ∨ (∃ r : W, H = starGraph r) ∨ (∃ r : W, Hᶜ = starGraph r))
    {x y : W} (hx : H.degree x = 0) (hy : H.degree y = 1) : False := by
  classical
  have hxy : x ≠ y := fun h ↦ by subst h; omega
  have hiso : H.IsIsolated x := (H.degree_eq_zero x).mp hx
  obtain ⟨z, hyz⟩ := (H.degree_pos_iff_exists_adj y).mp (by omega : 0 < H.degree y)
  rcases hExt with hbot | htop | ⟨r, hstar⟩ | ⟨r, hcompl⟩
  · rw [hbot] at hyz; exact hyz
  · exact hiso y (by rw [htop]; exact hxy)
  · by_cases hxr : x = r
    · exact hiso y (by rw [hstar, starGraph_adj]; exact ⟨hxy, Or.inl hxr⟩)
    · exact hiso r (by rw [hstar, starGraph_adj]; exact ⟨hxr, Or.inr rfl⟩)
  · have hyr : y ≠ r := fun h ↦
      (by rw [hcompl, starGraph_adj]; exact ⟨hyz.ne, Or.inl h⟩ : Hᶜ.Adj y z).2 hyz
    have hrem : 2 ≤ (Finset.univ \ {r, y} : Finset W).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair hyr.symm]; omega
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ {r, y} : Finset W).card)
    have hadj_of : ∀ w ∈ (Finset.univ \ {r, y} : Finset W), H.Adj y w := fun w hw ↦ by
      obtain ⟨hwr, hwy⟩ : w ≠ r ∧ w ≠ y := by simpa using hw
      by_contra hna
      have hc : (starGraph r).Adj y w := by rw [← hcompl]; exact ⟨hwy.symm, hna⟩
      rcases (starGraph_adj.mp hc).2 with h1 | h2 <;> [exact hyr h1; exact hwr h2]
    have h2 : 2 ≤ H.degree y := by
      rw [← H.card_neighborFinset_eq_degree, ← Finset.card_pair hab]
      refine Finset.card_le_card fun w hw ↦ ?_
      rw [Finset.mem_insert, Finset.mem_singleton] at hw; rw [H.mem_neighborFinset]
      rcases hw with rfl | rfl <;> [exact hadj_of _ ha; exact hadj_of _ hb]
    omega

private lemma induce_eq_starGraph_adj {V : Type*} {G : SimpleGraph V} {u : V}
    {t : ↑({u}ᶜ : Set V)} (ht : G.induce ({u}ᶜ : Set V) = starGraph t)
    {x y : V} (hx : x ≠ u) (hy : y ≠ u) : G.Adj x y ↔ x ≠ y ∧ (x = t.val ∨ y = t.val) :=
  by simpa [starGraph_adj, Subtype.ext_iff] using
    (by rw [ht] : (G.induce ({u}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔
      (starGraph t).Adj ⟨x, hx⟩ ⟨y, hy⟩)

private lemma induce_compl_eq_starGraph_adj {V : Type*} {G : SimpleGraph V} {u : V}
    {t : ↑({u}ᶜ : Set V)} (ht : (G.induce ({u}ᶜ : Set V))ᶜ = starGraph t)
    {x y : V} (hx : x ≠ u) (hy : y ≠ u) (hxy : x ≠ y) : ¬ G.Adj x y ↔ x = t.val ∨ y = t.val := by
  have h1 : (G.induce ({u}ᶜ : Set V))ᶜ.Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔
      (starGraph t).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by rw [ht]
  simp only [compl_adj, induce_adj, starGraph_adj, ne_eq, Subtype.ext_iff] at h1
  simpa [hxy] using h1

private lemma eq_of_induce_compl_singleton_bot {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 5 ≤ Fintype.card V)
    (hAll : ∀ u : V, let Gu := G.induce ({u}ᶜ : Set V)
      Gu = ⊥ ∨ Gu = ⊤ ∨ (∃ r, Gu = starGraph r) ∨ (∃ r, Guᶜ = starGraph r))
    {v : V} (hv : G.induce ({v}ᶜ : Set V) = ⊥) : G = ⊥ ∨ ∃ r : V, G = starGraph r := by
  classical
  have hno_edge : ∀ a b : V, a ≠ v → b ≠ v → ¬ G.Adj a b := fun a b hav hbv hadj ↦ by
    have hbot : (G.induce ({v}ᶜ : Set V)).Adj ⟨a, hav⟩ ⟨b, hbv⟩ := hadj; rw [hv] at hbot; exact hbot
  by_cases hd0 : G.degree v = 0
  · left; have hiso : G.IsIsolated v := (G.degree_eq_zero v).mp hd0
    ext a b; by_cases hav : a = v <;> by_cases hbv : b = v
    · simp [hav, hbv]
    · subst hav; simp [hiso b]
    · subst hbv; exact iff_false_intro fun h ↦ hiso a h.symm
    · simp [hno_edge a b hav hbv]
  · have hd_pos : 1 ≤ G.degree v := Nat.pos_of_ne_zero hd0
    by_cases hd_full : G.degree v = Fintype.card V - 1
    · right; refine ⟨v, ?_⟩
      have huniv : G.IsUniversal v := (G.degree_eq_card_sub_one v).mp hd_full
      ext a b; rw [starGraph_adj]; constructor
      · intro hadj; refine ⟨hadj.ne, ?_⟩; by_contra hne; push Not at hne
        exact hno_edge a b hne.1 hne.2 hadj
      · rintro ⟨hne, rfl | rfl⟩
        · exact huniv hne
        · exact (huniv hne.symm).symm
    · exfalso
      have hdeg_del : ∀ u x (hx : x ≠ u), ¬ G.Adj u x →
          (G.induce ({u}ᶜ : Set V)).degree ⟨x, hx⟩ = G.degree x := fun u x hx hna ↦ by
        have hna' : ¬ G.Adj x u := fun h ↦ hna h.symm
        simpa [hna'] using G.degree_induce_compl_singleton (v := u) ⟨x, hx⟩
      have hdeg_zero : ∀ x : V, x ≠ v → ¬ G.Adj v x → G.degree x = 0 := fun x hxv hna ↦ by
        rw [G.degree_eq_zero]; intro z hxz
        by_cases hzv : z = v
        · exact hna (hzv ▸ hxz.symm)
        · exact hno_edge x z hxv hzv hxz
      obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp hd_pos
      have hwv : w ≠ v := hvw.ne.symm
      by_cases hd1 : G.degree v = 1
      · have huniq : G.neighborFinset v = {w} := by
          rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one] at hd1; obtain ⟨z, hz⟩ := hd1
          have hwmem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw
          rw [hz, Finset.mem_singleton] at hwmem; rwa [← hwmem] at hz
        have hcard3 : 3 ≤ (Finset.univ \ {v, w} : Finset V).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Finset.card_pair hwv.symm]; omega
        obtain ⟨u, hu, x, hx, hux⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ {v, w} : Finset V).card)
        obtain ⟨huv, huw⟩ : u ≠ v ∧ u ≠ w := by simpa using hu
        obtain ⟨hxv, hxw⟩ : x ≠ v ∧ x ≠ w := by simpa using hx
        have hnuv : ¬ G.Adj u v := fun h ↦
          huw (by simpa [huniq] using (G.mem_neighborFinset v u).mpr h.symm)
        have hnvx : ¬ G.Adj v x := fun h ↦
          hxw (by simpa [huniq] using (G.mem_neighborFinset v x).mpr h)
        exact not_degree_zero_and_one_in_extremal _ (by rw [card_compl_singleton_nat]; omega)
          (hAll u) ((hdeg_del u x hux.symm (fun h ↦ hno_edge u x huv hxv h)).trans
            (hdeg_zero x hxv hnvx)) ((hdeg_del u v huv.symm hnuv).trans hd1)
      · obtain ⟨x, hxv, hnvx⟩ : ∃ x : V, v ≠ x ∧ ¬ G.Adj v x := by
          simpa [IsUniversal] using (G.degree_lt_card_sub_one v).mp
            (by have := G.degree_lt_card_verts v; omega)
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v w).mpr hvw),
            G.card_neighborFinset_eq_degree]; omega : 1 ≤ ((G.neighborFinset v).erase w).card)
        have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (Finset.mem_of_mem_erase hy)
        have hdy_G : G.degree y = 1 := G.degree_eq_one_iff_existsUnique_adj.mpr
          ⟨v, hvy.symm, fun z hyz ↦ by by_contra hzv; exact hno_edge y z hvy.ne.symm hzv hyz⟩
        exact not_degree_zero_and_one_in_extremal _ (by rw [card_compl_singleton_nat]; omega)
          (hAll w) ((hdeg_del w x (fun h ↦ hnvx (h ▸ hvw))
            (fun h ↦ hno_edge w x hwv hxv.symm h)).trans (hdeg_zero x hxv.symm hnvx))
          ((hdeg_del w y (Finset.ne_of_mem_erase hy)
            (fun h ↦ hno_edge w y hwv hvy.ne.symm h)).trans hdy_G)

private lemma false_of_induce_compl_singleton_star {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 5 ≤ Fintype.card V)
    (hStars : ∀ u : V, let Gu := G.induce ({u}ᶜ : Set V)
      (∃ r, Gu = starGraph r) ∨ (∃ r, Guᶜ = starGraph r))
    {v : V} {r : ↑({v}ᶜ : Set V)} (hv : G.induce ({v}ᶜ : Set V) = starGraph r) : False := by
  classical
  let r₀ : V := r.val; have hr₀v : r₀ ≠ v := r.property
  have hcard3 : 3 ≤ (Finset.univ \ {v, r₀} : Finset V).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair hr₀v.symm]; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ {v, r₀} : Finset V).card)
  obtain ⟨b, hb', c, hc', hbc⟩ := Finset.one_lt_card.mp
    (by rw [Finset.card_erase_of_mem ha]; omega : 1 < ((Finset.univ \ {v, r₀}).erase a).card)
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb').symm
  have hac : a ≠ c := (Finset.ne_of_mem_erase hc').symm
  obtain ⟨hav, har₀⟩ : a ≠ v ∧ a ≠ r₀ := by simpa using ha
  obtain ⟨hbv, hbr₀⟩ : b ≠ v ∧ b ≠ r₀ := by simpa using Finset.mem_of_mem_erase hb'
  obtain ⟨hcv, hcr₀⟩ : c ≠ v ∧ c ≠ r₀ := by simpa using Finset.mem_of_mem_erase hc'
  have hr₀b : G.Adj r₀ b := (induce_eq_starGraph_adj hv hr₀v hbv).mpr ⟨hbr₀.symm, Or.inl rfl⟩
  have hr₀c : G.Adj r₀ c := (induce_eq_starGraph_adj hv hr₀v hcv).mpr ⟨hcr₀.symm, Or.inl rfl⟩
  have hnon : ∀ {x y : V}, x ≠ v → x ≠ r₀ → y ≠ v → y ≠ r₀ → ¬ G.Adj x y :=
    fun {x y} hx hxr hy hyr h ↦ by
      rcases (induce_eq_starGraph_adj hv hx hy).mp h with ⟨_, h1 | h2⟩ <;>
        [exact hxr h1; exact hyr h2]
  have ⟨hnab, hnac, hnbc⟩ := (⟨hnon hav har₀ hbv hbr₀, hnon hav har₀ hcv hcr₀,
    hnon hbv hbr₀ hcv hcr₀⟩ : ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c)
  have hGr₀_star : ∃ s : ↑({r₀}ᶜ : Set V), G.induce ({r₀}ᶜ : Set V) = starGraph s := by
    rcases hStars r₀ with h | ⟨s, hs⟩
    · exact h
    · exfalso; rcases (induce_compl_eq_starGraph_adj hs har₀ hbr₀ hab).mp hnab with has | hbs
      · rcases (induce_compl_eq_starGraph_adj hs hbr₀ hcr₀ hbc).mp hnbc with hbs' | hcs' <;>
          [exact hab (has.trans hbs'.symm); exact hac (has.trans hcs'.symm)]
      · rcases (induce_compl_eq_starGraph_adj hs har₀ hcr₀ hac).mp hnac with has' | hcs' <;>
          [exact hab (has'.trans hbs.symm); exact hbc (hbs.trans hcs'.symm)]
  obtain ⟨s, hs⟩ := hGr₀_star
  have hsv : s.val = v := by
    by_contra hsvne; by_cases hsa : s.val = a
    · exact hnab (hsa ▸ (induce_eq_starGraph_adj hs s.property hbr₀).mpr ⟨hsa ▸ hab, Or.inl rfl⟩)
    · have hsa' : G.Adj s.val a :=
        (induce_eq_starGraph_adj hs s.property har₀).mpr ⟨hsa, Or.inl rfl⟩
      rcases (induce_eq_starGraph_adj hv hsvne hav).mp hsa' with ⟨_, hsr | har⟩ <;>
        [exact s.property hsr; exact har₀ har]
  have hvb : G.Adj v b :=
    (induce_eq_starGraph_adj hs hr₀v.symm hbr₀).mpr ⟨hbv.symm, Or.inl hsv.symm⟩
  have hvc : G.Adj v c :=
    (induce_eq_starGraph_adj hs hr₀v.symm hcr₀).mpr ⟨hcv.symm, Or.inl hsv.symm⟩
  rcases hStars a with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hcenter : ∀ {z : V}, z ≠ a → G.Adj z b → G.Adj z c → z = t.val := by
      intro z hz hzb hzc; by_contra hzt
      exact hbc ((((induce_eq_starGraph_adj ht hz hab.symm).mp hzb).2.resolve_left hzt).trans
        (((induce_eq_starGraph_adj ht hz hac.symm).mp hzc).2.resolve_left hzt).symm)
    exact hr₀v ((hcenter har₀.symm hr₀b hr₀c).trans (hcenter hav.symm hvb hvc).symm)
  · rcases (induce_compl_eq_starGraph_adj ht hab.symm hac.symm hbc).mp hnbc with hbt | hct <;>
      [exact (induce_compl_eq_starGraph_adj ht har₀.symm hab.symm hbr₀.symm).mpr (Or.inr hbt) hr₀b;
        exact (induce_compl_eq_starGraph_adj ht har₀.symm hac.symm hcr₀.symm).mpr (Or.inr hct) hr₀c]

private lemma induce_compl_extremal {V : Type*} {G : SimpleGraph V} {u : V}
    (h : let Gu := G.induce ({u}ᶜ : Set V)
      Gu = ⊥ ∨ Gu = ⊤ ∨ (∃ r, Gu = starGraph r) ∨ (∃ r, Guᶜ = starGraph r)) :
    let Gu := Gᶜ.induce ({u}ᶜ : Set V)
    Gu = ⊥ ∨ Gu = ⊤ ∨ (∃ r, Gu = starGraph r) ∨ (∃ r, Guᶜ = starGraph r) := by
  dsimp only; rw [induce_compl]; rcases h with h | h | ⟨r, hr⟩ | ⟨r, hr⟩ <;>
    [exact Or.inr (Or.inl (by rw [h]; simp)); exact Or.inl (by rw [h]; simp);
      exact Or.inr (Or.inr (Or.inr ⟨r, by rw [compl_compl, hr]⟩));
      exact Or.inr (Or.inr (Or.inl ⟨r, hr⟩))]

private lemma deCaenSlack_eq_zero_aux : ∀ n : ℕ, 2 ≤ n → ∀ {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n → G.deCaenSlack = 0 →
    G = ⊥ ∨ G = ⊤ ∨ (∃ r : V, G = starGraph r) ∨ (∃ r : V, Gᶜ = starGraph r) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn2 V _ G _ hcard h0; classical
    rcases eq_or_ne n 2 with rfl | hn2ne
    · rcases eq_bot_or_top_of_card_two G hcard with h | h <;>
        [exact Or.inl h; exact Or.inr (Or.inl h)]
    · rcases eq_or_ne n 3 with rfl | hn3ne
      · exact card_three_classification G hcard
      · rcases eq_or_ne n 4 with rfl | hn4ne
        · exact (deCaenSlack_card_four G hcard).2 h0
        · have hn5 : 5 ≤ n := by omega
          have hsum_zero : ∑ v : V, (G.induce ({v}ᶜ : Set V)).deCaenSlack = 0 := by
            rw [sum_deCaenSlack_induce_compl_singleton, h0, mul_zero]
          have hAll : ∀ u : V, let Gu := G.induce ({u}ᶜ : Set V)
              Gu = ⊥ ∨ Gu = ⊤ ∨ (∃ r, Gu = starGraph r) ∨ (∃ r, Guᶜ = starGraph r) := fun u ↦
            ih (n - 1) (by omega) (by omega) _ (by rw [card_compl_singleton_nat, hcard])
              ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ deCaenSlack_nonneg _).mp
                hsum_zero u (Finset.mem_univ u))
          by_cases hbot : ∃ v : V, G.induce ({v}ᶜ : Set V) = ⊥
          · obtain ⟨v, hv⟩ := hbot
            rcases eq_of_induce_compl_singleton_bot G (hcard ▸ hn5) hAll hv with h | h <;>
              [exact Or.inl h; exact Or.inr (Or.inr (Or.inl h))]
          · by_cases htop : ∃ v : V, G.induce ({v}ᶜ : Set V) = ⊤
            · obtain ⟨v, hv⟩ := htop
              have hvc : Gᶜ.induce ({v}ᶜ : Set V) = ⊥ := by rw [induce_compl, hv]; simp
              rcases eq_of_induce_compl_singleton_bot Gᶜ (hcard ▸ hn5)
                (fun u ↦ induce_compl_extremal (hAll u)) hvc with h | h <;>
                [exact Or.inr (Or.inl (compl_eq_bot.mp h)); exact Or.inr (Or.inr (Or.inr h))]
            · have hStars : ∀ u : V, let Gu := G.induce ({u}ᶜ : Set V)
                  (∃ r, Gu = starGraph r) ∨ (∃ r, Guᶜ = starGraph r) := fun u ↦ by
                rcases hAll u with h | h | h | h <;>
                  [exact absurd ⟨u, h⟩ hbot; exact absurd ⟨u, h⟩ htop;
                    exact Or.inl h; exact Or.inr h]
              by_cases hStar1 :
                  ∃ v : V, ∃ r : ↑({v}ᶜ : Set V), G.induce ({v}ᶜ : Set V) = starGraph r
              · obtain ⟨v, r, hr⟩ := hStar1
                exact False.elim (false_of_induce_compl_singleton_star G (hcard ▸ hn5) hStars hr)
              · have hStars_c : ∀ u : V, let Gu := Gᶜ.induce ({u}ᶜ : Set V)
                    (∃ r, Gu = starGraph r) ∨ (∃ r, Guᶜ = starGraph r) := fun u ↦ by
                  rw [induce_compl]; rcases hStars u with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
                    [exact Or.inr ⟨r, by rw [compl_compl, hr]⟩; exact Or.inl ⟨r, hr⟩]
                obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
                rcases hStars v with ⟨r, hr⟩ | ⟨r, hr⟩
                · exact absurd ⟨v, r, hr⟩ hStar1
                · exact False.elim (false_of_induce_compl_singleton_star Gᶜ (hcard ▸ hn5) hStars_c
                    ((G.induce_compl ({v}ᶜ : Set V)).trans hr))

/-- Complete equality classification for de Caen's inequality on $n \ge 2$ vertices:
$\Delta_{\mathrm{dC}}(G) = 0$ if and only if $G$ is $\bot$, $\top$, a star graph, or the complement
of a star graph. -/
theorem deCaenSlack_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) :
    G.deCaenSlack = 0 ↔
      G = ⊥ ∨ G = ⊤ ∨ (∃ r : V, G = starGraph r) ∨ (∃ r : V, Gᶜ = starGraph r) := by
  classical
  refine ⟨fun h0 ↦ deCaenSlack_eq_zero_aux (Fintype.card V) hn G rfl h0, ?_⟩
  rintro (hbot | htop | ⟨r, hstar⟩ | ⟨r, hr⟩) <;>
    [exact (deCaenSlack_eq_of_eq hbot).trans deCaenSlack_bot;
      exact (deCaenSlack_eq_of_eq htop).trans deCaenSlack_top;
      exact (deCaenSlack_eq_of_eq hstar).trans (deCaenSlack_starGraph r);
      exact (deCaenSlack_compl G).symm.trans ((deCaenSlack_eq_of_eq hr).trans
        (deCaenSlack_starGraph r))]

/-- Complete equality characterization for de Caen's upper bound on the first Zagreb index when
$2 \le |V|$. -/
theorem firstZagrebIndex_eq_deCaen_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    G.firstZagrebIndex =
      2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
        (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) - 2 * (#G.edgeFinset : ℝ) ↔
      G = ⊥ ∨ G = ⊤ ∨ (∃ r : V, G = starGraph r) ∨ (∃ r : V, Gᶜ = starGraph r) := by
  have hne : (Fintype.card V : ℝ) - 1 ≠ 0 := (card_sub_one_pos hn).ne'
  have hiff : G.firstZagrebIndex = 2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
      (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) - 2 * (#G.edgeFinset : ℝ) ↔
      G.deCaenSlack = 0 := by
    rw [deCaenSlack_def]; constructor
    · intro h; rw [h]; field_simp [hne]; ring
    · intro h; apply mul_left_cancel₀ hne; field_simp [hne]; linarith
  exact hiff.trans (G.deCaenSlack_eq_zero_iff hn)

/-- Connected equality classification for de Caen's upper bound: among connected graphs on at
least two vertices, equality holds if and only if $G$ is a star graph or complete. -/
theorem Connected.firstZagrebIndex_eq_deCaen_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) (hG : G.Connected) :
    G.firstZagrebIndex =
      2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
        (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) - 2 * (#G.edgeFinset : ℝ) ↔
      (∃ r : V, G = starGraph r) ∨ G = ⊤ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hmin : 1 ≤ G.minDegree := hG.preconnected.minDegree_pos_of_nontrivial
  rw [G.firstZagrebIndex_eq_deCaen_iff hn]; constructor
  · rintro (hbot | htop | hstar | ⟨r, hr⟩)
    · exfalso; obtain ⟨v⟩ := ‹Nontrivial V›.to_nonempty
      have hdeg0 : G.degree v = 0 := (G.degree_eq_zero v).mpr fun w hw ↦ by
        rw [hbot] at hw; exact hw
      have hle := G.minDegree_le_degree v; omega
    · exact Or.inr htop
    · exact Or.inl hstar
    · exfalso
      have hdeg0 : G.degree r = 0 := (G.degree_eq_zero r).mpr fun w hrw ↦
        (by rw [hr, starGraph_adj]; exact ⟨hrw.ne, Or.inl rfl⟩ : Gᶜ.Adj r w).2 hrw
      have hmin0 := G.minDegree_le_degree r; omega
  · rintro (hstar | rfl) <;> [exact Or.inr (Or.inr (Or.inl hstar)); exact Or.inr (Or.inl rfl)]

end DeCaenBound

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses on `Fin 4` -/

section Witnesses

/-- Equality witness on `Fin 4`: `starGraph (0 : Fin 4)` has $M_1 = 12$, matching de Caen's upper
bound. -/
theorem firstZagrebIndex_starGraph_fin_four :
    (starGraph (0 : Fin 4)).firstZagrebIndex = 12 ∧
      (starGraph (0 : Fin 4)).firstZagrebIndex =
        2 * (#(starGraph (0 : Fin 4)).edgeFinset : ℝ) ^ 2 / ((Fintype.card (Fin 4) : ℝ) - 1) +
          (#(starGraph (0 : Fin 4)).edgeFinset : ℝ) * (Fintype.card (Fin 4) : ℝ) -
          2 * (#(starGraph (0 : Fin 4)).edgeFinset : ℝ) :=
  ⟨by rw [firstZagrebIndex_starGraph]; norm_num,
    ((starGraph (0 : Fin 4)).firstZagrebIndex_eq_deCaen_iff (by decide)).mpr
      (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))⟩

/-- Equality witness on `Fin 4`: the complete graph $K_4$ (`⊤ : SimpleGraph (Fin 4)`) has
$M_1 = 36$, matching de Caen's upper bound. -/
theorem firstZagrebIndex_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).firstZagrebIndex = 36 ∧
      (⊤ : SimpleGraph (Fin 4)).firstZagrebIndex =
        2 * (#(⊤ : SimpleGraph (Fin 4)).edgeFinset : ℝ) ^ 2 / ((Fintype.card (Fin 4) : ℝ) - 1) +
          (#(⊤ : SimpleGraph (Fin 4)).edgeFinset : ℝ) * (Fintype.card (Fin 4) : ℝ) -
          2 * (#(⊤ : SimpleGraph (Fin 4)).edgeFinset : ℝ) :=
  ⟨by rw [firstZagrebIndex_top, (by decide : (Fintype.card (Fin 4)).choose 2 = 6)]; norm_num,
    ((⊤ : SimpleGraph (Fin 4)).firstZagrebIndex_eq_deCaen_iff (by decide)).mpr
      (Or.inr (Or.inl rfl))⟩

/-- Explicit evaluation on the $4$-vertex path: $M_1(P_4) = 10$. -/
theorem firstZagrebIndex_pathGraph_four : (pathGraph 4).firstZagrebIndex = 10 := by
  have hd : (pathGraph 4).degree 0 = 1 ∧ (pathGraph 4).degree 1 = 2 ∧
      (pathGraph 4).degree 2 = 2 ∧ (pathGraph 4).degree 3 = 1 := by decide
  rw [firstZagrebIndex_eq_sum_degree_sq, Fin.sum_univ_four, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  norm_num

/-- Strict-inequality witness on `Fin 4`: $M_1(P_4) = 10 < 12$, strictly below de Caen's bound. -/
theorem firstZagrebIndex_pathGraph_four_lt_deCaen :
    (pathGraph 4).firstZagrebIndex <
      2 * (#(pathGraph 4).edgeFinset : ℝ) ^ 2 / ((Fintype.card (Fin 4) : ℝ) - 1) +
        (#(pathGraph 4).edgeFinset : ℝ) * (Fintype.card (Fin 4) : ℝ) -
        2 * (#(pathGraph 4).edgeFinset : ℝ) := by
  rw [firstZagrebIndex_pathGraph_four, (by decide : #(pathGraph 4).edgeFinset = 3)]; norm_num

/-- Sharpness witness for connectedness on `Fin 4`: `(starGraph (0 : Fin 4))ᶜ` is disconnected yet
attains equality in de Caen's upper bound ($M_1 = 12$). -/
theorem firstZagrebIndex_compl_starGraph_fin_four :
    ¬ ((starGraph (0 : Fin 4))ᶜ).Connected ∧
      (starGraph (0 : Fin 4))ᶜ.firstZagrebIndex = 12 ∧
      (starGraph (0 : Fin 4))ᶜ.firstZagrebIndex =
        2 * (#(starGraph (0 : Fin 4))ᶜ.edgeFinset : ℝ) ^ 2 / ((Fintype.card (Fin 4) : ℝ) - 1) +
          (#(starGraph (0 : Fin 4))ᶜ.edgeFinset : ℝ) * (Fintype.card (Fin 4) : ℝ) -
          2 * (#(starGraph (0 : Fin 4))ᶜ.edgeFinset : ℝ) := by
  have h2 := ((starGraph (0 : Fin 4))ᶜ.firstZagrebIndex_eq_deCaen_iff (by decide)).mpr
    (Or.inr (Or.inr (Or.inr ⟨0, compl_compl (starGraph (0 : Fin 4))⟩)))
  have hnc : ¬ ((starGraph (0 : Fin 4))ᶜ).Connected := fun hconn ↦ by
    have hmin := hconn.preconnected.minDegree_pos_of_nontrivial
    have hle := ((starGraph (0 : Fin 4))ᶜ).minDegree_le_degree 0
    have h0 : ((starGraph (0 : Fin 4))ᶜ).degree 0 = 0 := by decide
    omega
  refine ⟨hnc,
    by rw [h2, (by decide : #(starGraph (0 : Fin 4))ᶜ.edgeFinset = 3)]; norm_num, h2⟩

end Witnesses

end SimpleGraph
