/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Sandpile.Stochastic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Graph Orientations, Hakimi's Criterion, and Stochastic Sandpile Recurrence

Combinatorial characterization of stochastically recurrent sandpile configurations on finite
connected sinked simple graphs `G : SimpleGraph (Option V)`, following Chan, Marckert, and Selig
and Hakimi's orientation theorem.

## Main declarations

- `SimpleGraph.NonSinkOrientation`, `SimpleGraph.NonSinkOrientation.toDigraph`,
  `SimpleGraph.NonSinkOrientation.equivDigraphOrientation`,
  `SimpleGraph.NonSinkOrientation.inDegree`, `SimpleGraph.NonSinkOrientation.inDegree_toDigraph`,
  `SimpleGraph.NonSinkOrientation.sum_inDegree_eq_card_edges_add_cross`,
  `SimpleGraph.NonSinkOrientation.card_induce_edgeFinset_le_sum_inDegree`,
  `SimpleGraph.DominatesOrientation`, `SimpleGraph.dominatesOrientation_iff_exists_digraph`:
  orientations of the induced non-sink subgraph `G[V]`, canonical equivalence with
  `{D : Digraph V // D.IsOrientationOf (G.comap Option.some)}`, compatibility with
  `Digraph.inDegree`, induced-subgraph edge-counting identities, and orientation domination.
- `SimpleGraph.dominatesOrientation_maxStableSandpile`, `SimpleGraph.dominatesOrientation_mono`,
  `SimpleGraph.dominatesOrientation_add_right`, `SimpleGraph.dominatesOrientation_of_stoToppleAt`,
  `SimpleGraph.dominatesOrientation_of_stoStackStep`,
  `SimpleGraph.dominatesOrientation_of_reflTransGen_stoStackStep`: orientation domination of
  `maxStableSandpile` via sink-distance orientation and invariance under grain addition and
  stochastic topplings.
- `SimpleGraph.dominatesOrientation_iff_forall_subset_edge_le_sum`,
  `SimpleGraph.dominatesOrientation_iff_forall_subset_two_mul_le`: Hakimi's subgraph-density
  characterization of orientation domination on `G[V]`.
- `SimpleGraph.dominatesOrientation_of_isStoRecurrent`,
  `SimpleGraph.isStoRecurrent_of_dominatesOrientation`,
  `SimpleGraph.isStoRecurrent_iff_dominatesOrientation`,
  `SimpleGraph.isStoRecurrent_iff_exists_digraph_isOrientationOf`,
  `SimpleGraph.isStoRecurrent_iff_forall_subset_edge_le_sum`,
  `SimpleGraph.isStoRecurrent_iff_forall_subset_two_mul_le`,
  `SimpleGraph.card_edges_le_sum_of_isStoRecurrent`: parent-tree drainage reachability and complete
  characterizations of `IsStoRecurrent`.
- `SimpleGraph.onesStableFinThree`, `SimpleGraph.dominatesOrientation_onesStableFinThree`,
  `SimpleGraph.isStoRecurrent_onesStableFinThree`,
  `SimpleGraph.not_isDetRecurrent_onesStableFinThree`,
  `SimpleGraph.exists_isStoRecurrent_and_not_isDetRecurrent_fin_three`: strictness witness
  separating `IsDetRecurrent` from `IsStoRecurrent` on `K₄ = (⊤ : SimpleGraph (Option (Fin 3)))`.

## References

* Thomas Selig, Haoyue Zhu, *Abelian and stochastic sandpile models on complete bipartite
  graphs*, arXiv:2409.11811 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Orientations of the non-sink subgraph `G[V]`, in-degrees, and edge counting -/

section NonSinkOrientationBasic

variable {V : Type*} (G : SimpleGraph (Option V))

/-- An **orientation of the induced non-sink subgraph `G[V]`** of a sinked simple graph
`G : SimpleGraph (Option V)`, assigning a Boolean arc indicator `arc u w` (`true` when `{u, w}` is
directed `u → w`) that vanishes off edges of `G[V]` and chooses exactly one direction on every
undirected non-sink edge `{u, w}`. -/
@[ext]
structure NonSinkOrientation where
  /-- Boolean indicator of a directed arc `u → w` between non-sink vertices `u, w : V`. -/
  arc : V → V → Bool
  /-- Non-adjacent pairs in `G[V]` carry no directed arc. -/
  arc_eq_false_of_not_adj : ∀ u w : V, ¬ G.Adj (some u) (some w) → arc u w = false
  /-- On every undirected edge `{u, w}` of `G[V]`, `arc w u` and `arc u w` are complementary. -/
  arc_antisymm : ∀ u w : V, G.Adj (some u) (some w) → arc w u = !arc u w

/-- Equivalence between `G.NonSinkOrientation` and the subtype of valid Boolean arc matrices
`V → V → Bool`. -/
def NonSinkOrientation.equivSubtype :
    G.NonSinkOrientation ≃
      {f : V → V → Bool //
        (∀ u w : V, ¬ G.Adj (some u) (some w) → f u w = false) ∧
        (∀ u w : V, G.Adj (some u) (some w) → f w u = !f u w)} where
  toFun O := ⟨O.arc, O.arc_eq_false_of_not_adj, O.arc_antisymm⟩
  invFun f := ⟨f.val, f.property.1, f.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem NonSinkOrientation.equivSubtype_apply_coe (O : G.NonSinkOrientation) :
    ((NonSinkOrientation.equivSubtype G) O : V → V → Bool) = O.arc := rfl

@[simp, grind =]
theorem NonSinkOrientation.equivSubtype_symm_arc
    (f : {f : V → V → Bool //
      (∀ u w : V, ¬ G.Adj (some u) (some w) → f u w = false) ∧
      (∀ u w : V, G.Adj (some u) (some w) → f w u = !f u w)}) :
    ((NonSinkOrientation.equivSubtype G).symm f).arc = f.val := rfl

variable {G}

/-- Every directed arc `u → w` of `O : G.NonSinkOrientation` comes from an undirected edge between
`some u` and `some w` in `G`. -/
theorem NonSinkOrientation.adj_of_arc_eq_true (O : G.NonSinkOrientation) {u w : V}
    (h : O.arc u w = true) : G.Adj (some u) (some w) := by
  by_contra hna
  exact Bool.false_ne_true (O.arc_eq_false_of_not_adj u w hna ▸ h)

/-- Directed arcs of `O : G.NonSinkOrientation` never connect a vertex to itself. -/
theorem NonSinkOrientation.ne_of_arc_eq_true (O : G.NonSinkOrientation) {u w : V}
    (h : O.arc u w = true) : u ≠ w :=
  fun heq ↦ G.ne_of_adj (O.adj_of_arc_eq_true h) (congrArg some heq)

@[simp, grind =]
theorem NonSinkOrientation.arc_self (O : G.NonSinkOrientation) (u : V) : O.arc u u = false :=
  O.arc_eq_false_of_not_adj u u (G.loopless.irrefl (some u))

/-- If `u → w` in `O : G.NonSinkOrientation`, then the reverse arc `w → u` is absent. -/
theorem NonSinkOrientation.arc_symm_eq_false_of_arc_eq_true (O : G.NonSinkOrientation) {u w : V}
    (h : O.arc u w = true) : O.arc w u = false := by
  rw [O.arc_antisymm u w (O.adj_of_arc_eq_true h), h]; rfl

private theorem NonSinkOrientation.ite_arc_add_ite_arc_symm (O : G.NonSinkOrientation) (x y : V)
    [Decidable (G.Adj (some x) (some y))] :
    (if O.arc x y then 1 else 0) + (if O.arc y x then 1 else 0) =
      if G.Adj (some x) (some y) then 1 else 0 := by
  by_cases h : G.Adj (some x) (some y)
  · rw [O.arc_antisymm x y h]; cases O.arc x y <;> simp [h]
  · rw [O.arc_eq_false_of_not_adj x y h, O.arc_eq_false_of_not_adj y x (fun hyx ↦ h hyx.symm)]
    simp [h]

private noncomputable def NonSinkOrientation.ofInjective {α : Type*} [LinearOrder α]
    (G : SimpleGraph (Option V)) (f : V → α) (hf : Function.Injective f) :
    G.NonSinkOrientation := by
  classical
  refine
    { arc := fun u w ↦ decide (G.Adj (some u) (some w) ∧ f w < f u)
      arc_eq_false_of_not_adj := fun u w hna ↦ decide_eq_false fun h ↦ hna h.1
      arc_antisymm := fun u w hadj ↦ ?_ }
  have hne : f u ≠ f w := fun heq ↦ G.ne_of_adj hadj (congrArg some (hf heq))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [hadj, hadj.symm, hlt, lt_asymm hlt]
  · simp [hadj, hadj.symm, hgt, lt_asymm hgt]

private theorem NonSinkOrientation.ofInjective_arc_eq_true_iff {α : Type*} [LinearOrder α]
    {G : SimpleGraph (Option V)} (f : V → α) (hf : Function.Injective f) (u w : V) :
    (NonSinkOrientation.ofInjective G f hf).arc u w = true ↔
      G.Adj (some u) (some w) ∧ f w < f u := by
  classical simp [NonSinkOrientation.ofInjective]

/-- Every finite non-sink vertex type `V` admits at least one orientation of `G[V]` (obtained by
orienting edges toward smaller indices under `Fintype.equivFin V`). -/
instance instNonemptyNonSinkOrientation (G : SimpleGraph (Option V)) [Finite V] :
    Nonempty G.NonSinkOrientation := by
  cases nonempty_fintype V
  exact ⟨NonSinkOrientation.ofInjective G (Fintype.equivFin V) (Fintype.equivFin V).injective⟩

/-- Underlying directed graph `O.toDigraph : Digraph V` of `O : G.NonSinkOrientation`. -/
def NonSinkOrientation.toDigraph {G : SimpleGraph (Option V)} (O : G.NonSinkOrientation) :
    Digraph V where
  Adj u w := O.arc u w = true

theorem NonSinkOrientation.toDigraph_def {G : SimpleGraph (Option V)} (O : G.NonSinkOrientation) :
    O.toDigraph = ⟨fun u w ↦ O.arc u w = true⟩ := rfl

@[simp, grind =]
theorem NonSinkOrientation.toDigraph_adj {G : SimpleGraph (Option V)} (O : G.NonSinkOrientation)
    (u w : V) : O.toDigraph.Adj u w ↔ O.arc u w = true := Iff.rfl

/-- Computable decidability of adjacency in `O.toDigraph`. -/
instance instDecidableRelNonSinkOrientationToDigraphAdj {G : SimpleGraph (Option V)}
    (O : G.NonSinkOrientation) : DecidableRel O.toDigraph.Adj :=
  fun u w ↦ inferInstanceAs (Decidable (O.arc u w = true))

/-- For every `O : G.NonSinkOrientation`, `O.toDigraph` is an orientation of `G.comap Option.some`
in the sense of `Digraph.IsOrientationOf`. -/
theorem NonSinkOrientation.isOrientationOf_toDigraph {G : SimpleGraph (Option V)}
    (O : G.NonSinkOrientation) : O.toDigraph.IsOrientationOf (G.comap Option.some) := by
  rw [Digraph.isOrientationOf_iff, Digraph.isOriented_iff]
  refine ⟨fun u w huv hwu ↦ Bool.false_ne_true
      ((O.arc_symm_eq_false_of_arc_eq_true huv).symm.trans hwu), ?_⟩
  ext u w
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, toDigraph_adj,
    SimpleGraph.comap_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact O.adj_of_arc_eq_true h
    · exact (O.adj_of_arc_eq_true h).symm
  · intro hadj
    refine ⟨fun heq ↦ G.ne_of_adj hadj (congrArg Option.some heq), ?_⟩
    cases h : O.arc u w
    · right; rw [O.arc_antisymm u w hadj, h]; rfl
    · left; rfl

/-- Canonical equivalence between `G.NonSinkOrientation` and orientations
`{D : Digraph V // D.IsOrientationOf (G.comap Option.some)}` of the non-sink subgraph `G[V]`. -/
noncomputable def NonSinkOrientation.equivDigraphOrientation (G : SimpleGraph (Option V)) :
    G.NonSinkOrientation ≃ {D : Digraph V // D.IsOrientationOf (G.comap Option.some)} := by
  classical
  exact
    { toFun := fun O ↦ ⟨O.toDigraph, O.isOrientationOf_toDigraph⟩
      invFun := fun D ↦
        { arc := fun u w ↦ decide (D.val.Adj u w)
          arc_eq_false_of_not_adj := fun u w hna ↦
            decide_eq_false fun huv ↦ hna (D.property.adj_of_adj huv)
          arc_antisymm := fun u w hadj ↦ by
            rcases D.property.adj_or_adj_of_adj hadj with huv | hwu
            · have hnwu : ¬ D.val.Adj w u := D.property.isOriented huv
              simp [huv, hnwu]
            · have hnuw : ¬ D.val.Adj u w := D.property.isOriented hwu
              simp [hwu, hnuw] }
      left_inv := fun O ↦ by ext u w; simp
      right_inv := fun D ↦ by ext u w; simp }

@[simp, grind =]
theorem NonSinkOrientation.equivDigraphOrientation_apply_coe (G : SimpleGraph (Option V))
    (O : G.NonSinkOrientation) :
    ((NonSinkOrientation.equivDigraphOrientation G O :
        {D : Digraph V // D.IsOrientationOf (G.comap Option.some)}).val) = O.toDigraph := rfl

end NonSinkOrientationBasic

section NonSinkOrientationFinite

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V]

/-- Decidable equality on `G.NonSinkOrientation` when `V` is finite. -/
instance instDecidableEqNonSinkOrientation : DecidableEq G.NonSinkOrientation :=
  fun O₁ O₂ ↦ decidable_of_iff (O₁.arc = O₂.arc) NonSinkOrientation.ext_iff.symm

/-- Finite-type instance on `G.NonSinkOrientation` when `V` and `G.Adj` are decidable. -/
instance instFintypeNonSinkOrientation [DecidableEq V] [DecidableRel G.Adj] :
    Fintype G.NonSinkOrientation :=
  Fintype.ofEquiv _ (NonSinkOrientation.equivSubtype G).symm

/-- The **in-degree** `O.inDegree v` of a non-sink vertex `v : V` in an orientation
`O : G.NonSinkOrientation`, counting non-sink vertices `u : V` with `O.arc u v = true`. -/
def NonSinkOrientation.inDegree {G : SimpleGraph (Option V)} (O : G.NonSinkOrientation)
    (v : V) : ℕ :=
  (Finset.univ.filter fun u : V ↦ O.arc u v).card

theorem NonSinkOrientation.inDegree_def {G : SimpleGraph (Option V)} (O : G.NonSinkOrientation)
    (v : V) :
    O.inDegree v = (Finset.univ.filter fun u : V ↦ O.arc u v).card := rfl

/-- Compatibility of `O.inDegree` with `Digraph.inDegree` on `O.toDigraph`. -/
@[simp, grind =]
theorem NonSinkOrientation.inDegree_toDigraph {G : SimpleGraph (Option V)}
    (O : G.NonSinkOrientation) (v : V) : O.toDigraph.inDegree v = O.inDegree v := by
  rw [Digraph.inDegree_eq_card_filter, NonSinkOrientation.inDegree_def]
  rfl

/-- A configuration `c : V → ℕ` **dominates an orientation** of `G[V]` if there exists an
orientation `O : G.NonSinkOrientation` satisfying `O.inDegree v ≤ c v` for every `v : V`. -/
def DominatesOrientation (c : V → ℕ) : Prop :=
  ∃ O : G.NonSinkOrientation, ∀ v : V, O.inDegree v ≤ c v

theorem dominatesOrientation_def (c : V → ℕ) :
    G.DominatesOrientation c = ∃ O : G.NonSinkOrientation, ∀ v : V, O.inDegree v ≤ c v := rfl

theorem dominatesOrientation_iff {c : V → ℕ} :
    G.DominatesOrientation c ↔ ∃ O : G.NonSinkOrientation, ∀ v : V, O.inDegree v ≤ c v := Iff.rfl

/-- Equivalence of `G.DominatesOrientation c` with existence of an orientation `D : Digraph V`
satisfying `D.IsOrientationOf (G.comap Option.some)` and `∀ v, D.inDegree v ≤ c v`. -/
theorem dominatesOrientation_iff_exists_digraph {c : V → ℕ} :
    G.DominatesOrientation c ↔
      ∃ D : Digraph V, D.IsOrientationOf (G.comap Option.some) ∧ ∀ v : V, D.inDegree v ≤ c v := by
  constructor
  · rintro ⟨O, hO⟩
    exact ⟨O.toDigraph, O.isOrientationOf_toDigraph, fun v ↦ by simpa using hO v⟩
  · rintro ⟨D, hD, hle⟩
    let O := (NonSinkOrientation.equivDigraphOrientation G).symm ⟨D, hD⟩
    have hOD : O.toDigraph = D :=
      congrArg Subtype.val ((NonSinkOrientation.equivDigraphOrientation G).apply_symm_apply ⟨D, hD⟩)
    exact ⟨O, fun v ↦ by rw [← O.inDegree_toDigraph, hOD]; exact hle v⟩

/-- Decidability of `G.DominatesOrientation` on finite decidable graphs. -/
instance instDecidablePredDominatesOrientation [DecidableEq V] [DecidableRel G.Adj] :
    DecidablePred G.DominatesOrientation :=
  fun c ↦ decidable_of_iff (∃ O : G.NonSinkOrientation, ∀ v : V, O.inDegree v ≤ c v)
    G.dominatesOrientation_iff.symm

/-- Pointwise larger configurations preserve `DominatesOrientation`. -/
theorem dominatesOrientation_mono {G : SimpleGraph (Option V)} {c c' : V → ℕ}
    (hc : G.DominatesOrientation c) (hle : c ≤ c') : G.DominatesOrientation c' :=
  let ⟨O, hO⟩ := hc; ⟨O, fun v ↦ (hO v).trans (hle v)⟩

/-- Adding any non-negative grain vector `d : V → ℕ` preserves `DominatesOrientation`. -/
theorem dominatesOrientation_add_right {G : SimpleGraph (Option V)} {c : V → ℕ}
    (hc : G.DominatesOrientation c) (d : V → ℕ) : G.DominatesOrientation (c + d) :=
  G.dominatesOrientation_mono hc fun v ↦ Nat.le_add_right (c v) (d v)

end NonSinkOrientationFinite

section EdgeCountingSet

variable {V : Type*} (G : SimpleGraph (Option V)) [DecidableRel G.Adj]

/-- Twice the number of undirected edges in the induced non-sink subgraph `G[U]` equals the number
of ordered adjacent pairs in `U ×ˢ U`. -/
theorem card_filter_product_adj_eq_two_mul_card_edges (U : Finset V) :
    ((U ×ˢ U).filter fun p : V × V ↦ G.Adj (some p.1) (some p.2)).card =
      2 * ((G.comap Option.some).induce (U : Set V)).edgeFinset.card := by
  classical
  set H := (G.comap Option.some).induce (U : Set V)
  have h2 : ∑ x : (U : Set V), H.degree x = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ x : (U : Set V),
      H.degree x = ∑ y ∈ U, if G.Adj (some x.val) (some y) then 1 else 0 := by
    intro x
    rw [← H.card_neighborFinset_eq_degree]
    have hite := (Finset.sum_ite_mem (Finset.univ : Finset (U : Set V))
      (H.neighborFinset x) (fun _ ↦ (1 : ℕ))).symm
    rw [Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one] at hite
    rw [hite]
    have hsub :
        (∑ y : (U : Set V), if y ∈ H.neighborFinset x then 1 else 0) =
          ∑ y : (U : Set V), if G.Adj (some x.val) (some y.val) then 1 else 0 :=
      Finset.sum_congr rfl fun y _ ↦ if_congr (H.mem_neighborFinset x y) rfl rfl
    exact hsub.trans (Finset.sum_coe_sort U (fun y ↦ if G.Adj (some x.val) (some y) then 1 else 0))
  calc
    ((U ×ˢ U).filter fun p : V × V ↦ G.Adj (some p.1) (some p.2)).card
      = ∑ p ∈ U ×ˢ U, if G.Adj (some p.1) (some p.2) then 1 else 0 := Finset.card_filter _ _
    _ = ∑ x ∈ U, ∑ y ∈ U, if G.Adj (some x) (some y) then 1 else 0 := Finset.sum_product _ _ _
    _ = ∑ x : (U : Set V), ∑ y ∈ U, if G.Adj (some x.val) (some y) then 1 else 0 :=
          (Finset.sum_coe_sort U _).symm
    _ = ∑ x : (U : Set V), H.degree x := Finset.sum_congr rfl fun x _ ↦ (hdeg x).symm
    _ = 2 * H.edgeFinset.card := h2

private theorem card_filter_product_arc_eq_card_edges (O : G.NonSinkOrientation) (U : Finset V) :
    ((U ×ˢ U).filter fun p : V × V ↦ O.arc p.1 p.2).card =
      ((G.comap Option.some).induce (U : Set V)).edgeFinset.card := by
  have hdouble :
      2 * ((U ×ˢ U).filter fun p : V × V ↦ O.arc p.1 p.2).card =
        ((U ×ˢ U).filter fun p : V × V ↦ G.Adj (some p.1) (some p.2)).card := by
    rw [Finset.card_filter, Finset.sum_product, two_mul]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    have hinner :
        (∑ x ∈ U, ((∑ y ∈ U, if O.arc x y then 1 else 0) + ∑ y ∈ U, if O.arc y x then 1 else 0)) =
          ∑ x ∈ U, ∑ y ∈ U, if G.Adj (some x) (some y) then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ O.ite_arc_add_ite_arc_symm x y
    rw [hinner, ← Finset.sum_product U U
      (fun p : V × V ↦ if G.Adj (some p.1) (some p.2) then 1 else 0), ← Finset.card_filter]
  have hadj := G.card_filter_product_adj_eq_two_mul_card_edges U
  omega

end EdgeCountingSet

section EdgeCountingFintype

variable {V : Type*} {G : SimpleGraph (Option V)} [Fintype V] [DecidableRel G.Adj]

/-- **Induced-subgraph in-degree balance**: for any orientation `O : G.NonSinkOrientation` and any
subset `U : Finset V`, the sum of `O.inDegree` over `U` equals the number of undirected edges of
`G[U]` plus the number of cross arcs entering `U` from `Uᶜ`. -/
theorem NonSinkOrientation.sum_inDegree_eq_card_edges_add_cross [DecidableEq V]
    (O : G.NonSinkOrientation) (U : Finset V) :
    ∑ u ∈ U, O.inDegree u =
      ((G.comap Option.some).induce (U : Set V)).edgeFinset.card +
        ((Uᶜ ×ˢ U).filter fun p : V × V ↦ O.arc p.1 p.2).card := by
  have huniv : (Finset.univ : Finset V) = U ∪ Uᶜ := (Finset.union_compl U).symm
  have hpoint : ∀ u : V, O.inDegree u =
      (∑ x ∈ U, if O.arc x u then 1 else 0) + ∑ x ∈ Uᶜ, if O.arc x u then 1 else 0 := fun u ↦ by
    rw [O.inDegree_def, Finset.card_filter, huniv, Finset.sum_union disjoint_compl_right]
  calc
    ∑ u ∈ U, O.inDegree u
      = ∑ u ∈ U, ((∑ x ∈ U, if O.arc x u then 1 else 0) +
          ∑ x ∈ Uᶜ, if O.arc x u then 1 else 0) := Finset.sum_congr rfl fun u _ ↦ hpoint u
    _ = (∑ x ∈ U, ∑ u ∈ U, if O.arc x u then 1 else 0) +
          ∑ x ∈ Uᶜ, ∑ u ∈ U, if O.arc x u then 1 else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_comm (s := U) (t := U),
            Finset.sum_comm (s := U) (t := Uᶜ)]
    _ = ((U ×ˢ U).filter fun p : V × V ↦ O.arc p.1 p.2).card +
          ((Uᶜ ×ˢ U).filter fun p : V × V ↦ O.arc p.1 p.2).card := by
          rw [Finset.card_filter, Finset.sum_product, Finset.card_filter, Finset.sum_product]
    _ = ((G.comap Option.some).induce (U : Set V)).edgeFinset.card +
          ((Uᶜ ×ˢ U).filter fun p : V × V ↦ O.arc p.1 p.2).card := by
          rw [card_filter_product_arc_eq_card_edges G O U]

/-- For every orientation `O : G.NonSinkOrientation` and subset `U : Finset V`, the number of
edges in `G[U]` is at most `∑ u ∈ U, O.inDegree u`. -/
theorem NonSinkOrientation.card_induce_edgeFinset_le_sum_inDegree
    (O : G.NonSinkOrientation) (U : Finset V) :
    ((G.comap Option.some).induce (U : Set V)).edgeFinset.card ≤ ∑ u ∈ U, O.inDegree u := by
  classical
  have heq := O.sum_inDegree_eq_card_edges_add_cross U
  omega

/-- When no directed arc of `O` enters `U` from `Uᶜ`, the sum of `O.inDegree` over `U` equals the
number of undirected edges in `G[U]`. -/
theorem NonSinkOrientation.sum_inDegree_eq_card_edges_of_forall_not_arc
    (O : G.NonSinkOrientation) {U : Finset V}
    (hcross : ∀ x : V, x ∉ U → ∀ y ∈ U, O.arc x y = false) :
    ∑ u ∈ U, O.inDegree u = ((G.comap Option.some).induce (U : Set V)).edgeFinset.card := by
  classical
  rw [O.sum_inDegree_eq_card_edges_add_cross U]
  have hemp : ((Uᶜ ×ˢ U).filter fun p : V × V ↦ O.arc p.1 p.2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [hcross p.1 (Finset.mem_compl.mp hp1) p.2 hp2]
    exact Bool.false_ne_true
  rw [hemp, Finset.card_empty, add_zero]

end EdgeCountingFintype

/-! ### Domination by `maxStableSandpile` and invariance under stochastic toppling -/

section Invariance

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V] [DecidableRel G.Adj]

/-- **Orientation domination of `maxStableSandpile`**: on a connected sinked graph `G`, the
maximal stable configuration `G.maxStableSandpile hG` dominates an orientation of `G[V]` (obtained
by directing every non-sink edge toward smaller sink distance `G.dist (some ·) none`). -/
theorem dominatesOrientation_maxStableSandpile (hG : G.Connected) :
    G.DominatesOrientation (G.maxStableSandpile hG).val := by
  classical
  set M := Fintype.card V + 1
  let key : V → ℕ := fun w ↦ G.dist (some w) none * M + (Fintype.equivFin V w).val
  have hkey_inj : Function.Injective key := by
    intro u w heq
    have hu_lt : (Fintype.equivFin V u).val < M := Nat.lt_succ_of_lt (Fintype.equivFin V u).isLt
    have hw_lt : (Fintype.equivFin V w).val < M := Nat.lt_succ_of_lt (Fintype.equivFin V w).isLt
    have hmod : key u % M = key w % M := congrArg (· % M) heq
    dsimp only [key] at hmod
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu_lt,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hw_lt] at hmod
    exact (Fintype.equivFin V).injective (Fin.ext hmod)
  let O := NonSinkOrientation.ofInjective G key hkey_inj
  refine ⟨O, fun v ↦ ?_⟩
  rw [G.maxStableSandpile_apply hG v]
  set d := G.dist (some v) none
  have hd_pos : 1 ≤ d := hG.pos_dist_of_ne (Option.some_ne_none v)
  obtain ⟨p, hp_len⟩ := hG.exists_walk_length_eq_dist (some v) none
  have hnil : ¬ p.Nil := fun hn ↦ by have := Walk.Nil.length_eq_zero hn; omega
  set x₀ := p.snd
  have hx₀_mem : x₀ ∈ G.neighborFinset (some v) := (G.mem_neighborFinset _ _).mpr (p.adj_snd hnil)
  have hx₀_dist : G.dist x₀ none ≤ d - 1 := by
    have htail : p.tail.length + 1 = p.length := p.length_tail_add_one hnil
    have hle : G.dist x₀ none ≤ p.tail.length := G.dist_le p.tail
    omega
  let emb : V ↪ Option V := ⟨Option.some, Option.some_injective V⟩
  have hsub :
      (Finset.univ.filter fun u : V ↦ O.arc u v).map emb ⊆
        (G.neighborFinset (some v)).erase x₀ := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨u, hu, rfl⟩
    obtain ⟨hadj, hlt⟩ :=
      (NonSinkOrientation.ofInjective_arc_eq_true_iff key hkey_inj u v).mp
        (Finset.mem_filter.mp hu).2
    rw [Finset.mem_erase, G.mem_neighborFinset]
    refine ⟨fun hux₀ ↦ ?_, hadj.symm⟩
    change some u = x₀ at hux₀
    have hu_dist : G.dist (some u) none + 1 ≤ d := by rw [hux₀]; omega
    have hu_rem : (Fintype.equivFin V u).val < M := Nat.lt_succ_of_lt (Fintype.equivFin V u).isLt
    have hkey_le : key u < key v := calc
      key u < G.dist (some u) none * M + M := Nat.add_lt_add_left hu_rem _
      _ = (G.dist (some u) none + 1) * M := (Nat.succ_mul _ _).symm
      _ ≤ d * M := Nat.mul_le_mul_right M hu_dist
      _ ≤ key v := Nat.le_add_right _ _
    exact lt_asymm hlt hkey_le
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_erase_of_mem hx₀_mem,
    G.card_neighborFinset_eq_degree] at hcard_le
  exact hcard_le

variable [DecidableEq V]

/-- **Invariance of orientation domination under elementary stochastic toppling**: if `c : V → ℕ`
dominates an orientation of `G[V]` and `v : V` is unstable (`G.degree (some v) ≤ c v`), then
`G.stoToppleAt c v b` also dominates an orientation of `G[V]` for every instruction
`b : G.SandpileInstruction v`. -/
theorem dominatesOrientation_of_stoToppleAt {c : V → ℕ} {v : V}
    (hc : G.DominatesOrientation c) (hv : G.degree (some v) ≤ c v)
    (b : G.SandpileInstruction v) :
    G.DominatesOrientation (G.stoToppleAt c v b) := by
  obtain ⟨O, hO⟩ := hc
  let O' : G.NonSinkOrientation :=
    { arc := fun x y ↦
        if x = v then
          if hy : G.Adj (some v) (some y) then
            b ⟨some y, (G.mem_neighborFinset _ _).mpr hy⟩
          else false
        else if y = v then
          if hx : G.Adj (some v) (some x) then
            !b ⟨some x, (G.mem_neighborFinset _ _).mpr hx⟩
          else false
        else O.arc x y
      arc_eq_false_of_not_adj := fun x y hna ↦ by
        by_cases hxv : x = v
        · subst hxv; simp [hna]
        · by_cases hyv : y = v
          · subst hyv; simp [hxv, show ¬ G.Adj (some y) (some x) from fun h ↦ hna h.symm]
          · simp [hxv, hyv, O.arc_eq_false_of_not_adj x y hna]
      arc_antisymm := fun x y hxy ↦ by
        have hne : x ≠ y := fun heq ↦ G.ne_of_adj hxy (congrArg some heq)
        by_cases hxv : x = v
        · subst hxv; simp [hne.symm, hxy]
        · by_cases hyv : y = v
          · subst hyv; simp [hxv, hxy.symm]
          · simp [hxv, hyv, O.arc_antisymm x y hxy] }
  refine ⟨O', fun u ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    rw [G.stoToppleAt_self]
    have harc_v : ∀ x : V, O'.arc x u =
        if hx : G.Adj (some u) (some x) then
          !b ⟨some x, (G.mem_neighborFinset _ _).mpr hx⟩
        else false := fun x ↦ by
      by_cases hxu : x = u
      · subst hxu; simp [O']
      · simp [O', hxu]
    let toNbr : {x : V // O'.arc x u = true} → G.neighborFinset (some u) := fun x ↦
      ⟨some x.val, (G.mem_neighborFinset _ _).mpr (by
        have hx := x.property; rw [harc_v x.val] at hx
        by_contra hna; simp [hna] at hx)⟩
    let emb : {x : V // O'.arc x u = true} ↪ G.neighborFinset (some u) :=
      ⟨toNbr, fun x₁ x₂ heq ↦ Subtype.ext (Option.some_injective V (congrArg Subtype.val heq))⟩
    have hmap_sub :
        (Finset.univ : Finset {x : V // O'.arc x u = true}).map emb ⊆
          Finset.univ.filter (fun y : G.neighborFinset (some u) ↦ !b y) := by
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨x, -, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (!b (toNbr x)) = true
      have hx := x.property; rw [harc_v x.val] at hx
      have hadj : G.Adj (some u) (some x.val) := (G.mem_neighborFinset _ _).mp (toNbr x).property
      dsimp only [toNbr]
      simpa [hadj] using hx
    have hle_false :
        O'.inDegree u ≤ (Finset.univ.filter fun y : G.neighborFinset (some u) ↦ !b y).card := by
      calc
        O'.inDegree u = Fintype.card {x : V // O'.arc x u = true} := (Fintype.card_subtype _).symm
        _ = ((Finset.univ : Finset {x : V // O'.arc x u = true}).map emb).card := by
          rw [Finset.card_map, Finset.card_univ]
        _ ≤ (Finset.univ.filter fun y : G.neighborFinset (some u) ↦ !b y).card :=
          Finset.card_le_card hmap_sub
    have hpart :
        (Finset.univ.filter fun y : G.neighborFinset (some u) ↦ b y).card +
          (Finset.univ.filter fun y : G.neighborFinset (some u) ↦ !b y).card =
            G.degree (some u) := by
      have hdisj : Disjoint (Finset.univ.filter fun y : G.neighborFinset (some u) ↦ b y)
          (Finset.univ.filter fun y : G.neighborFinset (some u) ↦ !b y) :=
        Finset.disjoint_filter.mpr fun y _ h1 h2 ↦ by simp [h1] at h2
      have hunion :
          (Finset.univ.filter fun y : G.neighborFinset (some u) ↦ b y) ∪
            (Finset.univ.filter fun y : G.neighborFinset (some u) ↦ !b y) = Finset.univ := by
        ext y; cases b y <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe,
        G.card_neighborFinset_eq_degree]
    omega
  · rw [G.stoToppleAt_of_ne c b huv]
    have huniv : (Finset.univ : Finset V) = insert v (Finset.univ.erase v) :=
      (Finset.insert_erase (Finset.mem_univ v)).symm
    have hind' : O'.inDegree u =
        (if O'.arc v u then 1 else 0) +
          ((Finset.univ.erase v).filter fun x : V ↦ O.arc x u).card := by
      conv_lhs => rw [O'.inDegree_def, huniv, Finset.filter_insert]
      have hrest :
          ((Finset.univ.erase v).filter fun x : V ↦ O'.arc x u) =
            ((Finset.univ.erase v).filter fun x : V ↦ O.arc x u) :=
        Finset.filter_congr fun x hx ↦ by simp [O', Finset.ne_of_mem_erase hx, huv]
      rw [hrest]
      split_ifs with hvu
      · rw [Finset.card_insert_of_notMem (by simp)]; omega
      · simp
    have hind : ((Finset.univ.erase v).filter fun x : V ↦ O.arc x u).card ≤ O.inDegree u :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v Finset.univ))
    have hv_arc :
        (if O'.arc v u then 1 else 0) =
          if h : G.Adj (some v) (some u) then
            (if b ⟨some u, (G.mem_neighborFinset _ _).mpr h⟩ then 1 else 0)
          else 0 := by by_cases h : G.Adj (some v) (some u) <;> simp [O', h]
    have hOu := hO u
    omega

/-- `DominatesOrientation` is preserved under any legal one-step stack transition
`G.StoStackStep ξ`. -/
theorem dominatesOrientation_of_stoStackStep {ξ : G.InstructionStack}
    {s₁ s₂ : (V → ℕ) × (V → ℕ)} (hc : G.DominatesOrientation s₁.1)
    (hstep : G.StoStackStep ξ s₁ s₂) : G.DominatesOrientation s₂.1 := by
  rcases G.stoStackStep_iff.mp hstep with ⟨v, hv, hc₂, -⟩
  exact hc₂ ▸ G.dominatesOrientation_of_stoToppleAt hc hv (ξ (v, s₁.2 v))

/-- `DominatesOrientation` is preserved along any multi-step instruction-stack reduction
`(c₀, τ₀) →*_ξ (c, τ)`. -/
theorem dominatesOrientation_of_reflTransGen_stoStackStep {ξ : G.InstructionStack}
    {c₀ c τ₀ τ : V → ℕ} (hc₀ : G.DominatesOrientation c₀)
    (h : Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) (c, τ)) :
    G.DominatesOrientation c := by
  have key : ∀ st : (V → ℕ) × (V → ℕ),
      Relation.ReflTransGen (G.StoStackStep ξ) (c₀, τ₀) st → G.DominatesOrientation st.1 := by
    intro st hst
    induction hst with
    | refl => exact hc₀
    | tail _ hstep ih => exact G.dominatesOrientation_of_stoStackStep ih hstep
  exact key (c, τ) h

end Invariance

/-! ### Hakimi's orientation criterion on `G[V]` -/

section HakimiFlip

variable {V : Type*} {G : SimpleGraph (Option V)} [DecidableEq V]

private def NonSinkOrientation.flipArc (O : G.NonSinkOrientation) {u w : V}
    (huw : O.arc u w = true) : G.NonSinkOrientation where
  arc x y :=
    if x = u ∧ y = w then false else if x = w ∧ y = u then true else O.arc x y
  arc_eq_false_of_not_adj x y hna := by
    by_cases h1 : x = u ∧ y = w
    · simp [h1]
    · by_cases h2 : x = w ∧ y = u
      · rcases h2 with ⟨rfl, rfl⟩; exact False.elim (hna (O.adj_of_arc_eq_true huw).symm)
      · simp [h1, h2, O.arc_eq_false_of_not_adj x y hna]
  arc_antisymm x y hxy := by
    have hne : u ≠ w := O.ne_of_arc_eq_true huw
    by_cases h1 : x = u ∧ y = w
    · rcases h1 with ⟨rfl, rfl⟩; simp [hne.symm]
    · by_cases h2 : x = w ∧ y = u
      · rcases h2 with ⟨rfl, rfl⟩; simp [hne]
      · simp [h1, h2, show ¬ (y = u ∧ x = w) from fun ⟨hyu, hxw⟩ ↦ h2 ⟨hxw, hyu⟩,
          show ¬ (y = w ∧ x = u) from fun ⟨hyw, hxu⟩ ↦ h1 ⟨hxu, hyw⟩, O.arc_antisymm x y hxy]

private def ArcWalkLen (O : G.NonSinkOrientation) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | m + 1, x, z => ∃ y : V, O.arc x y = true ∧ ArcWalkLen O m y z

private theorem arcWalkLen_flipArc_or_shorter (O : G.NonSinkOrientation) {u w : V}
    (huw : O.arc u w = true) :
    ∀ (m : ℕ) (a b : V), ArcWalkLen O m a b →
      ArcWalkLen (O.flipArc huw) m a b ∨ ∃ k ≤ m, ArcWalkLen O k u b
  | 0, _, _, hab => Or.inl hab
  | m + 1, a, b, ⟨a', haa', hrest⟩ => by
    by_cases hau : a = u
    · subst hau; exact Or.inr ⟨m + 1, le_rfl, ⟨a', haa', hrest⟩⟩
    · have harc' : (O.flipArc huw).arc a a' = true := by
        by_cases haw : a = w
        · subst haw
          have ha'u : a' ≠ u := fun h ↦ by
            subst h; exact Bool.false_ne_true (O.arc_symm_eq_false_of_arc_eq_true huw ▸ haa')
          simp [NonSinkOrientation.flipArc, hau, ha'u, haa']
        · simp [NonSinkOrientation.flipArc, hau, haw, haa']
      rcases arcWalkLen_flipArc_or_shorter O huw m a' b hrest with hflip | ⟨k, hk, hk_walk⟩
      · exact Or.inl ⟨a', harc', hflip⟩
      · exact Or.inr ⟨k, Nat.le_succ_of_le hk, hk_walk⟩

variable [Fintype V]

private theorem NonSinkOrientation.inDegree_flipArc_source (O : G.NonSinkOrientation) {u w : V}
    (huw : O.arc u w = true) : (O.flipArc huw).inDegree u = O.inDegree u + 1 := by
  have hne : u ≠ w := O.ne_of_arc_eq_true huw
  have hwu : O.arc w u = false := O.arc_symm_eq_false_of_arc_eq_true huw
  have hfilt : (Finset.univ.filter fun x : V ↦ (O.flipArc huw).arc x u) =
      insert w (Finset.univ.filter fun x : V ↦ O.arc x u) := by
    ext x; by_cases hxw : x = w <;> simp [NonSinkOrientation.flipArc, hxw, hne]
  rw [NonSinkOrientation.inDegree_def, NonSinkOrientation.inDegree_def, hfilt,
    Finset.card_insert_of_notMem (by simp [hwu])]

private theorem NonSinkOrientation.inDegree_flipArc_target (O : G.NonSinkOrientation) {u w : V}
    (huw : O.arc u w = true) : (O.flipArc huw).inDegree w + 1 = O.inDegree w := by
  have hne : u ≠ w := O.ne_of_arc_eq_true huw
  have hfilt : insert u (Finset.univ.filter fun x : V ↦ (O.flipArc huw).arc x w) =
      (Finset.univ.filter fun x : V ↦ O.arc x w) := by
    ext x; by_cases hxu : x = u <;> simp [NonSinkOrientation.flipArc, hxu, huw, hne.symm]
  rw [NonSinkOrientation.inDegree_def, NonSinkOrientation.inDegree_def, ← hfilt,
    Finset.card_insert_of_notMem (by simp [NonSinkOrientation.flipArc])]

private theorem NonSinkOrientation.inDegree_flipArc_other (O : G.NonSinkOrientation) {u w z : V}
    (huw : O.arc u w = true) (hzu : z ≠ u) (hzw : z ≠ w) :
    (O.flipArc huw).inDegree z = O.inDegree z := by
  rw [NonSinkOrientation.inDegree_def, NonSinkOrientation.inDegree_def]
  congr 1; ext x; simp [NonSinkOrientation.flipArc, hzu, hzw]

end HakimiFlip

section Hakimi

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V] [DecidableRel G.Adj]

/-- **Hakimi's orientation domination criterion on `G[V]`**: a grain configuration `c : V → ℕ`
dominates an orientation of `G[V]` if and only if every subset `U : Finset V` satisfies
`|E(G[U])| ≤ ∑ u ∈ U, c u`. -/
theorem dominatesOrientation_iff_forall_subset_edge_le_sum (c : V → ℕ) :
    G.DominatesOrientation c ↔
      ∀ U : Finset V,
        ((G.comap Option.some).induce (U : Set V)).edgeFinset.card ≤ ∑ u ∈ U, c u := by
  constructor
  · rintro ⟨O, hO⟩ U
    exact (O.card_induce_edgeFinset_le_sum_inDegree U).trans (Finset.sum_le_sum fun u _ ↦ hO u)
  · intro hsub
    classical
    let excess : G.NonSinkOrientation → ℕ := fun O ↦ ∑ v : V, (O.inDegree v - c v)
    obtain ⟨O₀, -, hO₀_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset G.NonSinkOrientation) excess
        Finset.univ_nonempty
    set E_min := excess O₀
    have hmin : ∀ O : G.NonSinkOrientation, E_min ≤ excess O :=
      fun O ↦ hO₀_min O (Finset.mem_univ O)
    have hwalk_ge :
        ∀ (n : ℕ) (O : G.NonSinkOrientation), excess O = E_min →
          ∀ u v₀ : V, ArcWalkLen O n u v₀ → c v₀ < O.inDegree v₀ → c u ≤ O.inDegree u := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro O hO_eq u v₀ hwalk hv₀
        cases n with
        | zero => rcases hwalk with rfl; omega
        | succ m =>
          rcases hwalk with ⟨w, huw, hwalk_w⟩
          by_contra hu_not
          have hu_lt : O.inDegree u < c u := Nat.lt_of_not_ge hu_not
          rcases arcWalkLen_flipArc_or_shorter O huw m w v₀ hwalk_w with hflip | ⟨k, hk, hk_walk⟩
          · set O' := O.flipArc huw
            have hind_u : O'.inDegree u = O.inDegree u + 1 := O.inDegree_flipArc_source huw
            have hind_w : O'.inDegree w + 1 = O.inDegree w := O.inDegree_flipArc_target huw
            have hex_other : ∀ z : V, z ≠ w → O'.inDegree z - c z = O.inDegree z - c z := by
              intro z hzw
              by_cases hzu : z = u
              · subst hzu; omega
              · rw [O.inDegree_flipArc_other huw hzu hzw]
            have hsum_erase :
                ∑ z ∈ Finset.univ.erase w, (O'.inDegree z - c z) =
                  ∑ z ∈ Finset.univ.erase w, (O.inDegree z - c z) :=
              Finset.sum_congr rfl fun z hz ↦ hex_other z (Finset.ne_of_mem_erase hz)
            have hex_split : ∀ P : G.NonSinkOrientation,
                excess P = (P.inDegree w - c w) +
                  ∑ z ∈ Finset.univ.erase w, (P.inDegree z - c z) :=
              fun P ↦ (Finset.add_sum_erase Finset.univ (fun z ↦ P.inDegree z - c z)
                (Finset.mem_univ w)).symm
            by_cases hcw : c w < O.inDegree w
            · have h1 := hex_split O'; have h2 := hex_split O
              exact Nat.not_le_of_gt (show excess O' < E_min by omega) (hmin O')
            · have h1 := hex_split O'; have h2 := hex_split O
              have hex_eq : excess O' = E_min := by omega
              have hv₀_ne_u : v₀ ≠ u := fun h ↦ by subst h; omega
              have hv₀_ne_w : v₀ ≠ w := fun h ↦ by subst h; omega
              have hv₀' : c v₀ < O'.inDegree v₀ := by
                rw [O.inDegree_flipArc_other huw hv₀_ne_u hv₀_ne_w]; exact hv₀
              have hcw_le := ih m (Nat.lt_succ_self m) O' hex_eq w v₀ hflip hv₀'
              omega
          · have hcu_le := ih k (Nat.lt_succ_of_le hk) O hO_eq u v₀ hk_walk hv₀
            omega
    by_cases hE0 : E_min = 0
    · refine ⟨O₀, fun v ↦ ?_⟩
      have hv0 : O₀.inDegree v - c v = 0 := Finset.sum_eq_zero_iff.mp hE0 v (Finset.mem_univ v)
      omega
    · obtain ⟨v₀, -, hv₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hE0
      have hv₀_gt : c v₀ < O₀.inDegree v₀ := by omega
      let U : Finset V := Finset.univ.filter fun u : V ↦ ∃ n : ℕ, ArcWalkLen O₀ n u v₀
      have hv₀_mem : v₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, 0, rfl⟩
      have hU_ge : ∀ u ∈ U, c u ≤ O₀.inDegree u := fun u hu ↦
        let ⟨n, hn⟩ := (Finset.mem_filter.mp hu).2; hwalk_ge n O₀ rfl u v₀ hn hv₀_gt
      have hcross : ∀ x : V, x ∉ U → ∀ y ∈ U, O₀.arc x y = false := by
        intro x hxU y hyU
        by_contra hxy_ne
        obtain ⟨n, hn⟩ := (Finset.mem_filter.mp hyU).2
        exact hxU (Finset.mem_filter.mpr
          ⟨Finset.mem_univ x, n + 1, y, Bool.eq_true_of_not_eq_false hxy_ne, hn⟩)
      have hsum_lt : ∑ u ∈ U, c u < ∑ u ∈ U, O₀.inDegree u :=
        Finset.sum_lt_sum hU_ge ⟨v₀, hv₀_mem, hv₀_gt⟩
      rw [O₀.sum_inDegree_eq_card_edges_of_forall_not_arc hcross] at hsum_lt
      exact False.elim (Nat.not_le_of_gt hsum_lt (hsub U))

/-- Ordered-pair formulation of Hakimi's orientation domination criterion on `G[V]`. -/
theorem dominatesOrientation_iff_forall_subset_two_mul_le (c : V → ℕ) :
    G.DominatesOrientation c ↔
      ∀ U : Finset V,
        ((U ×ˢ U).filter fun p : V × V ↦ G.Adj (some p.1) (some p.2)).card ≤
          2 * ∑ u ∈ U, c u := by
  rw [G.dominatesOrientation_iff_forall_subset_edge_le_sum]
  refine forall_congr' fun U ↦ ?_
  rw [G.card_filter_product_adj_eq_two_mul_card_edges U]
  omega

end Hakimi

/-! ### Parent-tree drainage and three-way characterization of `IsStoRecurrent` -/

section DrainageHelpers

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private def applyInstList (v : V) : (V → ℕ) → List (G.SandpileInstruction v) → V → ℕ
  | x, [] => x
  | x, b :: bs => applyInstList v (G.stoToppleAt x v b) bs

private def ValidInstList (v : V) : (V → ℕ) → List (G.SandpileInstruction v) → Prop
  | _, [] => True
  | x, b :: bs => G.degree (some v) ≤ x v ∧ ValidInstList v (G.stoToppleAt x v b) bs

private def ReachAtVertex (v : V) (x y : V → ℕ) : Prop :=
  ∃ L : List (G.SandpileInstruction v), ValidInstList G v x L ∧ applyInstList G v x L = y

private theorem reachAtVertex_refl (v : V) (x : V → ℕ) : ReachAtVertex G v x x :=
  ⟨[], trivial, rfl⟩

private theorem reachAtVertex_step {v : V} {x : V → ℕ} (hv : G.degree (some v) ≤ x v)
    (b : G.SandpileInstruction v) : ReachAtVertex G v x (G.stoToppleAt x v b) :=
  ⟨[b], ⟨hv, trivial⟩, rfl⟩

private theorem applyInstList_append (v : V) (L₁ L₂ : List (G.SandpileInstruction v)) :
    ∀ x : V → ℕ,
      applyInstList G v x (L₁ ++ L₂) = applyInstList G v (applyInstList G v x L₁) L₂ := by
  induction L₁ with
  | nil => exact fun _ ↦ rfl
  | cons b _ ih => exact fun x ↦ ih (G.stoToppleAt x v b)

private theorem validInstList_append (v : V) (L₁ L₂ : List (G.SandpileInstruction v)) :
    ∀ x : V → ℕ, ValidInstList G v x L₁ → ValidInstList G v (applyInstList G v x L₁) L₂ →
      ValidInstList G v x (L₁ ++ L₂) := by
  induction L₁ with
  | nil => exact fun _ _ h₂ ↦ h₂
  | cons b _ ih => exact fun x ⟨hv, h₁⟩ h₂ ↦ ⟨hv, ih (G.stoToppleAt x v b) h₁ h₂⟩

private theorem reachAtVertex_trans {v : V} {x y z : V → ℕ}
    (hxy : ReachAtVertex G v x y) (hyz : ReachAtVertex G v y z) : ReachAtVertex G v x z := by
  rcases hxy with ⟨L₁, hV₁, rfl⟩; rcases hyz with ⟨L₂, hV₂, rfl⟩
  exact ⟨L₁ ++ L₂, validInstList_append G v L₁ L₂ x hV₁ hV₂, applyInstList_append G v L₁ L₂ x⟩

private theorem exists_reflTransGen_of_reachAtVertex {x₀ x y τ : V → ℕ} {v : V}
    {ξ : G.InstructionStack}
    (hreach : Relation.ReflTransGen (G.StoStackStep ξ) (x₀, 0) (x, τ))
    (hτv : τ v = 0) (hvy : ReachAtVertex G v x y) :
    ∃ (ξ' : G.InstructionStack) (τ' : V → ℕ),
      Relation.ReflTransGen (G.StoStackStep ξ') (x₀, 0) (y, τ') ∧
      ∀ w : V, w ≠ v → τ' w = τ w := by
  rcases hvy with ⟨L, hValid, rfl⟩
  let ξ' : G.InstructionStack := fun q ↦
    if h : q.1 = v then h ▸ (L[q.2]?.getD (fun _ ↦ false)) else ξ q
  have hprefix : Relation.ReflTransGen (G.StoStackStep ξ') (x₀, 0) (x, τ) :=
    G.reflTransGen_stoStackStep_congr hreach fun w k _ hk ↦ by
      have hwv : w ≠ v := fun h ↦ by subst h; omega
      simp [ξ', hwv]
  have hrun : ∀ (idx : ℕ) (M : List (G.SandpileInstruction v)) (z : V → ℕ),
      ValidInstList G v z M → (∀ m < M.length, L[idx + m]? = M[m]?) →
      Relation.ReflTransGen (G.StoStackStep ξ')
        (z, τ + Pi.single v idx)
        (applyInstList G v z M, τ + Pi.single v (idx + M.length)) := by
    intro idx M
    induction M generalizing idx with
    | nil => intro z _ _; simp [applyInstList, Relation.ReflTransGen.refl]
    | cons b bs ih =>
      intro z ⟨hz, hVbs⟩ hget
      have hτ_at_v : (τ + Pi.single v idx : V → ℕ) v = idx := by simp [hτv]
      have hslot : ξ' (v, (τ + Pi.single v idx : V → ℕ) v) = b := by
        rw [hτ_at_v]
        have h0 : L[idx]? = some b := by simpa using hget 0 (Nat.zero_lt_succ bs.length)
        simp [ξ', h0]
      have hstep : G.StoStackStep ξ' (z, τ + Pi.single v idx)
          (G.stoToppleAt z v b, τ + Pi.single v (idx + 1)) := by
        rw [G.stoStackStep_iff]
        refine ⟨v, hz, by dsimp only; rw [hslot], ?_⟩
        ext w; by_cases hwv : w = v <;> simp [hwv, add_assoc]
      have htail := ih (idx + 1) (G.stoToppleAt z v b) hVbs fun m hm ↦ by
        rw [Nat.add_assoc idx 1 m, Nat.one_add m]
        exact hget (m + 1) (Nat.succ_lt_succ hm)
      rw [List.length_cons, show idx + (bs.length + 1) = (idx + 1) + bs.length by omega]
      exact Relation.ReflTransGen.head hstep htail
  have hsteps := hrun 0 L x hValid (fun _ _ ↦ by simp)
  simp only [Pi.single_zero, add_zero, zero_add] at hsteps
  exact ⟨ξ', τ + Pi.single v L.length, hprefix.trans hsteps, fun w hwv ↦ by simp [hwv]⟩

private def singleNeighborInst (v : V) (z : Option V) : G.SandpileInstruction v :=
  fun x ↦ decide (x.val = z)

private theorem stoToppleAt_singleNeighborInst_self (c : V → ℕ) (v : V) {z : Option V}
    (hz : z ∈ G.neighborFinset (some v)) :
    G.stoToppleAt c v (singleNeighborInst G v z) v = c v - 1 := by
  rw [G.stoToppleAt_self]
  have heq : (Finset.univ.filter fun x : G.neighborFinset (some v) ↦
      singleNeighborInst G v z x) = {⟨z, hz⟩} := by
    ext x; simp [singleNeighborInst, Subtype.ext_iff]
  rw [heq, Finset.card_singleton]

private theorem stoToppleAt_singleNeighborInst_of_ne (c : V → ℕ) {v u : V} (huv : u ≠ v)
    {z : Option V} (hz : z ∈ G.neighborFinset (some v)) :
    G.stoToppleAt c v (singleNeighborInst G v z) u = c u + if some u = z then 1 else 0 := by
  rw [G.stoToppleAt_of_ne c _ huv]
  by_cases huz : some u = z
  · subst huz
    have hadj : G.Adj (some v) (some u) := (G.mem_neighborFinset _ _).mp hz
    simp [singleNeighborInst, hadj]
  · by_cases hadj : G.Adj (some v) (some u) <;> simp [singleNeighborInst, huz, hadj]

private def subsetNeighborInst (v : V) (A : Finset (Option V)) : G.SandpileInstruction v :=
  fun x ↦ decide (x.val ∈ A)

private theorem stoToppleAt_subsetNeighborInst_self (c : V → ℕ) (v : V) {A : Finset (Option V)}
    (hA : A ⊆ G.neighborFinset (some v)) :
    G.stoToppleAt c v (subsetNeighborInst G v A) v = c v - A.card := by
  rw [G.stoToppleAt_self]
  let emb : (G.neighborFinset (some v)) ↪ Option V := ⟨Subtype.val, Subtype.val_injective⟩
  have hcard : (Finset.univ.filter fun x : G.neighborFinset (some v) ↦
      subsetNeighborInst G v A x).card = A.card := by
    rw [← Finset.card_map emb]
    congr 1; ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, subsetNeighborInst,
      decide_eq_true_eq, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hxA, hxy⟩ ↦ hxy ▸ hxA, fun hyA ↦ ⟨⟨y, hA hyA⟩, hyA, rfl⟩⟩
  rw [hcard]

private theorem stoToppleAt_subsetNeighborInst_of_ne (c : V → ℕ) {v u : V} (huv : u ≠ v)
    {A : Finset (Option V)} (hA : A ⊆ G.neighborFinset (some v)) :
    G.stoToppleAt c v (subsetNeighborInst G v A) u = c u + if some u ∈ A then 1 else 0 := by
  rw [G.stoToppleAt_of_ne c _ huv]
  by_cases huA : some u ∈ A
  · have hadj : G.Adj (some v) (some u) := (G.mem_neighborFinset _ _).mp (hA huA)
    simp [subsetNeighborInst, huA, hadj]
  · by_cases hadj : G.Adj (some v) (some u) <;> simp [subsetNeighborInst, huA, hadj]

private theorem reachAtVertex_single_finset (v : V) :
    ∀ (R : Finset (Option V)), R ⊆ G.neighborFinset (some v) →
      ∀ x : V → ℕ, G.degree (some v) + R.card ≤ x v →
        ∃ x₁ : V → ℕ, ReachAtVertex G v x x₁ ∧ x₁ v = x v - R.card ∧
          ∀ u : V, u ≠ v → x₁ u = x u + if some u ∈ R then 1 else 0 := by
  intro R
  induction R using Finset.induction_on with
  | empty => exact fun _ x _ ↦ ⟨x, reachAtVertex_refl G v x, by simp, fun _ _ ↦ by simp⟩
  | @insert z R' hzR' ih =>
    intro hR x hx
    have hz_mem : z ∈ G.neighborFinset (some v) := hR (Finset.mem_insert_self z R')
    have hcard_ins : (insert z R').card = R'.card + 1 := Finset.card_insert_of_notMem hzR'
    have hx_deg : G.degree (some v) ≤ x v := by omega
    let y := G.stoToppleAt x v (singleNeighborInst G v z)
    have hyv : y v = x v - 1 := stoToppleAt_singleNeighborInst_self G x v hz_mem
    obtain ⟨x₁, hreach₁, hx₁v, hx₁u⟩ := ih ((Finset.subset_insert z R').trans hR) y (by omega)
    refine ⟨x₁, reachAtVertex_trans G (reachAtVertex_step G hx_deg _) hreach₁, by omega,
      fun u huv ↦ ?_⟩
    rw [hx₁u u huv]
    dsimp only [y]
    rw [stoToppleAt_singleNeighborInst_of_ne G x huv hz_mem]
    by_cases huz : some u = z
    · subst huz; simp [hzR']
    · simp [huz]

private theorem reachAtVertex_repeat_single (v : V) {p_k : Option V}
    (hp_k : p_k ∈ G.neighborFinset (some v)) :
    ∀ (m : ℕ) (x : V → ℕ), G.degree (some v) + m ≤ x v →
      ∃ x₂ : V → ℕ, ReachAtVertex G v x x₂ ∧ x₂ v = x v - m ∧
        ∀ u : V, u ≠ v → x₂ u = x u + if some u = p_k then m else 0 := by
  intro m
  induction m with
  | zero => exact fun x _ ↦ ⟨x, reachAtVertex_refl G v x, by simp, fun _ _ ↦ by simp⟩
  | succ m ih =>
    intro x hx
    have hx_deg : G.degree (some v) ≤ x v := by omega
    let y := G.stoToppleAt x v (singleNeighborInst G v p_k)
    have hyv : y v = x v - 1 := stoToppleAt_singleNeighborInst_self G x v hp_k
    obtain ⟨x₂, hreach₂, hx₂v, hx₂u⟩ := ih y (by omega)
    refine ⟨x₂, reachAtVertex_trans G (reachAtVertex_step G hx_deg _) hreach₂, by omega,
      fun u huv ↦ ?_⟩
    rw [hx₂u u huv]
    dsimp only [y]
    rw [stoToppleAt_singleNeighborInst_of_ne G x huv hp_k]
    by_cases hup : some u = p_k
    · simp only [hup, ↓reduceIte]; omega
    · simp [hup]

/-- Partition and cardinality balance of `G.neighborFinset (some (u ⟨k, hk1⟩))` into settled
outgoing arcs `S_k`, settled incoming arcs `I_lt`, and future/sink neighbors `F_k`. -/
private theorem drainage_neighbor_partition (O : G.NonSinkOrientation)
    (u : Fin (Fintype.card V) ≃ V) {k : ℕ} (hk1 : k + 1 ≤ Fintype.card V) :
    let v := u ⟨k, hk1⟩
    let S_k := (G.neighborFinset (some v)).filter fun z ↦
      ∃ i : Fin (Fintype.card V), i.val < k ∧ z = some (u i) ∧ O.arc v (u i) = true
    let I_lt := (G.neighborFinset (some v)).filter fun z ↦
      ∃ i : Fin (Fintype.card V), i.val < k ∧ z = some (u i) ∧ O.arc (u i) v = true
    let F_k := (G.neighborFinset (some v)).filter fun z ↦
      z = none ∨ ∃ j : Fin (Fintype.card V), k < j.val ∧ z = some (u j)
    let I_gt := (Finset.univ.filter fun j : Fin (Fintype.card V) ↦
      k + 1 ≤ j.val ∧ O.arc (u j) v = true).card
    Disjoint S_k F_k ∧
      (∀ {i : Fin (Fintype.card V)}, i.val < k → some (u i) ∉ F_k) ∧
      S_k.card + I_lt.card + F_k.card = G.degree (some v) ∧
      I_lt.card + I_gt = O.inDegree v := by
  let kFin : Fin (Fintype.card V) := ⟨k, hk1⟩
  let v := u kFin
  let S_k := (G.neighborFinset (some v)).filter fun z ↦
    ∃ i : Fin (Fintype.card V), i.val < k ∧ z = some (u i) ∧ O.arc v (u i) = true
  let I_lt := (G.neighborFinset (some v)).filter fun z ↦
    ∃ i : Fin (Fintype.card V), i.val < k ∧ z = some (u i) ∧ O.arc (u i) v = true
  let F_k := (G.neighborFinset (some v)).filter fun z ↦
    z = none ∨ ∃ j : Fin (Fintype.card V), k < j.val ∧ z = some (u j)
  have hdisj_SI : Disjoint S_k I_lt := Finset.disjoint_left.mpr fun z hzS hzI ↦ by
    rcases (Finset.mem_filter.mp hzS).2 with ⟨i₁, -, rfl, harc₁⟩
    rcases (Finset.mem_filter.mp hzI).2 with ⟨i₂, -, heq, harc₂⟩
    obtain rfl : i₁ = i₂ := u.injective (Option.some_injective V heq)
    exact Bool.false_ne_true (O.arc_symm_eq_false_of_arc_eq_true harc₁ ▸ harc₂)
  have hnot_F_of_lt : ∀ {i : Fin (Fintype.card V)}, i.val < k → some (u i) ∉ F_k := by
    intro i hi hF
    rcases (Finset.mem_filter.mp hF).2 with hnone | ⟨j, hj, heq⟩
    · exact Option.some_ne_none _ hnone
    · obtain rfl : i = j := u.injective (Option.some_injective V heq); omega
  have hdisj_SF : Disjoint S_k F_k := Finset.disjoint_left.mpr fun z hzS hzF ↦ by
    rcases (Finset.mem_filter.mp hzS).2 with ⟨i, hi, rfl, -⟩; exact hnot_F_of_lt hi hzF
  have hdisj_IF : Disjoint I_lt F_k := Finset.disjoint_left.mpr fun z hzI hzF ↦ by
    rcases (Finset.mem_filter.mp hzI).2 with ⟨i, hi, rfl, -⟩; exact hnot_F_of_lt hi hzF
  have hunion_nbr : S_k ∪ I_lt ∪ F_k = G.neighborFinset (some v) := by
    ext z; simp only [Finset.mem_union]
    refine ⟨fun h ↦ by rcases h with ((hz | hz) | hz) <;> exact (Finset.mem_filter.mp hz).1,
      fun hz ↦ ?_⟩
    cases z with
    | none => exact Or.inr (Finset.mem_filter.mpr ⟨hz, Or.inl rfl⟩)
    | some w =>
      let idx := u.symm w
      have hw : w = u idx := (u.apply_symm_apply w).symm
      have hadj : G.Adj (some v) (some (u idx)) := hw ▸ (G.mem_neighborFinset _ _).mp hz
      have hne_k : idx.val ≠ k := fun heq ↦ by
        have hidx_eq : idx = kFin := Fin.ext heq
        exact G.ne_of_adj hadj (congrArg (fun j ↦ some (u j)) hidx_eq).symm
      rcases lt_or_gt_of_ne hne_k with hlt | hgt
      · have hanti_arc := O.arc_antisymm v (u idx) hadj
        cases harc : O.arc v (u idx)
        · rw [harc] at hanti_arc
          exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hz, idx, hlt, congrArg some hw, hanti_arc⟩))
        · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hz, idx, hlt, congrArg some hw, harc⟩))
      · exact Or.inr (Finset.mem_filter.mpr ⟨hz, Or.inr ⟨idx, hgt, congrArg some hw⟩⟩)
  have hdeg_part : S_k.card + I_lt.card + F_k.card = G.degree (some v) := by
    rw [← Finset.card_union_of_disjoint hdisj_SI,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_SF, hdisj_IF⟩),
      hunion_nbr, G.card_neighborFinset_eq_degree]
  let I_lt_idx := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.val < k ∧ O.arc (u i) v = true
  let I_gt_idx := Finset.univ.filter fun j : Fin (Fintype.card V) ↦
    k + 1 ≤ j.val ∧ O.arc (u j) v = true
  have hind_part : I_lt.card + I_gt_idx.card = O.inDegree v := by
    let embOpt : Fin (Fintype.card V) ↪ Option V :=
      ⟨fun i ↦ some (u i), fun i₁ i₂ h ↦ u.injective (Option.some_injective V h)⟩
    have hI_lt_eq : I_lt_idx.map embOpt = I_lt := by
      ext z; simp only [I_lt_idx, I_lt, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, embOpt]
      exact ⟨fun ⟨i, ⟨hik, harc⟩, h⟩ ↦
        h ▸ ⟨(G.mem_neighborFinset _ _).mpr (O.adj_of_arc_eq_true harc).symm, i, hik, rfl, harc⟩,
        fun ⟨_, i, hik, hz, harc⟩ ↦ ⟨i, ⟨hik, harc⟩, hz.symm⟩⟩
    have hdisj_idx : Disjoint I_lt_idx I_gt_idx := Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
      have := (Finset.mem_filter.mp hi₁).2.1; have := (Finset.mem_filter.mp hi₂).2.1; omega
    have hunion_idx : (I_lt_idx ∪ I_gt_idx).map u.toEmbedding =
        Finset.univ.filter (fun w : V ↦ O.arc w v = true) := by
      ext w; simp only [Finset.mem_map, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Equiv.toEmbedding_apply, I_lt_idx, I_gt_idx]
      refine ⟨fun ⟨i, h, hw⟩ ↦ hw ▸ h.elim And.right And.right, fun harc ↦ ?_⟩
      refine ⟨u.symm w, ?_, u.apply_symm_apply w⟩
      have harc' : O.arc (u (u.symm w)) v = true := by rwa [u.apply_symm_apply]
      have hne_k : (u.symm w).val ≠ k := fun heq ↦ by
        have hvv : u (u.symm w) = v := congrArg u (Fin.ext heq)
        rw [hvv, O.arc_self v] at harc'
        exact Bool.false_ne_true harc'
      exact (lt_or_gt_of_ne hne_k).imp (fun h ↦ ⟨h, harc'⟩) (fun h ↦ ⟨h, harc'⟩)
    rw [← hI_lt_eq, Finset.card_map, ← Finset.card_union_of_disjoint hdisj_idx,
      ← Finset.card_map u.toEmbedding, hunion_idx, O.inDegree_def]
  exact ⟨hdisj_SF, hnot_F_of_lt, hdeg_part, hind_part⟩

/-- Single-stage vertex drainage lemma: given an orientation `O` dominated by stable `c`, a
sink-distance antitone numbering `u : Fin (Fintype.card V) ≃ V`, and configuration `x` satisfying
the stage-`k` invariant, toppling `u ⟨k, hk⟩` alone advances the invariant to stage `k + 1`. -/
private theorem exists_drainage_stage_step (hG : G.Connected) {c : G.StableSandpile}
    {O : G.NonSinkOrientation} (hO : ∀ w : V, O.inDegree w ≤ c w)
    (u : Fin (Fintype.card V) ≃ V)
    (hu_anti : Antitone (fun i : Fin (Fintype.card V) ↦ G.dist (some (u i)) none))
    {k : ℕ} (hk1 : k + 1 ≤ Fintype.card V) (x : V → ℕ)
    (hx_lt : ∀ i : Fin (Fintype.card V), i.val < k →
      x (u i) + (Finset.univ.filter fun j : Fin (Fintype.card V) ↦
        k ≤ j.val ∧ O.arc (u j) (u i)).card = c (u i))
    (hx_ge : ∀ j : Fin (Fintype.card V), k ≤ j.val → 2 * G.degree (some (u j)) ≤ x (u j)) :
    ∃ x' : V → ℕ,
      ReachAtVertex G (u ⟨k, hk1⟩) x x' ∧
      (∀ i : Fin (Fintype.card V), i.val < k + 1 →
        x' (u i) + (Finset.univ.filter fun j : Fin (Fintype.card V) ↦
          k + 1 ≤ j.val ∧ O.arc (u j) (u i)).card = c (u i)) ∧
      (∀ j : Fin (Fintype.card V), k + 1 ≤ j.val → 2 * G.degree (some (u j)) ≤ x' (u j)) := by
  let kFin : Fin (Fintype.card V) := ⟨k, hk1⟩
  let v := u kFin
  have hv_ge : 2 * G.degree (some v) ≤ x v := hx_ge kFin le_rfl
  set d_v := G.dist (some v) none
  have hd_pos : 1 ≤ d_v := hG.pos_dist_of_ne (Option.some_ne_none v)
  obtain ⟨pw, hpw_len⟩ := hG.exists_walk_length_eq_dist (some v) none
  have hpw_nil : ¬ pw.Nil := fun hn ↦ by have := Walk.Nil.length_eq_zero hn; omega
  set p_k := pw.snd
  have hp_k_mem : p_k ∈ G.neighborFinset (some v) :=
    (G.mem_neighborFinset _ _).mpr (pw.adj_snd hpw_nil)
  have hp_k_ne_le : ∀ i : Fin (Fintype.card V), i.val ≤ k → some (u i) ≠ p_k := by
    intro i hik heq
    have htail : pw.tail.length + 1 = pw.length := pw.length_tail_add_one hpw_nil
    have hle : G.dist p_k none ≤ pw.tail.length := G.dist_le pw.tail
    have hik_fin : i ≤ kFin := Fin.mk_le_mk.mpr hik
    have hanti : d_v ≤ G.dist (some (u i)) none := hu_anti hik_fin
    rw [heq] at hanti; omega
  let S_k := (G.neighborFinset (some v)).filter fun z ↦
    ∃ i : Fin (Fintype.card V), i.val < k ∧ z = some (u i) ∧ O.arc v (u i) = true
  let I_lt := (G.neighborFinset (some v)).filter fun z ↦
    ∃ i : Fin (Fintype.card V), i.val < k ∧ z = some (u i) ∧ O.arc (u i) v = true
  let F_k := (G.neighborFinset (some v)).filter fun z ↦
    z = none ∨ ∃ j : Fin (Fintype.card V), k < j.val ∧ z = some (u j)
  let remIn (m : ℕ) (i : Fin (Fintype.card V)) : ℕ :=
    (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ m ≤ j.val ∧ O.arc (u j) (u i)).card
  set I_gt := remIn (k + 1) kFin
  have hpart_all := drainage_neighbor_partition G O u hk1
  change Disjoint S_k F_k ∧ (∀ {i : Fin (Fintype.card V)}, i.val < k → some (u i) ∉ F_k) ∧
    (S_k.card + I_lt.card + F_k.card = G.degree (some v)) ∧
    (I_lt.card + I_gt = O.inDegree v) at hpart_all
  rcases hpart_all with ⟨hdisj_SF, hnot_F_of_lt, hdeg_part, hind_part⟩
  have hcv_ge : O.inDegree v ≤ c.val v := hO v
  have hcv_lt : c.val v < G.degree (some v) := c.property v
  set t_k := c.val v - I_gt
  set Δ_k := G.degree (some v) - t_k
  set s' := min Δ_k S_k.card
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq (s := S_k) (n := s')
    (Nat.min_le_right Δ_k S_k.card)
  obtain ⟨F', hF'_sub, hF'_card⟩ := Finset.exists_subset_card_eq (s := F_k) (n := Δ_k - s')
    (by omega)
  let R_k := S_k \ S'
  have hR_sub : R_k ⊆ G.neighborFinset (some v) :=
    Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hR_card_le : R_k.card ≤ G.degree (some v) :=
    (Finset.card_le_card hR_sub).trans (le_of_eq (G.card_neighborFinset_eq_degree _))
  obtain ⟨x₁, hreach₁, hx₁v, hx₁u⟩ := reachAtVertex_single_finset G v R_k hR_sub x (by omega)
  set m := x₁ v - G.degree (some v)
  obtain ⟨x₂, hreach₂, hx₂v, hx₂u⟩ :=
    reachAtVertex_repeat_single G v hp_k_mem m x₁ (by omega)
  let A := S' ∪ F'
  have hA_sub : A ⊆ G.neighborFinset (some v) :=
    Finset.union_subset (hS'_sub.trans (Finset.filter_subset _ _))
      (hF'_sub.trans (Finset.filter_subset _ _))
  have hA_card : A.card = Δ_k := by
    rw [Finset.card_union_of_disjoint (hdisj_SF.mono hS'_sub hF'_sub), hS'_card, hF'_card]; omega
  let x₃ := G.stoToppleAt x₂ v (subsetNeighborInst G v A)
  have hx₂v_deg : x₂ v = G.degree (some v) := by omega
  refine ⟨x₃, reachAtVertex_trans G (reachAtVertex_trans G hreach₁ hreach₂)
    (reachAtVertex_step G (le_of_eq hx₂v_deg.symm) _), ?_, ?_⟩
  · intro i hik1
    by_cases hik : i.val = k
    · have hik_eq : i = kFin := Fin.ext hik
      subst hik_eq
      change G.stoToppleAt x₂ v (subsetNeighborInst G v A) v + I_gt = c.val v
      rw [stoToppleAt_subsetNeighborInst_self G x₂ v hA_sub, hx₂v_deg, hA_card]; omega
    · have hi_lt : i.val < k := by omega
      have hi_ne : u i ≠ v := fun h ↦ hik (congrArg Fin.val (u.injective h))
      have hi_not_F : some (u i) ∉ F' := fun h ↦ hnot_F_of_lt hi_lt (hF'_sub h)
      have hi_mem_S_iff : some (u i) ∈ S_k ↔ O.arc v (u i) = true := by
        simp only [S_k, Finset.mem_filter, G.mem_neighborFinset]
        constructor
        · rintro ⟨-, i', -, heq, harc⟩
          exact u.injective (Option.some_injective V heq) ▸ harc
        · exact fun harc ↦ ⟨O.adj_of_arc_eq_true harc, i, hi_lt, rfl, harc⟩
      have hsplit_S :
          (if some (u i) ∈ R_k then 1 else 0) + (if some (u i) ∈ A then 1 else 0) =
            if O.arc v (u i) then 1 else 0 := by
        have hA_iff : some (u i) ∈ A ↔ some (u i) ∈ S' := by simp [A, hi_not_F]
        by_cases hS : some (u i) ∈ S_k
        · by_cases hS' : some (u i) ∈ S' <;>
            simp [R_k, hS, hS', hA_iff, hi_mem_S_iff.mp hS]
        · simp [R_k, hS, hA_iff, show some (u i) ∉ S' from fun h ↦ hS (hS'_sub h),
            show ¬ (O.arc v (u i) = true) from fun h ↦ hS (hi_mem_S_iff.mpr h)]
      have hx₃_ui : x₃ (u i) = x (u i) + if O.arc v (u i) then 1 else 0 := by
        dsimp only [x₃]
        rw [stoToppleAt_subsetNeighborInst_of_ne G x₂ hi_ne hA_sub,
          hx₂u (u i) hi_ne, hx₁u (u i) hi_ne]
        simp only [hp_k_ne_le i (le_of_lt hi_lt), ↓reduceIte, add_zero, add_assoc, hsplit_S]
      have hrem_split : remIn k i = (if O.arc v (u i) then 1 else 0) + remIn (k + 1) i := by
        dsimp only [remIn]
        rw [Finset.card_filter, Finset.card_filter,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kFin)]
        have herase :
            (∑ j ∈ Finset.univ.erase kFin, if k ≤ j.val ∧ O.arc (u j) (u i) then 1 else 0) =
              ∑ j : Fin (Fintype.card V), if k + 1 ≤ j.val ∧ O.arc (u j) (u i) then 1 else 0 := by
          rw [← Finset.add_sum_erase Finset.univ
            (fun j : Fin (Fintype.card V) ↦ if k + 1 ≤ j.val ∧ O.arc (u j) (u i) then 1 else 0)
            (Finset.mem_univ kFin)]
          have hk0 : (if k + 1 ≤ kFin.val ∧ O.arc (u kFin) (u i) then 1 else 0) = 0 := by
            simp [kFin]
          rw [hk0, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j.val ≠ k := fun heq ↦ Finset.ne_of_mem_erase hj (Fin.ext heq)
          have hiff : k ≤ j.val ↔ k + 1 ≤ j.val := by omega
          simp only [hiff]
        rw [herase]
        simp [kFin, v]
      have hprev : x (u i) + remIn k i = c.val (u i) := hx_lt i hi_lt
      change x₃ (u i) + remIn (k + 1) i = c.val (u i)
      omega
  · intro j hj
    have hj_ne : u j ≠ v := fun h ↦ by
      have : j.val = k := congrArg Fin.val (u.injective h); omega
    have hprev_ge := hx_ge j (by omega)
    have h₁ := hx₁u (u j) hj_ne
    have h₂ := hx₂u (u j) hj_ne
    have h₃ : x₃ (u j) = x₂ (u j) + if some (u j) ∈ A then 1 else 0 :=
      stoToppleAt_subsetNeighborInst_of_ne G x₂ hj_ne hA_sub
    omega

end DrainageHelpers

section StoRecCharacterization

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [Nonempty V]

/-- Every stochastically recurrent configuration `c : G.StableSandpile` dominates an orientation of
`G[V]`. -/
theorem dominatesOrientation_of_isStoRecurrent {hG : G.Connected} {p : ℝ} {hp : p ∈ Set.Ioo 0 1}
    {c : G.StableSandpile} (hc : G.IsStoRecurrent hG p hp c) :
    G.DominatesOrientation c.val := by
  obtain ⟨e, ξ, τ, hreach⟩ := (G.isStoRecurrent_iff_exists_add_stoStackStep hG p hp c).mp hc
  exact G.dominatesOrientation_of_reflTransGen_stoStackStep
    (G.dominatesOrientation_add_right (G.dominatesOrientation_maxStableSandpile hG) e) hreach

/-- **Parent-tree drainage reachability**: every sandpile-stable configuration
`c : G.StableSandpile` that dominates an orientation of `G[V]` is stochastically recurrent for
every `p ∈ (0, 1)`. -/
theorem isStoRecurrent_of_dominatesOrientation (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    {c : G.StableSandpile} (hc : G.DominatesOrientation c.val) :
    G.IsStoRecurrent hG p hp c := by
  obtain ⟨O, hO⟩ := hc
  set N := Fintype.card V
  let e₀ : Fin N ≃ V := (Fintype.equivFin V).symm
  let σ : Equiv.Perm (Fin N) :=
    Tuple.sortDesc (fun i : Fin N ↦ G.dist (some (e₀ i)) none)
  let u : Fin N ≃ V := σ.trans e₀
  have hu_anti : Antitone (fun i : Fin N ↦ G.dist (some (u i)) none) := by
    change Antitone ((fun i : Fin N ↦ G.dist (some (e₀ i)) none) ∘ σ)
    exact Tuple.antitone_sortDesc (fun i : Fin N ↦ G.dist (some (e₀ i)) none)
  let e_add : V → ℕ := fun v ↦ G.degree (some v) + 1
  let x₀ : V → ℕ := (G.maxStableSandpile hG).val + e_add
  have hx₀_eq : ∀ v : V, x₀ v = 2 * G.degree (some v) := fun v ↦ by
    change G.maxStableSandpile hG v + (G.degree (some v) + 1) = 2 * G.degree (some v)
    rw [G.maxStableSandpile_apply hG v]
    have hdeg := G.one_le_degree_some hG v
    omega
  let remIn (k : ℕ) (i : Fin N) : ℕ :=
    (Finset.univ.filter fun j : Fin N ↦ k ≤ j.val ∧ O.arc (u j) (u i)).card
  have hstages :
      ∀ k ≤ N, ∃ (x : V → ℕ) (ξ : G.InstructionStack) (τ : V → ℕ),
        Relation.ReflTransGen (G.StoStackStep ξ) (x₀, 0) (x, τ) ∧
        (∀ j : Fin N, k ≤ j.val → τ (u j) = 0) ∧
        (∀ i : Fin N, i.val < k → x (u i) + remIn k i = c (u i)) ∧
        (∀ j : Fin N, k ≤ j.val → 2 * G.degree (some (u j)) ≤ x (u j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨x₀, G.allTrueStack, 0, .refl, fun _ _ ↦ rfl, fun _ hi ↦ by omega,
        fun j _ ↦ by rw [hx₀_eq]⟩
    | succ k ih =>
      intro hk1
      obtain ⟨x, ξ, τ, hreach, hτ_zero, hx_lt, hx_ge⟩ := ih (Nat.le_of_succ_le hk1)
      obtain ⟨x', hreach_v, hx'_lt, hx'_ge⟩ :=
        exists_drainage_stage_step G hG hO u hu_anti hk1 x hx_lt hx_ge
      obtain ⟨ξ', τ', hreach', hτ'_other⟩ :=
        exists_reflTransGen_of_reachAtVertex G hreach (hτ_zero ⟨k, hk1⟩ le_rfl) hreach_v
      refine ⟨x', ξ', τ', hreach', ?_, hx'_lt, hx'_ge⟩
      intro j hj
      have hj_ne : u j ≠ u ⟨k, hk1⟩ := fun h ↦ by
        have : j.val = k := congrArg Fin.val (u.injective h); omega
      rw [hτ'_other (u j) hj_ne]
      exact hτ_zero j (by omega)
  obtain ⟨x_N, ξ, τ, hreach_N, -, hx_N_eq, -⟩ := hstages N le_rfl
  have hx_N : x_N = c.val := by
    funext w
    set i := u.symm w
    have hrem0 : remIn N i = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj; have := j.isLt; omega
    have hi := hx_N_eq i i.isLt
    rw [hrem0, add_zero, u.apply_symm_apply w] at hi
    exact hi
  rw [hx_N] at hreach_N
  exact (G.isStoRecurrent_iff_exists_add_stoStackStep hG p hp c).mpr ⟨e_add, ξ, τ, hreach_N⟩

/-- **Orientation characterization of stochastic recurrence**: on a finite connected sinked graph
`G` with `Nonempty V`, a stable configuration `c : G.StableSandpile` is stochastically recurrent at
`p ∈ (0, 1)` if and only if `c` dominates an orientation of `G[V]`. -/
theorem isStoRecurrent_iff_dominatesOrientation (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (c : G.StableSandpile) :
    G.IsStoRecurrent hG p hp c ↔ G.DominatesOrientation c.val :=
  ⟨G.dominatesOrientation_of_isStoRecurrent, G.isStoRecurrent_of_dominatesOrientation hG p hp⟩

/-- **Digraph-orientation characterization of stochastic recurrence**: `c : G.StableSandpile` is
stochastically recurrent at `p ∈ (0, 1)` if and only if there exists an orientation `D : Digraph V`
satisfying `D.IsOrientationOf (G.comap Option.some)` and `∀ v, D.inDegree v ≤ c v`. -/
theorem isStoRecurrent_iff_exists_digraph_isOrientationOf (hG : G.Connected) (p : ℝ)
    (hp : p ∈ Set.Ioo 0 1) (c : G.StableSandpile) :
    G.IsStoRecurrent hG p hp c ↔
      ∃ D : Digraph V, D.IsOrientationOf (G.comap Option.some) ∧ ∀ v : V, D.inDegree v ≤ c v :=
  (G.isStoRecurrent_iff_dominatesOrientation hG p hp c).trans
    G.dominatesOrientation_iff_exists_digraph

/-- **Hakimi subgraph-density characterization of stochastic recurrence**: a stable configuration
`c : G.StableSandpile` is stochastically recurrent at `p ∈ (0, 1)` if and only if every subset
`U : Finset V` satisfies `|E(G[U])| ≤ ∑ u ∈ U, c u`. -/
theorem isStoRecurrent_iff_forall_subset_edge_le_sum (hG : G.Connected) (p : ℝ)
    (hp : p ∈ Set.Ioo 0 1) (c : G.StableSandpile) :
    G.IsStoRecurrent hG p hp c ↔
      ∀ U : Finset V,
        ((G.comap Option.some).induce (U : Set V)).edgeFinset.card ≤ ∑ u ∈ U, c u :=
  (G.isStoRecurrent_iff_dominatesOrientation hG p hp c).trans
    (G.dominatesOrientation_iff_forall_subset_edge_le_sum c.val)

/-- Ordered-pair subgraph-density characterization of `IsStoRecurrent`. -/
theorem isStoRecurrent_iff_forall_subset_two_mul_le (hG : G.Connected) (p : ℝ)
    (hp : p ∈ Set.Ioo 0 1) (c : G.StableSandpile) :
    G.IsStoRecurrent hG p hp c ↔
      ∀ U : Finset V,
        ((U ×ˢ U).filter fun p : V × V ↦ G.Adj (some p.1) (some p.2)).card ≤
          2 * ∑ u ∈ U, c u :=
  (G.isStoRecurrent_iff_dominatesOrientation hG p hp c).trans
    (G.dominatesOrientation_iff_forall_subset_two_mul_le c.val)

/-- Every stochastically recurrent configuration `c : G.StableSandpile` holds at least `|E(G[V])|`
total non-sink grains. -/
theorem card_edges_le_sum_of_isStoRecurrent {hG : G.Connected} {p : ℝ} {hp : p ∈ Set.Ioo 0 1}
    {c : G.StableSandpile} (hc : G.IsStoRecurrent hG p hp c) :
    ((G.comap Option.some).induce (Set.univ : Set V)).edgeFinset.card ≤ ∑ u : V, c u := by
  have hU := (G.isStoRecurrent_iff_forall_subset_edge_le_sum hG p hp c).mp hc Finset.univ
  have heq : ((Finset.univ : Finset V) : Set V) = Set.univ := Finset.coe_univ
  have hcard : ∀ (s : Set V) [Fintype ((G.comap Option.some).induce s).edgeSet],
      ((G.comap Option.some).induce s).edgeFinset.card =
        Nat.card ((G.comap Option.some).induce s).edgeSet :=
    fun s _ ↦ by rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  rw [hcard, ← heq, ← hcard]
  exact hU

end StoRecCharacterization

/-! ### Strictness witness `DetRec(K₄) ⊂neq StoRec(K₄)` on `Option (Fin 3)` -/

section Witnesses

private theorem degree_top_option_fin_three (x : Option (Fin 3)) :
    (⊤ : SimpleGraph (Option (Fin 3))).degree x = 3 := by simp

/-- The all-ones sandpile-stable configuration `(1, 1, 1)` on the complete sinked graph
`K₄ = (⊤ : SimpleGraph (Option (Fin 3)))`. -/
def onesStableFinThree : (⊤ : SimpleGraph (Option (Fin 3))).StableSandpile :=
  StableSandpile.mk _ (fun _ : Fin 3 ↦ 1) (by
    rw [isSandpileStable_iff]
    intro v; rw [degree_top_option_fin_three]; omega)

theorem onesStableFinThree_def : onesStableFinThree.val = fun _ : Fin 3 ↦ 1 := rfl

@[simp, grind =]
theorem onesStableFinThree_apply (i : Fin 3) : onesStableFinThree i = 1 := rfl

/-- The all-ones configuration `(1, 1, 1)` on `K₄ = (⊤ : SimpleGraph (Option (Fin 3)))` dominates
the directed `3`-cycle orientation `0 → 1 → 2 → 0` of `K₃`. -/
theorem dominatesOrientation_onesStableFinThree :
    (⊤ : SimpleGraph (Option (Fin 3))).DominatesOrientation onesStableFinThree.val := by
  let O : (⊤ : SimpleGraph (Option (Fin 3))).NonSinkOrientation :=
    { arc := fun u w ↦ decide (w = u + 1)
      arc_eq_false_of_not_adj := fun u w hna ↦ by
        have huw : u = w := by by_contra hne; exact hna (by simp [hne])
        subst huw; fin_cases u <;> decide
      arc_antisymm := fun u w hadj ↦ by
        have hne : u ≠ w := fun h ↦ (⊤ : SimpleGraph (Option (Fin 3))).ne_of_adj hadj
          (congrArg some h)
        fin_cases u <;> fin_cases w <;> simp_all }
  refine ⟨O, fun v ↦ ?_⟩
  rw [onesStableFinThree_def, O.inDegree_def]
  fin_cases v <;> decide

/-- The all-ones configuration `onesStableFinThree` on `K₄` is stochastically recurrent for every
parameter `p ∈ (0, 1)`. -/
theorem isStoRecurrent_onesStableFinThree (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    (⊤ : SimpleGraph (Option (Fin 3))).IsStoRecurrent SimpleGraph.connected_top p hp
      onesStableFinThree :=
  (⊤ : SimpleGraph (Option (Fin 3))).isStoRecurrent_of_dominatesOrientation
    SimpleGraph.connected_top p hp dominatesOrientation_onesStableFinThree

/-- The all-ones configuration `onesStableFinThree` on `K₄` fails Dhar allowedness and is therefore
not deterministically recurrent under the Abelian sandpile Markov chain. -/
theorem not_isDetRecurrent_onesStableFinThree :
    ¬ (⊤ : SimpleGraph (Option (Fin 3))).IsDetRecurrent SimpleGraph.connected_top
      onesStableFinThree := by
  rw [(⊤ : SimpleGraph (Option (Fin 3))).isDetRecurrent_iff_isDharAllowed
    SimpleGraph.connected_top, isDharAllowed_iff]
  intro hdhar
  obtain ⟨u, -, hu⟩ := hdhar Finset.univ Finset.univ_nonempty
  rw [onesStableFinThree_apply] at hu
  have hcard :
      ((Finset.univ : Finset (Fin 3)).filter fun w : Fin 3 ↦
        (⊤ : SimpleGraph (Option (Fin 3))).Adj (some u) (some w)).card = 2 := by
    fin_cases u <;> decide
  omega

/-- **Strict inclusion witness (`DetRec(K₄) ⊂neq StoRec(K₄)`)**: on the complete sinked graph
`K₄ = (⊤ : SimpleGraph (Option (Fin 3)))`, the stable configuration `(1, 1, 1)` is stochastically
recurrent for every `p ∈ (0, 1)` yet not deterministically recurrent. -/
theorem exists_isStoRecurrent_and_not_isDetRecurrent_fin_three (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    ∃ c : (⊤ : SimpleGraph (Option (Fin 3))).StableSandpile,
      (∀ i : Fin 3, c i = 1) ∧
      (⊤ : SimpleGraph (Option (Fin 3))).IsStoRecurrent SimpleGraph.connected_top p hp c ∧
      ¬ (⊤ : SimpleGraph (Option (Fin 3))).IsDetRecurrent SimpleGraph.connected_top c :=
  ⟨onesStableFinThree, onesStableFinThree_apply, isStoRecurrent_onesStableFinThree p hp,
    not_isDetRecurrent_onesStableFinThree⟩

end Witnesses

end SimpleGraph
