/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.Combinatorics.Words.SubwordComplexity
public import TauCeti.Combinatorics.Graph.Orientation.Walk

/-!
# Rauzy Graphs of Finite Words, Canonical Orientations, and Cyclomatic Complexity

This module defines the Rauzy factor multigraph $\Gamma_r(w)$ of order `r` associated to a finite
word `w : List α` over an arbitrary alphabet `α`, equips it with its canonical sliding-window
orientation, proves directed reachability from the length-`r` prefix and weak connectivity for
`r ≤ w.length`, and establishes the subword-complexity and cyclomatic-number formulas.

## Main declarations

* `List.rauzyGraph`, `List.rauzyGraph_def`, `List.mem_vertexSet_rauzyGraph`,
  `List.mem_edgeSet_rauzyGraph`, `List.rauzyGraph_isLink`, `List.rauzyGraph_isLoopAt`,
  `List.rauzyGraph_eq_bot_of_lt`, `List.edgeSet_rauzyGraph_eq_empty_of_le`,
  `List.rauzyGraph_length_eq_noEdge`, `List.vertexSet_rauzyGraph_zero`,
  `List.finite_vertexSet_rauzyGraph`, `List.finite_edgeSet_rauzyGraph`,
  `List.instFiniteVertexSetRauzyGraph`, `List.instFiniteEdgeSetRauzyGraph`
* `List.rauzyOrientation`, `List.coe_rauzyOrientation_tail`, `List.coe_rauzyOrientation_head`,
  `List.followsOrientation_rauzyOrientation_cons_iff`, `List.subsingleton_rauzyOrientation_hom`,
  `List.exists_walk_followsOrientation_take`, `List.connected_rauzyGraph_iff`,
  `List.connected_rauzyGraph`
* `List.vertexSet_rauzyGraph_eq_subwordSet`, `List.edgeSet_rauzyGraph_eq_subwordSet`,
  `List.ncard_vertexSet_rauzyGraph`, `List.ncard_edgeSet_rauzyGraph`,
  `List.subwordComplexity_one_eq_card_toFinset`, `List.subwordComplexity_le_succ_list`,
  `List.subwordComplexity_add_cyclomaticNumber_rauzyGraph`, `List.cyclomaticNumber_rauzyGraph`
* Witnesses: `List.rauzyGraph_aababa_cyclomatic_witness`, `List.rauzyGraph_aba_tree_witness`

## References

* Srečko Brlek, Shuo Li, *On the number of squares in a finite word*, arXiv:2204.10204 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph

namespace List

/-! ### 1. Rauzy Graphs, Orientations, and Connectivity -/

section RauzyGraphCore

variable {α : Type*}

private lemma finite_infixes_of_length (w : List α) (m : ℕ) :
    {u : List α | u <:+: w ∧ u.length = m}.Finite := by
  refine (Set.finite_range fun i : Fin (w.length + 1 - m) ↦ (w.drop i.val).take m).subset ?_
  rintro u ⟨⟨s, t, hst⟩, hlen⟩
  have hsum : s.length + (u.length + t.length) = w.length := by
    have := congrArg List.length hst; simpa [length_append] using this
  refine ⟨⟨s.length, by omega⟩, ?_⟩
  dsimp only
  rw [← hst, append_assoc, drop_left, take_left' hlen]

/-- The Rauzy multigraph $\Gamma_r(w)$ of order $r$ of `w : List α`: vertices are length-`r`
factors of `w`, edges are length-`(r + 1)` factors of `w`, and each edge `e` joins `e.take r` and
`e.drop 1`. -/
def rauzyGraph (w : List α) (r : ℕ) : Graph (List α) (List α) where
  vertexSet := {v : List α | v <:+: w ∧ v.length = r}
  edgeSet := {e : List α | e <:+: w ∧ e.length = r + 1}
  IsLink e x y :=
    (e <:+: w ∧ e.length = r + 1) ∧
      ((x = e.take r ∧ y = e.drop 1) ∨ (x = e.drop 1 ∧ y = e.take r))
  isLink_symm _ _ :=
    { symm _ _ h := ⟨h.1, by rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩ }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ ⟨e.take r, e.drop 1, he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
  left_mem_of_isLink e _ _ h := by
    rcases h.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨(take_prefix r e).isInfix.trans h.1.1, by simp [h.1.2]⟩
    · exact ⟨(drop_suffix 1 e).isInfix.trans h.1.1, by simp [h.1.2]⟩

/-- Unfolding characterization of `List.rauzyGraph`. -/
theorem rauzyGraph_def (w : List α) (r : ℕ) :
    V(w.rauzyGraph r) = {v : List α | v <:+: w ∧ v.length = r} ∧
      E(w.rauzyGraph r) = {e : List α | e <:+: w ∧ e.length = r + 1} ∧
      ∀ e x y, (w.rauzyGraph r).IsLink e x y ↔
        e <:+: w ∧ e.length = r + 1 ∧
          ((x = e.take r ∧ y = e.drop 1) ∨ (x = e.drop 1 ∧ y = e.take r)) :=
  ⟨rfl, rfl, fun _ _ _ ↦ and_assoc⟩

/-- Membership in `V(w.rauzyGraph r)`. -/
@[simp, grind =]
theorem mem_vertexSet_rauzyGraph {w : List α} {r : ℕ} {v : List α} :
    v ∈ V(w.rauzyGraph r) ↔ v <:+: w ∧ v.length = r := Iff.rfl

/-- Membership in `E(w.rauzyGraph r)`. -/
@[simp, grind =]
theorem mem_edgeSet_rauzyGraph {w : List α} {r : ℕ} {e : List α} :
    e ∈ E(w.rauzyGraph r) ↔ e <:+: w ∧ e.length = r + 1 := Iff.rfl

/-- Incidence-link characterization in `List.rauzyGraph`. -/
@[simp, grind =]
theorem rauzyGraph_isLink {w : List α} {r : ℕ} {e x y : List α} :
    (w.rauzyGraph r).IsLink e x y ↔
      e <:+: w ∧ e.length = r + 1 ∧
        ((x = e.take r ∧ y = e.drop 1) ∨ (x = e.drop 1 ∧ y = e.take r)) := and_assoc

/-- Loop characterization in `List.rauzyGraph`. -/
@[simp]
theorem rauzyGraph_isLoopAt {w : List α} {r : ℕ} {e x : List α} :
    (w.rauzyGraph r).IsLoopAt e x ↔
      e <:+: w ∧ e.length = r + 1 ∧ x = e.take r ∧ x = e.drop 1 := by
  rw [← Graph.isLink_self_iff, rauzyGraph_isLink]; tauto

/-- When `w.length < r`, `w.rauzyGraph r = ⊥`. -/
theorem rauzyGraph_eq_bot_of_lt {w : List α} {r : ℕ} (h : w.length < r) :
    w.rauzyGraph r = ⊥ := by
  rw [← Graph.vertexSet_eq_empty_iff, Set.eq_empty_iff_forall_notMem]
  rintro v ⟨hv, rfl⟩; exact absurd hv.length_le (Nat.not_le_of_gt h)

/-- When `w.length ≤ r`, `E(w.rauzyGraph r) = ∅`. -/
theorem edgeSet_rauzyGraph_eq_empty_of_le {w : List α} {r : ℕ} (h : w.length ≤ r) :
    E(w.rauzyGraph r) = ∅ := by
  ext e; simp only [mem_edgeSet_rauzyGraph, Set.mem_empty_iff_false, iff_false]
  rintro ⟨he, hlen⟩; have := he.length_le; omega

/-- At order `r = w.length`, `w.rauzyGraph w.length` is `Graph.noEdge {w} (List α)`. -/
theorem rauzyGraph_length_eq_noEdge (w : List α) :
    w.rauzyGraph w.length = Graph.noEdge {w} (List α) := by
  refine Graph.ext (Set.ext fun v ↦ ?_) (fun e x y ↦ ?_)
  · simp only [mem_vertexSet_rauzyGraph, Graph.vertexSet_noEdge, Set.mem_singleton_iff]
    exact ⟨fun ⟨hv, hlen⟩ ↦ hv.eq_of_length hlen, fun hv ↦ ⟨hv ▸ List.infix_rfl, by simp [hv]⟩⟩
  · simp only [rauzyGraph_isLink, Graph.noEdge_isLink, iff_false]
    rintro ⟨he, hlen, _⟩; have := he.length_le; omega

/-- At order `r = 0`, `V(w.rauzyGraph 0) = {[]}`. -/
theorem vertexSet_rauzyGraph_zero (w : List α) : V(w.rauzyGraph 0) = {[]} := by
  ext v; simp only [mem_vertexSet_rauzyGraph, Set.mem_singleton_iff, length_eq_zero_iff]
  exact ⟨And.right, fun hv ↦ ⟨hv ▸ List.nil_infix, hv⟩⟩

/-- Every Rauzy graph `w.rauzyGraph r` has finite vertex set. -/
theorem finite_vertexSet_rauzyGraph (w : List α) (r : ℕ) : V(w.rauzyGraph r).Finite :=
  finite_infixes_of_length w r

/-- Every Rauzy graph `w.rauzyGraph r` has finite edge set. -/
theorem finite_edgeSet_rauzyGraph (w : List α) (r : ℕ) : E(w.rauzyGraph r).Finite :=
  finite_infixes_of_length w (r + 1)

/-- Finiteness instance for the vertex set of `w.rauzyGraph r`. -/
instance instFiniteVertexSetRauzyGraph (w : List α) (r : ℕ) : Finite V(w.rauzyGraph r) :=
  (finite_vertexSet_rauzyGraph w r).to_subtype

/-- Finiteness instance for the edge set of `w.rauzyGraph r`. -/
instance instFiniteEdgeSetRauzyGraph (w : List α) (r : ℕ) : Finite E(w.rauzyGraph r) :=
  (finite_edgeSet_rauzyGraph w r).to_subtype

/-- The canonical orientation of `w.rauzyGraph r`: each edge `e` goes from `e.take r` to
`e.drop 1`. -/
def rauzyOrientation (w : List α) (r : ℕ) : (w.rauzyGraph r).Orientation where
  tail e :=
    ⟨e.val.take r, (take_prefix r _).isInfix.trans e.property.1, by simp [e.property.2]⟩
  head e :=
    ⟨e.val.drop 1, (drop_suffix 1 _).isInfix.trans e.property.1, by simp [e.property.2]⟩
  isLink e := ⟨e.property, Or.inl ⟨rfl, rfl⟩⟩

/-- Tail of an edge under `List.rauzyOrientation`. -/
@[simp, grind =]
theorem coe_rauzyOrientation_tail (w : List α) (r : ℕ) (e : E(w.rauzyGraph r)) :
    ((w.rauzyOrientation r).tail e : List α) = e.val.take r := by
  rfl

/-- Head of an edge under `List.rauzyOrientation`. -/
@[simp, grind =]
theorem coe_rauzyOrientation_head (w : List α) (r : ℕ) (e : E(w.rauzyGraph r)) :
    ((w.rauzyOrientation r).head e : List α) = e.val.drop 1 := by
  rfl

/-- Characterization of a single step following `List.rauzyOrientation`. -/
theorem followsOrientation_rauzyOrientation_cons_iff {w : List α} {r : ℕ} {e : List α}
    {x y z : List α} (h : (w.rauzyGraph r).IsLink e x y) (q : (w.rauzyGraph r).Walk y z) :
    (Graph.Walk.cons e h q).FollowsOrientation (w.rauzyOrientation r) ↔
      e.take r = x ∧ e.drop 1 = y ∧ q.FollowsOrientation (w.rauzyOrientation r) := by
  simp only [Graph.Walk.followsOrientation_cons, coe_rauzyOrientation_tail,
    coe_rauzyOrientation_head]

/-- For `r ≥ 1`, at most one directed arrow runs from `u` to `v` in `List.rauzyOrientation`. -/
theorem subsingleton_rauzyOrientation_hom {w : List α} {r : ℕ} (hr : 1 ≤ r)
    (u v : V(w.rauzyGraph r)) : Subsingleton ((w.rauzyOrientation r).Hom u v) := by
  refine ⟨fun a b ↦ Graph.Orientation.Hom.ext (Subtype.ext ?_)⟩
  have hta : a.edge.val.take r = u.val := congrArg Subtype.val a.tail_eq
  have htb : b.edge.val.take r = u.val := congrArg Subtype.val b.tail_eq
  have hha : a.edge.val.drop 1 = v.val := congrArg Subtype.val a.head_eq
  have hhb : b.edge.val.drop 1 = v.val := congrArg Subtype.val b.head_eq
  have hla := (mem_edgeSet_rauzyGraph.mp a.edge.property).2
  have hlb := (mem_edgeSet_rauzyGraph.mp b.edge.property).2
  refine ext_getElem (hla.trans hlb.symm) fun i hi _ ↦ ?_
  cases i with
  | zero =>
    have h0a : (a.edge.val.take r)[0]'(by simp [hla]; omega) = a.edge.val[0] := List.getElem_take
    have h0b : (b.edge.val.take r)[0]'(by simp [hlb]; omega) = b.edge.val[0] := List.getElem_take
    rw [← h0a, ← h0b]; simp_rw [hta, htb]
  | succ i =>
    have h1a : (a.edge.val.drop 1)[i]'(by simp [hla]; omega) = a.edge.val[i + 1] := by simp
    have h1b : (b.edge.val.drop 1)[i]'(by simp [hlb]; omega) = b.edge.val[i + 1] := by simp
    rw [← h1a, ← h1b]; simp_rw [hha, hhb]

private lemma exists_directed_walk_take_drop (w : List α) (r : ℕ) :
    ∀ i, i + r ≤ w.length →
      ∃ p : (w.rauzyGraph r).Walk (w.take r) ((w.drop i).take r),
        p.FollowsOrientation (w.rauzyOrientation r) := by
  intro i; induction i with
  | zero => intro _; exact ⟨Graph.Walk.nil, Graph.Walk.followsOrientation_nil _⟩
  | succ i ih =>
    intro hir; obtain ⟨p, hp⟩ := ih (by omega)
    let e : List α := (w.drop i).take (r + 1)
    have he_inf : e <:+: w := (take_prefix (r + 1) _).isInfix.trans (drop_suffix i w).isInfix
    have he_len : e.length = r + 1 := by simp [e, length_take, length_drop]; omega
    have he_take : e.take r = (w.drop i).take r := by simp [e, take_take]
    have he_drop : e.drop 1 = (w.drop (i + 1)).take r := by simp [e, drop_take, drop_drop]
    have hlink : (w.rauzyGraph r).IsLink e ((w.drop i).take r) ((w.drop (i + 1)).take r) :=
      rauzyGraph_isLink.mpr ⟨he_inf, he_len, Or.inl ⟨he_take.symm, he_drop.symm⟩⟩
    exact ⟨p.append hlink.toWalk, (Graph.Walk.followsOrientation_append p hlink.toWalk).mpr
      ⟨hp, (Graph.IsLink.followsOrientation_toWalk_iff hlink).mpr ⟨he_take, he_drop⟩⟩⟩

/-- Every vertex of `w.rauzyGraph r` is reachable from `w.take r` along a directed walk following
`w.rauzyOrientation r`. -/
theorem exists_walk_followsOrientation_take {w : List α} {r : ℕ}
    {v : List α} (hv : v ∈ V(w.rauzyGraph r)) :
    ∃ p : (w.rauzyGraph r).Walk (w.take r) v, p.FollowsOrientation (w.rauzyOrientation r) := by
  rw [mem_vertexSet_rauzyGraph] at hv; obtain ⟨⟨s, t, hst⟩, hvlen⟩ := hv
  have hlen : s.length + (v.length + t.length) = w.length := by
    have := congrArg List.length hst; simpa [length_append] using this
  have hv_eq : (w.drop s.length).take r = v := by
    rw [← hst, append_assoc, drop_left, take_left' hvlen]
  exact hv_eq ▸ exists_directed_walk_take_drop w r s.length (by omega)

/-- The Rauzy graph `w.rauzyGraph r` is connected if and only if `r ≤ w.length`. -/
theorem connected_rauzyGraph_iff (w : List α) (r : ℕ) :
    (w.rauzyGraph r).Connected ↔ r ≤ w.length := by
  rw [Graph.connected_iff_forall_reachable]
  constructor
  · rintro ⟨⟨v, hv⟩, _⟩; rw [mem_vertexSet_rauzyGraph] at hv; exact hv.2 ▸ hv.1.length_le
  · intro hr
    have hv0 : w.take r ∈ V(w.rauzyGraph r) :=
      mem_vertexSet_rauzyGraph.mpr ⟨(take_prefix r w).isInfix, by simp [hr]⟩
    refine ⟨⟨w.take r, hv0⟩, fun x y hx hy ↦ ?_⟩
    obtain ⟨px, _⟩ := exists_walk_followsOrientation_take hx
    obtain ⟨py, _⟩ := exists_walk_followsOrientation_take hy
    exact Graph.Reachable.trans (px.reverse.reachable (px.end_mem_vertexSet hv0)) (py.reachable hv0)

/-- For `r ≤ w.length`, `w.rauzyGraph r` is connected. -/
theorem connected_rauzyGraph {w : List α} {r : ℕ} (hr : r ≤ w.length) :
    (w.rauzyGraph r).Connected := (connected_rauzyGraph_iff w r).mpr hr

end RauzyGraphCore

/-! ### 2. Subword Complexity and Cyclomatic Number Bridge -/

section ComplexityBridge

variable {α : Type*} [DecidableEq α]

/-- Over a decidable alphabet, `V(w.rauzyGraph r) = w.subwordSet r`. -/
theorem vertexSet_rauzyGraph_eq_subwordSet (w : List α) (r : ℕ) :
    V(w.rauzyGraph r) = (w.subwordSet r : Set (List α)) := by
  ext v; simp only [mem_vertexSet_rauzyGraph, Finset.mem_coe, mem_subwordSet]

/-- Over a decidable alphabet, `E(w.rauzyGraph r) = w.subwordSet (r + 1)`. -/
theorem edgeSet_rauzyGraph_eq_subwordSet (w : List α) (r : ℕ) :
    E(w.rauzyGraph r) = (w.subwordSet (r + 1) : Set (List α)) := by
  ext e; simp only [mem_edgeSet_rauzyGraph, Finset.mem_coe, mem_subwordSet]

/-- The vertex count of `w.rauzyGraph r` equals `w.subwordComplexity r`. -/
@[simp]
theorem ncard_vertexSet_rauzyGraph (w : List α) (r : ℕ) :
    V(w.rauzyGraph r).ncard = w.subwordComplexity r := by
  rw [vertexSet_rauzyGraph_eq_subwordSet, Set.ncard_coe_finset, subwordComplexity_def]

/-- The edge count of `w.rauzyGraph r` equals `w.subwordComplexity (r + 1)`. -/
@[simp]
theorem ncard_edgeSet_rauzyGraph (w : List α) (r : ℕ) :
    E(w.rauzyGraph r).ncard = w.subwordComplexity (r + 1) := by
  rw [edgeSet_rauzyGraph_eq_subwordSet, Set.ncard_coe_finset, subwordComplexity_def]

/-- The length-`1` subword complexity of `w` equals `w.toFinset.card`. -/
theorem subwordComplexity_one_eq_card_toFinset (w : List α) :
    w.subwordComplexity 1 = w.toFinset.card := by
  rw [subwordComplexity_def]; refine (Finset.card_bij (fun a _ ↦ [a]) ?_ ?_ ?_).symm
  · intro a ha; rw [mem_toFinset] at ha; obtain ⟨s, t, hst⟩ := List.append_of_mem ha
    exact (mem_subwordSet 1 w [a]).mpr ⟨⟨s, t, by simpa using hst.symm⟩, rfl⟩
  · intro _ _ _ _ h; exact (List.cons.inj h).1
  · intro v hv; rw [mem_subwordSet] at hv; obtain ⟨a, rfl⟩ := length_eq_one_iff.mp hv.2
    exact ⟨a, mem_toFinset.mpr (hv.1.subset (by simp)), rfl⟩

/-- Stepwise complexity bound `w.subwordComplexity r ≤ w.subwordComplexity (r + 1) + 1`. -/
theorem subwordComplexity_le_succ_list (w : List α) (r : ℕ) :
    w.subwordComplexity r ≤ w.subwordComplexity (r + 1) + 1 := by
  rw [Tuple.listSubwordComplexity_eq_subwordComplexity_get,
    Tuple.listSubwordComplexity_eq_subwordComplexity_get]
  exact Tuple.subwordComplexity_le_succ r w.get

/-- For `r ≤ w.length`,
`w.subwordComplexity r + (w.rauzyGraph r).cyclomaticNumber = w.subwordComplexity (r + 1) + 1`. -/
theorem subwordComplexity_add_cyclomaticNumber_rauzyGraph {w : List α} {r : ℕ}
    (hr : r ≤ w.length) :
    w.subwordComplexity r + (w.rauzyGraph r).cyclomaticNumber =
      w.subwordComplexity (r + 1) + 1 := by
  have hadd := (w.rauzyGraph r).ncard_vertexSet_add_cyclomaticNumber
  rw [Graph.componentCount_eq_one_iff.mpr (connected_rauzyGraph hr),
    ncard_vertexSet_rauzyGraph, ncard_edgeSet_rauzyGraph] at hadd
  exact hadd

/-- For `r ≤ w.length`, `(w.rauzyGraph r).cyclomaticNumber = w.subwordComplexity (r + 1) + 1 -
w.subwordComplexity r`. -/
theorem cyclomaticNumber_rauzyGraph {w : List α} {r : ℕ} (hr : r ≤ w.length) :
    (w.rauzyGraph r).cyclomaticNumber =
      w.subwordComplexity (r + 1) + 1 - w.subwordComplexity r := by
  rw [Graph.cyclomaticNumber_def, Graph.componentCount_eq_one_iff.mpr (connected_rauzyGraph hr),
    ncard_vertexSet_rauzyGraph, ncard_edgeSet_rauzyGraph]

end ComplexityBridge

/-! ### 3. Concrete Rauzy Graph Witnesses -/

section Witnesses

/-- On `w = [false, false, true, false, true, false]`, `w.rauzyGraph 1` is connected with `2`
vertices, `3` edges, cyclomatic number `2`, and a loop `[false, false]` at `[false]`. -/
theorem rauzyGraph_aababa_cyclomatic_witness :
    let w : List Bool := [false, false, true, false, true, false]
    (w.rauzyGraph 1).Connected ∧ V(w.rauzyGraph 1).ncard = 2 ∧ E(w.rauzyGraph 1).ncard = 3 ∧
      (w.rauzyGraph 1).cyclomaticNumber = 2 ∧
      (w.rauzyGraph 1).IsLoopAt [false, false] [false] := by
  intro w
  refine ⟨connected_rauzyGraph (by decide), ?_, ?_, ?_, ?_⟩
  · rw [ncard_vertexSet_rauzyGraph]; decide
  · rw [ncard_edgeSet_rauzyGraph]; decide
  · rw [cyclomaticNumber_rauzyGraph (by decide)]; decide
  · rw [rauzyGraph_isLoopAt]; decide

/-- On `w = [false, true, false]`, `w.rauzyGraph 2` is a connected tree (`cyclomaticNumber = 0`)
with `2` vertices and `1` edge, whereas `w.rauzyGraph 4 = ⊥` is disconnected. -/
theorem rauzyGraph_aba_tree_witness :
    let w : List Bool := [false, true, false]
    (w.rauzyGraph 2).Connected ∧ V(w.rauzyGraph 2).ncard = 2 ∧ E(w.rauzyGraph 2).ncard = 1 ∧
      (w.rauzyGraph 2).cyclomaticNumber = 0 ∧ (w.rauzyGraph 2).IsTree ∧
      w.rauzyGraph 4 = ⊥ ∧ ¬ (w.rauzyGraph 4).Connected := by
  intro w
  have hconn : (w.rauzyGraph 2).Connected := connected_rauzyGraph (by decide)
  have hcyc : (w.rauzyGraph 2).cyclomaticNumber = 0 := by
    rw [cyclomaticNumber_rauzyGraph (by decide)]; decide
  have htree : (w.rauzyGraph 2).IsTree :=
    (Graph.isTree_def _).mpr
      ⟨hconn, (w.rauzyGraph 2).cyclomaticNumber_eq_zero_iff_isForest.mp hcyc⟩
  refine ⟨hconn, ?_, ?_, hcyc, htree, rauzyGraph_eq_bot_of_lt (by decide), ?_⟩
  · rw [ncard_vertexSet_rauzyGraph]; decide
  · rw [ncard_edgeSet_rauzyGraph]; decide
  · rw [connected_rauzyGraph_iff]; decide

end Witnesses

end List
