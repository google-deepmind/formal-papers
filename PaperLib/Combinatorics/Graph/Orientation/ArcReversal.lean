/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Combinatorics.Graph.Orientation.Indegree
public import TauCeti.Combinatorics.Graph.Orientation.Walk

/-!
# Directed Reachability, Sources, Sinks, and Path-Reversal Degree Calculus

This module develops directed reachability finsets, source and sink predicates, edge-subset
orientation flipping, and the directed path-reversal outdegree and indegree calculus on finite
multigraph orientations `o : G.Orientation` under standard Lean axioms.

## Main declarations

* `Graph.Orientation.reachableFrom`, `Graph.Orientation.reaches`,
  `Graph.Orientation.mem_reachableFrom`, `Graph.Orientation.mem_reaches`: the finset of vertices
  reachable from `v` via a directed walk in `o`, and the finset of vertices that reach `v` via a
  directed walk in `o`.
* `Graph.Orientation.exists_isPath_followsOrientation_of_mem_reachableFrom`,
  `Graph.Orientation.exists_isPath_followsOrientation_of_mem_reaches`: shortcutting any
  orientation-following walk witnessing reachability to a simple directed path.
* `Graph.Orientation.reaches_reverse`, `Graph.Orientation.reachableFrom_reverse`,
  `Graph.Orientation.mem_reachableFrom_of_arrow`, `Graph.Orientation.mem_reaches_of_arrow`:
  orientation-reversal duality and single-arc closure of reachability finsets.
* `Graph.Orientation.IsSource`, `Graph.Orientation.IsSink`,
  `Graph.Orientation.isSource_iff_indegree_eq_zero`,
  `Graph.Orientation.isSink_iff_outdegree_eq_zero`,
  `Graph.Orientation.exists_arrow_from_of_not_isSink`,
  `Graph.Orientation.exists_arrow_to_of_not_isSource`,
  `Graph.Orientation.reachableFrom_eq_singleton_of_isSink`,
  `Graph.Orientation.reaches_eq_singleton_of_isSource`: source and sink vertices, their degree
  characterizations, outgoing/incoming arc witnesses, and singleton reachability sets.
* `Graph.Orientation.flipEdges`, `Graph.Orientation.outdegree_flipEdges_add`,
  `Graph.Orientation.indegree_flipEdges_add`, `Graph.Orientation.outdegree_flipEdges_path`,
  `Graph.Orientation.indegree_flipEdges_path`: reversing a subset of edges and reversing a simple
  directed path between distinct endpoints `u ≠ v`, shifting `outdegree` by `-1` at `u` and `+1`
  at `v` (and dually shifting `indegree` by `+1` at `u` and `-1` at `v`) while preserving all
  other vertex degrees.

## References

* Owen Henderschedt, Jessica McDonald, *On orientations with forbidden out-degrees*,
  arXiv:2406.05095 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Set
open scoped Graph

namespace Graph.Orientation

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-! ### Directed Reachability Sets, Sources, and Sinks -/

section Reachability

/-- The finset of vertices reachable from `v` via an orientation-following walk in `o`. -/
noncomputable def reachableFrom [Fintype V(G)] (o : G.Orientation) (v : V(G)) : Finset V(G) := by
  classical
  exact Finset.univ.filter fun u ↦ ∃ p : G.Walk v.val u.val, p.FollowsOrientation o

/-- Explicit filter formula for `Graph.Orientation.reachableFrom`. -/
theorem reachableFrom_def [Fintype V(G)] (o : G.Orientation) (v : V(G))
    [DecidablePred fun u : V(G) ↦ ∃ p : G.Walk v.val u.val, p.FollowsOrientation o] :
    o.reachableFrom v =
      Finset.univ.filter fun u ↦ ∃ p : G.Walk v.val u.val, p.FollowsOrientation o := by
  simp only [reachableFrom]
  congr

/-- The finset of vertices that can reach `v` via an orientation-following walk in `o`. -/
noncomputable def reaches [Fintype V(G)] (o : G.Orientation) (v : V(G)) : Finset V(G) := by
  classical
  exact Finset.univ.filter fun u ↦ ∃ p : G.Walk u.val v.val, p.FollowsOrientation o

/-- Explicit filter formula for `Graph.Orientation.reaches`. -/
theorem reaches_def [Fintype V(G)] (o : G.Orientation) (v : V(G))
    [DecidablePred fun u : V(G) ↦ ∃ p : G.Walk u.val v.val, p.FollowsOrientation o] :
    o.reaches v =
      Finset.univ.filter fun u ↦ ∃ p : G.Walk u.val v.val, p.FollowsOrientation o := by
  simp only [reaches]
  congr

/-- Membership in `o.reachableFrom v` is witnessed by a walk from `v` following `o`. -/
@[simp, grind =]
theorem mem_reachableFrom [Fintype V(G)] (o : G.Orientation) (v u : V(G)) :
    u ∈ o.reachableFrom v ↔ ∃ p : G.Walk v.val u.val, p.FollowsOrientation o := by
  classical
  simp [reachableFrom]

/-- Membership in `o.reaches v` is witnessed by a walk to `v` following `o`. -/
@[simp, grind =]
theorem mem_reaches [Fintype V(G)] (o : G.Orientation) (v u : V(G)) :
    u ∈ o.reaches v ↔ ∃ p : G.Walk u.val v.val, p.FollowsOrientation o := by
  classical
  simp [reaches]

/-- A vertex `u` belongs to `o.reaches v` if and only if `v` belongs to `o.reachableFrom u`. -/
theorem mem_reaches_iff_mem_reachableFrom [Fintype V(G)] (o : G.Orientation) (v u : V(G)) :
    u ∈ o.reaches v ↔ v ∈ o.reachableFrom u := by
  rw [mem_reaches, mem_reachableFrom]

/-- Every vertex is reachable from itself via the trivial nil walk. -/
theorem self_mem_reachableFrom [Fintype V(G)] (o : G.Orientation) (v : V(G)) :
    v ∈ o.reachableFrom v :=
  (o.mem_reachableFrom v v).mpr ⟨.nil, Walk.followsOrientation_nil _⟩

/-- Every vertex reaches itself via the trivial nil walk. -/
theorem self_mem_reaches [Fintype V(G)] (o : G.Orientation) (v : V(G)) :
    v ∈ o.reaches v :=
  (o.mem_reaches v v).mpr ⟨.nil, Walk.followsOrientation_nil _⟩

/-- Directed reachability from `v` is transitive under walk concatenation. -/
theorem mem_reachableFrom_trans [Fintype V(G)] (o : G.Orientation) {v u w : V(G)}
    (hu : u ∈ o.reachableFrom v) (hw : w ∈ o.reachableFrom u) :
    w ∈ o.reachableFrom v := by
  obtain ⟨p, hp⟩ := (o.mem_reachableFrom v u).mp hu
  obtain ⟨q, hq⟩ := (o.mem_reachableFrom u w).mp hw
  exact (o.mem_reachableFrom v w).mpr
    ⟨p.append q, (Walk.followsOrientation_append p q).mpr ⟨hp, hq⟩⟩

/-- Directed reachability to `v` is transitive under walk concatenation. -/
theorem mem_reaches_trans [Fintype V(G)] (o : G.Orientation) {v u w : V(G)}
    (hu : u ∈ o.reaches w) (hw : w ∈ o.reaches v) :
    u ∈ o.reaches v := by
  rw [mem_reaches_iff_mem_reachableFrom] at hu hw ⊢
  exact o.mem_reachableFrom_trans hu hw

/-- Every vertex in `o.reachableFrom v` is reachable from `v` via a simple directed path. -/
theorem exists_isPath_followsOrientation_of_mem_reachableFrom [Fintype V(G)]
    (o : G.Orientation) {v u : V(G)} (hu : u ∈ o.reachableFrom v) :
    ∃ p : G.Walk v.val u.val, p.FollowsOrientation o ∧ p.IsPath := by
  obtain ⟨p, hp⟩ := (o.mem_reachableFrom v u).mp hu
  obtain ⟨q, hq, -⟩ := TauCeti.ArrowWalk.exists_isPath_arrows_subset (p.toOriented hp v.property)
  exact ⟨o.forgetWalk q, o.followsOrientation_forgetWalk q, (o.isPath_forgetWalk_iff q).mpr hq⟩

/-- Every vertex in `o.reaches v` can reach `v` via a simple directed path. -/
theorem exists_isPath_followsOrientation_of_mem_reaches [Fintype V(G)]
    (o : G.Orientation) {v u : V(G)} (hu : u ∈ o.reaches v) :
    ∃ p : G.Walk u.val v.val, p.FollowsOrientation o ∧ p.IsPath := by
  obtain ⟨p, hp⟩ := (o.mem_reaches v u).mp hu
  obtain ⟨q, hq, -⟩ := TauCeti.ArrowWalk.exists_isPath_arrows_subset (p.toOriented hp u.property)
  exact ⟨o.forgetWalk q, o.followsOrientation_forgetWalk q, (o.isPath_forgetWalk_iff q).mpr hq⟩

/-- Reversing the orientation swaps `reaches` with `reachableFrom`. -/
@[simp]
theorem reaches_reverse [Fintype V(G)] (o : G.Orientation) (v : V(G)) :
    o.reverse.reaches v = o.reachableFrom v := by
  ext u
  rw [mem_reaches, mem_reachableFrom]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.reverse, by simpa using (Walk.followsOrientation_reverse p).mpr hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.reverse, (Walk.followsOrientation_reverse (o := o) p).mpr hp⟩

/-- Reversing the orientation swaps `reachableFrom` with `reaches`. -/
@[simp]
theorem reachableFrom_reverse [Fintype V(G)] (o : G.Orientation) (v : V(G)) :
    o.reverse.reachableFrom v = o.reaches v := by
  have h := o.reverse.reaches_reverse v
  simpa using h.symm

/-- Appending an oriented arc `u → w` extends reachability from `v` to `w`. -/
theorem mem_reachableFrom_of_arrow [Fintype V(G)] (o : G.Orientation) {v u w : V(G)}
    (hu : u ∈ o.reachableFrom v) (a : o.Hom u w) : w ∈ o.reachableFrom v := by
  obtain ⟨p, hp⟩ := (o.mem_reachableFrom v u).mp hu
  rw [o.mem_reachableFrom]
  exact ⟨p.append a.isLink.toWalk,
    (Walk.followsOrientation_append _ _).mpr ⟨hp, a.followsOrientation_toWalk⟩⟩

/-- Prepending an oriented arc `u → w` to a vertex `w ∈ o.reaches v` yields `u ∈ o.reaches v`. -/
theorem mem_reaches_of_arrow [Fintype V(G)] (o : G.Orientation) {v u w : V(G)}
    (ha : o.Hom u w) (hw : w ∈ o.reaches v) : u ∈ o.reaches v := by
  rw [← o.reachableFrom_reverse v] at hw ⊢
  exact o.reverse.mem_reachableFrom_of_arrow hw
    ⟨ha.edge, (o.reverse_tail ha.edge).trans ha.head_eq, (o.reverse_head ha.edge).trans ha.tail_eq⟩

/-- A vertex `v` is a source in `o` if no actual edge of `G` has `v` as its head. -/
def IsSource (o : G.Orientation) (v : V(G)) : Prop :=
  ∀ e : E(G), o.head e ≠ v

/-- Unfolding characterization of `Graph.Orientation.IsSource`. -/
theorem isSource_def (o : G.Orientation) (v : V(G)) :
    o.IsSource v ↔ ∀ e : E(G), o.head e ≠ v :=
  Iff.rfl

/-- A vertex `v` is a sink in `o` if no actual edge of `G` has `v` as its tail. -/
def IsSink (o : G.Orientation) (v : V(G)) : Prop :=
  ∀ e : E(G), o.tail e ≠ v

/-- Unfolding characterization of `Graph.Orientation.IsSink`. -/
theorem isSink_def (o : G.Orientation) (v : V(G)) :
    o.IsSink v ↔ ∀ e : E(G), o.tail e ≠ v :=
  Iff.rfl

/-- Sources in the reversed orientation are precisely sinks in the original orientation. -/
@[simp]
theorem isSource_reverse_iff (o : G.Orientation) (v : V(G)) :
    o.reverse.IsSource v ↔ o.IsSink v := by
  simp [IsSource, IsSink]

/-- Sinks in the reversed orientation are precisely sources in the original orientation. -/
@[simp]
theorem isSink_reverse_iff (o : G.Orientation) (v : V(G)) :
    o.reverse.IsSink v ↔ o.IsSource v := by
  simp [IsSource, IsSink]

/-- On a multigraph with finitely many edges, `v` is a sink in `o` iff `o.outdegree v = 0`. -/
theorem isSink_iff_outdegree_eq_zero [Fintype E(G)] (o : G.Orientation) (v : V(G)) :
    o.IsSink v ↔ o.outdegree v = 0 := by
  classical
  rw [IsSink, o.outdegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp [ne_comm]

/-- On a multigraph with finitely many edges, `v` is a source in `o` iff `o.indegree v = 0`. -/
theorem isSource_iff_indegree_eq_zero [Fintype E(G)] (o : G.Orientation) (v : V(G)) :
    o.IsSource v ↔ o.indegree v = 0 := by
  rw [← o.outdegree_reverse v, ← o.reverse.isSink_iff_outdegree_eq_zero v, isSink_reverse_iff]

/-- Every non-sink vertex has at least one outgoing oriented arc. -/
theorem exists_arrow_from_of_not_isSink {o : G.Orientation} {u : V(G)} (hu : ¬ o.IsSink u) :
    ∃ w : V(G), Nonempty (o.Hom u w) := by
  rw [IsSink] at hu
  push Not at hu
  obtain ⟨e, he⟩ := hu
  exact ⟨o.head e, ⟨⟨e, he, rfl⟩⟩⟩

/-- Every non-source vertex has at least one incoming oriented arc. -/
theorem exists_arrow_to_of_not_isSource {o : G.Orientation} {u : V(G)} (hu : ¬ o.IsSource u) :
    ∃ w : V(G), Nonempty (o.Hom w u) := by
  rw [IsSource] at hu
  push Not at hu
  obtain ⟨e, he⟩ := hu
  exact ⟨o.tail e, ⟨⟨e, rfl, he⟩⟩⟩

/-- If `v` is a sink in `o`, then `v` can reach only itself. -/
theorem reachableFrom_eq_singleton_of_isSink [Fintype V(G)] {o : G.Orientation} {v : V(G)}
    (hv : o.IsSink v) : o.reachableFrom v = {v} := by
  classical
  have haux : ∀ {x y : α} (p : G.Walk x y), p.FollowsOrientation o → x = v.val → y = v.val := by
    intro x y p hp hx
    cases p with
    | nil => exact hx
    | @cons _ z _ e hxz q' =>
      have htail : o.tail ⟨e, hxz.edge_mem⟩ = v :=
        Subtype.ext (((Walk.followsOrientation_cons hxz q').mp hp).1.trans hx)
      exact absurd htail (hv ⟨e, hxz.edge_mem⟩)
  ext u
  rw [mem_reachableFrom, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp⟩
    exact Subtype.ext (haux p hp rfl)
  · rintro rfl
    exact ⟨.nil, Walk.followsOrientation_nil _⟩

/-- If `v` is a source in `o`, then only `v` can reach `v`. -/
theorem reaches_eq_singleton_of_isSource [Fintype V(G)] {o : G.Orientation} {v : V(G)}
    (hv : o.IsSource v) : o.reaches v = {v} := by
  rw [← o.reachableFrom_reverse v]
  exact reachableFrom_eq_singleton_of_isSink ((o.isSink_reverse_iff v).mpr hv)

end Reachability

/-! ### Edge-Subset Flipping and Directed Path Reversal -/

section FlipEdges

/-- Reverse the orientation of every actual edge whose label lies in `S : Set β`, leaving edges
outside `S` unchanged. -/
noncomputable def flipEdges (o : G.Orientation) (S : Set β) : G.Orientation where
  tail e := by
    classical
    exact if e.val ∈ S then o.head e else o.tail e
  head e := by
    classical
    exact if e.val ∈ S then o.tail e else o.head e
  isLink e := by
    classical
    split_ifs
    · exact (o.isLink e).symm
    · exact o.isLink e

/-- Tail of an edge after flipping all edges in `S`. -/
@[simp]
theorem flipEdges_tail (o : G.Orientation) (S : Set β) [DecidablePred (· ∈ S)] (e : E(G)) :
    (o.flipEdges S).tail e = if e.val ∈ S then o.head e else o.tail e := by
  simp only [flipEdges]
  congr

/-- Head of an edge after flipping all edges in `S`. -/
@[simp]
theorem flipEdges_head (o : G.Orientation) (S : Set β) [DecidablePred (· ∈ S)] (e : E(G)) :
    (o.flipEdges S).head e = if e.val ∈ S then o.tail e else o.head e := by
  simp only [flipEdges]
  congr

/-- Flipping the empty edge set leaves the orientation unchanged. -/
@[simp]
theorem flipEdges_empty (o : G.Orientation) : o.flipEdges ∅ = o := by
  ext e
  simp

/-- Flipping all edges produces the reversed orientation `o.reverse`. -/
@[simp]
theorem flipEdges_univ (o : G.Orientation) : o.flipEdges Set.univ = o.reverse := by
  ext e
  simp

/-- Global orientation reversal commutes with flipping an edge subset `S`. -/
@[simp]
theorem reverse_flipEdges (o : G.Orientation) (S : Set β) :
    (o.flipEdges S).reverse = o.reverse.flipEdges S := by
  classical
  ext e
  simp only [reverse_tail, flipEdges_head, flipEdges_tail, reverse_head]

/-- Flipping the same edge subset `S` twice restores the original orientation. -/
@[simp]
theorem flipEdges_self (o : G.Orientation) (S : Set β) :
    (o.flipEdges S).flipEdges S = o := by
  classical
  ext e
  simp only [flipEdges_tail, flipEdges_head]
  split_ifs <;> rfl

/-- Balance identity relating `outdegree` before and after flipping an edge subset `S`. -/
theorem outdegree_flipEdges_add [Fintype E(G)] [DecidableEq V(G)] (o : G.Orientation) (S : Set β)
    [DecidablePred (· ∈ S)] (v : V(G)) :
    (o.flipEdges S).outdegree v +
        (Finset.univ.filter fun e : E(G) ↦ e.val ∈ S ∧ o.tail e = v).card =
      o.outdegree v +
        (Finset.univ.filter fun e : E(G) ↦ e.val ∈ S ∧ o.head e = v).card := by
  classical
  simp only [outdegree_def, o.flipEdges_tail S]
  have hL :
      (Finset.univ.filter fun e : E(G) ↦ (if e.val ∈ S then o.head e else o.tail e) = v) =
        (Finset.univ.filter fun e : E(G) ↦ e.val ∉ S ∧ o.tail e = v) ∪
          (Finset.univ.filter fun e : E(G) ↦ e.val ∈ S ∧ o.head e = v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases he : e.val ∈ S <;> simp [he]
  have hR :
      (Finset.univ.filter fun e : E(G) ↦ o.tail e = v) =
        (Finset.univ.filter fun e : E(G) ↦ e.val ∉ S ∧ o.tail e = v) ∪
          (Finset.univ.filter fun e : E(G) ↦ e.val ∈ S ∧ o.tail e = v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases he : e.val ∈ S <;> simp [he]
  have hdisjL : Disjoint
      (Finset.univ.filter fun e : E(G) ↦ e.val ∉ S ∧ o.tail e = v)
      (Finset.univ.filter fun e : E(G) ↦ e.val ∈ S ∧ o.head e = v) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.1 h2.1
  have hdisjR : Disjoint
      (Finset.univ.filter fun e : E(G) ↦ e.val ∉ S ∧ o.tail e = v)
      (Finset.univ.filter fun e : E(G) ↦ e.val ∈ S ∧ o.tail e = v) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.1 h2.1
  rw [hL, Finset.card_union_of_disjoint hdisjL, hR, Finset.card_union_of_disjoint hdisjR]
  omega

/-- Balance identity relating `indegree` before and after flipping an edge subset `S`. -/
theorem indegree_flipEdges_add [Fintype E(G)] [DecidableEq V(G)] (o : G.Orientation) (S : Set β)
    [DecidablePred (· ∈ S)] (v : V(G)) :
    (o.flipEdges S).indegree v +
        (Finset.univ.filter fun e : E(G) ↦ e.val ∈ S ∧ o.head e = v).card =
      o.indegree v +
        (Finset.univ.filter fun e : E(G) ↦ e.val ∈ S ∧ o.tail e = v).card := by
  rw [← (o.flipEdges S).outdegree_reverse v, reverse_flipEdges]
  simpa [outdegree_reverse, reverse_tail, reverse_head] using o.reverse.outdegree_flipEdges_add S v

/-- Reversing all edges along a simple directed path `p` from `u` to `v` (`u ≠ v`) decreases
`o.outdegree` at `u` by `1`, increases `o.outdegree` at `v` by `1`, and leaves all other vertex
outdegrees unchanged. -/
theorem outdegree_flipEdges_path [Fintype E(G)] [DecidableEq α]
    (o : G.Orientation) {u v : α} (p : G.Walk u v) (hpF : p.FollowsOrientation o)
    (hpP : p.IsPath) (huv : u ≠ v) (w : V(G)) :
    (o.flipEdges {e | e ∈ p.edges}).outdegree w =
      if w.val = u then o.outdegree w - 1
      else if w.val = v then o.outdegree w + 1
      else o.outdegree w := by
  classical
  have hbase := o.outdegree_flipEdges_add {e | e ∈ p.edges} w
  have hstep : ∀ {a b : α} (q : G.Walk a b), q.FollowsOrientation o → q.IsPath →
      ((Finset.univ.filter fun e : E(G) ↦ e.val ∈ q.edges ∧ o.tail e = w).card : ℤ) -
        ((Finset.univ.filter fun e : E(G) ↦ e.val ∈ q.edges ∧ o.head e = w).card : ℤ) =
      (if w.val = a then 1 else 0) - (if w.val = b then 1 else 0) := by
    intro a b q hqF hqP
    induction q with
    | nil => simp
    | @cons x y z e hxy q' ih =>
      have hqF' := (Walk.followsOrientation_cons hxy q').mp hqF
      have hqP' : q'.IsPath := ((Walk.isPath_cons e hxy q').1 hqP).1
      have he_notMem : e ∉ q'.edges := ((Walk.isTrail_cons e hxy q').1 hqP.isTrail).2
      have htail : o.tail ⟨e, hxy.edge_mem⟩ = ⟨x, hxy.left_mem⟩ := Subtype.ext hqF'.1
      have hhead : o.head ⟨e, hxy.edge_mem⟩ = ⟨y, hxy.right_mem⟩ := Subtype.ext hqF'.2.1
      have hsplitT :
          (Finset.univ.filter fun f : E(G) ↦ (f.val = e ∨ f.val ∈ q'.edges) ∧ o.tail f = w) =
            (if o.tail ⟨e, hxy.edge_mem⟩ = w then {⟨e, hxy.edge_mem⟩} else ∅) ∪
              (Finset.univ.filter fun f : E(G) ↦ f.val ∈ q'.edges ∧ o.tail f = w) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hf : f = ⟨e, hxy.edge_mem⟩
        · subst hf
          simp only [true_or, true_and]
          split_ifs with ht <;> simp [ht, he_notMem]
        · have hf1 : f.val ≠ e := fun h ↦ hf (Subtype.ext h)
          simp only [hf1, false_or]
          split_ifs <;> simp [hf]
      have hsplitH :
          (Finset.univ.filter fun f : E(G) ↦ (f.val = e ∨ f.val ∈ q'.edges) ∧ o.head f = w) =
            (if o.head ⟨e, hxy.edge_mem⟩ = w then {⟨e, hxy.edge_mem⟩} else ∅) ∪
              (Finset.univ.filter fun f : E(G) ↦ f.val ∈ q'.edges ∧ o.head f = w) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hf : f = ⟨e, hxy.edge_mem⟩
        · subst hf
          simp only [true_or, true_and]
          split_ifs with hh <;> simp [hh, he_notMem]
        · have hf1 : f.val ≠ e := fun h ↦ hf (Subtype.ext h)
          simp only [hf1, false_or]
          split_ifs <;> simp [hf]
      have hdisjT : Disjoint
          (if o.tail ⟨e, hxy.edge_mem⟩ = w then ({⟨e, hxy.edge_mem⟩} : Finset E(G)) else ∅)
          (Finset.univ.filter fun f : E(G) ↦ f.val ∈ q'.edges ∧ o.tail f = w) := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        split_ifs at hf1 with ht
        · rw [Finset.mem_singleton.mp hf1] at hf2
          exact he_notMem (Finset.mem_filter.mp hf2).2.1
        · simp at hf1
      have hdisjH : Disjoint
          (if o.head ⟨e, hxy.edge_mem⟩ = w then ({⟨e, hxy.edge_mem⟩} : Finset E(G)) else ∅)
          (Finset.univ.filter fun f : E(G) ↦ f.val ∈ q'.edges ∧ o.head f = w) := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        split_ifs at hf1 with hh
        · rw [Finset.mem_singleton.mp hf1] at hf2
          exact he_notMem (Finset.mem_filter.mp hf2).2.1
        · simp at hf1
      have hih := ih hqF'.2.2 hqP'
      simp only [Walk.edges_cons, List.mem_cons]
      rw [hsplitT, Finset.card_union_of_disjoint hdisjT,
        hsplitH, Finset.card_union_of_disjoint hdisjH]
      let sT : Finset E(G) := if o.tail ⟨e, hxy.edge_mem⟩ = w then {⟨e, hxy.edge_mem⟩} else ∅
      have hct : (sT.card : ℤ) = if w.val = x then 1 else 0 := by
        dsimp only [sT]
        rw [htail]
        split_ifs with h1 h2 h2
        · simp
        · exact absurd (congrArg Subtype.val h1).symm h2
        · exact absurd (Subtype.ext h2.symm) h1
        · simp
      let sH : Finset E(G) := if o.head ⟨e, hxy.edge_mem⟩ = w then {⟨e, hxy.edge_mem⟩} else ∅
      have hch : (sH.card : ℤ) = if w.val = y then 1 else 0 := by
        dsimp only [sH]
        rw [hhead]
        split_ifs with h1 h2 h2
        · simp
        · exact absurd (congrArg Subtype.val h1).symm h2
        · exact absurd (Subtype.ext h2.symm) h1
        · simp
      change ((sT.card +
          (Finset.univ.filter fun f : E(G) ↦ f.val ∈ q'.edges ∧ o.tail f = w).card : ℕ) : ℤ) -
        ((sH.card +
          (Finset.univ.filter fun f : E(G) ↦ f.val ∈ q'.edges ∧ o.head f = w).card : ℕ) : ℤ) =
        (if w.val = x then 1 else 0) - (if w.val = z then 1 else 0)
      push_cast
      omega
  let fT := Finset.univ.filter fun e : E(G) ↦ e.val ∈ p.edges ∧ o.tail e = w
  let fH := Finset.univ.filter fun e : E(G) ↦ e.val ∈ p.edges ∧ o.head e = w
  have hbase' : (o.flipEdges {e | e ∈ p.edges}).outdegree w + fT.card =
      o.outdegree w + fH.card := by
    convert hbase using 2
  clear hbase
  have h1 : (fT.card : ℤ) - (fH.card : ℤ) =
      (if w.val = u then 1 else 0) - (if w.val = v then 1 else 0) := by
    convert hstep p hpF hpP using 3
  split_ifs at h1 ⊢ with hwu hwv hwv
  · exact absurd (hwu.symm.trans hwv) huv
  · have hpos : 1 ≤ o.outdegree w := by
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ y _ e hxy q' =>
        have hF := (Walk.followsOrientation_cons hxy q').mp hpF
        rw [o.outdegree_def]
        exact Finset.card_pos.mpr ⟨⟨e, hxy.edge_mem⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (hF.1.trans hwu.symm)⟩⟩
    omega
  · omega
  · omega

/-- Reversing all edges along a simple directed path `p` from `u` to `v` (`u ≠ v`) increases
`o.indegree` at `u` by `1`, decreases `o.indegree` at `v` by `1`, and leaves all other vertex
indegrees unchanged. -/
theorem indegree_flipEdges_path [Fintype E(G)] [DecidableEq α]
    (o : G.Orientation) {u v : α} (p : G.Walk u v) (hpF : p.FollowsOrientation o)
    (hpP : p.IsPath) (huv : u ≠ v) (w : V(G)) :
    (o.flipEdges {e | e ∈ p.edges}).indegree w =
      if w.val = v then o.indegree w - 1
      else if w.val = u then o.indegree w + 1
      else o.indegree w := by
  have hpF_rev : p.reverse.FollowsOrientation o.reverse :=
    (Walk.followsOrientation_reverse (o := o) p).mpr hpF
  have hpP_rev : p.reverse.IsPath := p.isPath_reverse.mpr hpP
  have hedges : {e : β | e ∈ p.edges} = {e : β | e ∈ p.reverse.edges} := by
    ext e
    simp
  rw [← (o.flipEdges {e | e ∈ p.edges}).outdegree_reverse w, reverse_flipEdges, hedges,
    o.reverse.outdegree_flipEdges_path p.reverse hpF_rev hpP_rev huv.symm w,
    o.outdegree_reverse w]

end FlipEdges

end Graph.Orientation
