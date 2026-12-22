/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.InArborescence

import PaperLib.Combinatorics.Network.EdmondsArborescence
import Mathlib.Tactic.FinCases

/-!
# Unique Directed Walks and Spanning Arborescence Extraction

This module proves directed acyclicity, walk simplicity, and walk uniqueness for branchings and
in-branchings on arbitrary (not necessarily a priori finite) vertex types `V : Type u`, obtains
unique simple directed walk characterizations of rooted arborescences and rooted in-arborescences
(`Combinatorics.Network.isRootedArborescence_iff_forall_unique_walk`,
`Combinatorics.Network.isRootedInArborescence_iff_forall_unique_walk`), and derives automatic
vertex finiteness and spanning arborescence / in-arborescence extraction from reachability
hypotheses (`Combinatorics.Network.exists_subset_isRootedArborescence_of_forall_directedReachable`,
`Combinatorics.Network.exists_subset_isRootedInArborescence_of_forall_directedReachable`).

## Main declarations

* `Combinatorics.Network.isAcyclic_of_isBranching`,
  `Combinatorics.Network.IsInBranching.isAcyclic`,
  `Combinatorics.Network.isPath_of_isBranching`,
  `Combinatorics.Network.IsInBranching.isPath`,
  `Combinatorics.Network.restrictedWalk_eq_of_isBranching`,
  `Combinatorics.Network.IsInBranching.restrictedWalk_eq`: directed acyclicity, walk simplicity,
  and walk uniqueness in branchings and in-branchings without finiteness assumptions on `V`.
* `Combinatorics.Network.unique_walk_of_isRootedArborescence`,
  `Combinatorics.Network.rootedArborescenceWalk`,
  `Combinatorics.Network.rootedArborescenceWalk_eq`,
  `Combinatorics.Network.rootedArborescenceWalk_root`,
  `Combinatorics.Network.isPath_rootedArborescenceWalk`,
  `Combinatorics.Network.isRootedArborescence_iff_forall_unique_walk`: canonical unique simple
  directed walks and unique-walk characterization of rooted arborescences.
* `Combinatorics.Network.IsRootedInArborescence.unique_walk`,
  `Combinatorics.Network.IsRootedInArborescence.walk`,
  `Combinatorics.Network.IsRootedInArborescence.walk_eq`,
  `Combinatorics.Network.IsRootedInArborescence.walk_root`,
  `Combinatorics.Network.IsRootedInArborescence.isPath_walk`,
  `Combinatorics.Network.isRootedInArborescence_iff_forall_unique_walk`: dual unique simple
  directed walks and unique-walk characterization of rooted in-arborescences.
* `Combinatorics.Network.finite_of_forall_directedReachable_from`,
  `Combinatorics.Network.finite_of_forall_directedReachable_to`,
  `Combinatorics.Network.exists_subset_isRootedArborescence_of_forall_directedReachable`,
  `Combinatorics.Network.exists_subset_isRootedInArborescence_of_forall_directedReachable`:
  automatic vertex finiteness and spanning arborescence / in-arborescence extraction.
* `Combinatorics.Network.exists_nontrivial_spanningArborescence_witness`: concrete `[Nontrivial]`
  extraction, unique-walk, and non-extraction witness on `Fin 3` with parallel arcs (`Fin 2`).

## References

* Uri Mendlovic, Yossi Matias, *Existence of Deadlock-Free Routing for Arbitrary Networks*,
  arXiv:2503.04583 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.Network

open Set Finset TauCeti
open scoped Graph

universe u v

/-! ### 1. Acyclicity and Unique Directed Walks on Arbitrary Vertex Sets -/

section UniqueWalks

variable {V : Type u} {Q : V → V → Type v}

private def restrictedWalkToUndir {B : Finset (Σ u v, Q u v)} {a : V} :
    ∀ {b : V}, ArrowWalk (ArrowSubgraph.restrictHom B) a b →
      (underlyingMultigraph B).Walk a b
  | _, @Quiver.Path.nil _ .(_) _ => Graph.Walk.nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ q e =>
    (restrictedWalkToUndir q).append
      (Graph.IsLink.toWalk (underlyingMultigraph_isLink_of_mem e.property))

private theorem restrictedWalkToUndir_support {B : Finset (Σ u v, Q u v)} {a b : V}
    (q : ArrowWalk (ArrowSubgraph.restrictHom B) a b) :
    (restrictedWalkToUndir q).support =
      ArrowWalk.vertices (Q := ArrowSubgraph.restrictHom B) q := by
  induction q with
  | nil =>
    rw [ArrowWalk.vertices_nil]
    change (Graph.Walk.nil : (underlyingMultigraph B).Walk a a).support = [a]
    rw [Graph.Walk.support_nil]
  | @cons y z q e ih =>
    change ((restrictedWalkToUndir q).append
      (Graph.IsLink.toWalk (underlyingMultigraph_isLink_of_mem e.property))).support =
      ArrowWalk.vertices (Q := ArrowSubgraph.restrictHom B) (ArrowWalk.cons q e)
    rw [Graph.Walk.support_append, ih, Graph.IsLink.support_toWalk, List.tail_cons,
      ArrowWalk.vertices_cons, List.concat_eq_append]

private theorem restrictedWalkToUndir_edges {B : Finset (Σ u v, Q u v)} {a b : V}
    (q : ArrowWalk (ArrowSubgraph.restrictHom B) a b) :
    (restrictedWalkToUndir q).edges =
      (ArrowWalk.arrows (Q := ArrowSubgraph.restrictHom B) q).map (ArrowSubgraph.arrowIncl B) := by
  induction q with
  | nil =>
    simp [restrictedWalkToUndir, ArrowWalk.arrows_nil]
  | @cons y z q e ih =>
    change ((restrictedWalkToUndir q).append
      (Graph.IsLink.toWalk (underlyingMultigraph_isLink_of_mem e.property))).edges =
      (ArrowWalk.arrows (Q := ArrowSubgraph.restrictHom B) (ArrowWalk.cons q e)).map
        (ArrowSubgraph.arrowIncl B)
    rw [Graph.Walk.edges_append, ih, Graph.IsLink.edges_toWalk, ArrowWalk.arrows_cons,
      List.map_append]
    rfl

private theorem restrictedWalkToUndir_length {B : Finset (Σ u v, Q u v)} {a b : V}
    (q : ArrowWalk (ArrowSubgraph.restrictHom B) a b) :
    (restrictedWalkToUndir q).length =
      ArrowWalk.length (Q := ArrowSubgraph.restrictHom B) q := by
  induction q with
  | nil =>
    change (Graph.Walk.nil : (underlyingMultigraph B).Walk a a).length =
      @Quiver.Path.length V ⟨ArrowSubgraph.restrictHom B⟩ a a
        (@Quiver.Path.nil V ⟨ArrowSubgraph.restrictHom B⟩ a)
    rw [Graph.Walk.length_nil, @Quiver.Path.length_nil V ⟨ArrowSubgraph.restrictHom B⟩]
  | @cons y z q e ih =>
    change ((restrictedWalkToUndir q).append
      (Graph.IsLink.toWalk (underlyingMultigraph_isLink_of_mem e.property))).length =
      ArrowWalk.length (Q := ArrowSubgraph.restrictHom B) q + 1
    rw [Graph.Walk.length_append, Graph.IsLink.length_toWalk, ih]

private theorem closed_restrictedWalk_eq_nil_of_isForest {B : Finset (Σ u v, Q u v)}
    (hF : (underlyingMultigraph B).IsForest) {x : V}
    (c : ArrowWalk (ArrowSubgraph.restrictHom B) x x) : c = ArrowWalk.nil x := by
  by_contra hc_ne
  have hlen_pos : 0 < ArrowWalk.length (Q := ArrowSubgraph.restrictHom B) c :=
    Nat.pos_of_ne_zero fun h0 ↦ hc_ne (@Quiver.Path.eq_nil_of_length_zero V
      ⟨ArrowSubgraph.restrictHom B⟩ x c h0)
  obtain ⟨c', hc'cyc, -⟩ := ArrowWalk.exists_isCycle_arrows_subset c hlen_pos
  obtain ⟨hc'pos, hc'nodup⟩ := (ArrowWalk.isCycle_def c').mp hc'cyc
  have hw_cyc : (restrictedWalkToUndir c').IsCycle := by
    rw [Graph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · intro hnil
      have hlen0 : (restrictedWalkToUndir c').length = 0 := by
        rw [hnil, Graph.Walk.length_nil]
      rw [restrictedWalkToUndir_length] at hlen0
      exact Nat.ne_of_gt hc'pos hlen0
    · rw [restrictedWalkToUndir_edges]
      exact hc'cyc.nodup_arrows.map (ArrowSubgraph.arrowIncl B).injective
    · rw [restrictedWalkToUndir_support]
      exact hc'nodup
  exact Graph.isForest_def.mp hF (restrictedWalkToUndir c') hw_cyc

/-- Every branching `B` is directed-acyclic (`ArrowSubgraph.IsAcyclic B`), with no finiteness
assumption on `V`. -/
theorem isAcyclic_of_isBranching {B : Finset (Σ u v, Q u v)} (hB : IsBranching B) :
    ArrowSubgraph.IsAcyclic B := by
  rw [ArrowSubgraph.isAcyclic_def,
    @TauCeti.Quiver.isAcyclic_def V ⟨ArrowSubgraph.restrictHom B⟩]
  intro a c
  exact closed_restrictedWalk_eq_nil_of_isForest hB.isForest c

/-- Every in-branching `B` is directed-acyclic (`ArrowSubgraph.IsAcyclic B`), with no finiteness
assumption on `V`. -/
theorem IsInBranching.isAcyclic {B : Finset (Σ u v, Q u v)} (hB : IsInBranching B) :
    ArrowSubgraph.IsAcyclic B := by
  rw [ArrowSubgraph.isAcyclic_def,
    @TauCeti.Quiver.isAcyclic_def V ⟨ArrowSubgraph.restrictHom B⟩]
  intro a c
  exact closed_restrictedWalk_eq_nil_of_isForest hB.1 c

/-- Every directed walk along a branching `B` is a simple directed path. -/
theorem isPath_of_isBranching {B : Finset (Σ u v, Q u v)} (hB : IsBranching B) {s t : V}
    (p : ArrowWalk (ArrowSubgraph.restrictHom B) s t) : p.IsPath := by
  rw [ArrowWalk.isPath_def]
  exact @TauCeti.Quiver.IsAcyclic.vertices_nodup V ⟨ArrowSubgraph.restrictHom B⟩
    (isAcyclic_of_isBranching hB) s t p

/-- Every directed walk along an in-branching `B` is a simple directed path. -/
theorem IsInBranching.isPath {B : Finset (Σ u v, Q u v)} (hB : IsInBranching B) {s t : V}
    (p : ArrowWalk (ArrowSubgraph.restrictHom B) s t) : p.IsPath := by
  rw [ArrowWalk.isPath_def]
  exact @TauCeti.Quiver.IsAcyclic.vertices_nodup V ⟨ArrowSubgraph.restrictHom B⟩ hB.isAcyclic
    s t p

/-- Any two directed walks along a branching `B` between the same endpoints `s` and `t` are
equal. -/
theorem restrictedWalk_eq_of_isBranching {B : Finset (Σ u v, Q u v)} (hB : IsBranching B) {s t : V}
    (p q : ArrowWalk (ArrowSubgraph.restrictHom B) s t) : p = q := by
  have hacyc : @TauCeti.Quiver.IsAcyclic V ⟨ArrowSubgraph.restrictHom B⟩ :=
    ArrowSubgraph.isAcyclic_iff.mp (isAcyclic_of_isBranching hB)
  have hdeg := ((isBranching_iff B).mp hB).2
  induction p with
  | nil => exact (@TauCeti.Quiver.IsAcyclic.eq_nil V ⟨ArrowSubgraph.restrictHom B⟩ hacyc _ q).symm
  | @cons x y p e ih =>
    cases q with
    | nil =>
      exact @TauCeti.Quiver.IsAcyclic.eq_nil V ⟨ArrowSubgraph.restrictHom B⟩ hacyc _
        (ArrowWalk.cons (Q := ArrowSubgraph.restrictHom B) p e)
    | @cons z _ q e' =>
      have heq_arrow : (⟨x, y, e.val⟩ : Σ u v, Q u v) = ⟨z, y, e'.val⟩ :=
        hdeg y e.property e'.property rfl rfl
      have hxz : x = z := (Sigma.mk.inj_iff.mp heq_arrow).1
      subst hxz
      have he : e = e' := by
        apply Subtype.ext
        have hheq := (Sigma.mk.inj_iff.mp heq_arrow).2
        exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq hheq)).2
      subst he
      rw [ih q]

/-- Any two directed walks along an in-branching `B` between the same endpoints `s` and `t` are
equal. -/
theorem IsInBranching.restrictedWalk_eq {B : Finset (Σ u v, Q u v)} (hB : IsInBranching B) {s t : V}
    (p q : ArrowWalk (ArrowSubgraph.restrictHom B) s t) : p = q :=
  reverseRestrictedWalkEquiv.injective
    (restrictedWalk_eq_of_isBranching ((isBranching_reverseArcs_iff B).mpr hB) _ _)

/-- In an arborescence `B` rooted at `r` (on an arbitrary vertex type `V`), every vertex `v` admits
a unique directed walk from `r` to `v` along `B`. -/
theorem unique_walk_of_isRootedArborescence {r : V} {B : Finset (Σ u v, Q u v)}
    (hB : IsRootedArborescence r B) (v : V) :
    Nonempty (Unique (ArrowWalk (ArrowSubgraph.restrictHom B) r v)) := by
  obtain ⟨p⟩ := directedReachable_iff_nonempty_restrictWalk.mp (hB.reachable v)
  have harb := ((isRootedArborescence_iff r B).mp hB).1
  have hbr := ((isArborescence_iff B).mp harb).1
  exact ⟨⟨⟨p⟩, fun q ↦ restrictedWalk_eq_of_isBranching hbr q p⟩⟩

/-- Canonical unique directed walk from `r` to `v` in an arborescence `B` rooted at `r`. -/
noncomputable def rootedArborescenceWalk {r : V} {B : Finset (Σ u v, Q u v)}
    (hB : IsRootedArborescence r B) (v : V) : ArrowWalk (ArrowSubgraph.restrictHom B) r v :=
  Classical.choice (directedReachable_iff_nonempty_restrictWalk.mp (hB.reachable v))

/-- Every directed walk from `r` to `v` along a rooted arborescence `B` equals
`rootedArborescenceWalk hB v`. -/
theorem rootedArborescenceWalk_eq {r : V} {B : Finset (Σ u v, Q u v)}
    (hB : IsRootedArborescence r B) {v : V}
    (q : ArrowWalk (ArrowSubgraph.restrictHom B) r v) : q = rootedArborescenceWalk hB v :=
  restrictedWalk_eq_of_isBranching
    (((isArborescence_iff B).mp ((isRootedArborescence_iff r B).mp hB).1).1)
    q (rootedArborescenceWalk hB v)

/-- The canonical walk from `r` to `r` in a rooted arborescence is `ArrowWalk.nil r`. -/
@[simp]
theorem rootedArborescenceWalk_root {r : V} {B : Finset (Σ u v, Q u v)}
    (hB : IsRootedArborescence r B) : rootedArborescenceWalk hB r = ArrowWalk.nil r :=
  (rootedArborescenceWalk_eq hB (ArrowWalk.nil r)).symm

/-- Every canonical walk `rootedArborescenceWalk hB v` in a rooted arborescence is a simple
directed path. -/
theorem isPath_rootedArborescenceWalk {r : V} {B : Finset (Σ u v, Q u v)}
    (hB : IsRootedArborescence r B) (v : V) : (rootedArborescenceWalk hB v).IsPath := by
  rw [ArrowWalk.isPath_def]
  have hbr := ((isArborescence_iff B).mp ((isRootedArborescence_iff r B).mp hB).1).1
  exact @TauCeti.Quiver.IsAcyclic.vertices_nodup V ⟨ArrowSubgraph.restrictHom B⟩
    (isAcyclic_of_isBranching hbr) r v (rootedArborescenceWalk hB v)

private theorem finite_of_forall_directedReachable_from_aux {F : Finset (Σ u v, Q u v)} {r : V}
    (h : ∀ v : V, DirectedReachable F r v) : Finite V := by
  classical
  have hfin : ({r} ∪ (fun a : Σ u v, Q u v ↦ a.2.1) '' (F : Set (Σ u v, Q u v))).Finite :=
    (Set.finite_singleton r).union (F.finite_toSet.image _)
  refine Set.finite_univ_iff.mp (hfin.subset fun v _ ↦ ?_)
  obtain ⟨p, hp⟩ := reachableWithout_def.mp (h v)
  have hv_mem : v ∈ ArrowWalk.vertices (Q := Q) p := @Quiver.Path.end_mem_vertices V ⟨Q⟩ r v p
  rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.mem_cons] at hv_mem
  rcases hv_mem with rfl | hv_img
  · exact Or.inl rfl
  · obtain ⟨a, ha_arrows, rfl⟩ := List.mem_map.mp hv_img
    exact Or.inr ⟨a, by simpa using hp a ha_arrows, rfl⟩

/-- **Unique Directed Walk Characterization of Rooted Arborescences** (on an arbitrary, not
necessarily a priori finite, vertex type `V`): `B` is an arborescence rooted at `r` iff for every
vertex `v : V`, there is a unique directed walk from `r` to `v` along `B`. -/
theorem isRootedArborescence_iff_forall_unique_walk {r : V} {B : Finset (Σ u v, Q u v)} :
    IsRootedArborescence r B ↔
      ∀ v : V, Nonempty (Unique (ArrowWalk (ArrowSubgraph.restrictHom B) r v)) := by
  refine ⟨fun hB v ↦ unique_walk_of_isRootedArborescence hB v, fun huniq ↦ ?_⟩
  classical
  have hreach : ∀ v : V, DirectedReachable B r v := fun v ↦
    directedReachable_iff_nonempty_restrictWalk.mpr ⟨(Classical.choice (huniq v)).default⟩
  have hVfin : Finite V := finite_of_forall_directedReachable_from_aux hreach
  rw [isRootedArborescence_iff_inDegree_and_reachable]
  refine ⟨?_, fun v hv ↦ ?_, hreach⟩
  · rw [ArrowSubgraph.inDegree_eq_zero_iff]
    intro ⟨u, w, e⟩ haB hwr
    dsimp at hwr; subst hwr
    let p_u := (Classical.choice (huniq u)).default
    let hU := Classical.choice (huniq w)
    have hloop : ArrowWalk.cons p_u (⟨e, haB⟩ : ArrowSubgraph.restrictHom B u w) =
        ArrowWalk.nil w :=
      (hU.uniq (ArrowWalk.cons p_u ⟨e, haB⟩)).trans (hU.uniq (ArrowWalk.nil w)).symm
    exact (@Quiver.Path.cons_ne_nil V ⟨ArrowSubgraph.restrictHom B⟩ w u p_u ⟨e, haB⟩ hloop).elim
  · have hle : ArrowSubgraph.inDegree B v ≤ 1 := by
      rw [ArrowSubgraph.inDegree_def, ArrowSubgraph.inArcs_def, Finset.card_le_one]
      intro a₁ ha₁ a₂ ha₂
      obtain ⟨ha₁B, ha₁v⟩ := Finset.mem_filter.mp ha₁
      obtain ⟨ha₂B, ha₂v⟩ := Finset.mem_filter.mp ha₂
      rcases a₁ with ⟨u₁, w₁, e₁⟩
      rcases a₂ with ⟨u₂, w₂, e₂⟩
      dsimp at ha₁v ha₂v
      subst w₁
      subst w₂
      let p₁ : ArrowWalk (ArrowSubgraph.restrictHom B) r v :=
        ArrowWalk.cons (Classical.choice (huniq u₁)).default ⟨e₁, ha₁B⟩
      let p₂ : ArrowWalk (ArrowSubgraph.restrictHom B) r v :=
        ArrowWalk.cons (Classical.choice (huniq u₂)).default ⟨e₂, ha₂B⟩
      have hU := Classical.choice (huniq v)
      have hp : p₁ = p₂ := (hU.uniq p₁).trans (hU.uniq p₂).symm
      have hu : u₁ = u₂ := @Quiver.Path.obj_eq_of_cons_eq_cons V ⟨ArrowSubgraph.restrictHom B⟩
        r u₁ u₂ v _ _ ⟨e₁, ha₁B⟩ ⟨e₂, ha₂B⟩ hp
      subst hu
      have he : (⟨e₁, ha₁B⟩ : ArrowSubgraph.restrictHom B u₁ v) = ⟨e₂, ha₂B⟩ :=
        eq_of_heq (@Quiver.Path.hom_heq_of_cons_eq_cons V ⟨ArrowSubgraph.restrictHom B⟩
          r u₁ u₁ v _ _ ⟨e₁, ha₁B⟩ ⟨e₂, ha₂B⟩ hp)
      cases he
      rfl
    have hpos : 0 < ArrowSubgraph.inDegree B v := by
      rw [ArrowSubgraph.inDegree_def, ArrowSubgraph.inArcs_def, Finset.card_pos]
      cases hp : (Classical.choice (huniq v)).default with
      | nil => exact (hv rfl).elim
      | @cons u _ _ e => exact ⟨⟨u, v, e.val⟩, Finset.mem_filter.mpr ⟨e.property, rfl⟩⟩
    omega

/-- In an in-arborescence `B` rooted at `r` (on an arbitrary vertex type `V`), every vertex `v`
admits a unique directed walk from `v` to `r` along `B`. -/
theorem IsRootedInArborescence.unique_walk {r : V} {B : Finset (Σ u v, Q u v)}
    (hB : IsRootedInArborescence r B) (v : V) :
    Nonempty (Unique (ArrowWalk (ArrowSubgraph.restrictHom B) v r)) := by
  obtain ⟨hU⟩ :=
    unique_walk_of_isRootedArborescence ((isRootedArborescence_reverseArcs_iff r B).mpr hB) v
  exact ⟨{ default := reverseRestrictedWalkEquiv.symm hU.default
           uniq := fun q ↦ by
             have := hU.uniq (reverseRestrictedWalkEquiv q)
             exact (Equiv.symm_apply_apply reverseRestrictedWalkEquiv q).symm.trans
               (congrArg reverseRestrictedWalkEquiv.symm this) }⟩

/-- Canonical unique directed walk from `v` to `r` in an in-arborescence `B` rooted at `r`. -/
noncomputable def IsRootedInArborescence.walk {r : V} {B : Finset (Σ u v, Q u v)}
    (hB : IsRootedInArborescence r B) (v : V) : ArrowWalk (ArrowSubgraph.restrictHom B) v r :=
  Classical.choice (directedReachable_iff_nonempty_restrictWalk.mp (hB.reachable v))

/-- Every directed walk from `v` to `r` along a rooted in-arborescence `B` equals `hB.walk v`. -/
theorem IsRootedInArborescence.walk_eq {r : V} {B : Finset (Σ u v, Q u v)}
    (hB : IsRootedInArborescence r B) {v : V}
    (q : ArrowWalk (ArrowSubgraph.restrictHom B) v r) : q = hB.walk v := by
  obtain ⟨hU⟩ := hB.unique_walk v
  exact (hU.uniq q).trans (hU.uniq (hB.walk v)).symm

/-- The canonical walk from `r` to `r` in a rooted in-arborescence is `ArrowWalk.nil r`. -/
@[simp]
theorem IsRootedInArborescence.walk_root {r : V} {B : Finset (Σ u v, Q u v)}
    (hB : IsRootedInArborescence r B) : hB.walk r = ArrowWalk.nil r :=
  (hB.walk_eq (ArrowWalk.nil r)).symm

/-- Every canonical walk `hB.walk v` in a rooted in-arborescence is a simple directed path. -/
theorem IsRootedInArborescence.isPath_walk {r : V} {B : Finset (Σ u v, Q u v)}
    (hB : IsRootedInArborescence r B) (v : V) : (hB.walk v).IsPath := by
  rw [ArrowWalk.isPath_def]
  exact @TauCeti.Quiver.IsAcyclic.vertices_nodup V ⟨ArrowSubgraph.restrictHom B⟩ hB.1.1.isAcyclic
    v r (hB.walk v)

/-- **Unique Directed Walk Characterization of Rooted In-Arborescences** (on an arbitrary, not
necessarily a priori finite, vertex type `V`): `B` is an in-arborescence rooted at `r` iff for
every vertex `v : V`, there is a unique directed walk from `v` to `r` along `B`. -/
theorem isRootedInArborescence_iff_forall_unique_walk {r : V} {B : Finset (Σ u v, Q u v)} :
    IsRootedInArborescence r B ↔
      ∀ v : V, Nonempty (Unique (ArrowWalk (ArrowSubgraph.restrictHom B) v r)) := by
  rw [isRootedInArborescence_iff_reverseArcs, isRootedArborescence_iff_forall_unique_walk]
  refine forall_congr' fun v ↦ ⟨fun ⟨hU⟩ ↦ ⟨{
      default := reverseRestrictedWalkEquiv.symm hU.default
      uniq := fun q ↦ (Equiv.symm_apply_apply reverseRestrictedWalkEquiv q).symm.trans
        (congrArg reverseRestrictedWalkEquiv.symm (hU.uniq (reverseRestrictedWalkEquiv q)))
    }⟩, fun ⟨hU⟩ ↦ ⟨{
      default := reverseRestrictedWalkEquiv hU.default
      uniq := fun q ↦ (Equiv.apply_symm_apply reverseRestrictedWalkEquiv q).symm.trans
        (congrArg reverseRestrictedWalkEquiv (hU.uniq (reverseRestrictedWalkEquiv.symm q)))
    }⟩⟩

end UniqueWalks

/-! ### 2. Automatic Finiteness and Spanning Extraction -/

section SpanningExtraction

variable {V : Type u} {Q : V → V → Type v}

/-- If every vertex `v : V` is directed-reachable from `r` along a finite arrow subset `F`, then
the vertex type `V` is automatically finite. -/
theorem finite_of_forall_directedReachable_from {F : Finset (Σ u v, Q u v)} {r : V}
    (h : ∀ v : V, DirectedReachable F r v) : Finite V :=
  finite_of_forall_directedReachable_from_aux h

/-- If `r` is directed-reachable from every vertex `v : V` along a finite arrow subset `F`, then
the vertex type `V` is automatically finite. -/
theorem finite_of_forall_directedReachable_to {F : Finset (Σ u v, Q u v)} {r : V}
    (h : ∀ v : V, DirectedReachable F v r) : Finite V :=
  finite_of_forall_directedReachable_from (F := reverseArcs F) (r := r)
    fun v ↦ directedReachable_reverseArcs_iff.mpr (h v)

/-- **Spanning Arborescence Extraction**: for any vertex type `V` (without an a priori `[Finite V]`
hypothesis), root `r : V`, and finite arrow subset `F`, if every vertex `v : V` is
directed-reachable from `r` along `F`, then `F` contains an arborescence `T ⊆ F` rooted at `r`. -/
theorem exists_subset_isRootedArborescence_of_forall_directedReachable
    {F : Finset (Σ u v, Q u v)} {r : V} (h : ∀ v : V, DirectedReachable F r v) :
    ∃ T ⊆ F, IsRootedArborescence r T := by
  classical
  have hVfin : Finite V := finite_of_forall_directedReachable_from h
  have hcut : ∀ X : Finset V, X.Nonempty → r ∉ X → 1 ≤ ArrowSubgraph.cutInDegree F X := by
    intro X ⟨x, hxX⟩ hrX
    obtain ⟨p, hp⟩ := reachableWithout_def.mp (h x)
    obtain ⟨u, w, e, he_arrows, huX, hwX⟩ :=
      ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := (X : Set V)ᶜ) p hrX
        (by simpa using hxX)
    have heF : (⟨u, w, e⟩ : Σ a b, Q a b) ∈ F := by
      simpa using hp ⟨u, w, e⟩ he_arrows
    rw [ArrowSubgraph.cutInDegree_def]
    exact Finset.one_le_card.mpr ⟨⟨u, w, e⟩, ArrowSubgraph.mem_cutInArcs.mpr
      ⟨heF, by simpa using huX, by simpa using hwX⟩⟩
  obtain ⟨B, hsub, harb, _⟩ :=
    (ArrowSubgraph.exists_disjoint_isRootedArborescence_iff_forall_le_cutInDegree F r 1).mpr hcut
  exact ⟨B 0, hsub 0, harb 0⟩

/-- **Spanning In-Arborescence Extraction**: for any vertex type `V` (without an a priori
`[Finite V]` hypothesis), root `r : V`, and finite arrow subset `F`, if `r` is directed-reachable
from every vertex `v : V` along `F`, then `F` contains an in-arborescence `T ⊆ F` rooted at
`r`. -/
theorem exists_subset_isRootedInArborescence_of_forall_directedReachable
    {F : Finset (Σ u v, Q u v)} {r : V} (h : ∀ v : V, DirectedReachable F v r) :
    ∃ T ⊆ F, IsRootedInArborescence r T := by
  obtain ⟨T', hT'sub, hT'arb⟩ :=
    exists_subset_isRootedArborescence_of_forall_directedReachable (F := reverseArcs F) (r := r)
      fun v ↦ directedReachable_reverseArcs_iff.mpr (h v)
  refine ⟨reverseArcs T', ?_, ?_⟩
  · simpa using reverseArcs_subset_iff.mpr hT'sub
  · rwa [isRootedInArborescence_iff_reverseArcs, reverseArcs_reverseArcs]

end SpanningExtraction

/-! ### 3. Non-Vacuity and Hypothesis-Sharpness Witness -/

section Witness

private def spanArbWitnessHom : Fin 3 → Fin 3 → Type
  | 1, 0 => Fin 2
  | 0, 2 => Unit
  | 2, 1 => Unit
  | _, _ => Empty

/-- Concrete `[Nontrivial]` witness on `Fin 3` with parallel arcs (`Fin 2` from `1` to `0`):
from the 4-arc subset `F` reaching `0`, spanning extraction extracts a rooted in-arborescence `T`
with unique simple directed walks to `0` (`IsRootedInArborescence.unique_walk` and
`IsRootedInArborescence.isPath_walk`), whereas deleting `2 → 1` breaks reachability of `0` from
`2`. -/
theorem exists_nontrivial_spanningArborescence_witness :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (Q : V → V → Type) (F T F_broken : Finset (Σ u v, Q u v)) (r : V),
      T ⊆ F ∧ F_broken ⊆ F ∧ T.card < F.card ∧
      IsRootedInArborescence r T ∧
      (∀ v : V, Nonempty (Unique (ArrowWalk (ArrowSubgraph.restrictHom T) v r))) ∧
      (∃ u : V, ¬ DirectedReachable F_broken u r) := by
  classical
  let a10 : Σ u v, spanArbWitnessHom u v := ⟨1, 0, (0 : Fin 2)⟩
  let a10' : Σ u v, spanArbWitnessHom u v := ⟨1, 0, (1 : Fin 2)⟩
  let a02 : Σ u v, spanArbWitnessHom u v := ⟨0, 2, ()⟩
  let a21 : Σ u v, spanArbWitnessHom u v := ⟨2, 1, ()⟩
  let F : Finset (Σ u v, spanArbWitnessHom u v) := {a10, a10', a02, a21}
  let F_broken : Finset (Σ u v, spanArbWitnessHom u v) := {a10, a10', a02}
  have hreach : ∀ v : Fin 3, DirectedReachable F v 0 := by
    have h10 : DirectedReachable F (1 : Fin 3) 0 :=
      (ReachableWithout.refl _ (1 : Fin 3)).tail (0 : Fin 2) (by simp [F, a10])
    have h21 : DirectedReachable F (2 : Fin 3) 1 :=
      (ReachableWithout.refl _ (2 : Fin 3)).tail () (by simp [F, a21])
    intro v; fin_cases v; exacts [ReachableWithout.refl _ 0, h10, h21.trans h10]
  obtain ⟨T, hTF, hT_root⟩ :=
    exists_subset_isRootedInArborescence_of_forall_directedReachable hreach
  have hbrokenF : F_broken ⊆ F := fun x hx ↦ by
    simp only [F_broken, F, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have ha10_ne_a10' : a10 ≠ a10' := fun h ↦ by
    have hval : ((0 : Fin 2) : ℕ) = ((1 : Fin 2) : ℕ) :=
      congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2)
    omega
  have ha10'_ne_21 : a10' ≠ a21 := fun h ↦ absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
  have hcard_lt : T.card < F.card := by
    have hTcard : T.card = 2 := by
      have hbr : IsBranching (reverseArcs T) :=
        ((isArborescence_iff _).mp ((isRootedArborescence_iff 0 _).mp
          ((isRootedArborescence_reverseArcs_iff 0 T).mpr hT_root)).1).1
      rw [← card_reverseArcs T, hbr.card_eq_card_headSet,
        ((isRootedArborescence_reverseArcs_iff 0 T).mpr hT_root).headSet_eq_erase,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    have hFcard : F.card = 4 := by
      have ha10_ne_02 : a10 ≠ a02 := fun h ↦ absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
      have ha10_ne_21 : a10 ≠ a21 := fun h ↦ absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
      have ha10'_ne_02 : a10' ≠ a02 := fun h ↦ absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
      have ha02_ne_21 : a02 ≠ a21 := fun h ↦ absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
      simp [F, ha10_ne_a10', ha10_ne_02, ha10_ne_21, ha10'_ne_02, ha10'_ne_21, ha02_ne_21]
    omega
  have hnot_reach : ¬ DirectedReachable F_broken (2 : Fin 3) 0 := fun h ↦ by
    have hmem : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) :=
      h.mem_of_mem rfl fun x y e hx hnot ↦ by
        rcases hx with rfl
        have hF : (⟨2, y, e⟩ : Σ u v, spanArbWitnessHom u v) ∈ F_broken := by simpa using hnot
        simp only [F_broken, Finset.mem_insert, Finset.mem_singleton] at hF
        rcases hF with h1 | h2 | h3 <;>
          exact absurd (Sigma.mk.inj_iff.mp (by first | exact h1 | exact h2 | exact h3)).1
            (by decide)
    exact absurd hmem (by decide)
  exact ⟨Fin 3, inferInstance, inferInstance, inferInstance, spanArbWitnessHom, F, T, F_broken,
    0, hTF, hbrokenF, hcard_lt, hT_root, hT_root.unique_walk, ⟨2, hnot_reach⟩⟩

end Witness

end Combinatorics.Network
