/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessCut
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Cyclic Edge Connectivity of Simple Graphs

This module defines *cyclic $k$-edge connectivity* (`SimpleGraph.IsCyclicallyEdgeConnected`) for
simple graphs and develops reusable edge-boundary, vertex-connectivity, acyclic-cut, and bipartite
cubic cut-classification lemmas on `G.paEdgeBdy U` and `G.induce U`:

1. **Cyclic $k$-edge connectivity**: `SimpleGraph.HasCycleInComponent`,
   `SimpleGraph.IsCyclicallyEdgeConnected`, monotonicity, isomorphism invariance, and the base
   bound on graphs of order at most `5` (including $K_4$).
2. **Edge boundary and degree sum**: `SimpleGraph.paEdgeBdy_subset_edgeSet`,
   `SimpleGraph.sum_degree_eq_two_mul_ncard_induce_add_ncard_paEdgeBdy`, and
   `SimpleGraph.IsRegularOfDegree.mul_ncard_eq_two_mul_ncard_induce_add_ncard_paEdgeBdy`.
3. **Connectivity cut bounds**: `SimpleGraph.le_ncard_paEdgeBdy_of_isEdgeConnected`,
   `SimpleGraph.three_le_ncard_paEdgeBdy_of_isVertexConnected_three`, and connectedness of both
   sides of cuts of size at most `5` in 3-edge- and 3-vertex-connected finite graphs.
4. **Acyclic induced cuts and cubic cut classification**: `SimpleGraph.HasCycleInSet`, the forest
   edge bound `SimpleGraph.ncard_edgeSet_induce_add_one_le_of_not_hasCycleInSet`, the cubic acyclic
   3-cut lemma, and the cubic acyclic 4-cut lemma.
5. **Cyclic connectivity and bipartite 3-cut monochromaticity**:
   `SimpleGraph.not_hasCycleInSet_or_compl_of_isCyclicallyEdgeConnected`,
   `SimpleGraph.exists_four_bond_of_cyclically_four_not_five`, and
   `SimpleGraph.exists_bool_eq_of_bipartite_cubic_paEdgeBdy_three`.

## Main declarations

* `SimpleGraph.HasCycleInComponent`, `SimpleGraph.IsCyclicallyEdgeConnected`,
  `SimpleGraph.isCyclicallyEdgeConnected_def`, `SimpleGraph.isCyclicallyEdgeConnected_iff`,
  `SimpleGraph.IsCyclicallyEdgeConnected.mono`, `SimpleGraph.Iso.isCyclicallyEdgeConnected_iff`,
  `SimpleGraph.isCyclicallyEdgeConnected_completeGraph_fin4`.
* `SimpleGraph.paEdgeBdy_subset_edgeSet`,
  `SimpleGraph.sum_degree_eq_two_mul_ncard_induce_add_ncard_paEdgeBdy`,
  `SimpleGraph.IsRegularOfDegree.mul_ncard_eq_two_mul_ncard_induce_add_ncard_paEdgeBdy`.
* `SimpleGraph.le_ncard_paEdgeBdy_of_isEdgeConnected`,
  `SimpleGraph.three_le_ncard_paEdgeBdy_of_isVertexConnected_three`,
  `SimpleGraph.connected_induce_of_isEdgeConnected_three_of_ncard_paEdgeBdy_le_five`,
  `SimpleGraph.connected_induce_of_isVertexConnected_three_of_ncard_paEdgeBdy_le_five`.
* `SimpleGraph.HasCycleInSet`, `SimpleGraph.hasCycleInSet_def`, `SimpleGraph.hasCycleInSet_iff`,
  `SimpleGraph.not_hasCycleInSet_iff_isAcyclic`,
  `SimpleGraph.ncard_edgeSet_induce_add_one_le_of_not_hasCycleInSet`,
  `SimpleGraph.ncard_eq_one_of_cubic_of_not_hasCycleInSet_of_paEdgeBdy_le_three`,
  `SimpleGraph.ncard_eq_two_and_exists_adj_of_cubic_of_not_hasCycleInSet_of_paEdgeBdy_eq_four`.
* `SimpleGraph.not_hasCycleInSet_or_compl_of_isCyclicallyEdgeConnected`,
  `SimpleGraph.exists_four_bond_of_cyclically_four_not_five`.
* `SimpleGraph.exists_bool_eq_of_bipartite_cubic_paEdgeBdy_three`.

## References

* Meike Weiß, Alice C. Niemeyer, *Strong Embeddings of 3-Connected Cubic Planar Graphs on
  Surfaces of non-negative Euler Characteristic*, arXiv:2407.17972 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

universe u v

namespace SimpleGraph

section CyclicEdgeConnectivity

variable {V : Type u} {W : Type v}

/-- A connected component `c` of a simple graph `G` contains a cycle if there is a vertex `v` in
`c` and a closed walk `p : G.Walk v v` that is a cycle (`p.IsCycle`). -/
def HasCycleInComponent (G : SimpleGraph V) (c : G.ConnectedComponent) : Prop :=
  ∃ (v : V) (p : G.Walk v v), G.connectedComponentMk v = c ∧ p.IsCycle

theorem hasCycleInComponent_def (G : SimpleGraph V) (c : G.ConnectedComponent) :
    G.HasCycleInComponent c =
      ∃ (v : V) (p : G.Walk v v), G.connectedComponentMk v = c ∧ p.IsCycle := rfl

@[simp, grind =]
theorem hasCycleInComponent_iff (G : SimpleGraph V) (c : G.ConnectedComponent) :
    G.HasCycleInComponent c ↔
      ∃ (v : V) (p : G.Walk v v), G.connectedComponentMk v = c ∧ p.IsCycle := Iff.rfl

/-- A simple graph `G` is *cyclically $k$-edge connected* if there is no edge set
$A \subseteq E(G)$ with $|A| < k$ such that $G \setminus A$ has at least two distinct connected
components each containing a cycle. -/
def IsCyclicallyEdgeConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ A : Set (Sym2 V), A ⊆ G.edgeSet → A.Finite → A.ncard < k →
    ∀ c₁ c₂ : (G.deleteEdges A).ConnectedComponent,
      (G.deleteEdges A).HasCycleInComponent c₁ →
      (G.deleteEdges A).HasCycleInComponent c₂ → c₁ = c₂

theorem isCyclicallyEdgeConnected_def (G : SimpleGraph V) (k : ℕ) :
    G.IsCyclicallyEdgeConnected k =
      (∀ A : Set (Sym2 V), A ⊆ G.edgeSet → A.Finite → A.ncard < k →
        ∀ c₁ c₂ : (G.deleteEdges A).ConnectedComponent,
          (G.deleteEdges A).HasCycleInComponent c₁ →
          (G.deleteEdges A).HasCycleInComponent c₂ → c₁ = c₂) := rfl

@[simp, grind =]
theorem isCyclicallyEdgeConnected_iff (G : SimpleGraph V) (k : ℕ) :
    G.IsCyclicallyEdgeConnected k ↔
      ∀ A : Set (Sym2 V), A ⊆ G.edgeSet → A.Finite → A.ncard < k →
        ∀ c₁ c₂ : (G.deleteEdges A).ConnectedComponent,
          (G.deleteEdges A).HasCycleInComponent c₁ →
          (G.deleteEdges A).HasCycleInComponent c₂ → c₁ = c₂ := Iff.rfl

/-- Cyclic $k$-edge connectivity is antitone in `k`: if `G` is cyclically `k₂`-edge connected and
`k₁ ≤ k₂`, then `G` is cyclically `k₁`-edge connected. -/
theorem IsCyclicallyEdgeConnected.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : G.IsCyclicallyEdgeConnected k₂) : G.IsCyclicallyEdgeConnected k₁ :=
  fun A hAE hAfin hAcard ↦ h A hAE hAfin (lt_of_lt_of_le hAcard hk)

/-- Every graph is vacuously cyclically `0`-edge connected. -/
theorem isCyclicallyEdgeConnected_zero (G : SimpleGraph V) : G.IsCyclicallyEdgeConnected 0 :=
  fun _ _ _ hA ↦ (Nat.not_lt_zero _ hA).elim

/-- Any cycle in `G` has at least `3` distinct vertices in its component. -/
theorem three_le_ncard_component_of_hasCycle {G : SimpleGraph V} [Finite V]
    {c : G.ConnectedComponent} (hc : G.HasCycleInComponent c) :
    3 ≤ ({v : V | G.connectedComponentMk v = c} : Set V).ncard := by
  classical
  obtain ⟨v, p, hv, hp⟩ := hc
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hnodup : p.support.tail.Nodup := hp.support_nodup
  have htail_len : p.support.tail.length = p.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hsub : (p.support.tail.toFinset : Set V) ⊆ {w : V | G.connectedComponentMk w = c} := by
    intro w hw
    rw [Finset.mem_coe, List.mem_toFinset] at hw
    have hw_mem : w ∈ p.support := List.mem_of_mem_tail hw
    have hreach : G.Reachable v w := Walk.reachable_of_mem_support p.start_mem_support hw_mem
    exact (ConnectedComponent.sound hreach.symm).trans hv
  have hcard_tail : 3 ≤ p.support.tail.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup, htail_len]; exact hlen
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hle
  omega

/-- Any finite graph on at most `5` vertices is cyclically `k`-edge connected for every `k`
(two disjoint cycles require at least `6` vertices). -/
theorem isCyclicallyEdgeConnected_of_card_le_five [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card V ≤ 5) (k : ℕ) : G.IsCyclicallyEdgeConnected k := by
  classical
  intro A _ _ _ c₁ c₂ h1 h2
  by_contra hne
  let S₁ : Set V := {v | (G.deleteEdges A).connectedComponentMk v = c₁}
  let S₂ : Set V := {v | (G.deleteEdges A).connectedComponentMk v = c₂}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun v hv1 hv2 ↦ hne (hv1.symm.trans hv2)
  have h31 : 3 ≤ S₁.ncard := three_le_ncard_component_of_hasCycle h1
  have h32 : 3 ≤ S₂.ncard := three_le_ncard_component_of_hasCycle h2
  have hunion : (S₁ ∪ S₂).ncard = S₁.ncard + S₂.ncard :=
    Set.ncard_union_eq hdisj (Set.toFinite S₁) (Set.toFinite S₂)
  have hle : (S₁ ∪ S₂).ncard ≤ Nat.card V := by
    rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  omega

/-- $K_4$ is cyclically `k`-edge connected for every `k`. -/
theorem isCyclicallyEdgeConnected_completeGraph_fin4 (k : ℕ) :
    (completeGraph (Fin 4)).IsCyclicallyEdgeConnected k :=
  isCyclicallyEdgeConnected_of_card_le_five (by simp) k

private theorem isCyclicallyEdgeConnected_of_iso {X : Type u} {Y : Type v}
    {G₁ : SimpleGraph X} {G₂ : SimpleGraph Y} (f : G₁ ≃g G₂) {k : ℕ}
    (h1 : G₁.IsCyclicallyEdgeConnected k) : G₂.IsCyclicallyEdgeConnected k := by
  intro A hAE hAfin hAcard c₁ c₂ hc₁ hc₂
  let A₁ : Set (Sym2 X) := Sym2.map f ⁻¹' A
  have hmap_inj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
  have hmap_surj : Function.Surjective (Sym2.map f) := fun y ↦
    ⟨Sym2.map f.symm y, by simp [Sym2.map_map]⟩
  have hA₁_img : Sym2.map f '' A₁ = A := Set.image_preimage_eq A hmap_surj
  have hA₁_fin : A₁.Finite := hAfin.preimage hmap_inj.injOn
  have hA₁_card : A₁.ncard = A.ncard := by
    rw [← hA₁_img, Set.ncard_image_of_injective A₁ hmap_inj]
  have hA₁_sub : A₁ ⊆ G₁.edgeSet := by
    intro x hx
    induction x using Sym2.ind with | _ a b =>
    have hmem : s(f a, f b) ∈ G₂.edgeSet := hAE hx
    exact f.map_rel_iff.mp hmem
  let fd : G₁.deleteEdges A₁ ≃g G₂.deleteEdges A :=
    { toEquiv := f.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        simp only [RelIso.coe_fn_toEquiv, deleteEdges_adj, f.map_adj_iff]
        exact and_congr_right fun _ ↦ Iff.rfl }
  obtain ⟨v₁, p₁, hv₁, hp₁⟩ := hc₁
  obtain ⟨v₂, p₂, hv₂, hp₂⟩ := hc₂
  have hcomp_eq : (G₁.deleteEdges A₁).connectedComponentMk (fd.symm v₁) =
      (G₁.deleteEdges A₁).connectedComponentMk (fd.symm v₂) :=
    h1 A₁ hA₁_sub hA₁_fin (hA₁_card.symm ▸ hAcard) _ _
      ⟨fd.symm v₁, p₁.map fd.symm.toHom, rfl, hp₁.map fd.symm.injective⟩
      ⟨fd.symm v₂, p₂.map fd.symm.toHom, rfl, hp₂.map fd.symm.injective⟩
  have hreach := ConnectedComponent.exact hcomp_eq
  have hreach₂ : (G₂.deleteEdges A).Reachable v₁ v₂ := by
    have := hreach.map fd.toHom
    simpa using this
  exact hv₁.symm.trans ((ConnectedComponent.sound hreach₂).trans hv₂)

/-- Graph isomorphisms preserve cyclic `k`-edge connectivity. -/
theorem Iso.isCyclicallyEdgeConnected_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.IsCyclicallyEdgeConnected k ↔ H.IsCyclicallyEdgeConnected k :=
  ⟨isCyclicallyEdgeConnected_of_iso e, isCyclicallyEdgeConnected_of_iso e.symm⟩

end CyclicEdgeConnectivity

/-! ### Edge Boundary and Degree Sum -/

section EdgeBoundaryDegree

variable {V : Type u}

/-- Every edge in the edge boundary `G.paEdgeBdy U` belongs to `G.edgeSet`. -/
theorem paEdgeBdy_subset_edgeSet (G : SimpleGraph V) (U : Set V) :
    G.paEdgeBdy U ⊆ G.edgeSet := by
  intro e he
  induction e using Sym2.ind with | _ a b =>
  exact (mem_edgeBoundary_pair.mp he).1

/-- Degree sum over a finite vertex subset `S` splits into twice the internal edge count of
`G.induce S` plus the size of `G.paEdgeBdy S`. -/
theorem sum_degree_eq_two_mul_ncard_induce_add_ncard_paEdgeBdy [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Finset V) :
    ∑ v ∈ S, G.degree v =
      2 * (G.induce (S : Set V)).edgeSet.ncard + (G.paEdgeBdy (S : Set V)).ncard := by
  classical
  have hdeg_split : ∀ v ∈ S,
      G.degree v = (G.neighborFinset v ∩ S).card + (G.neighborFinset v \ S).card := by
    intro v _
    rw [← card_neighborFinset_eq_degree, Finset.card_inter_add_card_sdiff]
  let _ : DecidableRel (G.induce (S : Set V)).Adj :=
    fun a b ↦ inferInstanceAs (Decidable (G.Adj a.val b.val))
  have hind : ∑ v ∈ S, (G.neighborFinset v ∩ S).card =
      2 * (G.induce (S : Set V)).edgeSet.ncard := by
    rw [← Set.fintypeCard_eq_ncard, ← edgeFinset_card,
      ← SimpleGraph.sum_degrees_eq_twice_card_edges (G := G.induce (S : Set V)),
      ← Finset.sum_attach S fun v ↦ (G.neighborFinset v ∩ S).card]
    refine Finset.sum_equiv (Equiv.refl _) (fun x ↦ by simp) fun ⟨v, hv⟩ _ ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_inter.mp hw).2⟩) ?_
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
    · intro w hw
      simp only [Finset.mem_inter, mem_neighborFinset] at hw
      simp only [mem_neighborFinset, induce_adj]
      exact hw.1
    · rintro ⟨w, hw⟩ hmem
      simp only [mem_neighborFinset, induce_adj] at hmem
      exact ⟨w, Finset.mem_inter.mpr ⟨(mem_neighborFinset G v w).mpr hmem, hw⟩, rfl⟩
  let B : Finset (Sym2 V) := (Set.toFinite (G.paEdgeBdy (S : Set V))).toFinset
  have hbdy : ∑ v ∈ S, (G.neighborFinset v \ S).card = (G.paEdgeBdy (S : Set V)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · rintro ⟨v, w⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_sdiff, mem_neighborFinset] at hp
      exact (Set.Finite.mem_toFinset _).mpr
        (mem_edgeBoundary_pair.mpr ⟨hp.2.1, Or.inl ⟨hp.1, hp.2.2⟩⟩)
    · rintro ⟨v₁, w₁⟩ hp₁ ⟨v₂, w₂⟩ hp₂ hEq
      simp only [Finset.mem_sigma, Finset.mem_sdiff, mem_neighborFinset] at hp₁ hp₂
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hp₂.2.2 hp₁.1).elim
    · intro e he
      induction e using Sym2.ind with | _ a b =>
      obtain ⟨hab, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ :=
        mem_edgeBoundary_pair.mp ((Set.Finite.mem_toFinset _).mp he)
      · refine ⟨⟨a, b⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_sdiff, mem_neighborFinset]
        exact ⟨ha, hab, hb⟩
      · refine ⟨⟨b, a⟩, ?_, Sym2.eq_swap⟩
        simp only [Finset.mem_sigma, Finset.mem_sdiff, mem_neighborFinset]
        exact ⟨hb, hab.symm, ha⟩
  calc
    ∑ v ∈ S, G.degree v
      = ∑ v ∈ S, ((G.neighborFinset v ∩ S).card + (G.neighborFinset v \ S).card) :=
        Finset.sum_congr rfl hdeg_split
    _ = (∑ v ∈ S, (G.neighborFinset v ∩ S).card) +
          ∑ v ∈ S, (G.neighborFinset v \ S).card := Finset.sum_add_distrib
    _ = 2 * (G.induce (S : Set V)).edgeSet.ncard + (G.paEdgeBdy (S : Set V)).ncard := by
        rw [hind, hbdy]

/-- In a finite `d`-regular graph, `d * |U| = 2 * |E(G[U])| + |∂_G(U)|` for every vertex subset
`U : Set V`. -/
theorem IsRegularOfDegree.mul_ncard_eq_two_mul_ncard_induce_add_ncard_paEdgeBdy
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (U : Set V) :
    d * U.ncard = 2 * (G.induce U).edgeSet.ncard + (G.paEdgeBdy U).ncard := by
  classical
  let S : Finset V := (Set.toFinite U).toFinset
  have hSU : (S : Set V) = U := Set.Finite.coe_toFinset _
  have hcard : S.card = U.ncard := (Set.ncard_eq_toFinset_card U (Set.toFinite U)).symm
  have hsum : ∑ v ∈ S, G.degree v = d * U.ncard := by
    calc
      ∑ v ∈ S, G.degree v = ∑ _v ∈ S, d := Finset.sum_congr rfl fun v _ ↦ hreg.degree_eq v
      _ = S.card * d := Finset.sum_const _
      _ = d * U.ncard := by rw [hcard, mul_comm]
  rw [← hsum]
  have hdeg := sum_degree_eq_two_mul_ncard_induce_add_ncard_paEdgeBdy (G := G) S
  rwa [hSU] at hdeg

end EdgeBoundaryDegree

/-! ### Edge-Boundary Bounds from Connectivity -/

section ConnectivityCutBounds

variable {V : Type u}

/-- Every proper nonempty vertex subset `U` of a finite `k`-edge-connected graph has edge boundary
of size at least `k`. -/
theorem le_ncard_paEdgeBdy_of_isEdgeConnected [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsEdgeConnected k) {U : Set V} (hU : U.Nonempty) (hUc : Uᶜ.Nonempty) :
    k ≤ (G.paEdgeBdy U).ncard := by
  by_contra! hlt
  have henc : (G.paEdgeBdy U).encard < (k : ℕ∞) := by
    rw [← (Set.toFinite (G.paEdgeBdy U)).cast_ncard_eq]
    exact Nat.cast_lt.mpr hlt
  obtain ⟨u, hu⟩ := hU
  obtain ⟨v, hv⟩ := hUc
  obtain ⟨p⟩ := isEdgeConnected_iff.mp hk henc u v
  obtain ⟨x, y, hxU, hyU, hxy⟩ := walk_exists_adj_mem_notMem p hu hv
  rw [deleteEdges_adj] at hxy
  exact hxy.2 (mem_edgeBoundary_pair.mpr ⟨hxy.1, Or.inl ⟨hxU, hyU⟩⟩)

/-- Every proper nonempty vertex subset `U` of a finite `3`-vertex-connected graph has edge
boundary of size at least `3`. -/
theorem three_le_ncard_paEdgeBdy_of_isVertexConnected_three [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {U : Set V} (hU : U.Nonempty) (hUc : Uᶜ.Nonempty) :
    3 ≤ (G.paEdgeBdy U).ncard :=
  le_ncard_paEdgeBdy_of_isEdgeConnected (k := 3) (by simpa using h3.isEdgeConnected) hU hUc

/-- In a finite `3`-edge-connected graph, every proper nonempty subset `U` with edge boundary of
size at most `5` induces a connected subgraph `G.induce U`. -/
theorem connected_induce_of_isEdgeConnected_three_of_ncard_paEdgeBdy_le_five [Finite V]
    {G : SimpleGraph V} (h3 : G.IsEdgeConnected 3) {U : Set V} (hU : U.Nonempty)
    (hUc : Uᶜ.Nonempty) (hbdy : (G.paEdgeBdy U).ncard ≤ 5) :
    (G.induce U).Connected := by
  classical
  refine (connected_iff (G.induce U)).mpr ⟨?_, ⟨⟨hU.some, hU.some_mem⟩⟩⟩
  intro a b
  by_contra hnr
  let W₁ : Set V := {v : V | ∃ hv : v ∈ U, (G.induce U).Reachable a ⟨v, hv⟩}
  let W₂ : Set V := U \ W₁
  have hW₁_sub : W₁ ⊆ U := fun _ ⟨hv, _⟩ ↦ hv
  have hW₂_sub : W₂ ⊆ U := Set.sdiff_subset
  have hW₁_ne : W₁.Nonempty := ⟨a.val, a.property, Reachable.refl _⟩
  have hW₂_ne : W₂.Nonempty := ⟨b.val, b.property, fun ⟨_, hrb⟩ ↦ hnr hrb⟩
  have hW₁c_ne : W₁ᶜ.Nonempty := hUc.mono (Set.compl_subset_compl.mpr hW₁_sub)
  have hW₂c_ne : W₂ᶜ.Nonempty := hUc.mono (Set.compl_subset_compl.mpr hW₂_sub)
  have hno_cross : ∀ ⦃x y : V⦄, x ∈ W₁ → y ∈ W₂ → ¬ G.Adj x y := by
    rintro x y ⟨hxU, hrx⟩ ⟨hyU, hyW₁⟩ hxy
    exact hyW₁ ⟨hyU, hrx.trans (Adj.reachable (show (G.induce U).Adj ⟨x, hxU⟩ ⟨y, hyU⟩ from hxy))⟩
  have hnotU₁ : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ W₁ → y ∉ W₁ → y ∉ U :=
    fun _ _ hxy hx hy hyU ↦ hno_cross hx ⟨hyU, hy⟩ hxy
  have hnotU₂ : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ W₂ → y ∉ W₂ → y ∉ U :=
    fun x y hxy hx hy hyU ↦ by
      by_cases hyW₁ : y ∈ W₁
      · exact hno_cross hyW₁ hx hxy.symm
      · exact hy ⟨hyU, hyW₁⟩
  have hbd_sub : ∀ {W : Set V}, W ⊆ U → (∀ ⦃x y : V⦄, G.Adj x y → x ∈ W → y ∉ W → y ∉ U) →
      G.paEdgeBdy W ⊆ G.paEdgeBdy U := by
    intro W hWU hnot e he
    induction e using Sym2.ind with | _ x y =>
    obtain ⟨hxy, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ := mem_edgeBoundary_pair.mp he
    · exact mem_edgeBoundary_pair.mpr ⟨hxy, Or.inl ⟨hWU hx, hnot hxy hx hy⟩⟩
    · exact mem_edgeBoundary_pair.mpr ⟨hxy, Or.inr ⟨hWU hy, hnot hxy.symm hy hx⟩⟩
  have hbd1_sub : G.paEdgeBdy W₁ ⊆ G.paEdgeBdy U := hbd_sub hW₁_sub hnotU₁
  have hbd2_sub : G.paEdgeBdy W₂ ⊆ G.paEdgeBdy U := hbd_sub hW₂_sub hnotU₂
  have hdisj : Disjoint (G.paEdgeBdy W₁) (G.paEdgeBdy W₂) := by
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ x y =>
    obtain ⟨hxy, ⟨hx1, hy1⟩ | ⟨hy1, hx1⟩⟩ := mem_edgeBoundary_pair.mp he1
    · obtain ⟨_, ⟨hx2, _⟩ | ⟨hy2, _⟩⟩ := mem_edgeBoundary_pair.mp he2
      · exact hx2.2 hx1
      · exact hnotU₁ hxy hx1 hy1 (hW₂_sub hy2)
    · obtain ⟨_, ⟨hx2, _⟩ | ⟨hy2, _⟩⟩ := mem_edgeBoundary_pair.mp he2
      · exact hnotU₁ hxy.symm hy1 hx1 (hW₂_sub hx2)
      · exact hy2.2 hy1
  have hsum : (G.paEdgeBdy W₁).ncard + (G.paEdgeBdy W₂).ncard ≤ (G.paEdgeBdy U).ncard := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard (Set.union_subset hbd1_sub hbd2_sub) (Set.toFinite _)
  have h1 : 3 ≤ (G.paEdgeBdy W₁).ncard :=
    le_ncard_paEdgeBdy_of_isEdgeConnected (k := 3) h3 hW₁_ne hW₁c_ne
  have h2 : 3 ≤ (G.paEdgeBdy W₂).ncard :=
    le_ncard_paEdgeBdy_of_isEdgeConnected (k := 3) h3 hW₂_ne hW₂c_ne
  omega

/-- In a finite `3`-vertex-connected graph, every proper nonempty subset `U` with edge boundary of
size at most `5` induces a connected subgraph `G.induce U`. -/
theorem connected_induce_of_isVertexConnected_three_of_ncard_paEdgeBdy_le_five [Finite V]
    {G : SimpleGraph V} (h3 : G.IsVertexConnected 3) {U : Set V} (hU : U.Nonempty)
    (hUc : Uᶜ.Nonempty) (hbdy : (G.paEdgeBdy U).ncard ≤ 5) :
    (G.induce U).Connected :=
  connected_induce_of_isEdgeConnected_three_of_ncard_paEdgeBdy_le_five
    (by simpa using h3.isEdgeConnected) hU hUc hbdy

end ConnectivityCutBounds

/-! ### Acyclic Induced Subgraphs and Cubic Cut Classification -/

section HasCycleInSet

variable {V : Type u}

/-- Predicate stating that the induced subgraph `G.induce U` contains at least one cycle. -/
def HasCycleInSet (G : SimpleGraph V) (U : Set V) : Prop :=
  ∃ (u : U) (p : (G.induce U).Walk u u), p.IsCycle

theorem hasCycleInSet_def (G : SimpleGraph V) (U : Set V) :
    G.HasCycleInSet U = ∃ (u : U) (p : (G.induce U).Walk u u), p.IsCycle := rfl

@[simp, grind =]
theorem hasCycleInSet_iff (G : SimpleGraph V) (U : Set V) :
    G.HasCycleInSet U ↔ ∃ (u : U) (p : (G.induce U).Walk u u), p.IsCycle := Iff.rfl

/-- `¬ G.HasCycleInSet U` holds if and only if the induced subgraph `G.induce U` is acyclic. -/
theorem not_hasCycleInSet_iff_isAcyclic (G : SimpleGraph V) (U : Set V) :
    ¬ G.HasCycleInSet U ↔ (G.induce U).IsAcyclic := by
  simp [hasCycleInSet_iff, isAcyclic_iff_forall_not_isCycle]

/-- In a finite graph, any nonempty acyclic induced vertex set `U` has at most `U.ncard - 1`
internal edges, written without truncation as `(G.induce U).edgeSet.ncard + 1 ≤ U.ncard`. -/
theorem ncard_edgeSet_induce_add_one_le_of_not_hasCycleInSet [Finite V] {G : SimpleGraph V}
    {U : Set V} (hU : U.Nonempty) (hacyc : ¬ G.HasCycleInSet U) :
    (G.induce U).edgeSet.ncard + 1 ≤ U.ncard := by
  have hAcyc : (G.induce U).IsAcyclic := (not_hasCycleInSet_iff_isAcyclic G U).mp hacyc
  have hcomp_eq := hAcyc.ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_coe_set_eq] at hcomp_eq
  let _ : Nonempty U := ⟨⟨hU.some, hU.some_mem⟩⟩
  have hpos : 1 ≤ Nat.card (G.induce U).ConnectedComponent := Nat.card_pos
  omega

/-- **Cubic acyclic 3-cut lemma**: in a finite cubic graph, a nonempty acyclic vertex subset `U`
with at most `3` boundary edges must be a singleton. -/
theorem ncard_eq_one_of_cubic_of_not_hasCycleInSet_of_paEdgeBdy_le_three [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) {U : Set V}
    (hU : U.Nonempty) (hacyc : ¬ G.HasCycleInSet U) (hbdy : (G.paEdgeBdy U).ncard ≤ 3) :
    U.ncard = 1 := by
  have hdeg := hcubic.mul_ncard_eq_two_mul_ncard_induce_add_ncard_paEdgeBdy U
  have hfor := ncard_edgeSet_induce_add_one_le_of_not_hasCycleInSet hU hacyc
  have hpos : 1 ≤ U.ncard := (Set.ncard_pos (Set.toFinite U)).mpr hU
  omega

/-- **Cubic acyclic 4-cut lemma**: in a finite cubic graph, a nonempty acyclic vertex subset `U`
with exactly `4` boundary edges consists of two adjacent vertices. -/
theorem ncard_eq_two_and_exists_adj_of_cubic_of_not_hasCycleInSet_of_paEdgeBdy_eq_four
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    {U : Set V} (hU : U.Nonempty) (hacyc : ¬ G.HasCycleInSet U)
    (hbdy : (G.paEdgeBdy U).ncard = 4) :
    U.ncard = 2 ∧ ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ G.Adj u v := by
  have hdeg := hcubic.mul_ncard_eq_two_mul_ncard_induce_add_ncard_paEdgeBdy U
  have hfor := ncard_edgeSet_induce_add_one_le_of_not_hasCycleInSet hU hacyc
  have hpos : 1 ≤ U.ncard := (Set.ncard_pos (Set.toFinite U)).mpr hU
  have hcard : U.ncard = 2 := by omega
  have hedge : (G.induce U).edgeSet.ncard = 1 := by omega
  have hene : (G.induce U).edgeSet.Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨e, he⟩ := hene
  induction e using Sym2.ind with | _ a b =>
  rw [mem_edgeSet] at he
  exact ⟨hcard, a.val, a.property, b.val, b.property, fun hEq ↦ he.ne (Subtype.ext hEq), he⟩

end HasCycleInSet

/-! ### Cyclic Connectivity and Edge-Boundary Cuts -/

section CyclicBoundary

variable {V : Type u}

private lemma hasCycleInComponent_deleteEdges_paEdgeBdy_of_hasCycleInSet {G : SimpleGraph V}
    {U A : Set V} (hsub : U = A ∨ U = Aᶜ) (hcyc : G.HasCycleInSet U) :
    ∃ v ∈ U, (G.deleteEdges (G.paEdgeBdy A)).HasCycleInComponent
      ((G.deleteEdges (G.paEdgeBdy A)).connectedComponentMk v) := by
  obtain ⟨u, p, hp⟩ := hcyc
  let ι : G.induce U →g G.deleteEdges (G.paEdgeBdy A) :=
    { toFun := Subtype.val
      map_rel' := by
        intro x y hxy
        refine deleteEdges_adj.mpr ⟨hxy, fun hmem ↦ ?_⟩
        obtain ⟨_, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ := mem_edgeBoundary_pair.mp hmem
        · rcases hsub with rfl | rfl
          · exact hy y.property
          · exact x.property hx
        · rcases hsub with rfl | rfl
          · exact hx x.property
          · exact y.property hy }
  exact ⟨u.val, u.property, u.val, p.map ι, rfl, hp.map Subtype.val_injective⟩

/-- If `G` is cyclically `k`-edge connected and `U : Set V` has fewer than `k` boundary edges,
then at least one of `G.induce U` or `G.induce Uᶜ` is acyclic. -/
theorem not_hasCycleInSet_or_compl_of_isCyclicallyEdgeConnected [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hcyc : G.IsCyclicallyEdgeConnected k) {U : Set V}
    (hbdy : (G.paEdgeBdy U).ncard < k) :
    ¬ G.HasCycleInSet U ∨ ¬ G.HasCycleInSet Uᶜ := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hU, hUc⟩ := hboth
  obtain ⟨u, huU, hcu⟩ :=
    hasCycleInComponent_deleteEdges_paEdgeBdy_of_hasCycleInSet (U := U) (A := U) (Or.inl rfl) hU
  obtain ⟨v, hvUc, hcv⟩ :=
    hasCycleInComponent_deleteEdges_paEdgeBdy_of_hasCycleInSet (U := Uᶜ) (A := U) (Or.inr rfl) hUc
  have hcomp_eq :
      (G.deleteEdges (G.paEdgeBdy U)).connectedComponentMk u =
        (G.deleteEdges (G.paEdgeBdy U)).connectedComponentMk v :=
    hcyc (G.paEdgeBdy U) (paEdgeBdy_subset_edgeSet G U) (Set.toFinite _) hbdy _ _ hcu hcv
  obtain ⟨w⟩ := ConnectedComponent.exact hcomp_eq
  obtain ⟨x, y, hxU, hyU, hxy⟩ := walk_exists_adj_mem_notMem w huU hvUc
  rw [deleteEdges_adj] at hxy
  exact hxy.2 (mem_edgeBoundary_pair.mpr ⟨hxy.1, Or.inl ⟨hxU, hyU⟩⟩)

/-- A finite `3`-vertex-connected graph that is cyclically `4`-edge connected but not cyclically
`5`-edge connected admits a `4`-edge bond `U` whose sides `U` and `Uᶜ` are both connected and
contain cycles. -/
theorem exists_four_bond_of_cyclically_four_not_five [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (h4 : G.IsCyclicallyEdgeConnected 4)
    (hnot5 : ¬ G.IsCyclicallyEdgeConnected 5) :
    ∃ U : Set V, (G.paEdgeBdy U).ncard = 4 ∧
      G.HasCycleInSet U ∧ G.HasCycleInSet Uᶜ ∧
      (G.induce U).Connected ∧ (G.induce Uᶜ).Connected := by
  classical
  rw [isCyclicallyEdgeConnected_iff] at hnot5
  push Not at hnot5
  obtain ⟨A, _, _, hAcard, c₁, c₂, hc₁, hc₂, hcne⟩ := hnot5
  let U : Set V := {v : V | (G.deleteEdges A).connectedComponentMk v = c₁}
  have hasCycleInSet_of_sub : ∀ {c : (G.deleteEdges A).ConnectedComponent} {S : Set V},
      (∀ v : V, (G.deleteEdges A).connectedComponentMk v = c → v ∈ S) →
      (G.deleteEdges A).HasCycleInComponent c → G.HasCycleInSet S := by
    intro c S hS ⟨v, p, hv, hp⟩
    have hpS : ∀ w ∈ p.support, w ∈ S := fun w hw ↦
      hS w ((ConnectedComponent.sound
        (p.reachable_of_mem_support p.start_mem_support hw)).symm.trans hv)
    let ι : G.deleteEdges A →g G := ⟨id, fun h ↦ (deleteEdges_adj.mp h).1⟩
    let hpS' : ∀ w ∈ (p.map ι).support, w ∈ S := fun w hw ↦ by
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact hpS z hz
    let p' : (G.induce S).Walk ⟨v, hpS v p.start_mem_support⟩ ⟨v, hpS v p.start_mem_support⟩ :=
      (p.map ι).induce S hpS'
    have hp'_cyc : p'.IsCycle := by
      refine Walk.IsCycle.of_map (f := (Embedding.induce S).toHom) ?_
      rw [Walk.map_induce]
      exact hp.map Function.injective_id
    exact ⟨⟨v, hpS v p.start_mem_support⟩, p', hp'_cyc⟩
  have hU_cyc : G.HasCycleInSet U := hasCycleInSet_of_sub (fun _ h ↦ h) hc₁
  have hUc_cyc : G.HasCycleInSet Uᶜ :=
    hasCycleInSet_of_sub (fun _ h hv ↦ hcne (hv.symm.trans h)) hc₂
  have hU_ne : U.Nonempty := by obtain ⟨u₀, _⟩ := hU_cyc; exact ⟨u₀.val, u₀.property⟩
  have hUc_ne : Uᶜ.Nonempty := by obtain ⟨v₀, _⟩ := hUc_cyc; exact ⟨v₀.val, v₀.property⟩
  have hbd_sub : G.paEdgeBdy U ⊆ A := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    obtain ⟨hab, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ := mem_edgeBoundary_pair.mp he
    · by_contra haA
      exact hb ((ConnectedComponent.sound (deleteEdges_adj.mpr ⟨hab, haA⟩).reachable).symm.trans ha)
    · by_contra hbA
      exact ha ((ConnectedComponent.sound
        (deleteEdges_adj.mpr ⟨hab.symm, by rwa [Sym2.eq_swap]⟩).reachable).symm.trans hb)
  have hbd_le : (G.paEdgeBdy U).ncard ≤ A.ncard :=
    Set.ncard_le_ncard hbd_sub (Set.toFinite A)
  have hbd_ge4 : 4 ≤ (G.paEdgeBdy U).ncard := by
    by_contra! hlt
    rcases not_hasCycleInSet_or_compl_of_isCyclicallyEdgeConnected h4 hlt with h | h
    · exact h hU_cyc
    · exact h hUc_cyc
  have hbd_eq4 : (G.paEdgeBdy U).ncard = 4 := by omega
  have hU_conn : (G.induce U).Connected :=
    connected_induce_of_isVertexConnected_three_of_ncard_paEdgeBdy_le_five
      h3 hU_ne hUc_ne (by omega)
  have hUc_conn : (G.induce Uᶜ).Connected :=
    connected_induce_of_isVertexConnected_three_of_ncard_paEdgeBdy_le_five
      h3 hUc_ne (by simpa [compl_compl] using hU_ne) (by rw [paEdgeBdy_compl]; omega)
  exact ⟨U, hbd_eq4, hU_cyc, hUc_cyc, hU_conn, hUc_conn⟩

end CyclicBoundary

/-! ### Bipartite Cubic 3-Cut Monochromaticity -/

section BipartiteCubicCut

variable {V : Type u}

/-- In a finite bipartite cubic graph with proper `Bool`-coloring `col`, all `U`-endpoints of a
`3`-edge boundary `G.paEdgeBdy U` carry the same color. -/
theorem exists_bool_eq_of_bipartite_cubic_paEdgeBdy_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) {col : V → Bool}
    (hcol : ∀ {u v : V}, G.Adj u v → col u ≠ col v) {U : Set V}
    (hbdy : (G.paEdgeBdy U).ncard = 3) :
    ∃ b : Bool, ∀ ⦃u v : V⦄, u ∈ U → v ∉ U → G.Adj u v → col u = b := by
  classical
  let U_col (c : Bool) : Set V := {u ∈ U | col u = c}
  let E_int : Set (Sym2 V) := {e ∈ G.edgeSet | ∃ u ∈ U, ∃ v ∈ U, e = s(u, v)}
  let E_col (c : Bool) : Set (Sym2 V) :=
    {e ∈ G.paEdgeBdy U | ∃ u ∈ U, ∃ v ∈ Uᶜ, e = s(u, v) ∧ col u = c}
  have hdeg_col : ∀ c : Bool, 3 * (U_col c).ncard = (G.paEdgeBdy (U_col c)).ncard := by
    intro c
    have he : (G.induce (U_col c)).edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, induce_adj, Set.mem_empty_iff_false, iff_false]
      intro hadj
      exact hcol hadj (a.property.2.trans b.property.2.symm)
    simpa [he] using hcubic.mul_ncard_eq_two_mul_ncard_induce_add_ncard_paEdgeBdy (U_col c)
  have hbd_un : G.paEdgeBdy U = E_col true ∪ E_col false := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with | _ a b =>
      obtain ⟨_, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ := mem_edgeBoundary_pair.mp he
      · cases hca : col a
        · exact Or.inr ⟨he, a, ha, b, hb, rfl, hca⟩
        · exact Or.inl ⟨he, a, ha, b, hb, rfl, hca⟩
      · cases hcb : col b
        · exact Or.inr ⟨he, b, hb, a, ha, Sym2.eq_swap, hcb⟩
        · exact Or.inl ⟨he, b, hb, a, ha, Sym2.eq_swap, hcb⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hbd_disj : Disjoint (E_col true) (E_col false) := by
    rw [Set.disjoint_left]
    rintro e ⟨_, u₁, hu₁, v₁, hv₁, h1, hc1⟩ ⟨_, u₂, hu₂, v₂, hv₂, h2, hc2⟩
    rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · simp [hc1] at hc2
    · exact hv₁ hu₂
  have hbd_col_un : ∀ c : Bool, G.paEdgeBdy (U_col c) = E_int ∪ E_col c := by
    intro c
    ext e
    induction e using Sym2.ind with | _ a b =>
    constructor
    · intro he
      obtain ⟨hab, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ := mem_edgeBoundary_pair.mp he
      · by_cases hbU : b ∈ U
        · exact Or.inl ⟨hab, a, ha.1, b, hbU, rfl⟩
        · exact Or.inr ⟨mem_edgeBoundary_pair.mpr ⟨hab, Or.inl ⟨ha.1, hbU⟩⟩,
            a, ha.1, b, hbU, rfl, ha.2⟩
      · by_cases haU : a ∈ U
        · exact Or.inl ⟨hab, b, hb.1, a, haU, Sym2.eq_swap⟩
        · exact Or.inr ⟨mem_edgeBoundary_pair.mpr ⟨hab, Or.inr ⟨hb.1, haU⟩⟩,
            b, hb.1, a, haU, Sym2.eq_swap, hb.2⟩
    · rintro (⟨hab, u, hu, v, hv, hEq⟩ | ⟨he, u, hu, v, hv, hEq, hcu⟩)
      · have huv : G.Adj u v := by rwa [hEq, mem_edgeSet] at hab
        have hne := hcol huv
        rw [hEq, mem_edgeBoundary_pair]
        refine ⟨huv, ?_⟩
        by_cases hcu : col u = c
        · exact Or.inl ⟨⟨hu, hcu⟩, fun hvC ↦ hne (hcu.trans hvC.2.symm)⟩
        · have hcv : col v = c := by
            cases h1 : col u <;> cases h2 : col v <;> cases c <;> simp_all
          exact Or.inr ⟨⟨hv, hcv⟩, fun huC ↦ hcu huC.2⟩
      · have huv : G.Adj u v := (mem_edgeBoundary_pair.mp (hEq ▸ he)).1
        rw [hEq, mem_edgeBoundary_pair]
        exact ⟨huv, Or.inl ⟨⟨hu, hcu⟩, fun hvC ↦ hv hvC.1⟩⟩
  have hbd_col_disj : ∀ c : Bool, Disjoint E_int (E_col c) := by
    intro c
    rw [Set.disjoint_left]
    rintro e ⟨_, u₁, hu₁, v₁, hv₁, h1⟩ ⟨_, u₂, _, v₂, hv₂, h2, _⟩
    rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hv₂ hv₁
    · exact hv₂ hu₁
  have hsum_bd : (E_col true).ncard + (E_col false).ncard = 3 := by
    rw [← Set.ncard_union_eq hbd_disj (Set.toFinite _) (Set.toFinite _), ← hbd_un, hbdy]
  have hsumT : 3 * (U_col true).ncard = E_int.ncard + (E_col true).ncard := by
    rw [hdeg_col true, hbd_col_un true,
      Set.ncard_union_eq (hbd_col_disj true) (Set.toFinite _) (Set.toFinite _)]
  have hsumF : 3 * (U_col false).ncard = E_int.ncard + (E_col false).ncard := by
    rw [hdeg_col false, hbd_col_un false,
      Set.ncard_union_eq (hbd_col_disj false) (Set.toFinite _) (Set.toFinite _)]
  have hzero : (E_col true).ncard = 0 ∨ (E_col false).ncard = 0 := by omega
  rcases hzero with hT0 | hF0
  · have hT_emp : E_col true = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hT0
    refine ⟨false, fun u v hu hv huv ↦ ?_⟩
    cases hcu : col u with
    | false => rfl
    | true =>
      have hmem : s(u, v) ∈ E_col true :=
        ⟨mem_edgeBoundary_pair.mpr ⟨huv, Or.inl ⟨hu, hv⟩⟩, u, hu, v, hv, rfl, hcu⟩
      rw [hT_emp] at hmem
      exact hmem.elim
  · have hF_emp : E_col false = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hF0
    refine ⟨true, fun u v hu hv huv ↦ ?_⟩
    cases hcu : col u with
    | true => rfl
    | false =>
      have hmem : s(u, v) ∈ E_col false :=
        ⟨mem_edgeBoundary_pair.mpr ⟨huv, Or.inl ⟨hu, hv⟩⟩, u, hu, v, hv, rfl, hcu⟩
      rw [hF_emp] at hmem
      exact hmem.elim

end BipartiteCubicCut

end SimpleGraph
