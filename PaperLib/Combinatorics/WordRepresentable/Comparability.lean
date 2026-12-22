module

public import PaperLib.Combinatorics.WordRepresentable.Basic
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import PaperLib.Order.Dimension.Basic
public import PaperLib.Order.Dimension.Product
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Data.Finset.Sort

/-!
# Comparability Graphs, Order Dimension, Hasse Diagrams, and Crown Graphs

This module develops the structural connection between permutation word representations of graphs,
comparability graphs, Dushnik–Miller poset dimension, Hasse diagrams of height-$1$ posets, and
the exact permutation representation number of crown graphs:

1. **Halldórsson–Kitaev–Pyatkin poset dimension bridge & Kitaev–Seif comparability theorem**:
   - `Order.posetDim_le_imp_isPermKRepresentable`: every finite poset $P$ with $\dim(P) \le k$
     ($k \ge 1$) has permutation $k$-representable comparability graph.
   - `SimpleGraph.IsPermKRepresentable.exists_partialOrder_posetDim_le`: every permutation
     $k$-representation of a graph $G$ induces a partial order on the vertex set whose
     comparability graph is $G$ and whose order dimension is at most $k$.
   - `SimpleGraph.IsPermRepresentable.isComparabilityGraph`,
     `SimpleGraph.IsComparabilityGraph.isPermRepresentable`,
     `SimpleGraph.isPermRepresentable_iff_isComparabilityGraph`: finite permutation-representable
     graphs coincide with finite comparability graphs, with
     $\mathcal{R}^p(G) = \min\{\dim(P) : G_P = G\}$ (`Order.permRepNum_comparabilityGraph_le`,
     `SimpleGraph.IsPermRepresentable.exists_partialOrder_posetDim_le_permRepNum`).
   - `SimpleGraph.IsBipartite.isComparabilityGraph`,
     `SimpleGraph.IsBipartite.isPermRepresentable`: every bipartite graph is a comparability graph,
     and every finite bipartite graph is permutation-representable.

2. **Hasse diagram characterization of bipartite comparability graphs**:
   - `Order.hasse_le_comparabilityGraph`, `Order.comparabilityGraph_eq_hasse_iff_no_chain`,
     `Order.comparabilityGraph_eq_hasse_imp_isBipartite`,
     `Order.nonempty_comparabilityGraph_iso_hasse_iff_isBipartite`,
     `SimpleGraph.isBipartite_iff_exists_transitiveOrientation_iso_hasse`: a finite comparability
     graph $G = G_P$ is bipartite if and only if $P$ has no $3$-element chain $x < y < z$, if and
     only if $G = \mathcal{H}(P)$, if and only if $G \cong \mathcal{H}(Q)$ for a poset $Q$.

3. **Crown graphs $H_{n, n}$, single-forcing-class rigidity, and $\mathcal{R}^p(H_{n, n}) = n$**:
   - `SimpleGraph.isBipartiteWith_crownGraph`, `SimpleGraph.isBipartite_crownGraph`,
     `SimpleGraph.crownGraphIsoComparabilityStandardExample`: bipartiteness of the canonical crown
     graph `SimpleGraph.crownGraph n` on `Fin 2 × Fin n` and graph isomorphism with the
     comparability graph of `Order.StandardExample n`.
   - `SimpleGraph.connected_crownGraph`,
     `SimpleGraph.IsBipartite.forall_sameEdgeClass_of_connected`,
     `SimpleGraph.forall_sameEdgeClass_crownGraph`,
     `SimpleGraph.nonempty_orderIso_or_orderDual_of_forall_sameEdgeClass`: for $n \ge 3$, $H_{n, n}$
     is connected with a single Gallai forcing class, so every compatible partial order is
     order-isomorphic to $S_n$ or $S_n^{\mathrm{op}}$.
   - `SimpleGraph.permRepNum_crownGraph`, `SimpleGraph.permRepNumENat_crownGraph`: for every
     $n \ge 2$, $\mathcal{R}^p(H_{n, n}) = n$.

## References

* Khyodeno Mozhui, K. V. Krishna, *On the Representation Number of Bipartite Graphs*,
  arXiv:2109.03458 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Halldórsson–Kitaev–Pyatkin Poset Dimension Bridge and Kitaev–Seif Theorem -/

section PosetDimensionBridge

private lemma exists_permWord_pairwise {P : Type*} [Finite P] (r : P → P → Prop)
    (hr : IsLinearOrder P r) :
    ∃ w : List P, w.IsPermWord ∧ w.Pairwise r := by
  classical
  have := Fintype.ofFinite P
  have := hr
  refine ⟨Finset.univ.sort r, ⟨Finset.sort_nodup _ _, fun v ↦ by simp⟩,
    Finset.pairwise_sort _ _⟩

private lemma sublist_pair_iff_of_isLinearOrder {P : Type*} {w : List P} (hw : w.IsPermWord)
    {r : P → P → Prop} (hr : IsLinearOrder P r) (hp : w.Pairwise r) {x y : P} (hxy : x ≠ y) :
    [x, y].Sublist w ↔ r x y := by
  refine ⟨fun hsub ↦ List.pairwise_pair.mp (hp.sublist hsub), fun hrxy ↦ ?_⟩
  exact (hw.sublist_or_sublist_rev hxy).resolve_right fun hrev ↦
    hxy (hr.antisymm x y hrxy (List.pairwise_pair.mp (hp.sublist hrev)))

namespace Order

/-- **Halldórsson–Kitaev–Pyatkin poset dimension upper bound**: if $P$ is a finite partial order
with $\dim(P) \le k$ and $1 \le k$, then the comparability graph of $P$ is permutation
$k$-representable. -/
theorem posetDim_le_imp_isPermKRepresentable {P : Type*} [PartialOrder P] [Finite P] {k : ℕ}
    (hk : 1 ≤ k) (hdim : Order.posetDim P ≤ k) :
    (Order.comparabilityGraph P).IsPermKRepresentable k := by
  obtain ⟨L, hL⟩ := Order.posetDim_le_iff_exists_isRealizer.mp hdim
  choose ws hws hp using fun i : Fin k ↦ exists_permWord_pairwise (L i) (hL.isLinearOrder i)
  refine ⟨hk, ws, hws, ?_⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  refine ⟨fun v ↦ List.mem_flatten.mpr ⟨ws i₀, List.mem_ofFn.mpr ⟨i₀, rfl⟩, (hws i₀).2 v⟩, ?_⟩
  intro a b hab
  rw [Order.comparabilityGraph_adj, List.alternatesIn_flatten_ofFn_iff hk hws hab]
  have hsub_ab : ∀ i : Fin k, [a, b].Sublist (ws i) ↔ L i a b :=
    fun i ↦ sublist_pair_iff_of_isLinearOrder (hws i) (hL.isLinearOrder i) (hp i) hab
  have hsub_ba : ∀ i : Fin k, [b, a].Sublist (ws i) ↔ L i b a :=
    fun i ↦ sublist_pair_iff_of_isLinearOrder (hws i) (hL.isLinearOrder i) (hp i) hab.symm
  simp only [hsub_ab, hsub_ba, ← hL.le_iff]
  refine ⟨fun h ↦ h.elim (fun hlt ↦ Or.inl hlt.le) (fun hlt ↦ Or.inr hlt.le),
    fun h ↦ h.elim (fun hle ↦ Or.inl (lt_of_le_of_ne hle hab))
      (fun hle ↦ Or.inr (lt_of_le_of_ne hle hab.symm))⟩

end Order

namespace SimpleGraph

/-- Every permutation `k`-representable graph has a finite vertex type. -/
theorem IsPermKRepresentable.finite {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.IsPermKRepresentable k) : Finite V := by
  obtain ⟨hk, ws, hws, -⟩ := h
  exact (hws ⟨0, by omega⟩).finite

/-- Every permutation-representable graph has a finite vertex type. -/
theorem IsPermRepresentable.finite {V : Type*} {G : SimpleGraph V}
    (h : G.IsPermRepresentable) : Finite V :=
  let ⟨_, hk⟩ := h
  hk.finite

private lemma sublist_trans_of_nodup {α : Type*} {w : List α} (hnodup : w.Nodup) {x y z : α}
    (hxy : [x, y].Sublist w) (hyz : [y, z].Sublist w) :
    [x, z].Sublist w := by
  induction w with
  | nil => cases hxy
  | cons a ws ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨ha, hnodup'⟩ := hnodup
    cases hxy with
    | cons _ hxy' =>
      have hy : y ∈ ws := hxy'.subset (by simp)
      cases hyz with
      | cons _ hyz' => exact List.Sublist.cons a (ih hnodup' hxy' hyz')
      | cons_cons _ _ => exact absurd hy ha
    | cons_cons _ hxy' =>
      have hy : y ∈ ws := hxy'.subset (by simp)
      cases hyz with
      | cons _ hyz' =>
        have hz : z ∈ ws := hyz'.subset (by simp)
        exact List.Sublist.cons_cons x (List.singleton_sublist.mpr hz)
      | cons_cons _ _ => exact absurd hy ha

/-- **Halldórsson–Kitaev–Pyatkin poset recovery**: if a graph $G$ is permutation $k$-representable,
then there exists a partial order on its vertex type whose comparability graph is $G$ and whose
Dushnik–Miller order dimension is at most $k$. -/
theorem IsPermKRepresentable.exists_partialOrder_posetDim_le {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (h : G.IsPermKRepresentable k) :
    ∃ inst : PartialOrder V,
      @Order.comparabilityGraph V inst = G ∧ @Order.posetDim V inst h.finite ≤ k := by
  obtain ⟨hk, ws, hws, hrep⟩ := h
  let i₀ : Fin k := ⟨0, by omega⟩
  have hfin : Finite V := (hws i₀).finite
  let L : Fin k → V → V → Prop := fun i x y ↦ x = y ∨ [x, y].Sublist (ws i)
  have hlin : ∀ i, IsLinearOrder V (L i) := fun i ↦
    { refl := fun _ ↦ Or.inl rfl
      trans := fun x y z hxy hyz ↦ by
        rcases hxy with rfl | hxy
        · exact hyz
        · rcases hyz with rfl | hyz
          · exact Or.inr hxy
          · exact Or.inr (sublist_trans_of_nodup (hws i).1 hxy hyz)
      antisymm := fun x y hxy hyx ↦ by
        rcases hxy with rfl | hxy
        · rfl
        · rcases hyx with rfl | hyx
          · rfl
          · exact absurd hyx ((hws i).not_sublist_rev_of_sublist hxy)
      total := fun x y ↦ by
        rcases eq_or_ne x y with rfl | hxy
        · exact Or.inl (Or.inl rfl)
        · exact ((hws i).sublist_or_sublist_rev hxy).imp Or.inr Or.inr }
  let inst : PartialOrder V :=
    { le := fun x y ↦ ∀ i, L i x y
      le_refl := fun _ _ ↦ Or.inl rfl
      le_trans := fun x y z hxy hyz i ↦ (hlin i).trans x y z (hxy i) (hyz i)
      le_antisymm := fun x y hxy hyx ↦ (hlin i₀).antisymm x y (hxy i₀) (hyx i₀) }
  have hreal : @Order.IsRealizer V inst.toLE (Fin k) L :=
    @Order.IsRealizer.of_forall_isLinearOrder V inst.toLE (Fin k) L hlin (fun _ _ ↦ Iff.rfl)
  have hdim : @Order.posetDim V inst hfin ≤ k :=
    (@Order.posetDim_le_iff_exists_isRealizer V inst hfin k).mpr ⟨L, hreal⟩
  refine ⟨inst, ?_, hdim⟩
  let _ : PartialOrder V := inst
  ext a b
  by_cases hab : a = b
  · subst hab
    simp
  · rw [Order.comparabilityGraph_adj, hrep.2 a b hab,
      List.alternatesIn_flatten_ofFn_iff hk hws hab]
    have hlt_ab : a < b ↔ ∀ i, [a, b].Sublist (ws i) := by
      rw [lt_iff_le_and_ne]
      refine ⟨fun ⟨hle, _⟩ i ↦ (hle i).resolve_left hab, fun hall ↦ ⟨fun i ↦ Or.inr (hall i), hab⟩⟩
    have hlt_ba : b < a ↔ ∀ i, [b, a].Sublist (ws i) := by
      rw [lt_iff_le_and_ne]
      refine ⟨fun ⟨hle, _⟩ i ↦ (hle i).resolve_left (Ne.symm hab),
        fun hall ↦ ⟨fun i ↦ Or.inr (hall i), Ne.symm hab⟩⟩
    rw [hlt_ab, hlt_ba]

/-- Every permutation-representable graph is a comparability graph. -/
theorem IsPermRepresentable.isComparabilityGraph {V : Type*} {G : SimpleGraph V}
    (h : G.IsPermRepresentable) : G.IsComparabilityGraph := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨inst, hcomp, -⟩ := hk.exists_partialOrder_posetDim_le
  exact isComparabilityGraph_iff_exists_partialOrder.mpr ⟨inst, hcomp⟩

/-- Every finite comparability graph is permutation-representable. -/
theorem IsComparabilityGraph.isPermRepresentable {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : G.IsComparabilityGraph) : G.IsPermRepresentable := by
  obtain ⟨inst, rfl⟩ := isComparabilityGraph_iff_exists_partialOrder.mp h
  let _ : PartialOrder V := inst
  exact ⟨max 1 (Order.posetDim V),
    Order.posetDim_le_imp_isPermKRepresentable (Nat.le_max_left 1 _) (Nat.le_max_right 1 _)⟩

/-- **Kitaev–Seif comparability theorem**: a finite simple graph is permutation-representable if
and only if it is a comparability graph. -/
theorem isPermRepresentable_iff_isComparabilityGraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsPermRepresentable ↔ G.IsComparabilityGraph :=
  ⟨IsPermRepresentable.isComparabilityGraph, IsComparabilityGraph.isPermRepresentable⟩

/-- For any permutation-representable graph $G$, there exists a partial order on its vertex type
with comparability graph $G$ and order dimension at most $\mathcal{R}^p(G)$. -/
theorem IsPermRepresentable.exists_partialOrder_posetDim_le_permRepNum {V : Type*}
    {G : SimpleGraph V} (h : G.IsPermRepresentable) :
    ∃ inst : PartialOrder V,
      @Order.comparabilityGraph V inst = G ∧ @Order.posetDim V inst h.finite ≤ G.permRepNum :=
  h.exists_isPermKRepresentable_permRepNum.exists_partialOrder_posetDim_le

/-- Every bipartite graph is a comparability graph (by orienting every edge from color `0` to
color `1`). -/
theorem IsBipartite.isComparabilityGraph {V : Type*} {G : SimpleGraph V}
    (h : G.IsBipartite) : G.IsComparabilityGraph := by
  obtain ⟨c⟩ := h
  let D : Digraph V := ⟨fun u v ↦ G.Adj u v ∧ c u = 0 ∧ c v = 1⟩
  refine isComparabilityGraph_iff.mpr ⟨D, ?_, ?_⟩
  · rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      rintro ⟨_, hu0, _⟩ ⟨_, _, hu1⟩
      exact absurd (hu0.symm.trans hu1) (by decide)
    · ext u v
      simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
      refine ⟨fun h' ↦ h'.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun huv ↦ ?_⟩
      have hu2 : (c u).val < 2 := (c u).isLt
      have hv2 : (c v).val < 2 := (c v).isLt
      have hne : (c u).val ≠ (c v).val := Fin.val_ne_of_ne (c.valid huv)
      by_cases hu0 : (c u).val = 0
      · have hv1 : (c v).val = 1 := by omega
        exact Or.inl ⟨huv, Fin.ext hu0, Fin.ext hv1⟩
      · have hu1 : (c u).val = 1 := by omega
        have hv0 : (c v).val = 0 := by omega
        exact Or.inr ⟨huv.symm, Fin.ext hv0, Fin.ext hu1⟩
  · intro a b d ⟨_, _, hb1⟩ ⟨_, hb0, _⟩
    exact absurd (hb0.symm.trans hb1) (by decide)

/-- Every finite bipartite graph is permutation-representable. -/
theorem IsBipartite.isPermRepresentable {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : G.IsBipartite) : G.IsPermRepresentable :=
  h.isComparabilityGraph.isPermRepresentable

end SimpleGraph

namespace Order

/-- For any finite nontrivial partial order $P$, the permutation representation number of its
comparability graph is at most $\dim(P)$. -/
theorem permRepNum_comparabilityGraph_le {P : Type*} [PartialOrder P] [Finite P] [Nontrivial P] :
    (Order.comparabilityGraph P).permRepNum ≤ Order.posetDim P := by
  have hpos : 1 ≤ Order.posetDim P := Order.posetDim_pos_iff.mpr ‹Nontrivial P›
  have hrep : (Order.comparabilityGraph P).IsPermKRepresentable (Order.posetDim P) :=
    Order.posetDim_le_imp_isPermKRepresentable hpos le_rfl
  have hperm : (Order.comparabilityGraph P).IsPermRepresentable := ⟨_, hrep⟩
  exact hperm.permRepNum_le_iff.mpr hrep

end Order

end PosetDimensionBridge

/-! ### 2. Hasse Diagram Characterization of Bipartite Comparability Graphs -/

section HasseCharacterization

namespace Order

/-- Every cover edge in the Hasse diagram of a partial order $P$ is an edge of the comparability
graph of $P$. -/
theorem hasse_le_comparabilityGraph (P : Type*) [PartialOrder P] :
    SimpleGraph.hasse P ≤ Order.comparabilityGraph P := by
  intro x y h
  rcases h with hxy | hyx
  · exact Or.inl hxy.lt
  · exact Or.inr hyx.lt

/-- The comparability graph of a partial order $P$ coincides with its Hasse diagram if and only if
$P$ has height at most $1$ (contains no $3$-element chain $x < y < z$). -/
theorem comparabilityGraph_eq_hasse_iff_no_chain {P : Type*} [PartialOrder P] :
    Order.comparabilityGraph P = SimpleGraph.hasse P ↔ ∀ x y z : P, ¬ (x < y ∧ y < z) := by
  refine ⟨fun heq x y z ⟨hxy, hyz⟩ ↦ ?_, fun hno ↦ ?_⟩
  · have hadj : (SimpleGraph.hasse P).Adj x z :=
      heq ▸ (Order.comparabilityGraph_adj.mpr (Or.inl (lt_trans hxy hyz)))
    rcases SimpleGraph.hasse_adj.mp hadj with hxz | hzx
    · exact hxz.2 hxy hyz
    · exact lt_asymm (lt_trans hxy hyz) hzx.lt
  · refine le_antisymm (fun x y hadj ↦ ?_) (hasse_le_comparabilityGraph P)
    rcases Order.comparabilityGraph_adj.mp hadj with hxy | hyx
    · exact SimpleGraph.hasse_adj.mpr (Or.inl ⟨hxy, fun z hxz hzy ↦ hno x z y ⟨hxz, hzy⟩⟩)
    · exact SimpleGraph.hasse_adj.mpr (Or.inr ⟨hyx, fun z hyz hzx ↦ hno y z x ⟨hyz, hzx⟩⟩)

/-- If the comparability graph of a partial order $P$ equals its Hasse diagram, then it is
bipartite (partitioned into minimal and non-minimal elements). -/
theorem comparabilityGraph_eq_hasse_imp_isBipartite {P : Type*} [PartialOrder P]
    (h : Order.comparabilityGraph P = SimpleGraph.hasse P) :
    (Order.comparabilityGraph P).IsBipartite := by
  have hno := comparabilityGraph_eq_hasse_iff_no_chain.mp h
  let A : Set P := {x : P | ∀ y : P, ¬ y < x}
  refine SimpleGraph.IsBipartiteWith.isBipartite (s := A) (t := Aᶜ)
    ⟨disjoint_compl_right, fun {u v} hadj ↦ ?_⟩
  rcases Order.comparabilityGraph_adj.mp hadj with huv | hvu
  · refine Or.inl ⟨fun w hwu ↦ hno w u v ⟨hwu, huv⟩, ?_⟩
    simp only [Set.mem_compl_iff, A, Set.mem_ofPred_eq, not_forall, not_not]
    exact ⟨u, huv⟩
  · refine Or.inr ⟨?_, fun w hwv ↦ hno w v u ⟨hwv, hvu⟩⟩
    simp only [Set.mem_compl_iff, A, Set.mem_ofPred_eq, not_forall, not_not]
    exact ⟨v, hvu⟩

/-- The comparability graph of a partial order $P$ is bipartite if and only if $P$ contains no
$3$-element chain $x < y < z$. -/
theorem isBipartite_comparabilityGraph_iff_no_chain {P : Type*} [PartialOrder P] :
    (Order.comparabilityGraph P).IsBipartite ↔ ∀ x y z : P, ¬ (x < y ∧ y < z) := by
  refine ⟨fun ⟨c⟩ x y z ⟨hxy, hyz⟩ ↦ ?_, fun hno ↦
    comparabilityGraph_eq_hasse_imp_isBipartite (comparabilityGraph_eq_hasse_iff_no_chain.mpr hno)⟩
  have h1 : (c x).val ≠ (c y).val := Fin.val_ne_of_ne (c.valid (Or.inl hxy))
  have h2 : (c y).val ≠ (c z).val := Fin.val_ne_of_ne (c.valid (Or.inl hyz))
  have h3 : (c x).val ≠ (c z).val := Fin.val_ne_of_ne (c.valid (Or.inl (lt_trans hxy hyz)))
  have hx := (c x).isLt
  have hy := (c y).isLt
  have hz := (c z).isLt
  omega

/-- The comparability graph of a partial order $P$ equals its Hasse diagram if and only if it is
bipartite. -/
theorem comparabilityGraph_eq_hasse_iff_isBipartite {P : Type*} [PartialOrder P] :
    Order.comparabilityGraph P = SimpleGraph.hasse P ↔ (Order.comparabilityGraph P).IsBipartite :=
  comparabilityGraph_eq_hasse_iff_no_chain.trans isBipartite_comparabilityGraph_iff_no_chain.symm

private def graphIsoOfEq {V : Type*} {G H : SimpleGraph V} (h : G = H) : G ≃g H :=
  { Equiv.refl V with map_rel_iff' := by rw [h]; exact Iff.rfl }

/-- The comparability graph of a partial order $P$ is isomorphic to the Hasse diagram of $P$ if
and only if it is bipartite. -/
theorem nonempty_comparabilityGraph_iso_hasse_iff_isBipartite {P : Type*} [PartialOrder P] :
    Nonempty (Order.comparabilityGraph P ≃g SimpleGraph.hasse P) ↔
      (Order.comparabilityGraph P).IsBipartite := by
  classical
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hbip ↦ ?_⟩
  · refine isBipartite_comparabilityGraph_iff_no_chain.mpr fun x y z ⟨hxy, hyz⟩ ↦ ?_
    have hxz : x < z := lt_trans hxy hyz
    let s : Finset P := {x, y, z}
    have hcard : s.card = 3 := by
      simp only [s, Finset.mem_insert, Finset.mem_singleton, ne_of_lt hxy, ne_of_lt hxz,
        ne_of_lt hyz, or_self, not_false_eq_true, Finset.card_insert_of_notMem,
        Finset.card_singleton]
    have hclique : (Order.comparabilityGraph P).IsClique s := by
      intro a ha b hb hab
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl hxy
      · exact Or.inl hxz
      · exact Or.inr hxy
      · exact absurd rfl hab
      · exact Or.inl hyz
      · exact Or.inr hxz
      · exact Or.inr hyz
      · exact absurd rfl hab
    have hnclique' : (SimpleGraph.hasse P).IsNClique 3 (s.map e.toEquiv.toEmbedding) := by
      refine ⟨fun a ha b hb hab ↦ ?_, by simp [hcard]⟩
      rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
      exact e.map_rel_iff.mpr (hclique ha' hb' fun h ↦ hab (congrArg e h))
    exact SimpleGraph.cliqueFree_hasse_three _ hnclique'
  · exact ⟨graphIsoOfEq (comparabilityGraph_eq_hasse_iff_isBipartite.mpr hbip)⟩

end Order

namespace SimpleGraph

/-- **Hasse diagram characterization of bipartite comparability graphs**: a simple graph $G$ is
bipartite if and only if $G$ admits a transitive orientation $\rho$ whose induced partial order
has Hasse diagram isomorphic to $G$. -/
theorem isBipartite_iff_exists_transitiveOrientation_iso_hasse {V : Type*} (G : SimpleGraph V) :
    G.IsBipartite ↔
      ∃ ρ : G.TransitiveOrientation,
        Nonempty (G ≃g @SimpleGraph.hasse V ρ.toPartialOrder.toPreorder) := by
  refine ⟨fun hbip ↦ ?_, fun ⟨ρ, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨ρ⟩ := hbip.isComparabilityGraph
    have hcomp := ρ.comparabilityGraph_toPartialOrder
    let _ : PartialOrder V := ρ.toPartialOrder
    have hbip' : (Order.comparabilityGraph V).IsBipartite := hcomp ▸ hbip
    obtain ⟨e⟩ := Order.nonempty_comparabilityGraph_iso_hasse_iff_isBipartite.mpr hbip'
    exact ⟨ρ, ⟨(Order.graphIsoOfEq hcomp).symm.trans e⟩⟩
  · have hcomp := ρ.comparabilityGraph_toPartialOrder
    let _ : PartialOrder V := ρ.toPartialOrder
    have e' : Order.comparabilityGraph V ≃g SimpleGraph.hasse V :=
      (Order.graphIsoOfEq hcomp).trans e
    have hbip' : (Order.comparabilityGraph V).IsBipartite :=
      Order.nonempty_comparabilityGraph_iso_hasse_iff_isBipartite.mp ⟨e'⟩
    exact hcomp ▸ hbip'

end SimpleGraph

end HasseCharacterization

/-! ### 3. Crown Graphs, Single-Forcing-Class Rigidity, and $\mathcal{R}^p(H_{n, n}) = n$ -/

section CrownGraphs

namespace SimpleGraph

/-- The crown graph $H_{n, n}$ is bipartite with parts `{u : Fin 2 × Fin n | u.1 = 0}` and
`{u : Fin 2 × Fin n | u.1 = 1}`. -/
theorem isBipartiteWith_crownGraph (n : ℕ) :
    (crownGraph n).IsBipartiteWith
      {u : Fin 2 × Fin n | u.1 = 0} {u : Fin 2 × Fin n | u.1 = 1} where
  disjoint := Set.disjoint_left.mpr fun _ (h0 : _ = 0) (h1 : _ = 1) ↦
    absurd (h0.symm.trans h1) (by decide)
  mem_of_adj := by
    rintro ⟨a, i⟩ ⟨b, j⟩ ⟨hab, -⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab

/-- Every crown graph $H_{n, n}$ is bipartite. -/
theorem isBipartite_crownGraph (n : ℕ) : (crownGraph n).IsBipartite :=
  (isBipartiteWith_crownGraph n).isBipartite

/-- Canonical graph isomorphism between the crown graph $H_{n, n}$ and the comparability graph of
the standard example poset `Order.StandardExample n`, mapping `(0, i) ↦ atom i` and
`(1, j) ↦ coatom j`. -/
def crownGraphIsoComparabilityStandardExample (n : ℕ) :
    crownGraph n ≃g Order.comparabilityGraph (Order.StandardExample n) where
  toFun u := if u.1 = 0 then Order.StandardExample.atom u.2 else Order.StandardExample.coatom u.2
  invFun x := if x.upper then (1, x.idx) else (0, x.idx)
  left_inv := by
    rintro ⟨a, i⟩
    fin_cases a <;> rfl
  right_inv x := by
    rcases Order.StandardExample.eq_atom_or_coatom x with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rfl
  map_rel_iff' := by
    rintro ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b
    · simp
    · simp
    · simp [ne_comm]
    · simp

@[simp]
theorem crownGraphIsoComparabilityStandardExample_zero (n : ℕ) (i : Fin n) :
    crownGraphIsoComparabilityStandardExample n (0, i) = Order.StandardExample.atom i :=
  rfl

@[simp]
theorem crownGraphIsoComparabilityStandardExample_one (n : ℕ) (j : Fin n) :
    crownGraphIsoComparabilityStandardExample n (1, j) = Order.StandardExample.coatom j :=
  rfl

@[simp]
theorem crownGraphIsoComparabilityStandardExample_symm_atom (n : ℕ) (i : Fin n) :
    (crownGraphIsoComparabilityStandardExample n).symm (Order.StandardExample.atom i) =
      (0, i) :=
  rfl

@[simp]
theorem crownGraphIsoComparabilityStandardExample_symm_coatom (n : ℕ) (j : Fin n) :
    (crownGraphIsoComparabilityStandardExample n).symm (Order.StandardExample.coatom j) =
      (1, j) :=
  rfl

/-- Every crown graph $H_{n, n}$ is a comparability graph. -/
theorem isComparabilityGraph_crownGraph (n : ℕ) : (crownGraph n).IsComparabilityGraph :=
  (isBipartite_crownGraph n).isComparabilityGraph

/-- Every crown graph $H_{n, n}$ is permutation-representable. -/
theorem isPermRepresentable_crownGraph (n : ℕ) : (crownGraph n).IsPermRepresentable :=
  (isBipartite_crownGraph n).isPermRepresentable

private lemma exists_fin_ne_ne {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_cases h0 : (⟨0, by omega⟩ : Fin n) ≠ i ∧ (⟨0, by omega⟩ : Fin n) ≠ j
  · exact ⟨⟨0, by omega⟩, h0⟩
  · by_cases h1 : (⟨1, by omega⟩ : Fin n) ≠ i ∧ (⟨1, by omega⟩ : Fin n) ≠ j
    · exact ⟨⟨1, by omega⟩, h1⟩
    · refine ⟨⟨2, by omega⟩, ?_⟩
      simp only [ne_eq, Fin.ext_iff] at h0 h1 ⊢
      omega

private lemma reachable_crownGraph_same {n : ℕ} (hn : 3 ≤ n) (a : Fin 2) (i j : Fin n) :
    (crownGraph n).Reachable (a, i) (a, j) := by
  obtain ⟨k, hki, hkj⟩ := exists_fin_ne_ne hn i j
  let b : Fin 2 := ⟨1 - a.val, by omega⟩
  have hab : a ≠ b := fun h ↦ by
    have := congrArg Fin.val h
    dsimp [b] at this
    omega
  have h1 : (crownGraph n).Adj (a, i) (b, k) := ⟨hab, hki.symm⟩
  have h2 : (crownGraph n).Adj (b, k) (a, j) := ⟨hab.symm, hkj⟩
  exact h1.reachable.trans h2.reachable

/-- For every $n \ge 3$, the crown graph $H_{n, n}$ is connected. -/
theorem connected_crownGraph {n : ℕ} (hn : 3 ≤ n) : (crownGraph n).Connected where
  preconnected := by
    rintro ⟨a, i⟩ ⟨b, j⟩
    by_cases hab : a = b
    · subst hab
      exact reachable_crownGraph_same hn a i j
    · obtain ⟨k, hki, _⟩ := exists_fin_ne_ne hn i j
      have h1 : (crownGraph n).Adj (a, i) (b, k) := ⟨hab, hki.symm⟩
      exact h1.reachable.trans (reachable_crownGraph_same hn b k j)
  nonempty := ⟨(0, ⟨0, by omega⟩)⟩

private lemma IsBipartite.not_adj_of_adj_of_adj {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) :
    ¬ G.Adj a c := by
  obtain ⟨col⟩ := hbip
  intro hac
  have h1 : (col a).val ≠ (col b).val := Fin.val_ne_of_ne (col.valid hab)
  have h2 : (col b).val ≠ (col c).val := Fin.val_ne_of_ne (col.valid hbc)
  have h3 : (col a).val ≠ (col c).val := Fin.val_ne_of_ne (col.valid hac)
  have ha := (col a).isLt
  have hb := (col b).isLt
  have hc := (col c).isLt
  omega

private lemma IsBipartite.sameEdgeClass_along_walk {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {v w : V} (hvw : G.Adj v w) {y : V} (p : G.Walk y v)
    (x : V) (hxy : G.Adj x y) :
    G.SameEdgeClass ⟨s(x, y), hxy⟩ ⟨s(v, w), hvw⟩ := by
  revert x hxy
  induction p with
  | nil =>
    intro x hxy
    exact (forcingAdj_of_p3 hxy hvw (hbip.not_adj_of_adj_of_adj hxy hvw)).sameEdgeClass
  | cons huz p' ih =>
    intro x hxy
    exact sameEdgeClass_trans
      (forcingAdj_of_p3 hxy huz (hbip.not_adj_of_adj_of_adj hxy huz)).sameEdgeClass
      (ih _ _ huz)

/-- In any connected bipartite graph, any two incident edges form an induced $P_3$ (by
triangle-freeness), so all edges belong to a single Gallai forcing class. -/
theorem IsBipartite.forall_sameEdgeClass_of_connected {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hconn : G.Connected) (e f : G.edgeSet) :
    G.SameEdgeClass e f := by
  obtain ⟨e', he'⟩ := e
  obtain ⟨f', hf'⟩ := f
  induction e' using Sym2.ind with | _ x y =>
  induction f' using Sym2.ind with | _ v w =>
  exact hbip.sameEdgeClass_along_walk hf' (hconn.preconnected y v).some x he'

/-- For every $n \ge 3$, all edges of the crown graph $H_{n, n}$ belong to a single Gallai
forcing class. -/
theorem forall_sameEdgeClass_crownGraph {n : ℕ} (hn : 3 ≤ n)
    (e f : (crownGraph n).edgeSet) : (crownGraph n).SameEdgeClass e f :=
  (isBipartite_crownGraph n).forall_sameEdgeClass_of_connected (connected_crownGraph hn) e f

private def transitiveOrientationOfIsoComparability {V P : Type*} {G : SimpleGraph V}
    [PartialOrder P] (e : G ≃g Order.comparabilityGraph P) :
    G.TransitiveOrientation where
  toDigraph :=
    ⟨fun u v ↦ (Order.comparabilityGraphTransitiveOrientation P).toDigraph.Adj (e u) (e v)⟩
  isOrientationOf := by
    let ρ := Order.comparabilityGraphTransitiveOrientation P
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      exact fun h1 h2 ↦ ρ.not_adj_symm h1 h2
    · ext u v
      simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
      exact (ρ.adj_iff_or_rev).symm.trans e.map_rel_iff
  isTransitive _ _ _ h1 h2 :=
    (Order.comparabilityGraphTransitiveOrientation P).trans h1 h2

private def transitiveOrientationOfComparabilityEq {V : Type*} {G : SimpleGraph V}
    (inst : PartialOrder V) (hcomp : @Order.comparabilityGraph V inst = G) :
    G.TransitiveOrientation where
  toDigraph := (@Order.comparabilityGraphTransitiveOrientation V inst).toDigraph
  isOrientationOf :=
    hcomp ▸ (@Order.comparabilityGraphTransitiveOrientation V inst).isOrientationOf
  isTransitive :=
    (@Order.comparabilityGraphTransitiveOrientation V inst).isTransitive

/-- **Single-forcing-class rigidity**: if all edges of $G$ lie in a single Gallai forcing class
and $G \cong G_P$ for a partial order $P$, then every partial order on $V$ whose comparability
graph equals $G$ is order-isomorphic to either $P$ or $P^{\mathrm{op}}$. -/
theorem nonempty_orderIso_or_orderDual_of_forall_sameEdgeClass
    {V P : Type*} {G : SimpleGraph V} [PartialOrder P]
    (hall : ∀ e f : G.edgeSet, G.SameEdgeClass e f)
    (e : G ≃g Order.comparabilityGraph P)
    (inst : PartialOrder V) (hcomp : @Order.comparabilityGraph V inst = G) :
    Nonempty (@OrderIso V P inst.toLE _) ∨ Nonempty (@OrderIso V Pᵒᵈ inst.toLE _) := by
  let ρ₁ := transitiveOrientationOfComparabilityEq inst hcomp
  let ρ₂ := transitiveOrientationOfIsoComparability e
  let _ : PartialOrder V := inst
  rcases TransitiveOrientation.eq_or_eq_reverse_of_forall_sameEdgeClass hall ρ₂ ρ₁ with
    h | h
  · left
    have hlt : ∀ u v : V, u < v ↔ e u < e v := fun u v ↦ by
      have hadj : ρ₁.toDigraph.Adj u v ↔ ρ₂.toDigraph.Adj u v := by rw [h]
      simpa only [ρ₁, ρ₂, transitiveOrientationOfComparabilityEq,
        transitiveOrientationOfIsoComparability,
        Order.comparabilityGraphTransitiveOrientation_adj] using hadj
    refine ⟨{ e.toEquiv with map_rel_iff' := fun {u v} ↦ ?_ }⟩
    change e u ≤ e v ↔ u ≤ v
    rw [le_iff_eq_or_lt, le_iff_eq_or_lt, e.injective.eq_iff, hlt u v]
  · right
    have hlt : ∀ u v : V, u < v ↔ OrderDual.toDual (e u) < OrderDual.toDual (e v) := fun u v ↦ by
      have hadj : ρ₁.toDigraph.Adj u v ↔ ρ₂.reverse.toDigraph.Adj u v := by rw [h]
      rw [OrderDual.toDual_lt_toDual]
      simpa only [ρ₁, ρ₂, transitiveOrientationOfComparabilityEq,
        transitiveOrientationOfIsoComparability, TransitiveOrientation.reverse_toDigraph,
        Digraph.reverse_adj, Order.comparabilityGraphTransitiveOrientation_adj] using hadj
    refine ⟨{ e.toEquiv.trans OrderDual.toDual with map_rel_iff' := fun {u v} ↦ ?_ }⟩
    change OrderDual.toDual (e u) ≤ OrderDual.toDual (e v) ↔ u ≤ v
    rw [le_iff_eq_or_lt, le_iff_eq_or_lt, OrderDual.toDual.injective.eq_iff,
      e.injective.eq_iff, hlt u v]

/-- If all edges of $G$ lie in a single forcing class and $G \cong G_P$, then every partial order
on $V$ with comparability graph $G$ has Dushnik–Miller order dimension equal to $\dim(P)$. -/
theorem posetDim_eq_of_forall_sameEdgeClass
    {V P : Type*} [Finite V] [PartialOrder P] [Finite P] {G : SimpleGraph V}
    (hall : ∀ e f : G.edgeSet, G.SameEdgeClass e f)
    (e : G ≃g Order.comparabilityGraph P)
    (inst : PartialOrder V) (hcomp : @Order.comparabilityGraph V inst = G) :
    @Order.posetDim V inst _ = Order.posetDim P := by
  rcases nonempty_orderIso_or_orderDual_of_forall_sameEdgeClass hall e inst hcomp with
    ⟨⟨iso⟩⟩ | ⟨⟨iso⟩⟩
  · exact @OrderIso.posetDim_eq V P inst _ _ _ iso
  · exact (@OrderIso.posetDim_eq V Pᵒᵈ inst _ _ _ iso).trans (Order.posetDim_orderDual P)

/-- For every $n \ge 3$, any partial order on `Fin 2 × Fin n` whose comparability graph is the
crown graph $H_{n, n}$ is order-isomorphic to `Order.StandardExample n` or its order dual. -/
theorem crownGraph_nonempty_orderIso_standardExample_or_dual
    {n : ℕ} (hn : 3 ≤ n) (inst : PartialOrder (Fin 2 × Fin n))
    (hcomp : @Order.comparabilityGraph (Fin 2 × Fin n) inst = crownGraph n) :
    Nonempty (@OrderIso (Fin 2 × Fin n) (Order.StandardExample n) inst.toLE _) ∨
      Nonempty (@OrderIso (Fin 2 × Fin n) (Order.StandardExample n)ᵒᵈ inst.toLE _) :=
  nonempty_orderIso_or_orderDual_of_forall_sameEdgeClass
    (forall_sameEdgeClass_crownGraph hn)
    (crownGraphIsoComparabilityStandardExample n) inst hcomp

/-- For every $n \ge 2$, the crown graph $H_{n, n}$ is permutation $n$-representable. -/
theorem isPermKRepresentable_crownGraph {n : ℕ} (hn : 2 ≤ n) :
    (crownGraph n).IsPermKRepresentable n := by
  have hstd : (Order.comparabilityGraph (Order.StandardExample n)).IsPermKRepresentable n :=
    Order.posetDim_le_imp_isPermKRepresentable (by omega) (Order.posetDim_standardExample hn).le
  exact ((crownGraphIsoComparabilityStandardExample n).isPermKRepresentable_iff n).mpr hstd

/-- **Exact permutation representation number of crown graphs**: for every $n \ge 2$,
$\mathcal{R}^p(H_{n, n}) = n$. -/
theorem permRepNum_crownGraph {n : ℕ} (hn : 2 ≤ n) :
    (crownGraph n).permRepNum = n := by
  have hrep : (crownGraph n).IsPermKRepresentable n := isPermKRepresentable_crownGraph hn
  have hperm : (crownGraph n).IsPermRepresentable := ⟨n, hrep⟩
  have hle : (crownGraph n).permRepNum ≤ n := hperm.permRepNum_le_iff.mpr hrep
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hge1 : 1 ≤ (crownGraph 2).permRepNum := hperm.one_le_permRepNum
    have hne1 : (crownGraph 2).permRepNum ≠ 1 := by
      intro h1
      have htop : crownGraph 2 = ⊤ :=
        (isPermKRepresentable_one_iff_eq_top (crownGraph 2)).mp
          (hperm.permRepNum_le_iff.mp h1.le)
      have hadj : (crownGraph 2).Adj (0, 0) (1, 0) := by
        rw [htop, top_adj]
        decide
      exact not_adj_crownGraph_same_index 2 0 hadj
    omega
  · obtain ⟨inst, hcomp, hdim⟩ :=
      hperm.exists_isPermKRepresentable_permRepNum.exists_partialOrder_posetDim_le
    have heq : @Order.posetDim (Fin 2 × Fin n) inst _ =
        Order.posetDim (Order.StandardExample n) :=
      posetDim_eq_of_forall_sameEdgeClass (forall_sameEdgeClass_crownGraph hn3)
        (crownGraphIsoComparabilityStandardExample n) inst hcomp
    rw [heq, Order.posetDim_standardExample hn] at hdim
    exact le_antisymm hle hdim

/-- Extended-natural permutation representation number of crown graphs: for every $n \ge 2$,
$\mathcal{R}^p(H_{n, n}) = n$ in $\mathbb{N}_\infty$. -/
theorem permRepNumENat_crownGraph {n : ℕ} (hn : 2 ≤ n) :
    (crownGraph n).permRepNumENat = n := by
  have hperm : (crownGraph n).IsPermRepresentable := ⟨n, isPermKRepresentable_crownGraph hn⟩
  rw [← hperm.coe_permRepNum, permRepNum_crownGraph hn]

end SimpleGraph

end CrownGraphs
