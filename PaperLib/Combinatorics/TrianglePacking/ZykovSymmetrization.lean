module

public import PaperLib.Combinatorics.TrianglePacking.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zykov Twin-Class Symmetrization and Clique-Linear Objectives

This module develops the general neighborhood vertex-clique counting identity, independent twin
sets, Zykov twin-class symmetrization (cloning an outside vertex onto an independent twin set),
the bridge to Mathlib's `SimpleGraph.replaceVertex`, exact linear shifts of all `k`-clique counts,
and monotone improvement for arbitrary clique-linear objectives on canonical `Mathlib` carriers
(`SimpleGraph`, `SimpleGraph.cliqueFinset`, `SimpleGraph.IsIndepSet`, `SimpleGraph.CliqueFree`).

## Main declarations

* **Neighborhood vertex-clique count identity**:
  `SimpleGraph.vertexCliqueCount_succ_eq_card_cliqueFinset_induce`,
  `SimpleGraph.vertexCliqueCount_eq_card_cliqueFinset_induce`.
* **Independent twin sets**:
  `SimpleGraph.IsIndepTwinSet`, `SimpleGraph.isIndepTwinSet_def`, `SimpleGraph.isIndepTwinSet_iff`,
  `SimpleGraph.IsIndepTwinSet.nonempty`, `SimpleGraph.IsIndepTwinSet.mem`,
  `SimpleGraph.IsIndepTwinSet.neighborSet_eq`, `SimpleGraph.IsIndepTwinSet.adj_iff`,
  `SimpleGraph.IsIndepTwinSet.isIndepSet`, `SimpleGraph.IsIndepTwinSet.not_adj`,
  `SimpleGraph.IsIndepTwinSet.card_inter_isClique_le_one`, `SimpleGraph.IsIndepTwinSet.of_mem`,
  `SimpleGraph.isIndepTwinSet_singleton`, `SimpleGraph.IsIndepTwinSet.subset`,
  `SimpleGraph.IsIndepTwinSet.vertexCliqueCount_eq`.
* **Zykov collapse and symmetrization**:
  `SimpleGraph.zykovCollapse` (`_def`, `_of_mem`, `_of_notMem`, `_eq_self`),
  `SimpleGraph.zykovSymmetrize` (`_def`, `_adj`),
  `SimpleGraph.instDecidableRelZykovSymmetrizeAdj`,
  `SimpleGraph.zykovSymmetrize_singleton_eq_replaceVertex`,
  `SimpleGraph.zykovSymmetrize_adj_of_notMem`, `SimpleGraph.not_adj_of_mem_zykovSymmetrize`,
  `SimpleGraph.neighborSet_zykovSymmetrize_of_mem`, `SimpleGraph.CliqueFree.zykovSymmetrize`,
  `SimpleGraph.card_le_of_isClique_zykovSymmetrize`,
  `SimpleGraph.isIndepTwinSet_union_zykovSymmetrize`,
  `SimpleGraph.isIndepTwinSet_zykovSymmetrize_of_disjoint`.
* **Exact linear clique-count shift and clique-linear objectives**:
  `SimpleGraph.card_cliqueFinset_eq_card_disjoint_add_sum_vertexCliqueCount`,
  `SimpleGraph.card_cliqueFinset_zykovSymmetrize_sub_eq`,
  `SimpleGraph.cliqueLinearObjective` (`_def`, `_zero`, `_congr`),
  `SimpleGraph.vertexCliqueLinearWeight` (`_def`, `_zero`, `_congr`),
  `SimpleGraph.cliqueLinearObjective_zykovSymmetrize_sub_eq`,
  `SimpleGraph.le_zykovSymmetrize_cliqueLinearObjective_of_le`,
  `SimpleGraph.symmetrizeTwinPair` (`_def`, `_of_le`, `_of_lt`,
  `instDecidableRelSymmetrizeTwinPairAdj`, `cliqueLinearObjective_le_symmetrizeTwinPair`,
  `CliqueFree.symmetrizeTwinPair`, `card_le_of_isClique_symmetrizeTwinPair`,
  `symmetrizeTwinPair_adj_of_notMem`, `isIndepTwinSet_union_symmetrizeTwinPair`,
  `isIndepTwinSet_symmetrizeTwinPair_of_disjoint`).
* **Non-vacuity and sharpness witnesses**:
  `SimpleGraph.zykovSymmetrize_fin_four_positive_witness`,
  `SimpleGraph.zykovSymmetrize_fin_four_adj_sharpness_witness`,
  `SimpleGraph.not_isIndepTwinSet_fin_four_witness`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Neighborhood vertex-clique count identity -/

section VertexCliqueInduce

/-- The number of `(k + 1)`-cliques of `G` containing a vertex `v` equals the number of
`k`-cliques in the subgraph induced by `G.neighborSet v`. -/
theorem vertexCliqueCount_succ_eq_card_cliqueFinset_induce {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (v : V) :
    G.vertexCliqueCount (k + 1) v = #((G.induce (G.neighborSet v)).cliqueFinset k) := by
  rw [vertexCliqueCount_def]
  symm
  refine Finset.card_bij
    (fun s _ ↦ insert v (s.map (.subtype (· ∈ G.neighborSet v)))) ?_ ?_ ?_
  · intro s hs
    have hcl : G.IsNClique k (s.map (.subtype (· ∈ G.neighborSet v))) :=
      (isNClique_induce_iff (G.neighborSet v) s k).mp (mem_cliqueFinset_iff.mp hs)
    have hadj : ∀ b ∈ s.map (.subtype (· ∈ G.neighborSet v)), G.Adj v b := by
      intro b hb
      rcases Finset.mem_map.mp hb with ⟨w, _, rfl⟩
      exact w.property
    exact Finset.mem_filter.mpr
      ⟨mem_cliqueFinset_iff.mpr (hcl.insert hadj), Finset.mem_insert_self v _⟩
  · intro s₁ _ s₂ _ hEq
    have hnot : ∀ s : Finset (G.neighborSet v),
        v ∉ s.map (.subtype (· ∈ G.neighborSet v)) := fun s hv ↦ by
      rcases Finset.mem_map.mp hv with ⟨w, _, hw⟩
      exact G.irrefl ((Function.Embedding.coe_subtype _ ▸ hw : w.val = v) ▸ w.property)
    have herase := congrArg (fun t ↦ Finset.erase t v) hEq
    rw [Finset.erase_insert (hnot s₁), Finset.erase_insert (hnot s₂)] at herase
    exact Finset.map_injective (.subtype (· ∈ G.neighborSet v)) herase
  · intro t ht
    rw [Finset.mem_filter, mem_cliqueFinset_iff] at ht
    have herase : G.IsNClique k (t.erase v) := by
      simpa using ht.1.erase_of_mem ht.2
    have hsub : ∀ x ∈ t.erase v, x ∈ G.neighborSet v := fun x hx ↦ by
      have hxe := Finset.mem_erase.mp hx
      exact ht.1.isClique ht.2 hxe.2 hxe.1.symm
    let s : Finset (G.neighborSet v) := (t.erase v).subtype (· ∈ G.neighborSet v)
    have hmap : s.map (.subtype (· ∈ G.neighborSet v)) = t.erase v := by
      rw [Finset.subtype_map, Finset.filter_eq_self.mpr hsub]
    refine ⟨s, mem_cliqueFinset_iff.mpr
      ((isNClique_induce_iff _ s k).mpr (hmap ▸ herase)), ?_⟩
    rw [hmap, Finset.insert_erase ht.2]

/-- For every `1 ≤ k`, the number of `k`-cliques of `G` containing `v` equals the number of
`(k - 1)`-cliques in the subgraph induced by `G.neighborSet v`. -/
theorem vertexCliqueCount_eq_card_cliqueFinset_induce {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (v : V) :
    G.vertexCliqueCount k v = #((G.induce (G.neighborSet v)).cliqueFinset (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using G.vertexCliqueCount_succ_eq_card_cliqueFinset_induce m v

end VertexCliqueInduce

/-! ### Independent twin sets -/

section IndepTwinSet

/-- A finite vertex set `W` is an *independent twin set* of `G` with representative `w` if
`w ∈ W` and every vertex in `W` shares the exact same open neighborhood in `G` as `w`.
(Independence of `W` follows automatically from irreflexivity of `G`.) -/
def IsIndepTwinSet {V : Type*} (G : SimpleGraph V) (W : Finset V) (w : V) : Prop :=
  w ∈ W ∧ ∀ x ∈ W, G.neighborSet x = G.neighborSet w

/-- Unfolding lemma for `SimpleGraph.IsIndepTwinSet`. -/
theorem isIndepTwinSet_def {V : Type*} {G : SimpleGraph V} {W : Finset V} {w : V} :
    G.IsIndepTwinSet W w ↔ w ∈ W ∧ ∀ x ∈ W, G.neighborSet x = G.neighborSet w :=
  Iff.rfl

/-- Adjacency-level characterization of `SimpleGraph.IsIndepTwinSet`. -/
theorem isIndepTwinSet_iff {V : Type*} {G : SimpleGraph V} {W : Finset V} {w : V} :
    G.IsIndepTwinSet W w ↔ w ∈ W ∧ ∀ x ∈ W, ∀ y, G.Adj x y ↔ G.Adj w y := by
  simp only [isIndepTwinSet_def, Set.ext_iff, mem_neighborSet]

/-- Every independent twin set is nonempty. -/
theorem IsIndepTwinSet.nonempty {V : Type*} {G : SimpleGraph V} {W : Finset V} {w : V}
    (hW : G.IsIndepTwinSet W w) : W.Nonempty :=
  ⟨w, hW.1⟩

/-- The distinguished representative belongs to the independent twin set. -/
theorem IsIndepTwinSet.mem {V : Type*} {G : SimpleGraph V} {W : Finset V} {w : V}
    (hW : G.IsIndepTwinSet W w) : w ∈ W :=
  hW.1

/-- Every vertex in an independent twin set has the same open neighborhood as the
representative. -/
theorem IsIndepTwinSet.neighborSet_eq {V : Type*} {G : SimpleGraph V} {W : Finset V} {w : V}
    (hW : G.IsIndepTwinSet W w) {x : V} (hx : x ∈ W) :
    G.neighborSet x = G.neighborSet w :=
  hW.2 x hx

/-- For any vertex `x` in an independent twin set `W` with representative `w`, adjacency to `x`
is equivalent to adjacency to `w`. -/
theorem IsIndepTwinSet.adj_iff {V : Type*} {G : SimpleGraph V} {W : Finset V} {w : V}
    (hW : G.IsIndepTwinSet W w) {x : V} (hx : x ∈ W) (y : V) :
    G.Adj x y ↔ G.Adj w y := by
  have hmem := Set.ext_iff.mp (hW.neighborSet_eq hx) y
  simpa only [mem_neighborSet] using hmem

/-- No two vertices of an independent twin set are adjacent in `G`. -/
theorem IsIndepTwinSet.not_adj {V : Type*} {G : SimpleGraph V} {W : Finset V} {w : V}
    (hW : G.IsIndepTwinSet W w) {x y : V} (hx : x ∈ W) (hy : y ∈ W) :
    ¬ G.Adj x y := by
  rw [hW.adj_iff hx, G.adj_comm, hW.adj_iff hy]
  exact G.irrefl

/-- Every independent twin set is an independent set of `G`. -/
theorem IsIndepTwinSet.isIndepSet {V : Type*} {G : SimpleGraph V} {W : Finset V} {w : V}
    (hW : G.IsIndepTwinSet W w) : G.IsIndepSet (W : Set V) :=
  fun _ hx _ hy _ ↦ hW.not_adj hx hy

/-- Any clique of `G` intersects an independent twin set in at most one vertex. -/
theorem IsIndepTwinSet.card_inter_isClique_le_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {W : Finset V} {w : V} (hW : G.IsIndepTwinSet W w)
    {s : Finset V} (hs : G.IsClique (s : Set V)) : #(s ∩ W) ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy ↦ by_contra fun hne ↦ ?_
  rw [Finset.mem_inter] at hx hy
  exact hW.not_adj hx.2 hy.2 (hs hx.1 hy.1 hne)

/-- Any element of an independent twin set serves as a valid representative. -/
theorem IsIndepTwinSet.of_mem {V : Type*} {G : SimpleGraph V} {W : Finset V} {w x : V}
    (hW : G.IsIndepTwinSet W w) (hx : x ∈ W) : G.IsIndepTwinSet W x :=
  ⟨hx, fun _ hy ↦ (hW.neighborSet_eq hy).trans (hW.neighborSet_eq hx).symm⟩

/-- Every singleton `{w}` is an independent twin set with representative `w`. -/
@[simp]
theorem isIndepTwinSet_singleton {V : Type*} (G : SimpleGraph V) (w : V) :
    G.IsIndepTwinSet {w} w :=
  ⟨Finset.mem_singleton_self w, fun _ hx ↦ by rw [Finset.mem_singleton.mp hx]⟩

/-- Any subset `W' ⊆ W` of an independent twin set containing `x` is an independent twin set
with representative `x`. -/
theorem IsIndepTwinSet.subset {V : Type*} {G : SimpleGraph V} {W W' : Finset V} {w x : V}
    (hW : G.IsIndepTwinSet W w) (hsub : W' ⊆ W) (hx : x ∈ W') : G.IsIndepTwinSet W' x :=
  ⟨hx, fun _ hy ↦ (hW.of_mem (hsub hx)).neighborSet_eq (hsub hy)⟩

private lemma card_cliqueFinset_induce_eq_of_eq {V : Type*} {G H : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    {s t : Set V} [hs : Fintype s] [ht : Fintype t] (hst : s = t)
    (hadj : ∀ x ∈ s, ∀ y ∈ s, G.Adj x y ↔ H.Adj x y) (k : ℕ) :
    #((G.induce s).cliqueFinset k) = #((H.induce t).cliqueFinset k) := by
  subst hst
  have hft : hs = ht := Subsingleton.elim hs ht
  subst hft
  have hgr : G.induce s = H.induce s := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    exact hadj x hx y hy
  have hcl : (G.induce s).cliqueFinset k = (H.induce s).cliqueFinset k := by
    ext c
    simp only [mem_cliqueFinset_iff, hgr]
  rw [hcl]

/-- All vertices in an independent twin set have the same vertex `k`-clique count for every
`k : ℕ`. -/
theorem IsIndepTwinSet.vertexCliqueCount_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V} {w x : V}
    (hW : G.IsIndepTwinSet W w) (hx : x ∈ W) (k : ℕ) :
    G.vertexCliqueCount k x = G.vertexCliqueCount k w := by
  cases k with
  | zero => simp
  | succ m =>
    rw [vertexCliqueCount_succ_eq_card_cliqueFinset_induce,
      vertexCliqueCount_succ_eq_card_cliqueFinset_induce]
    exact card_cliqueFinset_induce_eq_of_eq (G := G) (H := G) (hW.neighborSet_eq hx)
      (fun _ _ _ _ ↦ Iff.rfl) m

end IndepTwinSet

/-! ### Zykov collapse and symmetrization -/

section ZykovSymmetrization

/-- The Zykov collapse map `π_{W, u} : V → V`, sending every vertex of `W` to `u` and fixing all
vertices outside `W`. -/
def zykovCollapse {V : Type*} [DecidableEq V] (W : Finset V) (u x : V) : V :=
  if x ∈ W then u else x

/-- Unfolding lemma for `SimpleGraph.zykovCollapse`. -/
theorem zykovCollapse_def {V : Type*} [DecidableEq V] (W : Finset V) (u x : V) :
    zykovCollapse W u x = if x ∈ W then u else x :=
  rfl

/-- `zykovCollapse W u` maps every vertex in `W` to `u`. -/
@[simp, grind =]
theorem zykovCollapse_of_mem {V : Type*} [DecidableEq V] {W : Finset V} {u x : V}
    (hx : x ∈ W) : zykovCollapse W u x = u :=
  ite_eq_left hx

/-- `zykovCollapse W u` fixes every vertex outside `W`. -/
@[simp, grind =]
theorem zykovCollapse_of_notMem {V : Type*} [DecidableEq V] {W : Finset V} {u x : V}
    (hx : x ∉ W) : zykovCollapse W u x = x :=
  ite_eq_right hx

/-- `zykovCollapse W u` always maps `u` to `u` (whether or not `u ∈ W`). -/
@[simp, grind =]
theorem zykovCollapse_eq_self {V : Type*} [DecidableEq V] (W : Finset V) (u : V) :
    zykovCollapse W u u = u := by
  by_cases hu : u ∈ W
  · exact zykovCollapse_of_mem hu
  · exact zykovCollapse_of_notMem hu

/-- The Zykov symmetrization `G_{W → u}` of `G` replacing each vertex of `W` by a clone of `u`
(with no edges inside `W ∪ {u}`): two vertices `x, y` are adjacent iff `x ≠ y` and
`G.Adj (zykovCollapse W u x) (zykovCollapse W u y)`. -/
def zykovSymmetrize {V : Type*} [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (u : V) :
    SimpleGraph V where
  Adj x y := x ≠ y ∧ G.Adj (zykovCollapse W u x) (zykovCollapse W u y)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Unfolding lemma for `SimpleGraph.zykovSymmetrize` via adjacency. -/
theorem zykovSymmetrize_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (W : Finset V)
    (u : V) :
    G.zykovSymmetrize W u =
      { Adj := fun x y ↦ x ≠ y ∧ G.Adj (zykovCollapse W u x) (zykovCollapse W u y)
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } :=
  rfl

/-- Adjacency characterization for `SimpleGraph.zykovSymmetrize`. -/
@[simp, grind =]
theorem zykovSymmetrize_adj {V : Type*} [DecidableEq V] (G : SimpleGraph V) (W : Finset V)
    (u x y : V) :
    (G.zykovSymmetrize W u).Adj x y ↔
      x ≠ y ∧ G.Adj (zykovCollapse W u x) (zykovCollapse W u y) :=
  Iff.rfl

/-- Decidability of adjacency in `G.zykovSymmetrize W u`. -/
instance instDecidableRelZykovSymmetrizeAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Finset V) (u : V) :
    DecidableRel (G.zykovSymmetrize W u).Adj :=
  fun x y ↦ decidable_of_iff
    (x ≠ y ∧ G.Adj (zykovCollapse W u x) (zykovCollapse W u y))
    (G.zykovSymmetrize_adj W u x y).symm

/-- Mathlib bridge: Zykov symmetrization on a singleton `{w}` onto `u` coincides identically with
`SimpleGraph.replaceVertex G u w`. -/
theorem zykovSymmetrize_singleton_eq_replaceVertex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u w : V) :
    G.zykovSymmetrize {w} u = G.replaceVertex u w := by
  ext x y
  rw [zykovSymmetrize_adj]
  by_cases hx : x = w <;> by_cases hy : y = w
  · subst hx; subst hy
    simp [SimpleGraph.replaceVertex]
  · subst hx
    rw [zykovCollapse_of_mem (Finset.mem_singleton_self x),
      zykovCollapse_of_notMem (by simp [hy]),
      G.adj_replaceVertex_iff_of_ne_right u hy]
    exact and_iff_right (Ne.symm hy)
  · subst hy
    rw [zykovCollapse_of_notMem (by simp [hx]),
      zykovCollapse_of_mem (Finset.mem_singleton_self y),
      G.adj_comm, (G.replaceVertex u y).adj_comm,
      G.adj_replaceVertex_iff_of_ne_right u hx]
    exact and_iff_right hx
  · rw [zykovCollapse_of_notMem (by simp [hx]),
      zykovCollapse_of_notMem (by simp [hy]),
      G.adj_replaceVertex_iff_of_ne u hx hy]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- Adjacency in `G.zykovSymmetrize W u` outside `W` agrees with adjacency in `G`. -/
theorem zykovSymmetrize_adj_of_notMem {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {W : Finset V} {u x y : V} (hx : x ∉ W) (hy : y ∉ W) :
    (G.zykovSymmetrize W u).Adj x y ↔ G.Adj x y := by
  rw [zykovSymmetrize_adj, zykovCollapse_of_notMem hx, zykovCollapse_of_notMem hy]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- No two vertices of `insert u W` are adjacent in `G.zykovSymmetrize W u`. -/
theorem not_adj_of_mem_zykovSymmetrize {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {W : Finset V} {u x y : V} (hx : x ∈ insert u W) (hy : y ∈ insert u W) :
    ¬ (G.zykovSymmetrize W u).Adj x y := by
  have hcx : zykovCollapse W u x = u := by
    rcases Finset.mem_insert.mp hx with rfl | hxW
    · exact zykovCollapse_eq_self W x
    · exact zykovCollapse_of_mem hxW
  have hcy : zykovCollapse W u y = u := by
    rcases Finset.mem_insert.mp hy with rfl | hyW
    · exact zykovCollapse_eq_self W y
    · exact zykovCollapse_of_mem hyW
  rw [zykovSymmetrize_adj, hcx, hcy]
  exact fun h ↦ G.irrefl h.2

/-- Every vertex in `insert u W` has open neighborhood `G.neighborSet u \ (W : Set V)` in
`G.zykovSymmetrize W u`. -/
theorem neighborSet_zykovSymmetrize_of_mem {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {W : Finset V} {u x : V} (hx : x ∈ insert u W) :
    (G.zykovSymmetrize W u).neighborSet x = G.neighborSet u \ (W : Set V) := by
  have hcx : zykovCollapse W u x = u := by
    rcases Finset.mem_insert.mp hx with rfl | hxW
    · exact zykovCollapse_eq_self W x
    · exact zykovCollapse_of_mem hxW
  ext y
  rw [mem_neighborSet, zykovSymmetrize_adj, hcx, Set.mem_sdiff, mem_neighborSet, Finset.mem_coe]
  by_cases hy : y ∈ W
  · rw [zykovCollapse_of_mem hy]
    simp [hy]
  · rw [zykovCollapse_of_notMem hy]
    refine ⟨fun h ↦ ⟨h.2, hy⟩, fun h ↦ ⟨?_, h.1⟩⟩
    rintro rfl
    rcases Finset.mem_insert.mp hx with rfl | hxW
    · exact G.irrefl h.1
    · exact hy hxW

/-- Any clique `K` of `G.zykovSymmetrize W u` maps injectively under `zykovCollapse W u` to a
clique of `G` of the same cardinality. -/
private lemma isNClique_image_zykovCollapse {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {W : Finset V} {u : V} {k : ℕ} {K : Finset V}
    (hK : (G.zykovSymmetrize W u).IsNClique k K) :
    G.IsNClique k (K.image (zykovCollapse W u)) := by
  have hinj : Set.InjOn (zykovCollapse W u) (K : Set V) := by
    intro x hx y hy hEq
    by_contra hne
    have hadj := hK.isClique hx hy hne
    rw [zykovSymmetrize_adj, hEq] at hadj
    exact G.irrefl hadj.2
  refine ⟨?_, (Finset.card_image_of_injOn hinj).trans hK.card_eq⟩
  intro a ha b hb hab
  rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h ↦ hab (by rw [h])
  exact ((zykovSymmetrize_adj G W u x y).mp (hK.isClique hx hy hxy)).2

/-- Zykov symmetrization preserves `CliqueFree m` for every `m : ℕ` (unconditionally for any
finset `W` and vertex `u`). -/
theorem CliqueFree.zykovSymmetrize {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} (hfree : G.CliqueFree m) (W : Finset V) (u : V) :
    (G.zykovSymmetrize W u).CliqueFree m :=
  fun _ hK ↦ hfree _ (isNClique_image_zykovCollapse hK)

/-- Any clique of `G.zykovSymmetrize W u` containing `u` has cardinality bounded by `G`'s
maximum clique size (in particular, if every clique of `G` has size `≤ r`, then every clique
of `G.zykovSymmetrize W u` has size `≤ r`). More directly, every clique `S` of
`G.zykovSymmetrize W u` with `u ∈ S` has an image in `G` of the same size; hence if every
clique of `G` containing `u` has size `≤ r`, then `#S ≤ r`. -/
theorem card_le_of_isClique_zykovSymmetrize {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {W : Finset V} {u : V} {r : ℕ}
    (hbound : ∀ T : Finset V, G.IsClique (T : Set V) → u ∈ T → #T ≤ r)
    {S : Finset V} (hS : (G.zykovSymmetrize W u).IsClique (S : Set V)) (huS : u ∈ S) :
    #S ≤ r := by
  have hcl : G.IsNClique #S (S.image (zykovCollapse W u)) :=
    isNClique_image_zykovCollapse ⟨hS, rfl⟩
  have hu_img : u ∈ S.image (zykovCollapse W u) :=
    Finset.mem_image.mpr ⟨u, huS, zykovCollapse_eq_self W u⟩
  rw [← hcl.card_eq]
  exact hbound _ hcl.isClique hu_img

/-- In `G.zykovSymmetrize W u`, the union `insert u W` is an independent twin set with
representative `u`. -/
theorem isIndepTwinSet_union_zykovSymmetrize {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (W : Finset V) (u : V) :
    (G.zykovSymmetrize W u).IsIndepTwinSet (insert u W) u := by
  refine ⟨Finset.mem_insert_self u W, fun x hx ↦ ?_⟩
  rw [neighborSet_zykovSymmetrize_of_mem G hx,
    neighborSet_zykovSymmetrize_of_mem G (Finset.mem_insert_self u W)]

/-- Every independent twin set `T` of `G` disjoint from `W` remains an independent twin set of
`G.zykovSymmetrize W u` with the same representative `t`. -/
theorem isIndepTwinSet_zykovSymmetrize_of_disjoint {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {W T : Finset V} {u t : V}
    (hT : G.IsIndepTwinSet T t) (hdisj : Disjoint T W) :
    (G.zykovSymmetrize W u).IsIndepTwinSet T t := by
  refine ⟨hT.mem, fun x hx ↦ ?_⟩
  have hxW : x ∉ W := Finset.disjoint_left.mp hdisj hx
  have htW : t ∉ W := Finset.disjoint_left.mp hdisj hT.mem
  ext z
  simp only [mem_neighborSet, zykovSymmetrize_adj, zykovCollapse_of_notMem hxW,
    zykovCollapse_of_notMem htW]
  by_cases hz : z ∈ W
  · rw [zykovCollapse_of_mem hz]
    have hxz : x ≠ z := fun h ↦ hxW (h ▸ hz)
    have htz : t ≠ z := fun h ↦ htW (h ▸ hz)
    simp only [hxz, htz, ne_eq, not_false_eq_true, true_and]
    exact hT.adj_iff hx u
  · rw [zykovCollapse_of_notMem hz]
    exact ⟨fun h ↦ ⟨((hT.adj_iff hx z).mp h.2).ne, (hT.adj_iff hx z).mp h.2⟩,
      fun h ↦ ⟨((hT.adj_iff hx z).mpr h.2).ne, (hT.adj_iff hx z).mpr h.2⟩⟩

end ZykovSymmetrization

/-! ### Exact linear clique-count shift and clique-linear objectives -/

section LinearShift

/-- Partitioning `G.cliqueFinset k` relative to an independent set `W`: the total number of
`k`-cliques equals the number of `k`-cliques disjoint from `W` plus the sum of
`G.vertexCliqueCount k w` over `w ∈ W`. -/
theorem card_cliqueFinset_eq_card_disjoint_add_sum_vertexCliqueCount {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {W : Finset V}
    (hW : G.IsIndepSet (W : Set V)) (k : ℕ) :
    #(G.cliqueFinset k) =
      #((G.cliqueFinset k).filter (Disjoint · W)) + ∑ w ∈ W, G.vertexCliqueCount k w := by
  have hpart : G.cliqueFinset k =
      (G.cliqueFinset k).filter (Disjoint · W) ∪
        W.biUnion (fun w ↦ (G.cliqueFinset k).filter (w ∈ ·)) := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · intro hs
      by_cases hdisj : Disjoint s W
      · exact Or.inl ⟨hs, hdisj⟩
      · rw [Finset.not_disjoint_iff] at hdisj
        rcases hdisj with ⟨w, hws, hwW⟩
        exact Or.inr ⟨w, hwW, hs, hws⟩
    · rintro (⟨hs, _⟩ | ⟨_, _, hs, _⟩) <;> exact hs
  have hdisj_union : Disjoint ((G.cliqueFinset k).filter (Disjoint · W))
      (W.biUnion (fun w ↦ (G.cliqueFinset k).filter (w ∈ ·))) := by
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    have hsd := (Finset.mem_filter.mp hs₁).2
    rcases Finset.mem_biUnion.mp hs₂ with ⟨w, hwW, hsw⟩
    exact Finset.disjoint_left.mp hsd (Finset.mem_filter.mp hsw).2 hwW
  have hpair : Set.PairwiseDisjoint (W : Set V)
      (fun w ↦ (G.cliqueFinset k).filter (w ∈ ·)) := by
    intro w₁ hw₁ w₂ hw₂ hne
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    rw [Finset.mem_filter, mem_cliqueFinset_iff] at hs₁ hs₂
    exact hW hw₁ hw₂ hne (hs₁.1.isClique hs₁.2 hs₂.2 hne)
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hdisj_union, Finset.card_biUnion hpair]
  exact congrArg _ (Finset.sum_congr rfl fun w _ ↦ (G.vertexCliqueCount_def k w).symm)

/-- **Exact linear clique-count shift under Zykov symmetrization**: if `W` is an independent twin
set of `G` with representative `v` and `¬ G.Adj u v`, then in any commutative ring `R` and for
every `k : ℕ`,
`(#((G.zykovSymmetrize W u).cliqueFinset k) : R) - #(G.cliqueFinset k) =
  (#W : R) * ((G.vertexCliqueCount k u : R) - G.vertexCliqueCount k v)`. -/
theorem card_cliqueFinset_zykovSymmetrize_sub_eq {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V} {v u : V}
    (hW : G.IsIndepTwinSet W v) (hnadj : ¬ G.Adj u v) (k : ℕ) :
    (#((G.zykovSymmetrize W u).cliqueFinset k) : R) - (#(G.cliqueFinset k) : R) =
      (#W : R) * ((G.vertexCliqueCount k u : R) - (G.vertexCliqueCount k v : R)) := by
  let G' := G.zykovSymmetrize W u
  have hW_indep' : G'.IsIndepSet (W : Set V) :=
    (isIndepTwinSet_union_zykovSymmetrize G W u).isIndepSet.mono
      (Finset.coe_subset.mpr (Finset.subset_insert u W))
  have hdisj_eq :
      (G'.cliqueFinset k).filter (Disjoint · W) = (G.cliqueFinset k).filter (Disjoint · W) := by
    ext s
    simp only [Finset.mem_filter, mem_cliqueFinset_iff, isNClique_iff]
    refine ⟨fun ⟨⟨hcl, hcard⟩, hdisj⟩ ↦
        ⟨⟨fun x hx y hy hxy ↦ ?_, hcard⟩, hdisj⟩,
      fun ⟨⟨hcl, hcard⟩, hdisj⟩ ↦
        ⟨⟨fun x hx y hy hxy ↦ ?_, hcard⟩, hdisj⟩⟩
    · exact (zykovSymmetrize_adj_of_notMem G (Finset.disjoint_left.mp hdisj hx)
        (Finset.disjoint_left.mp hdisj hy)).mp (hcl hx hy hxy)
    · exact (zykovSymmetrize_adj_of_notMem G (Finset.disjoint_left.mp hdisj hx)
        (Finset.disjoint_left.mp hdisj hy)).mpr (hcl hx hy hxy)
  have hN_u_disj : ∀ z ∈ G.neighborSet u, z ∉ W := fun z hz hzW ↦
    hnadj (((hW.adj_iff hzW u).mp (G.adj_symm hz)).symm)
  have hN_eq : ∀ w ∈ W, G'.neighborSet w = G.neighborSet u := fun w hw ↦ by
    rw [neighborSet_zykovSymmetrize_of_mem G (Finset.mem_insert_of_mem hw)]
    exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun z hz hzW ↦ hN_u_disj z hz hzW)
  have hvcc' : ∀ w ∈ W, G'.vertexCliqueCount k w = G.vertexCliqueCount k u := fun w hw ↦ by
    cases k with
    | zero => simp
    | succ m =>
      rw [vertexCliqueCount_succ_eq_card_cliqueFinset_induce,
        vertexCliqueCount_succ_eq_card_cliqueFinset_induce]
      refine card_cliqueFinset_induce_eq_of_eq (G := G') (H := G) (hN_eq w hw)
        (fun x hx y hy ↦ ?_) m
      rw [hN_eq w hw] at hx hy
      exact zykovSymmetrize_adj_of_notMem G (hN_u_disj x hx) (hN_u_disj y hy)
  have hsumG : ∑ w ∈ W, G.vertexCliqueCount k w = #W * G.vertexCliqueCount k v := by
    rw [Finset.sum_congr rfl fun w hw ↦ hW.vertexCliqueCount_eq hw k, Finset.sum_const,
      smul_eq_mul]
  have hsumG' : ∑ w ∈ W, G'.vertexCliqueCount k w = #W * G.vertexCliqueCount k u := by
    rw [Finset.sum_congr rfl hvcc', Finset.sum_const, smul_eq_mul]
  have hcardG := card_cliqueFinset_eq_card_disjoint_add_sum_vertexCliqueCount G hW.isIndepSet k
  have hcardG' := card_cliqueFinset_eq_card_disjoint_add_sum_vertexCliqueCount G' hW_indep' k
  rw [hdisj_eq, hsumG'] at hcardG'
  rw [hsumG] at hcardG
  have hG_R : (#(G.cliqueFinset k) : R) =
      (#((G.cliqueFinset k).filter (Disjoint · W)) : R) +
        (#W : R) * (G.vertexCliqueCount k v : R) := by
    simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hcardG
  have hG'_R : (#(G'.cliqueFinset k) : R) =
      (#((G.cliqueFinset k).filter (Disjoint · W)) : R) +
        (#W : R) * (G.vertexCliqueCount k u : R) := by
    simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hcardG'
  rw [hG'_R, hG_R]
  ring

/-- A real clique-linear graph objective
`c + ∑ k ∈ Finset.range d, w k * #(G.cliqueFinset k)`. -/
def cliqueLinearObjective {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (w : ℕ → ℝ) (c : ℝ) : ℝ :=
  c + ∑ k ∈ Finset.range d, w k * (#(G.cliqueFinset k) : ℝ)

/-- Unfolding lemma for `SimpleGraph.cliqueLinearObjective`. -/
theorem cliqueLinearObjective_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (w : ℕ → ℝ) (c : ℝ) :
    G.cliqueLinearObjective d w c =
      c + ∑ k ∈ Finset.range d, w k * (#(G.cliqueFinset k) : ℝ) :=
  rfl

/-- At `d = 0`, `SimpleGraph.cliqueLinearObjective` reduces to the constant term `c`. -/
@[simp, grind =]
theorem cliqueLinearObjective_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : ℕ → ℝ) (c : ℝ) :
    G.cliqueLinearObjective 0 w c = c := by
  simp [cliqueLinearObjective_def]

/-- Graph isomorphisms preserve `SimpleGraph.cliqueLinearObjective`. -/
theorem cliqueLinearObjective_congr {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (d : ℕ) (w : ℕ → ℝ) (c : ℝ) :
    G.cliqueLinearObjective d w c = H.cliqueLinearObjective d w c := by
  classical
  have hmap : G.map e.toEquiv.toEmbedding = H := by
    ext a b
    simp only [map_adj, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨a', b', hab, ha, hb⟩ ↦ ha ▸ hb ▸ e.map_adj_iff.mpr hab,
      fun hab ↦ ⟨e.symm a, e.symm b, e.symm.map_adj_iff.mpr hab, e.apply_symm_apply a,
        e.apply_symm_apply b⟩⟩
  rw [cliqueLinearObjective_def, cliqueLinearObjective_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcl : H.cliqueFinset k = (G.map e.toEquiv).cliqueFinset k := by
    ext s
    rw [mem_cliqueFinset_iff, mem_cliqueFinset_iff]
    change H.IsNClique k s ↔ (G.map e.toEquiv.toEmbedding).IsNClique k s
    rw [hmap]
  rw [hcl, cliqueFinset_map_of_equiv G e.toEquiv k, Finset.card_map]

/-- The local vertex score `∑ k ∈ Finset.range d, w k * G.vertexCliqueCount k v` associated with
`SimpleGraph.cliqueLinearObjective`. -/
def vertexCliqueLinearWeight {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (w : ℕ → ℝ) (v : V) : ℝ :=
  ∑ k ∈ Finset.range d, w k * (G.vertexCliqueCount k v : ℝ)

/-- Unfolding lemma for `SimpleGraph.vertexCliqueLinearWeight`. -/
theorem vertexCliqueLinearWeight_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (w : ℕ → ℝ) (v : V) :
    G.vertexCliqueLinearWeight d w v =
      ∑ k ∈ Finset.range d, w k * (G.vertexCliqueCount k v : ℝ) :=
  rfl

/-- At `d = 0`, `SimpleGraph.vertexCliqueLinearWeight` vanishes. -/
@[simp, grind =]
theorem vertexCliqueLinearWeight_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : ℕ → ℝ) (v : V) :
    G.vertexCliqueLinearWeight 0 w v = 0 := by
  simp [vertexCliqueLinearWeight_def]

/-- Graph isomorphisms preserve `SimpleGraph.vertexCliqueLinearWeight`. -/
theorem vertexCliqueLinearWeight_congr {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (d : ℕ) (w : ℕ → ℝ) (v : V) :
    H.vertexCliqueLinearWeight d w (e v) = G.vertexCliqueLinearWeight d w v := by
  rw [vertexCliqueLinearWeight_def, vertexCliqueLinearWeight_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vertexCliqueCount_congr e k v]

/-- Exact linear shift of `SimpleGraph.cliqueLinearObjective` under Zykov symmetrization of a
non-adjacent independent twin set `W` onto `u`. -/
theorem cliqueLinearObjective_zykovSymmetrize_sub_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V} {v u : V}
    (hW : G.IsIndepTwinSet W v) (hnadj : ¬ G.Adj u v)
    (d : ℕ) (w : ℕ → ℝ) (c : ℝ) :
    (G.zykovSymmetrize W u).cliqueLinearObjective d w c - G.cliqueLinearObjective d w c =
      (#W : ℝ) * (G.vertexCliqueLinearWeight d w u - G.vertexCliqueLinearWeight d w v) := by
  rw [cliqueLinearObjective_def, cliqueLinearObjective_def, vertexCliqueLinearWeight_def,
    vertexCliqueLinearWeight_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sub, card_cliqueFinset_zykovSymmetrize_sub_eq (R := ℝ) hW hnadj k]
  ring

/-- If `G.vertexCliqueLinearWeight d w v ≤ G.vertexCliqueLinearWeight d w u`, then Zykov
symmetrization of `W` onto `u` does not decrease `G.cliqueLinearObjective d w c`. -/
theorem le_zykovSymmetrize_cliqueLinearObjective_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V} {v u : V}
    (hW : G.IsIndepTwinSet W v) (hnadj : ¬ G.Adj u v)
    {d : ℕ} {w : ℕ → ℝ} {c : ℝ}
    (hle : G.vertexCliqueLinearWeight d w v ≤ G.vertexCliqueLinearWeight d w u) :
    G.cliqueLinearObjective d w c ≤ (G.zykovSymmetrize W u).cliqueLinearObjective d w c := by
  have hshift := cliqueLinearObjective_zykovSymmetrize_sub_eq hW hnadj d w c
  have hnonneg : 0 ≤ (#W : ℝ) *
      (G.vertexCliqueLinearWeight d w u - G.vertexCliqueLinearWeight d w v) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hle)
  linarith

/-- One-step monotone Zykov symmetrization of two disjoint non-adjacent independent twin sets
`(A, a)` and `(B, b)` with respect to the clique-linear objective `(d, w)`: clones `b` onto `A`
if `vertexCliqueLinearWeight G d w a ≤ vertexCliqueLinearWeight G d w b`, and clones `a` onto `B`
otherwise. -/
noncomputable def symmetrizeTwinPair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (w : ℕ → ℝ)
    (A B : Finset V) (a b : V) : SimpleGraph V :=
  if G.vertexCliqueLinearWeight d w a ≤ G.vertexCliqueLinearWeight d w b then
    G.zykovSymmetrize A b
  else
    G.zykovSymmetrize B a

/-- Unfolding lemma for `SimpleGraph.symmetrizeTwinPair`. -/
theorem symmetrizeTwinPair_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (w : ℕ → ℝ)
    (A B : Finset V) (a b : V) :
    G.symmetrizeTwinPair d w A B a b =
      if G.vertexCliqueLinearWeight d w a ≤ G.vertexCliqueLinearWeight d w b then
        G.zykovSymmetrize A b
      else
        G.zykovSymmetrize B a :=
  rfl

/-- Evaluation of `SimpleGraph.symmetrizeTwinPair` when `a` has weight at most `b`. -/
@[simp, grind =]
theorem symmetrizeTwinPair_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {w : ℕ → ℝ}
    (A B : Finset V) {a b : V}
    (hle : G.vertexCliqueLinearWeight d w a ≤ G.vertexCliqueLinearWeight d w b) :
    G.symmetrizeTwinPair d w A B a b = G.zykovSymmetrize A b := by
  rw [symmetrizeTwinPair_def, ite_eq_left hle]

/-- Evaluation of `SimpleGraph.symmetrizeTwinPair` when `b` has strictly smaller weight than
`a`. -/
@[simp, grind =]
theorem symmetrizeTwinPair_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {w : ℕ → ℝ}
    (A B : Finset V) {a b : V}
    (hlt : G.vertexCliqueLinearWeight d w b < G.vertexCliqueLinearWeight d w a) :
    G.symmetrizeTwinPair d w A B a b = G.zykovSymmetrize B a := by
  rw [symmetrizeTwinPair_def, ite_eq_right (not_le.mpr hlt)]

/-- Decidability of adjacency in `G.symmetrizeTwinPair d w A B a b`. -/
noncomputable instance instDecidableRelSymmetrizeTwinPairAdj {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (w : ℕ → ℝ)
    (A B : Finset V) (a b : V) :
    DecidableRel (G.symmetrizeTwinPair d w A B a b).Adj := by
  classical
  exact inferInstance

private lemma cliqueLinearObjective_eq_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [hG : DecidableRel G.Adj] [hH : DecidableRel H.Adj]
    (hGH : G = H) (d : ℕ) (w : ℕ → ℝ) (c : ℝ) :
    G.cliqueLinearObjective d w c = H.cliqueLinearObjective d w c := by
  subst hGH
  have hdec : hG = hH := Subsingleton.elim hG hH
  subst hdec
  rfl

/-- `SimpleGraph.symmetrizeTwinPair` never decreases the clique-linear objective
`G.cliqueLinearObjective d w c` when `A` and `B` are non-adjacent independent twin sets. -/
theorem cliqueLinearObjective_le_symmetrizeTwinPair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {w : ℕ → ℝ} {c : ℝ}
    {A B : Finset V} {a b : V}
    (hA : G.IsIndepTwinSet A a) (hB : G.IsIndepTwinSet B b) (hnadj : ¬ G.Adj a b) :
    G.cliqueLinearObjective d w c ≤
      (G.symmetrizeTwinPair d w A B a b).cliqueLinearObjective d w c := by
  by_cases hle : G.vertexCliqueLinearWeight d w a ≤ G.vertexCliqueLinearWeight d w b
  · have hEq : G.symmetrizeTwinPair d w A B a b = G.zykovSymmetrize A b := by
      rw [symmetrizeTwinPair_def, ite_eq_left hle]
    rw [cliqueLinearObjective_eq_of_eq hEq]
    exact le_zykovSymmetrize_cliqueLinearObjective_of_le hA (fun h ↦ hnadj h.symm) hle
  · have hEq : G.symmetrizeTwinPair d w A B a b = G.zykovSymmetrize B a := by
      rw [symmetrizeTwinPair_def, ite_eq_right hle]
    rw [cliqueLinearObjective_eq_of_eq hEq]
    exact le_zykovSymmetrize_cliqueLinearObjective_of_le hB hnadj (le_of_not_ge hle)

/-- `SimpleGraph.symmetrizeTwinPair` preserves `CliqueFree m` for every `m : ℕ`. -/
theorem CliqueFree.symmetrizeTwinPair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hfree : G.CliqueFree m)
    (d : ℕ) (w : ℕ → ℝ) (A B : Finset V) (a b : V) :
    (G.symmetrizeTwinPair d w A B a b).CliqueFree m := by
  rw [symmetrizeTwinPair_def]
  split_ifs
  · exact hfree.zykovSymmetrize A b
  · exact hfree.zykovSymmetrize B a

/-- If every clique of `G` containing `a` has size `≤ r` and every clique of `G` containing `b`
has size `≤ r`, then any clique `S` of `G.symmetrizeTwinPair d w A B a b` meeting `{a, b}` has
`#S ≤ r`. -/
theorem card_le_of_isClique_symmetrizeTwinPair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {w : ℕ → ℝ}
    {A B : Finset V} {a b : V} {r : ℕ}
    (hA : G.IsIndepTwinSet A a) (hB : G.IsIndepTwinSet B b)
    (hbound_a : ∀ T : Finset V, G.IsClique (T : Set V) → a ∈ T → #T ≤ r)
    (hbound_b : ∀ T : Finset V, G.IsClique (T : Set V) → b ∈ T → #T ≤ r)
    {S : Finset V} (hS : (G.symmetrizeTwinPair d w A B a b).IsClique (S : Set V))
    (hmeet : a ∈ S ∨ b ∈ S) : #S ≤ r := by
  rw [symmetrizeTwinPair_def] at hS
  split_ifs at hS
  · rcases hmeet with haS | hbS
    · have hcl : G.IsNClique #S (S.image (zykovCollapse A b)) :=
        isNClique_image_zykovCollapse ⟨hS, rfl⟩
      have hb_img : b ∈ S.image (zykovCollapse A b) :=
        Finset.mem_image.mpr ⟨a, haS, zykovCollapse_of_mem hA.mem⟩
      rw [← hcl.card_eq]
      exact hbound_b _ hcl.isClique hb_img
    · exact card_le_of_isClique_zykovSymmetrize hbound_b hS hbS
  · rcases hmeet with haS | hbS
    · exact card_le_of_isClique_zykovSymmetrize hbound_a hS haS
    · have hcl : G.IsNClique #S (S.image (zykovCollapse B a)) :=
        isNClique_image_zykovCollapse ⟨hS, rfl⟩
      have ha_img : a ∈ S.image (zykovCollapse B a) :=
        Finset.mem_image.mpr ⟨b, hbS, zykovCollapse_of_mem hB.mem⟩
      rw [← hcl.card_eq]
      exact hbound_a _ hcl.isClique ha_img

/-- Outside `A ∪ B`, adjacency in `G.symmetrizeTwinPair d w A B a b` agrees with `G`. -/
theorem symmetrizeTwinPair_adj_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (w : ℕ → ℝ)
    {A B : Finset V} {a b x y : V} (hx : x ∉ A ∪ B) (hy : y ∉ A ∪ B) :
    (G.symmetrizeTwinPair d w A B a b).Adj x y ↔ G.Adj x y := by
  rw [Finset.mem_union, not_or] at hx hy
  rw [symmetrizeTwinPair_def]
  split_ifs
  · exact zykovSymmetrize_adj_of_notMem G hx.1 hy.1
  · exact zykovSymmetrize_adj_of_notMem G hx.2 hy.2

/-- After `SimpleGraph.symmetrizeTwinPair`, the union `A ∪ B` is an independent twin set
with representative `a` (and hence any representative in `A ∪ B`). -/
theorem isIndepTwinSet_union_symmetrizeTwinPair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (d : ℕ) (w : ℕ → ℝ)
    {A B : Finset V} {a b : V}
    (hA : G.IsIndepTwinSet A a) (hB : G.IsIndepTwinSet B b) (hdisj : Disjoint A B) :
    (G.symmetrizeTwinPair d w A B a b).IsIndepTwinSet (A ∪ B) a := by
  rw [symmetrizeTwinPair_def]
  split_ifs
  · have hAb := isIndepTwinSet_union_zykovSymmetrize G A b
    have hB' := isIndepTwinSet_zykovSymmetrize_of_disjoint (u := b) hB hdisj.symm
    have hall : (G.zykovSymmetrize A b).IsIndepTwinSet (A ∪ B) b := by
      refine ⟨Finset.mem_union_right A hB.mem, fun x hx ↦ ?_⟩
      rcases Finset.mem_union.mp hx with hxA | hxB
      · exact hAb.neighborSet_eq (Finset.mem_insert_of_mem hxA)
      · exact hB'.neighborSet_eq hxB
    exact hall.of_mem (Finset.mem_union_left B hA.mem)
  · have hBa := isIndepTwinSet_union_zykovSymmetrize G B a
    have hA' := isIndepTwinSet_zykovSymmetrize_of_disjoint (u := a) hA hdisj
    refine ⟨Finset.mem_union_left B hA.mem, fun x hx ↦ ?_⟩
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact hA'.neighborSet_eq hxA
    · exact hBa.neighborSet_eq (Finset.mem_insert_of_mem hxB)

/-- Every independent twin set `T` of `G` disjoint from `A ∪ B` remains an independent twin set
of `G.symmetrizeTwinPair d w A B a b`. -/
theorem isIndepTwinSet_symmetrizeTwinPair_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (d : ℕ) (w : ℕ → ℝ)
    {A B T : Finset V} {a b t : V}
    (hT : G.IsIndepTwinSet T t) (hdisj : Disjoint T (A ∪ B)) :
    (G.symmetrizeTwinPair d w A B a b).IsIndepTwinSet T t := by
  rw [Finset.disjoint_union_right] at hdisj
  rw [symmetrizeTwinPair_def]
  split_ifs
  · exact isIndepTwinSet_zykovSymmetrize_of_disjoint hT hdisj.1
  · exact isIndepTwinSet_zykovSymmetrize_of_disjoint hT hdisj.2

end LinearShift

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Witness graph on `Fin 4` with edges `{0, 2}`, `{0, 3}`, `{1, 2}`, `{2, 3}`: `K₄`-free,
with disjoint non-adjacent singleton twin sets `{1}` and `{3}` whose vertex `2`-clique counts
differ (`1` vs `2`), so symmetrizing `{1}` onto `3` strictly improves edge count while preserving
`CliqueFree 4`. -/
private def zykovWitnessGraph : SimpleGraph (Fin 4) where
  Adj x y :=
    (x = 0 ∧ (y = 2 ∨ y = 3)) ∨
    (y = 0 ∧ (x = 2 ∨ x = 3)) ∨
    (x = 1 ∧ y = 2) ∨ (y = 1 ∧ x = 2) ∨
    (x = 2 ∧ y = 3) ∨ (y = 2 ∧ x = 3)
  symm.symm _ _ h := by
    rcases h with h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  loopless.irrefl x h := by
    have hno : ∀ v : Fin 4, ¬ ((v = 0 ∧ (v = 2 ∨ v = 3)) ∨
        (v = 0 ∧ (v = 2 ∨ v = 3)) ∨
        (v = 1 ∧ v = 2) ∨ (v = 1 ∧ v = 2) ∨
        (v = 2 ∧ v = 3) ∨ (v = 2 ∧ v = 3)) := by decide
    exact hno x h

private instance : DecidableRel zykovWitnessGraph.Adj := fun x y ↦ by
  dsimp only [zykovWitnessGraph]
  infer_instance

/-- Positive non-vacuity witness on the `[Nontrivial]` carrier `Fin 4`: there exists a `K₄`-free
graph `G` with disjoint non-adjacent independent twin sets `{1}` and `{3}` such that Zykov
symmetrization preserves `K₄`-freeness, merges `{1, 3}` into a `2`-element independent twin set,
and strictly improves the edge-counting clique-linear objective (`w 2 = 1`, else `0`). -/
theorem zykovSymmetrize_fin_four_positive_witness :
    Nontrivial (Fin 4) ∧
      ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj),
        G.CliqueFree 4 ∧
        G.IsIndepTwinSet {1} 1 ∧
        G.IsIndepTwinSet {3} 3 ∧
        Disjoint ({1} : Finset (Fin 4)) {3} ∧
        ¬ G.Adj 1 3 ∧
        (G.zykovSymmetrize {1} 3).CliqueFree 4 ∧
        (G.zykovSymmetrize {1} 3).IsIndepTwinSet ({1, 3} : Finset (Fin 4)) 3 ∧
        G.cliqueLinearObjective 4 (fun k ↦ if k = 2 then (1 : ℝ) else 0) 0 <
          (G.zykovSymmetrize {1} 3).cliqueLinearObjective 4
            (fun k ↦ if k = 2 then (1 : ℝ) else 0) 0 := by
  let G := zykovWitnessGraph
  have hfree : G.CliqueFree 4 := by
    intro s hs
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs.card_eq)
    have h13 : G.Adj 1 3 := hs.isClique (by simp [huniv]) (by simp [huniv]) (by decide)
    exact absurd h13 (by decide)
  have hdisj : Disjoint ({1} : Finset (Fin 4)) {3} := by decide
  have hnadj : ¬ G.Adj 1 3 := by decide
  have htwin13 : (G.zykovSymmetrize {1} 3).IsIndepTwinSet ({1, 3} : Finset (Fin 4)) 3 := by
    have h := isIndepTwinSet_union_zykovSymmetrize G {1} 3
    have hset : insert (3 : Fin 4) ({1} : Finset (Fin 4)) = {1, 3} := by decide
    rwa [hset] at h
  have hshift := cliqueLinearObjective_zykovSymmetrize_sub_eq
    (G := G) (isIndepTwinSet_singleton G 1)
    (by decide : ¬ G.Adj 3 1) 4 (fun k ↦ if k = 2 then (1 : ℝ) else 0) 0
  have hv1 : G.vertexCliqueCount 2 1 = 1 := by
    rw [vertexCliqueCount_def]
    decide
  have hv3 : G.vertexCliqueCount 2 3 = 2 := by
    rw [vertexCliqueCount_def]
    decide
  have hlt : G.cliqueLinearObjective 4 (fun k ↦ if k = 2 then (1 : ℝ) else 0) 0 <
      (G.zykovSymmetrize {1} 3).cliqueLinearObjective 4
        (fun k ↦ if k = 2 then (1 : ℝ) else 0) 0 := by
    have hdiff :
        (G.zykovSymmetrize {1} 3).cliqueLinearObjective 4
            (fun k ↦ if k = 2 then (1 : ℝ) else 0) 0 -
          G.cliqueLinearObjective 4 (fun k ↦ if k = 2 then (1 : ℝ) else 0) 0 = 1 := by
      rw [hshift, vertexCliqueLinearWeight_def, vertexCliqueLinearWeight_def]
      simp only [Finset.card_singleton, Nat.cast_one, one_mul, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty]
      norm_num [hv1, hv3]
    linarith
  exact ⟨inferInstance, G, inferInstance, hfree, isIndepTwinSet_singleton G 1,
    isIndepTwinSet_singleton G 3, hdisj, hnadj, hfree.zykovSymmetrize {1} 3, htwin13, hlt⟩

/-- Sharpness witness for the non-adjacency hypothesis `¬ G.Adj u v` in
`SimpleGraph.card_cliqueFinset_zykovSymmetrize_sub_eq`: in `K₄` on `Fin 4`, `W = {0}` is an
independent twin set with `1 ∉ W` and `Adj 1 0`, yet symmetrizing `{0}` onto `1` strictly
destroys the edge `{0, 1}` so the linear shift formula fails (`5 - 6 ≠ 1 * (3 - 3)`). -/
theorem zykovSymmetrize_fin_four_adj_sharpness_witness :
    let G : SimpleGraph (Fin 4) := ⊤
    G.IsIndepTwinSet {0} 0 ∧
      (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) ∧
      G.Adj 1 0 ∧
      (#((G.zykovSymmetrize {0} 1).cliqueFinset 2) : ℤ) - (#(G.cliqueFinset 2) : ℤ) ≠
        (#({0} : Finset (Fin 4)) : ℤ) *
          ((G.vertexCliqueCount 2 1 : ℤ) - (G.vertexCliqueCount 2 0 : ℤ)) := by
  intro G
  refine ⟨isIndepTwinSet_singleton G 0, by decide, by decide, ?_⟩
  have h1 : #((G.zykovSymmetrize {0} 1).cliqueFinset 2) = 5 := by decide
  have h2 : #(G.cliqueFinset 2) = 6 := by decide
  have hv0 : G.vertexCliqueCount 2 0 = 3 := by
    rw [vertexCliqueCount_def]
    decide
  have hv1 : G.vertexCliqueCount 2 1 = 3 := by
    rw [vertexCliqueCount_def]
    decide
  rw [h1, h2, hv0, hv1]
  norm_num

/-- Negative witness for `SimpleGraph.IsIndepTwinSet` on `Fin 4`: in `K₄`, two distinct vertices
`{0, 1}` fail `IsIndepTwinSet` (both because they are adjacent and because their open neighborhoods
differ). Also in the witness graph `zykovWitnessGraph`, the non-adjacent pair `{1, 3}` is an
independent set yet fails `IsIndepTwinSet` because `0` is adjacent to `3` but not to `1`. -/
theorem not_isIndepTwinSet_fin_four_witness :
    (¬ (⊤ : SimpleGraph (Fin 4)).IsIndepTwinSet {0, 1} 0) ∧
      ∃ G : SimpleGraph (Fin 4),
        G.IsIndepSet (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) ∧
        ¬ G.IsIndepTwinSet {1, 3} 1 := by
  refine ⟨fun h ↦ h.not_adj (x := 0) (y := 1) (by decide) (by decide) (by decide),
    zykovWitnessGraph, ?_, ?_⟩
  · rw [Finset.coe_insert, Finset.coe_singleton, isIndepSet_iff]
    intro x hx y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  · intro h
    have h0 : zykovWitnessGraph.Adj 1 0 ↔ zykovWitnessGraph.Adj 3 0 :=
      (h.adj_iff (by decide : (3 : Fin 4) ∈ ({1, 3} : Finset (Fin 4))) 0).symm
    have h30 : zykovWitnessGraph.Adj 3 0 := by decide
    exact absurd (h0.mpr h30) (by decide)

end Witnesses

end SimpleGraph
