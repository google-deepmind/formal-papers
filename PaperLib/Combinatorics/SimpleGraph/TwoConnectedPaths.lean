/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.AlignedPaths

/-!
# Whitney's Theorem and Aligned Internally Disjoint Paths

This module establishes Whitney's characterization of `2`-vertex-connected simple graphs together
with `2`-vertex-connected and cut-vertex-free existence theorems for aligned internally disjoint
paths. All results are universe-polymorphic in the vertex type and require no finiteness or
decidability hypotheses.

## Main declarations

* `SimpleGraph.whitney_isVertexConnected_two_iff`: a simple graph `G` on at least three vertices is
  `2`-vertex-connected if and only if every pair of distinct vertices is joined by two distinct
  internally disjoint paths.
* `SimpleGraph.IsVertexConnected.exists_two_aligned_internallyDisjoint_paths`: for any path `W`
  between distinct vertices `x ≠ y` in a `2`-vertex-connected graph `G`, there exist two distinct
  internally disjoint `x`–`y` paths, each aligned with `W`.
* `SimpleGraph.exists_two_aligned_internallyDisjoint_paths_of_not_isCutVertex`: cut-vertex-free
  form of `IsVertexConnected.exists_two_aligned_internallyDisjoint_paths` on a component with at
  least three vertices.
* `SimpleGraph.IsVertexConnected.exists_two_aligned_internallyDisjoint_paths_mem`:
  prescribed-neighbor refinement guaranteeing one of the two aligned internally disjoint `x`–`y`
  paths passes through a given neighbor `z` of `x`.
* `SimpleGraph.exists_two_aligned_internallyDisjoint_paths_mem_of_not_isCutVertex`:
  cut-vertex-free form of `IsVertexConnected.exists_two_aligned_internallyDisjoint_paths_mem` on
  a component with at least three vertices.

## References

* Alexandr Kostochka, Ruth Luo, Grace McCourt, *On a property of $2$-connected graphs and
  Dirac's Theorem*, arXiv:2212.06897 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped List

namespace SimpleGraph

section Helpers

private lemma ne_of_two_sublist_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) {u v : α}
    (h : [u, v] <+ l) : u ≠ v := fun heq ↦ absurd (hl.sublist (heq ▸ h)) (by simp)

private lemma two_sublist_cons_of_ne {α : Type*} {a u v : α} {t : List α}
    (h : [u, v] <+ a :: t) (hua : u ≠ a) : [u, v] <+ t :=
  (List.sublist_cons_iff.mp h).resolve_right fun ⟨_, heq, _⟩ ↦ hua (List.cons.inj heq).1

private lemma two_sublist_reverse_iff {α : Type*} {l : List α} {u v : α} :
    [u, v] <+ l.reverse ↔ [v, u] <+ l := by
  rw [← List.reverse_sublist, List.reverse_reverse]; rfl

private lemma head_two_sublist_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {v : V} (hv : v ∈ p.support) (hva : v ≠ a) : [a, v] <+ p.support := by
  rw [← Walk.cons_tail_support p] at hv ⊢
  exact List.cons_sublist_cons.mpr
    (List.singleton_sublist.mpr ((List.mem_cons.mp hv).resolve_left hva))

private lemma isVertexConnected_two_induce_reachable {V : Type*} {G : SimpleGraph V}
    (hcut : ∀ v, ¬G.IsCutVertex v) {x y : V} (hxy : x ≠ y) (hry : G.Reachable x y)
    (hcomp : ∃ u : V, u ≠ x ∧ u ≠ y ∧ G.Reachable x u) :
    (G.induce {v : V | G.Reachable x v}).IsVertexConnected 2 := by
  let C : Set V := {v : V | G.Reachable x v}
  refine isVertexConnected_two_iff.mpr ⟨?_, ?_, fun v hv ↦ ?_⟩
  · obtain ⟨u, hux, huy, hru⟩ := hcomp
    have hsub : ({x, y, u} : Set V) ⊆ C := by rintro w (rfl | rfl | rfl); exacts [.rfl, hry, hru]
    have hnotMem : x ∉ ({y, u} : Set V) := by simp [hxy, hux.symm]
    have h3 : (3 : ℕ∞) = 2 + 1 := rfl
    rw [ENat.card_coe_set_eq, h3, ← Set.encard_pair huy.symm, ← Set.encard_insert_of_notMem hnotMem]
    exact Set.encard_le_encard hsub
  · have hreach_x : ∀ a : C, (G.induce C).Reachable ⟨x, .rfl⟩ a := fun ⟨a, ha⟩ ↦
      ha.elim fun p ↦ ⟨p.induce C fun z hz ↦ p.reachable_of_mem_support p.start_mem_support hz⟩
    exact (connected_iff _).mpr ⟨fun a b ↦ (hreach_x a).symm.trans (hreach_x b), ⟨⟨x, .rfl⟩⟩⟩
  · obtain ⟨a, b, hav, hbv, -, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
    obtain ⟨p, hp⟩ :=
      (a.property.symm.trans b.property).exists_walk_notMem_support_of_not_isCutVertex
        (hcut v.val) (fun h ↦ hav (Subtype.ext h)) (fun h ↦ hbv (Subtype.ext h))
    have hmem := hall (p.induce C fun z hz ↦
      a.property.trans (p.reachable_of_mem_support p.start_mem_support hz))
    rw [Walk.support_induce, List.mem_attachWith] at hmem; exact hp hmem

private abbrev induceSubHom {V : Type*} {G : SimpleGraph V} (C : Set V) : G.induce C →g G :=
  ⟨Subtype.val, fun h ↦ h⟩

private lemma map_induce_eq {V : Type*} {G : SimpleGraph V} {C : Set V} {a b : V} (p : G.Walk a b)
    (hp : ∀ z ∈ p.support, z ∈ C) : (p.induce C hp).map (induceSubHom C) = p := by
  induction p with
  | nil => rfl
  | cons hadj p' ih => exact congrArg (Walk.cons hadj) (ih _)

private lemma isPath_induce_of_isPath {V : Type*} {G : SimpleGraph V} {C : Set V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (hpC : ∀ z ∈ p.support, z ∈ C) :
    (p.induce C hpC).IsPath :=
  Walk.IsPath.of_map (f := induceSubHom C) (by rw [map_induce_eq]; exact hp)

private lemma map_induce_two_paths {V : Type*} {G : SimpleGraph V} {C : Set V} {x y : V}
    (hxy : x ≠ y) {W : G.Walk x y} (hWC : ∀ z ∈ W.support, z ∈ C)
    {Q₁ Q₂ : (G.induce C).Walk ⟨x, hWC x W.start_mem_support⟩ ⟨y, hWC y W.end_mem_support⟩}
    (hQne : Q₁ ≠ Q₂) (hQ₁ : Q₁.IsPath) (hQ₂ : Q₂.IsPath) (hQint : Q₁.InternallyDisjoint Q₂)
    (hQal₁ : Q₁.IsAlignedWith (W.induce C hWC)) (hQal₂ : Q₂.IsAlignedWith (W.induce C hWC)) :
    (Q₁.map (induceSubHom C) ≠ Q₂.map (induceSubHom C)) ∧
      (Q₁.map (induceSubHom C)).IsPath ∧ (Q₂.map (induceSubHom C)).IsPath ∧
      (Q₁.map (induceSubHom C)).InternallyDisjoint (Q₂.map (induceSubHom C)) ∧
      (Q₁.map (induceSubHom C)).IsAlignedWith W ∧ (Q₂.map (induceSubHom C)).IsAlignedWith W := by
  have hf : Function.Injective (induceSubHom C (G := G)) := Subtype.val_injective
  have hx'y' : (⟨x, hWC x W.start_mem_support⟩ : C) ≠ ⟨y, hWC y W.end_mem_support⟩ :=
    fun h ↦ hxy (congrArg Subtype.val h)
  have hP₁ : (Q₁.map (induceSubHom C)).IsPath := hQ₁.map hf
  have hP₂ : (Q₂.map (induceSubHom C)).IsPath := hQ₂.map hf
  obtain ⟨hne, hint⟩ := (hP₁.areInternallyDisjoint_iff hP₂ hxy).mp
    (((hQ₁.areInternallyDisjoint_iff hQ₂ hx'y').mpr ⟨hQne, hQint⟩).map (induceSubHom C) hf)
  have hal₁ := hQal₁.map (induceSubHom C) hf; have hal₂ := hQal₂.map (induceSubHom C) hf
  rw [map_induce_eq] at hal₁ hal₂; exact ⟨hne, hP₁, hP₂, hint, hal₁, hal₂⟩

end Helpers

section MainResults

variable {V : Type*} {G : SimpleGraph V}

/-- **Whitney's characterization of `2`-vertex-connected graphs.** A simple graph `G` on at least
three vertices is `2`-vertex-connected if and only if every pair of distinct vertices `u ≠ v` is
joined by two distinct internally disjoint paths. No finiteness assumption on `V` is required. -/
theorem whitney_isVertexConnected_two_iff (hcard : 3 ≤ ENat.card V) :
    G.IsVertexConnected 2 ↔ ∀ u v : V, u ≠ v →
      ∃ P₁ P₂ : G.Walk u v, P₁ ≠ P₂ ∧ P₁.IsPath ∧ P₂.IsPath ∧ P₁.InternallyDisjoint P₂ := by
  classical
  refine ⟨fun hG u v huv ↦ ?_, fun h ↦ isVertexConnected_def.mpr
    ⟨by norm_num at hcard ⊢; exact hcard, fun u v ↦ ?_⟩⟩
  · obtain ⟨w⟩ := (hG.connected (by simp)).preconnected u v
    obtain ⟨P₁, P₂, hP₁, hP₂, hdisj, -, -⟩ :=
      hG.exists_aligned_internallyDisjoint_paths w.bypass_isPath v
    obtain ⟨hne, hint⟩ := (hP₁.areInternallyDisjoint_iff hP₂ huv).mp hdisj
    exact ⟨P₁, P₂, hne, hP₁, hP₂, hint⟩
  · obtain rfl | huv := eq_or_ne u v
    · exact .rfl
    · obtain ⟨P₁, P₂, -, -, -, hdisj⟩ := h u v huv
      let P : Fin 2 → G.Walk u v := fun i ↦ if i = 0 then P₁ else P₂
      exact isVertexReachable_of_pairwise_internallyDisjoint (P := P) fun i j hij ↦ by
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact (hij rfl).elim
        | ⟨0, _⟩, ⟨1, _⟩ => exact hdisj
        | ⟨1, _⟩, ⟨0, _⟩ => exact hdisj.symm

/-- **Dirac's aligned-paths lemma (`2`-vertex-connected form).** For any path `W` between distinct
vertices `x ≠ y` in a `2`-vertex-connected graph `G`, there exist two distinct internally disjoint
`x`–`y` paths `P₁` and `P₂`, each aligned with `W`. -/
theorem IsVertexConnected.exists_two_aligned_internallyDisjoint_paths
    (hG : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y) {W : G.Walk x y} (hW : W.IsPath) :
    ∃ P₁ P₂ : G.Walk x y, P₁ ≠ P₂ ∧ P₁.IsPath ∧ P₂.IsPath ∧
      P₁.InternallyDisjoint P₂ ∧ P₁.IsAlignedWith W ∧ P₂.IsAlignedWith W := by
  obtain ⟨P₁, P₂, hP₁, hP₂, hdisj, hal₁, hal₂⟩ :=
    hG.exists_aligned_internallyDisjoint_paths hW y
  obtain ⟨hne, hint⟩ := (hP₁.areInternallyDisjoint_iff hP₂ hxy).mp hdisj
  exact ⟨P₁, P₂, hne, hP₁, hP₂, hint, hal₁, hal₂⟩

/-- **Dirac's aligned-paths lemma (cut-vertex-free form).** In a graph `G` without cut vertices,
if `W` is a path between distinct vertices `x ≠ y` whose connected component contains at least one
further vertex `u ∉ {x, y}`, then `G` contains two distinct internally disjoint `x`–`y` paths,
each aligned with `W`. -/
theorem exists_two_aligned_internallyDisjoint_paths_of_not_isCutVertex
    (hcut : ∀ v, ¬G.IsCutVertex v) {x y : V} (hxy : x ≠ y) {W : G.Walk x y} (hW : W.IsPath)
    (hcomp : ∃ u : V, u ≠ x ∧ u ≠ y ∧ G.Reachable x u) :
    ∃ P₁ P₂ : G.Walk x y, P₁ ≠ P₂ ∧ P₁.IsPath ∧ P₂.IsPath ∧
      P₁.InternallyDisjoint P₂ ∧ P₁.IsAlignedWith W ∧ P₂.IsAlignedWith W := by
  let C : Set V := {v : V | G.Reachable x v}
  have hWC : ∀ z ∈ W.support, z ∈ C := fun z hz ↦ W.reachable_of_mem_support W.start_mem_support hz
  obtain ⟨Q₁, Q₂, hQne, hQ₁, hQ₂, hQint, hQal₁, hQal₂⟩ :=
    (isVertexConnected_two_induce_reachable hcut hxy W.reachable hcomp)
      |>.exists_two_aligned_internallyDisjoint_paths
        (fun h ↦ hxy (congrArg Subtype.val h)) (isPath_induce_of_isPath hW hWC)
  exact ⟨_, _, map_induce_two_paths hxy hWC hQne hQ₁ hQ₂ hQint hQal₁ hQal₂⟩

/-- **Dirac's prescribed-neighbor corollary (`2`-vertex-connected form).** If `W` is a path between
distinct vertices `x ≠ y` in a `2`-vertex-connected graph `G` and `G.Adj x z`, then `G` contains
two distinct internally disjoint `x`–`y` paths `P₁` and `P₂`, both aligned with `W`, such that
`z ∈ P₁.support` (even without assuming `z ∈ W.support`). -/
theorem IsVertexConnected.exists_two_aligned_internallyDisjoint_paths_mem
    (hG : G.IsVertexConnected 2) {x y z : V} (hxy : x ≠ y) {W : G.Walk x y} (hW : W.IsPath)
    (hxz : G.Adj x z) :
    ∃ P₁ P₂ : G.Walk x y, P₁ ≠ P₂ ∧ P₁.IsPath ∧ P₂.IsPath ∧
      P₁.InternallyDisjoint P₂ ∧ P₁.IsAlignedWith W ∧ P₂.IsAlignedWith W ∧ z ∈ P₁.support := by
  by_cases hzy : z = y
  · subst hzy
    obtain ⟨P₁, P₂, hne, hP₁, hP₂, hint, hal₁, hal₂⟩ :=
      hG.exists_two_aligned_internallyDisjoint_paths hxy hW
    exact ⟨P₁, P₂, hne, hP₁, hP₂, hint, hal₁, hal₂, P₁.end_mem_support⟩
  · obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hdisj, hal₁, hal₂⟩ :=
      hG.exists_aligned_internallyDisjoint_paths hW.reverse z
    have honly : ∀ ⦃t : V⦄, t ∈ Q₁.support → t ∈ Q₂.support → t = y :=
      (Walk.areInternallyDisjoint_of_ne_iff hxz.ne').mp hdisj
    have hxQ₁ : x ∉ Q₁.support := fun hx ↦ hxy (honly hx Q₂.end_mem_support)
    have hzQ₂ : z ∉ Q₂.support := fun hz' ↦ hzy (honly Q₁.end_mem_support hz')
    let P₁ : G.Walk x y := Walk.cons hxz Q₁.reverse
    let P₂ : G.Walk x y := Q₂.reverse
    have hP₁ : P₁.IsPath :=
      (Walk.cons_isPath_iff hxz Q₁.reverse).mpr ⟨hQ₁.reverse, by simpa using hxQ₁⟩
    have hzP₁ : z ∈ P₁.support := by simp [P₁]
    have hne : P₁ ≠ P₂ := fun heq ↦ hzQ₂ (by simpa [P₂] using (heq ▸ hzP₁ : z ∈ P₂.support))
    have hint : P₁.InternallyDisjoint P₂ := Walk.internallyDisjoint_def.mpr fun v hv₁ hv₂ ↦ by
      rcases List.mem_cons.mp hv₁ with rfl | hv₁'
      · exact .inl rfl
      · exact .inr (honly (by simpa using hv₁') (by simpa [P₂] using hv₂))
    have halP₁ : P₁.IsAlignedWith W := by
      refine Walk.isAlignedWith_def.mpr fun u v hu hv hsub ↦ ?_
      have hne_uv : u ≠ v := ne_of_two_sublist_of_nodup hW.support_nodup hsub
      by_cases hux : u = x
      · subst hux; exact head_two_sublist_support P₁ hv hne_uv.symm
      · have hvx : v ≠ x := fun hvx ↦ hW.start_notMem_tail_support
          ((two_sublist_cons_of_ne (Walk.cons_tail_support W ▸ hsub) hux).subset (by simp [hvx]))
        have huQ₁ : u ∈ Q₁.support := by simpa using (List.mem_cons.mp hu).resolve_left hux
        have hvQ₁ : v ∈ Q₁.support := by simpa using (List.mem_cons.mp hv).resolve_left hvx
        have hQ₁_sub : [u, v] <+ Q₁.reverse.support := by
          simpa [Walk.support_reverse, two_sublist_reverse_iff] using
            (Walk.isAlignedWith_def.mp hal₁) hvQ₁ huQ₁
              (by simpa [Walk.support_reverse, two_sublist_reverse_iff] using hsub)
        exact hQ₁_sub.trans (List.sublist_cons_self _ _)
    exact ⟨P₁, P₂, hne, hP₁, hQ₂.reverse, hint, halP₁, Walk.isAlignedWith_reverse_iff.mp hal₂, hzP₁⟩

/-- **Dirac's prescribed-neighbor corollary (cut-vertex-free form).** In a graph `G` without cut
vertices, if `W` is a path between distinct vertices `x ≠ y`, `G.Adj x z`, and the connected
component of `x` contains at least one further vertex `u ∉ {x, y}`, then `G` contains two distinct
internally disjoint `x`–`y` paths `P₁` and `P₂`, both aligned with `W`, with `z ∈ P₁.support`. -/
theorem exists_two_aligned_internallyDisjoint_paths_mem_of_not_isCutVertex
    (hcut : ∀ v, ¬G.IsCutVertex v) {x y z : V} (hxy : x ≠ y) {W : G.Walk x y} (hW : W.IsPath)
    (hxz : G.Adj x z) (hcomp : ∃ u : V, u ≠ x ∧ u ≠ y ∧ G.Reachable x u) :
    ∃ P₁ P₂ : G.Walk x y, P₁ ≠ P₂ ∧ P₁.IsPath ∧ P₂.IsPath ∧
      P₁.InternallyDisjoint P₂ ∧ P₁.IsAlignedWith W ∧ P₂.IsAlignedWith W ∧ z ∈ P₁.support := by
  let C : Set V := {v : V | G.Reachable x v}
  have hWC : ∀ t ∈ W.support, t ∈ C := fun t ht ↦ W.reachable_of_mem_support W.start_mem_support ht
  obtain ⟨Q₁, Q₂, hQne, hQ₁, hQ₂, hQint, hQal₁, hQal₂, hzQ₁⟩ :=
    (isVertexConnected_two_induce_reachable hcut hxy W.reachable hcomp)
      |>.exists_two_aligned_internallyDisjoint_paths_mem (z := ⟨z, hxz.reachable⟩)
        (fun h ↦ hxy (congrArg Subtype.val h)) (isPath_induce_of_isPath hW hWC)
        (induce_adj.mpr hxz)
  obtain ⟨hne, hP₁, hP₂, hint, hal₁, hal₂⟩ :=
    map_induce_two_paths hxy hWC hQne hQ₁ hQ₂ hQint hQal₁ hQal₂
  exact ⟨_, _, hne, hP₁, hP₂, hint, hal₁, hal₂,
    by rw [Walk.support_map]; exact List.mem_map_of_mem hzQ₁⟩

end MainResults

end SimpleGraph
