/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Components
import TauCeti.Combinatorics.SimpleGraph.Bipartite.MooreBound

/-!
# Bipartitions and Paired Disjoint Path Covers

This module defines partitions of simple graphs into two color classes, equitable bipartitions,
paired $k$-to-$k$ disjoint path covers (`SimpleGraph.HasPairedPathCover`), balanced endpoint
conditions on bipartite graphs (`SimpleGraph.IsBalancedEndpoints`), and the associated
coverability predicates:

* `SimpleGraph.IsFullBipartition`: partition of all vertices into two independent color classes.
* `SimpleGraph.IsEquitableBipartition`: a bipartition whose parts have equal cardinality.
* `SimpleGraph.HasPairedPathCover`: a vertex-partitioning family of $k$ paths between prescribed
  endpoint tuples `s t : Fin k → V`.
* `SimpleGraph.IsPairedPathCoverable`: every disjoint pair of $k$-tuples has a $k$-PDPC.
* `SimpleGraph.IsHamiltonianConnected`: `IsPairedPathCoverable G 1`.
* `SimpleGraph.IsBalancedEndpoints`: the parity/size balance law
  $|(S \cup T) \cap V_1| - |(S \cup T) \cap V_2| = 2(|V_1| - |V_2|)$.
* `SimpleGraph.IsBalancedPairedPathCoverableWith`, `SimpleGraph.IsBalancedPairedPathCoverable`,
  `SimpleGraph.IsHamiltonianLaceable`: balanced paired $k$-to-$k$ disjoint path coverability
  (with the standard Simmons bound $\lvert |V_1| - |V_2| \rvert \le k$).
* `SimpleGraph.IsBipartitePairedPathCoverableWith`, `SimpleGraph.IsBipartitePairedPathCoverable`:
  side-prescribed paired $k$-to-$k$ disjoint path coverability from $V_1$ to $V_2$.

## Main declarations

* `SimpleGraph.IsFullBipartition`, `SimpleGraph.IsFullBipartition.support_ncard_inter_sub_eq`,
  `SimpleGraph.IsFullBipartition.eq_or_swap_of_preconnected`: full-vertex bipartitions, path parity
  and balance, and uniqueness on preconnected graphs.
* `SimpleGraph.IsEquitableBipartition`, `SimpleGraph.IsEquitableBipartition.even_natCard`:
  equitable bipartitions and even vertex-count consequences.
* `SimpleGraph.HasPairedPathCover`, `SimpleGraph.HasPairedPathCover.finite`,
  `SimpleGraph.HasPairedPathCover.two_mul_le_natCard`,
  `SimpleGraph.HasPairedPathCover.isBalancedEndpoints`,
  `SimpleGraph.HasPairedPathCover.natAbs_sub_le`: paired disjoint path covers, necessity of
  $2k \le |V|$, and necessity of the balanced endpoint law on bipartite graphs.
* `SimpleGraph.IsPairedPathCoverable`, `SimpleGraph.IsHamiltonianConnected`,
  `SimpleGraph.IsBalancedPairedPathCoverableWith`, `SimpleGraph.IsBalancedPairedPathCoverable`,
  `SimpleGraph.IsHamiltonianLaceable`, `SimpleGraph.IsBipartitePairedPathCoverableWith`,
  `SimpleGraph.IsBipartitePairedPathCoverable`: graph-level coverability properties.

## References

* Anna Coleman, Gabrielle Fischberg, Charles Gong, Joshua Harrington, Tony W. H. Wong, *Paired
  $(n-1)$-to-$(n-1)$ disjoint path covers in bipartite transposition-like graphs*,
  arXiv:2402.11381 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section Bipartition

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {V₁ V₂ : Set V}

/-- A full-vertex bipartition of `G` into disjoint color classes `V₁` and `V₂` whose union is
all of `V` and with every edge connecting `V₁` to `V₂`. -/
def IsFullBipartition (G : SimpleGraph V) (V₁ V₂ : Set V) : Prop :=
  G.IsBipartiteWith V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ

/-- Definitional expansion of `SimpleGraph.IsFullBipartition`. -/
theorem isFullBipartition_def :
    G.IsFullBipartition V₁ V₂ ↔ G.IsBipartiteWith V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ :=
  Iff.rfl

/-- Underlying `SimpleGraph.IsBipartiteWith` witness of a bipartition. -/
theorem IsFullBipartition.isBipartiteWith (h : G.IsFullBipartition V₁ V₂) :
    G.IsBipartiteWith V₁ V₂ :=
  h.1

/-- The two parts of a bipartition are disjoint. -/
theorem IsFullBipartition.disjoint (h : G.IsFullBipartition V₁ V₂) : Disjoint V₁ V₂ :=
  h.1.disjoint

/-- Every edge connects a vertex in `V₁` with a vertex in `V₂`. -/
theorem IsFullBipartition.mem_of_adj (h : G.IsFullBipartition V₁ V₂) ⦃u v : V⦄ (hadj : G.Adj u v) :
    u ∈ V₁ ∧ v ∈ V₂ ∨ u ∈ V₂ ∧ v ∈ V₁ :=
  h.1.mem_of_adj hadj

/-- The two parts of a bipartition cover `Set.univ`. -/
theorem IsFullBipartition.union_eq (h : G.IsFullBipartition V₁ V₂) : V₁ ∪ V₂ = Set.univ :=
  h.2

/-- Every vertex belongs to either `V₁` or `V₂`. -/
theorem IsFullBipartition.mem_or_mem (h : G.IsFullBipartition V₁ V₂) (v : V) : v ∈ V₁ ∨ v ∈ V₂ := by
  have hv : v ∈ V₁ ∪ V₂ := by rw [h.union_eq]; trivial
  exact hv

/-- Complement in a bipartition: `v ∉ V₁ ↔ v ∈ V₂`. -/
theorem IsFullBipartition.notMem_left_iff (h : G.IsFullBipartition V₁ V₂) {v : V} :
    v ∉ V₁ ↔ v ∈ V₂ :=
  ⟨fun hv ↦ (h.mem_or_mem v).resolve_left hv, fun hv ↦ Set.disjoint_right.mp h.disjoint hv⟩

/-- Complement in a bipartition: `v ∉ V₂ ↔ v ∈ V₁`. -/
theorem IsFullBipartition.notMem_right_iff (h : G.IsFullBipartition V₁ V₂) {v : V} :
    v ∉ V₂ ↔ v ∈ V₁ :=
  ⟨fun hv ↦ (h.mem_or_mem v).resolve_right hv, fun hv ↦ Set.disjoint_left.mp h.disjoint hv⟩

/-- A neighbor of a vertex in `V₁` lies in `V₂`. -/
theorem IsFullBipartition.mem_of_mem_adj (h : G.IsFullBipartition V₁ V₂) {u v : V}
    (hu : u ∈ V₁) (hadj : G.Adj u v) : v ∈ V₂ :=
  h.1.mem_of_mem_adj hu hadj

/-- A neighbor of a vertex in `V₂` lies in `V₁`. -/
theorem IsFullBipartition.mem_of_mem_adj' (h : G.IsFullBipartition V₁ V₂) {u v : V}
    (hu : u ∈ V₂) (hadj : G.Adj u v) : v ∈ V₁ :=
  h.1.mem_of_mem_adj' hu hadj.symm

/-- Reversing the order of the two color classes preserves `IsFullBipartition`. -/
theorem IsFullBipartition.symm (h : G.IsFullBipartition V₁ V₂) : G.IsFullBipartition V₂ V₁ :=
  ⟨h.1.symm, Set.union_comm V₁ V₂ ▸ h.2⟩

/-- Symmetry of `SimpleGraph.IsFullBipartition` in its two color classes. -/
theorem isFullBipartition_comm : G.IsFullBipartition V₁ V₂ ↔ G.IsFullBipartition V₂ V₁ :=
  ⟨IsFullBipartition.symm, IsFullBipartition.symm⟩

@[simp]
theorem isFullBipartition_univ_empty_iff : G.IsFullBipartition Set.univ ∅ ↔ G = ⊥ := by
  constructor
  · intro ⟨hb, _⟩
    ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    rcases hb.mem_of_adj hadj with ⟨_, hv⟩ | ⟨hu, _⟩
    · exact hv
    · exact hu
  · rintro rfl
    refine ⟨⟨Set.disjoint_empty _, fun u v h ↦ ?_⟩, Set.union_empty _⟩
    simp at h

@[simp]
theorem isFullBipartition_empty_univ_iff : G.IsFullBipartition ∅ Set.univ ↔ G = ⊥ :=
  isFullBipartition_comm.trans isFullBipartition_univ_empty_iff

/-- A graph admitting a bipartition is bipartite (`Colorable 2`). -/
theorem IsFullBipartition.isBipartite (h : G.IsFullBipartition V₁ V₂) : G.IsBipartite :=
  h.1.isBipartite

/-- Every bipartite graph admits a full-vertex bipartition covering all of `Set.univ`. -/
theorem IsBipartite.exists_isFullBipartition (h : G.IsBipartite) :
    ∃ V₁ V₂ : Set V, G.IsFullBipartition V₁ V₂ := by
  obtain ⟨A, B, hAB⟩ := h.exists_isBipartiteWith
  refine ⟨A ∪ (A ∪ B)ᶜ, B, ⟨?_, ?_⟩, ?_⟩
  · rw [Set.disjoint_left]
    rintro x (hxA | hxC) hxB
    · exact Set.disjoint_left.mp hAB.disjoint hxA hxB
    · exact hxC (Or.inr hxB)
  · intro u v huv
    rcases hAB.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨Or.inl hu, hv⟩
    · exact Or.inr ⟨hu, Or.inl hv⟩
  · ext x
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, Set.mem_univ, iff_true]
    tauto

/-- Restricting a bipartition to an induced subgraph `G.induce S` yields a bipartition of
`G.induce S`. -/
theorem IsFullBipartition.induce (h : G.IsFullBipartition V₁ V₂) (S : Set V) :
    (G.induce S).IsFullBipartition (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) := by
  refine ⟨⟨h.disjoint.preimage Subtype.val, fun u v huv ↦ h.mem_of_adj huv⟩, ?_⟩
  ext ⟨x, _⟩
  simpa only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true] using h.mem_or_mem x

/-- A graph isomorphism transports bipartitions. -/
theorem Iso.isFullBipartition_iff (e : G ≃g H) :
    H.IsFullBipartition (e '' V₁) (e '' V₂) ↔ G.IsFullBipartition V₁ V₂ := by
  constructor
  · intro ⟨⟨hd, hadj⟩, hunion⟩
    refine ⟨⟨?_, fun u v huv ↦ ?_⟩, ?_⟩
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      exact Set.disjoint_left.mp hd ⟨x, hx₁, rfl⟩ ⟨x, hx₂, rfl⟩
    · have hadj' := hadj (e.map_adj_iff.mpr huv)
      simpa only [Set.mem_image, e.injective.eq_iff, exists_eq_right] using hadj'
    · ext x
      have hx : e x ∈ e '' V₁ ∪ e '' V₂ := by rw [hunion]; trivial
      simpa only [Set.mem_union, Set.mem_image, e.injective.eq_iff, exists_eq_right,
        Set.mem_univ, iff_true] using hx
  · intro ⟨⟨hd, hadj⟩, hunion⟩
    refine ⟨⟨Set.disjoint_left.mpr fun y ⟨x₁, hx₁, hy₁⟩ ⟨x₂, hx₂, hy₂⟩ ↦
      Set.disjoint_left.mp hd hx₁ ((e.injective (hy₁.trans hy₂.symm)) ▸ hx₂),
      fun u v huv ↦ ?_⟩, ?_⟩
    · have hadj' : G.Adj (e.symm u) (e.symm v) := e.symm.map_adj_iff.mpr huv
      rcases hadj hadj' with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
      · exact Or.inr ⟨⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
    · ext y
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hy : e.symm y ∈ V₁ ∪ V₂ := by rw [hunion]; trivial
      rcases hy with h₁ | h₂
      · exact Or.inl ⟨e.symm y, h₁, e.apply_symm_apply y⟩
      · exact Or.inr ⟨e.symm y, h₂, e.apply_symm_apply y⟩

/-- On a bipartite graph with bipartition `(V₁, V₂)`, a walk has even length if and only if its
endpoints belong to the same part. -/
theorem IsFullBipartition.even_length_iff (h : G.IsFullBipartition V₁ V₂) {u v : V}
    (p : G.Walk u v) : Even p.length ↔ (u ∈ V₁ ↔ v ∈ V₁) := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [Walk.length_cons, Nat.even_add_one, ih]
    rcases h.mem_of_adj hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hb' : b ∉ V₁ := h.notMem_left_iff.mpr hb
      tauto
    · have ha' : a ∉ V₁ := h.notMem_left_iff.mpr ha
      tauto

/-- On a preconnected graph, any two bipartitions agree up to exchanging the two parts. -/
theorem IsFullBipartition.eq_or_swap_of_preconnected (hc : G.Preconnected)
    {A₁ A₂ B₁ B₂ : Set V} (hA : G.IsFullBipartition A₁ A₂) (hB : G.IsFullBipartition B₁ B₂) :
    (B₁ = A₁ ∧ B₂ = A₂) ∨ (B₁ = A₂ ∧ B₂ = A₁) := by
  classical
  let colA : G.Coloring Bool :=
    Coloring.mk (fun v ↦ decide (v ∈ A₁)) fun {u v} hadj ↦ by
      rcases hA.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp [hu, hA.notMem_left_iff.mpr hv]
      · simp [hv, hA.notMem_left_iff.mpr hu]
  let colB : G.Coloring Bool :=
    Coloring.mk (fun v ↦ decide (v ∈ B₁)) fun {u v} hadj ↦ by
      rcases hB.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp [hu, hB.notMem_left_iff.mpr hv]
      · simp [hv, hB.notMem_left_iff.mpr hu]
  rcases colA.eq_or_eq_recolorOfEquiv_boolNot hc colB with hEq | hSwap
  · refine Or.inl ⟨?_, ?_⟩
    · ext v
      have hv := DFunLike.congr_fun hEq v
      change decide (v ∈ B₁) = decide (v ∈ A₁) at hv
      simpa using hv
    · ext v
      have hv := DFunLike.congr_fun hEq v
      change decide (v ∈ B₁) = decide (v ∈ A₁) at hv
      rw [← hB.notMem_left_iff, ← hA.notMem_left_iff]
      have hiff : (v ∈ B₁) ↔ (v ∈ A₁) := by simpa using hv
      exact not_congr hiff
  · refine Or.inr ⟨?_, ?_⟩
    · ext v
      have hv := DFunLike.congr_fun hSwap v
      change decide (v ∈ B₁) = !decide (v ∈ A₁) at hv
      rw [← hA.notMem_left_iff]
      by_cases h1 : v ∈ B₁ <;> by_cases h2 : v ∈ A₁ <;> simp_all
    · ext v
      have hv := DFunLike.congr_fun hSwap v
      change decide (v ∈ B₁) = !decide (v ∈ A₁) at hv
      rw [← hB.notMem_left_iff]
      by_cases h1 : v ∈ B₁ <;> by_cases h2 : v ∈ A₁ <;> simp_all

/-- Exact vertex balance along any simple path in a bipartite graph: on the vertex set of a path
`p : G.Walk u v`, the difference between vertices in `V₁` and vertices in `V₂` equals
`|{u} ∩ V₁| + |{v} ∩ V₁| - 1`. -/
theorem IsFullBipartition.support_ncard_inter_sub_eq (h : G.IsFullBipartition V₁ V₂) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) :
    (({x | x ∈ p.support} ∩ V₁).ncard : ℤ) - (({x | x ∈ p.support} ∩ V₂).ncard : ℤ) =
      (({u} ∩ V₁).ncard : ℤ) + (({v} ∩ V₁).ncard : ℤ) - 1 := by
  classical
  induction p with
  | @nil a =>
    by_cases ha : a ∈ V₁
    · have ha2 : a ∉ V₂ := Set.disjoint_left.mp h.disjoint ha
      have h1 : {x | x ∈ (Walk.nil : G.Walk a a).support} ∩ V₁ = {a} := by
        ext x; simp [ha]
      have h2 : {x | x ∈ (Walk.nil : G.Walk a a).support} ∩ V₂ = ∅ := by
        ext x; simp [ha2]
      have h3 : {a} ∩ V₁ = {a} := by ext x; simp [ha]
      simp only [Walk.support_nil] at h1 h2
      simp only [Walk.support_nil, h1, h2, h3, Set.ncard_singleton, Set.ncard_empty]
      omega
    · have ha2 : a ∈ V₂ := h.notMem_left_iff.mp ha
      have h1 : {x | x ∈ (Walk.nil : G.Walk a a).support} ∩ V₁ = ∅ := by
        ext x; simp [ha]
      have h2 : {x | x ∈ (Walk.nil : G.Walk a a).support} ∩ V₂ = {a} := by
        ext x; simp [ha2]
      have h3 : {a} ∩ V₁ = ∅ := by ext x; simp [ha]
      simp only [Walk.support_nil] at h1 h2
      simp only [Walk.support_nil, h1, h2, h3, Set.ncard_empty, Set.ncard_singleton]
      omega
  | @cons a b c hadj q ih =>
    have hq : q.IsPath := hp.of_cons
    have haq : a ∉ q.support := ((Walk.cons_isPath_iff hadj q).mp hp).2
    have hfin1 : ({x | x ∈ q.support} ∩ V₁).Finite :=
      q.support.finite_toSet.inter_of_left V₁
    have hfin2 : ({x | x ∈ q.support} ∩ V₂).Finite :=
      q.support.finite_toSet.inter_of_left V₂
    have ihq := ih hq
    by_cases ha : a ∈ V₁
    · have ha2 : a ∉ V₂ := Set.disjoint_left.mp h.disjoint ha
      have hb : b ∈ V₂ := h.mem_of_mem_adj ha hadj
      have hb1 : b ∉ V₁ := Set.disjoint_right.mp h.disjoint hb
      have h1 : {x | x ∈ (Walk.cons hadj q).support} ∩ V₁ =
          insert a ({x | x ∈ q.support} ∩ V₁) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Walk.support_cons, List.mem_cons,
          Set.mem_insert_iff]
        exact ⟨by rintro ⟨rfl | hxq, hx1⟩; exacts [Or.inl rfl, Or.inr ⟨hxq, hx1⟩],
          by rintro (rfl | ⟨hxq, hx1⟩); exacts [⟨Or.inl rfl, ha⟩, ⟨Or.inr hxq, hx1⟩]⟩
      have h2 : {x | x ∈ (Walk.cons hadj q).support} ∩ V₂ = {x | x ∈ q.support} ∩ V₂ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Walk.support_cons, List.mem_cons]
        exact ⟨by rintro ⟨rfl | hxq, hx2⟩; exacts [absurd hx2 ha2, ⟨hxq, hx2⟩],
          fun ⟨hxq, hx2⟩ ↦ ⟨Or.inr hxq, hx2⟩⟩
      have ha_not : a ∉ {x | x ∈ q.support} ∩ V₁ := fun hm ↦ haq hm.1
      have ha1 : {a} ∩ V₁ = {a} := by ext x; simp [ha]
      have hb1_eq : {b} ∩ V₁ = ∅ := by ext x; simp [hb1]
      rw [h1, h2, Set.ncard_insert_of_notMem ha_not hfin1, ha1, Set.ncard_singleton]
      rw [hb1_eq, Set.ncard_empty] at ihq
      omega
    · have ha2 : a ∈ V₂ := h.notMem_left_iff.mp ha
      have hb : b ∈ V₁ := h.mem_of_mem_adj' ha2 hadj
      have h1 : {x | x ∈ (Walk.cons hadj q).support} ∩ V₁ = {x | x ∈ q.support} ∩ V₁ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Walk.support_cons, List.mem_cons]
        exact ⟨by rintro ⟨rfl | hxq, hx1⟩; exacts [absurd hx1 ha, ⟨hxq, hx1⟩],
          fun ⟨hxq, hx1⟩ ↦ ⟨Or.inr hxq, hx1⟩⟩
      have h2 : {x | x ∈ (Walk.cons hadj q).support} ∩ V₂ =
          insert a ({x | x ∈ q.support} ∩ V₂) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Walk.support_cons, List.mem_cons,
          Set.mem_insert_iff]
        exact ⟨by rintro ⟨rfl | hxq, hx2⟩; exacts [Or.inl rfl, Or.inr ⟨hxq, hx2⟩],
          by rintro (rfl | ⟨hxq, hx2⟩); exacts [⟨Or.inl rfl, ha2⟩, ⟨Or.inr hxq, hx2⟩]⟩
      have ha_not : a ∉ {x | x ∈ q.support} ∩ V₂ := fun hm ↦ haq hm.1
      have ha1 : {a} ∩ V₁ = ∅ := by ext x; simp [ha]
      have hb1_eq : {b} ∩ V₁ = {b} := by ext x; simp [hb]
      rw [h1, h2, Set.ncard_insert_of_notMem ha_not hfin2, ha1, Set.ncard_empty]
      rw [hb1_eq, Set.ncard_singleton] at ihq
      omega

end Bipartition

section EquitableBipartition

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {V₁ V₂ : Set V}

/-- An equitable bipartition of a finite simple graph `G` is a bipartition `(V₁, V₂)` whose
two parts have equal cardinality (with `V` finite). -/
def IsEquitableBipartition (G : SimpleGraph V) (V₁ V₂ : Set V) : Prop :=
  Finite V ∧ G.IsFullBipartition V₁ V₂ ∧ V₁.ncard = V₂.ncard

/-- Definitional expansion of `SimpleGraph.IsEquitableBipartition`. -/
theorem isEquitableBipartition_def :
    G.IsEquitableBipartition V₁ V₂ ↔ Finite V ∧ G.IsFullBipartition V₁ V₂ ∧ V₁.ncard = V₂.ncard :=
  Iff.rfl

/-- An equitable bipartition witnesses finiteness of the vertex type `V`. -/
theorem IsEquitableBipartition.finite (h : G.IsEquitableBipartition V₁ V₂) : Finite V :=
  h.1

/-- Underlying bipartition of an equitable bipartition. -/
theorem IsEquitableBipartition.isFullBipartition (h : G.IsEquitableBipartition V₁ V₂) :
    G.IsFullBipartition V₁ V₂ :=
  h.2.1

/-- Equal-cardinality property of an equitable bipartition. -/
theorem IsEquitableBipartition.ncard_eq (h : G.IsEquitableBipartition V₁ V₂) :
    V₁.ncard = V₂.ncard :=
  h.2.2

/-- Symmetry of `SimpleGraph.IsEquitableBipartition` in its two color classes. -/
theorem IsEquitableBipartition.symm (h : G.IsEquitableBipartition V₁ V₂) :
    G.IsEquitableBipartition V₂ V₁ :=
  ⟨h.1, h.2.1.symm, h.2.2.symm⟩

/-- Commutativity of `SimpleGraph.IsEquitableBipartition` in its two color classes. -/
theorem isEquitableBipartition_comm :
    G.IsEquitableBipartition V₁ V₂ ↔ G.IsEquitableBipartition V₂ V₁ :=
  ⟨IsEquitableBipartition.symm, IsEquitableBipartition.symm⟩

/-- On a graph with an equitable bipartition, `Nat.card V = 2 * V₁.ncard`. -/
theorem IsEquitableBipartition.natCard_eq_two_mul
    (h : G.IsEquitableBipartition V₁ V₂) : Nat.card V = 2 * V₁.ncard := by
  have : Finite V := h.finite
  have huniv : (Set.univ : Set V).ncard = Nat.card V := Set.ncard_univ V
  rw [← huniv, ← h.isFullBipartition.union_eq,
    Set.ncard_union_eq h.isFullBipartition.disjoint (Set.toFinite V₁) (Set.toFinite V₂),
    h.ncard_eq, two_mul]

/-- A graph with an equitable bipartition has an even number of vertices. -/
theorem IsEquitableBipartition.even_natCard (h : G.IsEquitableBipartition V₁ V₂) :
    Even (Nat.card V) := by
  rw [h.natCard_eq_two_mul]
  exact even_two_mul V₁.ncard

/-- Graph isomorphisms preserve `SimpleGraph.IsEquitableBipartition`. -/
theorem Iso.isEquitableBipartition_iff (e : G ≃g H) :
    H.IsEquitableBipartition (e '' V₁) (e '' V₂) ↔ G.IsEquitableBipartition V₁ V₂ := by
  simp only [isEquitableBipartition_def, e.isFullBipartition_iff,
    Set.ncard_image_of_injective _ e.injective]
  refine and_congr_left fun _ ↦ ?_
  exact ⟨fun hW ↦ Finite.of_equiv W e.toEquiv.symm, fun hV ↦ Finite.of_equiv V e.toEquiv⟩

@[simp]
theorem isEquitableBipartition_self_iff {A : Set V} :
    G.IsEquitableBipartition A A ↔ IsEmpty V := by
  constructor
  · intro h
    have hdis : A = ∅ := disjoint_self.mp h.isFullBipartition.disjoint
    have hun := h.isFullBipartition.union_eq
    rw [hdis, Set.empty_union] at hun
    exact Set.univ_eq_empty_iff.mp hun.symm
  · intro h
    exact ⟨Finite.of_subsingleton, ⟨⟨Set.disjoint_left.mpr fun x _ ↦ (h.false x).elim,
      fun u ↦ h.elim u⟩, Set.eq_univ_of_forall fun u ↦ h.elim u⟩, rfl⟩

end EquitableBipartition

section PairedPathCover

variable {V : Type*} {G : SimpleGraph V}

/-- A paired $k$-to-$k$ disjoint path cover (`k`-PDPC) of `G` with endpoint tuples
`s, t : Fin k → V`: `s` and `t` are injective with disjoint ranges, and there exist pairwise
vertex-disjoint paths `P i` from `s i` to `t i` whose supports cover every vertex of `G`. -/
def HasPairedPathCover {k : ℕ} (G : SimpleGraph V) (s t : Fin k → V) : Prop :=
  s.Injective ∧ t.Injective ∧ (∀ i j, s i ≠ t j) ∧
    ∃ P : ∀ i : Fin k, G.Walk (s i) (t i),
      (∀ i, (P i).IsPath) ∧ Pairwise (fun i j ↦ (P i).support.Disjoint (P j).support) ∧
        ∀ v : V, ∃ i, v ∈ (P i).support

/-- Definitional expansion of `SimpleGraph.HasPairedPathCover`. -/
theorem hasPairedPathCover_def {k : ℕ} (s t : Fin k → V) :
    G.HasPairedPathCover s t ↔
      s.Injective ∧ t.Injective ∧ (∀ i j, s i ≠ t j) ∧
        ∃ P : ∀ i : Fin k, G.Walk (s i) (t i),
          (∀ i, (P i).IsPath) ∧ Pairwise (fun i j ↦ (P i).support.Disjoint (P j).support) ∧
            ∀ v : V, ∃ i, v ∈ (P i).support :=
  Iff.rfl

/-- A graph admitting a paired disjoint path cover has finitely many vertices. -/
theorem HasPairedPathCover.finite {k : ℕ} {s t : Fin k → V} (h : G.HasPairedPathCover s t) :
    Finite V := by
  rcases h with ⟨_, _, _, P, _, _, hcov⟩
  have huniv : (Set.univ : Set V) = ⋃ i : Fin k, {v | v ∈ (P i).support} := by
    ext v
    simpa using hcov v
  have hfin : (Set.univ : Set V).Finite := by
    rw [huniv]
    exact Set.finite_iUnion fun i ↦ (P i).support.finite_toSet
  exact Set.finite_univ_iff.mp hfin

/-- A paired $k$-to-$k$ disjoint path cover requires at least `2 * k` vertices. -/
theorem HasPairedPathCover.two_mul_le_natCard {k : ℕ} {s t : Fin k → V}
    (h : G.HasPairedPathCover s t) : 2 * k ≤ Nat.card V := by
  have : Finite V := h.finite
  rcases h with ⟨hs, ht, hst, _⟩
  let f : Fin k ⊕ Fin k → V := Sum.elim s t
  have hf : Function.Injective f := by
    rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl (hs hij)
    · exact absurd hij (hst i j)
    · exact absurd hij.symm (hst j i)
    · exact congrArg Sum.inr (ht hij)
  have hle := Nat.card_le_card_of_injective f hf
  simpa [two_mul] using hle

@[simp]
theorem hasPairedPathCover_zero_iff (s t : Fin 0 → V) :
    G.HasPairedPathCover s t ↔ IsEmpty V := by
  constructor
  · rintro ⟨_, _, _, _, _, _, hcov⟩
    refine ⟨fun v ↦ ?_⟩
    obtain ⟨i, _⟩ := hcov v
    exact i.elim0
  · intro h
    exact ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun v ↦ h.elim v⟩

@[simp]
theorem not_hasPairedPathCover_bot_succ {k : ℕ} (s t : Fin (k + 1) → V) :
    ¬ (⊥ : SimpleGraph V).HasPairedPathCover s t := by
  rintro ⟨_, _, hst, P, _, _, _⟩
  have hwalk : ∀ {a b : V}, (⊥ : SimpleGraph V).Walk a b → a = b := fun q ↦ by
    cases q with
    | nil => rfl
    | cons hadj _ => simp at hadj
  exact hst 0 0 (hwalk (P 0))

/-- A graph is paired $k$-to-$k$ disjoint path coverable if it admits a $k$-PDPC for every choice
of disjoint $k$-tuples of endpoints `s` and `t`. -/
def IsPairedPathCoverable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ s t : Fin k → V, s.Injective → t.Injective → (∀ i j, s i ≠ t j) → G.HasPairedPathCover s t

/-- Definitional expansion of `SimpleGraph.IsPairedPathCoverable`. -/
theorem isPairedPathCoverable_def (k : ℕ) :
    G.IsPairedPathCoverable k ↔
      ∀ s t : Fin k → V, s.Injective → t.Injective → (∀ i j, s i ≠ t j) →
        G.HasPairedPathCover s t :=
  Iff.rfl

@[simp]
theorem isPairedPathCoverable_zero_iff : G.IsPairedPathCoverable 0 ↔ IsEmpty V := by
  constructor
  · intro h
    exact (hasPairedPathCover_zero_iff Fin.elim0 Fin.elim0).mp
      (h Fin.elim0 Fin.elim0 (Function.injective_of_subsingleton _)
        (Function.injective_of_subsingleton _) fun i ↦ i.elim0)
  · intro h s t _ _ _
    exact (hasPairedPathCover_zero_iff s t).mpr h

/-- A graph is Hamiltonian-connected if it is paired $1$-to-$1$ disjoint path coverable. -/
def IsHamiltonianConnected (G : SimpleGraph V) : Prop :=
  G.IsPairedPathCoverable 1

/-- Definitional expansion of `SimpleGraph.IsHamiltonianConnected`. -/
theorem isHamiltonianConnected_def :
    G.IsHamiltonianConnected ↔ G.IsPairedPathCoverable 1 :=
  Iff.rfl

/-- `G` is Hamiltonian-connected if and only if every pair of distinct vertices is connected by
a covering simple path. -/
theorem isHamiltonianConnected_iff :
    G.IsHamiltonianConnected ↔
      ∀ u v : V, u ≠ v → ∃ p : G.Walk u v, p.IsPath ∧ ∀ w : V, w ∈ p.support := by
  constructor
  · intro h u v huv
    have hcov := h (fun _ ↦ u) (fun _ ↦ v) (Function.injective_of_subsingleton _)
      (Function.injective_of_subsingleton _) (fun _ _ ↦ huv)
    rcases hcov with ⟨_, _, _, P, hP, _, hsupp⟩
    refine ⟨P 0, hP 0, fun w ↦ ?_⟩
    obtain ⟨i, hi⟩ := hsupp w
    rwa [Subsingleton.elim i 0] at hi
  · intro h s t _ _ hst
    refine ⟨Function.injective_of_subsingleton s, Function.injective_of_subsingleton t, hst, ?_⟩
    obtain ⟨p, hp, hsupp⟩ := h (s 0) (t 0) (hst 0 0)
    refine ⟨fun i ↦ p.copy (congrArg s (Subsingleton.elim 0 i))
      (congrArg t (Subsingleton.elim 0 i)), fun i ↦ ?_, fun i j hij ↦ ?_, fun v ↦ ?_⟩
    · simp [hp]
    · exact (hij (Subsingleton.elim i j)).elim
    · exact ⟨0, by simpa using hsupp v⟩

/-- Bridge between `IsHamiltonianConnected` and Mathlib's `SimpleGraph.Walk.IsHamiltonian`. -/
theorem isHamiltonianConnected_iff_walkIsHamiltonian [DecidableEq V] :
    G.IsHamiltonianConnected ↔ ∀ u v : V, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian := by
  rw [isHamiltonianConnected_iff]
  refine forall₃_congr fun _ _ _ ↦ exists_congr fun p ↦ ?_
  rw [Walk.isHamiltonian_iff_isPath_and_forall_mem_support]

end PairedPathCover

section BipartiteCoverability

variable {V : Type*} {G : SimpleGraph V}

/-- Balanced endpoint condition with respect to a bipartition `(V₁, V₂)` of a finite vertex set:
$|(S \cup T) \cap V_1| - |(S \cup T) \cap V_2| = 2(|V_1| - |V_2|)$, where $S = \mathrm{range}\,s$
and $T = \mathrm{range}\,t$. -/
def IsBalancedEndpoints (V₁ V₂ : Set V) {k : ℕ} (s t : Fin k → V) : Prop :=
  Finite V ∧
    (((Set.range s ∪ Set.range t) ∩ V₁).ncard : ℤ) -
        (((Set.range s ∪ Set.range t) ∩ V₂).ncard : ℤ) =
      2 * ((V₁.ncard : ℤ) - (V₂.ncard : ℤ))

/-- Definitional expansion of `SimpleGraph.IsBalancedEndpoints`. -/
theorem isBalancedEndpoints_def (V₁ V₂ : Set V) {k : ℕ} (s t : Fin k → V) :
    IsBalancedEndpoints V₁ V₂ s t ↔
      Finite V ∧
        (((Set.range s ∪ Set.range t) ∩ V₁).ncard : ℤ) -
            (((Set.range s ∪ Set.range t) ∩ V₂).ncard : ℤ) =
          2 * ((V₁.ncard : ℤ) - (V₂.ncard : ℤ)) :=
  Iff.rfl

/-- Balanced endpoints witness finiteness of the vertex type `V`. -/
theorem IsBalancedEndpoints.finite {V₁ V₂ : Set V} {k : ℕ} {s t : Fin k → V}
    (h : IsBalancedEndpoints V₁ V₂ s t) : Finite V :=
  h.1

/-- Symmetry of `IsBalancedEndpoints` under swapping `V₁` and `V₂`. -/
theorem isBalancedEndpoints_comm (V₁ V₂ : Set V) {k : ℕ} (s t : Fin k → V) :
    IsBalancedEndpoints V₁ V₂ s t ↔ IsBalancedEndpoints V₂ V₁ s t := by
  simp only [isBalancedEndpoints_def]
  refine and_congr_right fun _ ↦ ?_
  omega

/-- On an equitable bipartition, `IsBalancedEndpoints V₁ V₂ s t` holds if and only if
`S ∪ T` meets `V₁` and `V₂` in the same number of vertices. -/
theorem IsEquitableBipartition.isBalancedEndpoints_iff {V₁ V₂ : Set V}
    (h : G.IsEquitableBipartition V₁ V₂) {k : ℕ} (s t : Fin k → V) :
    IsBalancedEndpoints V₁ V₂ s t ↔
      ((Set.range s ∪ Set.range t) ∩ V₁).ncard = ((Set.range s ∪ Set.range t) ∩ V₂).ncard := by
  simp only [isBalancedEndpoints_def, h.ncard_eq, h.finite, true_and]
  omega

private lemma ncard_iUnion_fin_of_disjoint {V : Type*} [Finite V] {k : ℕ} (f : Fin k → Set V)
    (hf : Pairwise (fun i j ↦ Disjoint (f i) (f j))) :
    (⋃ i, f i).ncard = ∑ i : Fin k, (f i).ncard := by
  classical
  have hsub : ∀ s : Finset (Fin k),
      (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih, Set.ncard_union_eq]
      exact Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hf (fun hEq ↦ ha (hEq ▸ hi))
  simpa using hsub Finset.univ

private lemma ncard_range_inter_eq_sum {V : Type*} [Finite V] {k : ℕ} {f : Fin k → V}
    (hf : f.Injective) (A : Set V) :
    (Set.range f ∩ A).ncard = ∑ i : Fin k, ({f i} ∩ A).ncard := by
  classical
  have hEq : Set.range f ∩ A = ⋃ i : Fin k, {f i} ∩ A := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨⟨i, rfl⟩, hx⟩; exact ⟨i, rfl, hx⟩,
      by rintro ⟨i, rfl, hx⟩; exact ⟨⟨i, rfl⟩, hx⟩⟩
  have hd : Pairwise (fun i j : Fin k ↦ Disjoint ({f i} ∩ A) ({f j} ∩ A)) := fun i j hij ↦
    Set.disjoint_left.mpr fun x ⟨hxi, _⟩ ⟨hxj, _⟩ ↦ hij (hf (hxi.symm.trans hxj))
  rw [hEq, ncard_iUnion_fin_of_disjoint _ hd]

/-- Necessity of the balanced endpoint law: any $k$-PDPC in a bipartite graph with bipartition
`(V₁, V₂)` satisfies `IsBalancedEndpoints V₁ V₂ s t`. -/
theorem HasPairedPathCover.isBalancedEndpoints {k : ℕ} {V₁ V₂ : Set V}
    (hBip : G.IsFullBipartition V₁ V₂) {s t : Fin k → V} (hcov : G.HasPairedPathCover s t) :
    IsBalancedEndpoints V₁ V₂ s t := by
  classical
  have hfin : Finite V := hcov.finite
  rcases hcov with ⟨hs, ht, hst, P, hP, hdisj, hsupp⟩
  have hV₁ : V₁ = ⋃ i : Fin k, {x | x ∈ (P i).support} ∩ V₁ := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨i, hi⟩ := hsupp x
      exact Set.mem_iUnion.mpr ⟨i, hi, hx⟩
    · obtain ⟨i, _, hx⟩ := Set.mem_iUnion.mp hx
      exact hx
  have hV₂ : V₂ = ⋃ i : Fin k, {x | x ∈ (P i).support} ∩ V₂ := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨i, hi⟩ := hsupp x
      exact Set.mem_iUnion.mpr ⟨i, hi, hx⟩
    · obtain ⟨i, _, hx⟩ := Set.mem_iUnion.mp hx
      exact hx
  have hd₁ : Pairwise (fun i j ↦
      Disjoint ({x | x ∈ (P i).support} ∩ V₁) ({x | x ∈ (P j).support} ∩ V₁)) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ hdisj hij hxi.1 hxj.1
  have hd₂ : Pairwise (fun i j ↦
      Disjoint ({x | x ∈ (P i).support} ∩ V₂) ({x | x ∈ (P j).support} ∩ V₂)) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ hdisj hij hxi.1 hxj.1
  have hc₁ : V₁.ncard = ∑ i : Fin k, ({x | x ∈ (P i).support} ∩ V₁).ncard := by
    conv_lhs => rw [hV₁]
    exact ncard_iUnion_fin_of_disjoint _ hd₁
  have hc₂ : V₂.ncard = ∑ i : Fin k, ({x | x ∈ (P i).support} ∩ V₂).ncard := by
    conv_lhs => rw [hV₂]
    exact ncard_iUnion_fin_of_disjoint _ hd₂
  have hdiffV : 2 * ((V₁.ncard : ℤ) - (V₂.ncard : ℤ)) =
      ∑ i : Fin k, (2 * (({s i} ∩ V₁).ncard : ℤ) + 2 * (({t i} ∩ V₁).ncard : ℤ) - 2) := by
    rw [hc₁, hc₂, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hBip.support_ncard_inter_sub_eq (hP i)
    omega
  have hstDisj : ∀ A : Set V, Disjoint (Set.range s ∩ A) (Set.range t ∩ A) := fun A ↦
    Set.disjoint_left.mpr fun x ⟨⟨i, hi⟩, _⟩ ⟨⟨j, hj⟩, _⟩ ↦ hst i j (hi.trans hj.symm)
  have hE₁ : ((Set.range s ∪ Set.range t) ∩ V₁).ncard =
      (∑ i : Fin k, ({s i} ∩ V₁).ncard) + (∑ i : Fin k, ({t i} ∩ V₁).ncard) := by
    rw [Set.union_inter_distrib_right, Set.ncard_union_eq (hstDisj V₁) (Set.toFinite _)
      (Set.toFinite _), ncard_range_inter_eq_sum hs V₁, ncard_range_inter_eq_sum ht V₁]
  have hE₂ : ((Set.range s ∪ Set.range t) ∩ V₂).ncard =
      (∑ i : Fin k, ({s i} ∩ V₂).ncard) + (∑ i : Fin k, ({t i} ∩ V₂).ncard) := by
    rw [Set.union_inter_distrib_right, Set.ncard_union_eq (hstDisj V₂) (Set.toFinite _)
      (Set.toFinite _), ncard_range_inter_eq_sum hs V₂, ncard_range_inter_eq_sum ht V₂]
  have hpair : ∀ x : V, ({x} ∩ V₁).ncard + ({x} ∩ V₂).ncard = 1 := fun x ↦ by
    by_cases hx : x ∈ V₁
    · have h1 : {x} ∩ V₁ = {x} := by ext y; simp [hx]
      have h2 : {x} ∩ V₂ = ∅ := by ext y; simp [Set.disjoint_left.mp hBip.disjoint hx]
      simp [h1, h2]
    · have hx2 : x ∈ V₂ := hBip.notMem_left_iff.mp hx
      have h1 : {x} ∩ V₁ = ∅ := by ext y; simp [hx]
      have h2 : {x} ∩ V₂ = {x} := by ext y; simp [hx2]
      simp [h1, h2]
  rw [isBalancedEndpoints_def]
  refine ⟨hfin, ?_⟩
  rw [hdiffV, hE₁, hE₂]
  push_cast
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs' := hpair (s i)
  have ht' := hpair (t i)
  omega

/-- In a bipartite graph admitting a $k$-PDPC, the color-class sizes differ by at most `k`. -/
theorem HasPairedPathCover.natAbs_sub_le {k : ℕ} {V₁ V₂ : Set V}
    (hBip : G.IsFullBipartition V₁ V₂) {s t : Fin k → V} (hcov : G.HasPairedPathCover s t) :
    Int.natAbs ((V₁.ncard : ℤ) - (V₂.ncard : ℤ)) ≤ k := by
  have : Finite V := hcov.finite
  have hbal := hcov.isBalancedEndpoints hBip
  rw [isBalancedEndpoints_def] at hbal
  rcases hcov with ⟨hs, ht, _, _⟩
  have hE₁ : ((Set.range s ∪ Set.range t) ∩ V₁).ncard ≤ 2 * k := by
    calc
      ((Set.range s ∪ Set.range t) ∩ V₁).ncard ≤ (Set.range s ∪ Set.range t).ncard :=
        Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
      _ ≤ (Set.range s).ncard + (Set.range t).ncard := Set.ncard_union_le _ _
      _ = k + k := by
        rw [Set.ncard_range_of_injective hs, Set.ncard_range_of_injective ht, Nat.card_fin]
      _ = 2 * k := (two_mul k).symm
  have hE₂ : ((Set.range s ∪ Set.range t) ∩ V₂).ncard ≤ 2 * k := by
    calc
      ((Set.range s ∪ Set.range t) ∩ V₂).ncard ≤ (Set.range s ∪ Set.range t).ncard :=
        Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
      _ ≤ (Set.range s).ncard + (Set.range t).ncard := Set.ncard_union_le _ _
      _ = k + k := by
        rw [Set.ncard_range_of_injective hs, Set.ncard_range_of_injective ht, Nat.card_fin]
      _ = 2 * k := (two_mul k).symm
  omega

/-- Balanced $k$-to-$k$ disjoint path coverability relative to a bipartition `(V₁, V₂)` on a
finite graph `G`: `G` admits a $k$-PDPC for every choice of disjoint $k$-tuples satisfying
`IsBalancedEndpoints`, and the color-class difference satisfies the necessary bound
$\lvert |V_1| - |V_2| \rvert \le k$. -/
def IsBalancedPairedPathCoverableWith (G : SimpleGraph V) (V₁ V₂ : Set V)
    (k : ℕ) : Prop :=
  Finite V ∧ G.IsFullBipartition V₁ V₂ ∧ Int.natAbs ((V₁.ncard : ℤ) - (V₂.ncard : ℤ)) ≤ k ∧
    ∀ s t : Fin k → V, s.Injective → t.Injective → (∀ i j, s i ≠ t j) →
      IsBalancedEndpoints V₁ V₂ s t → G.HasPairedPathCover s t

/-- Definitional expansion of `SimpleGraph.IsBalancedPairedPathCoverableWith`. -/
theorem isBalancedPairedPathCoverableWith_def (V₁ V₂ : Set V) (k : ℕ) :
    G.IsBalancedPairedPathCoverableWith V₁ V₂ k ↔
      Finite V ∧ G.IsFullBipartition V₁ V₂ ∧ Int.natAbs ((V₁.ncard : ℤ) - (V₂.ncard : ℤ)) ≤ k ∧
        ∀ s t : Fin k → V, s.Injective → t.Injective → (∀ i j, s i ≠ t j) →
          IsBalancedEndpoints V₁ V₂ s t → G.HasPairedPathCover s t :=
  Iff.rfl

/-- Balanced paired path coverability with respect to `(V₁, V₂)` witnesses finiteness of `V`. -/
theorem IsBalancedPairedPathCoverableWith.finite {V₁ V₂ : Set V} {k : ℕ}
    (h : G.IsBalancedPairedPathCoverableWith V₁ V₂ k) : Finite V :=
  h.1

/-- Underlying bipartition of `SimpleGraph.IsBalancedPairedPathCoverableWith`. -/
theorem IsBalancedPairedPathCoverableWith.isFullBipartition {V₁ V₂ : Set V} {k : ℕ}
    (h : G.IsBalancedPairedPathCoverableWith V₁ V₂ k) : G.IsFullBipartition V₁ V₂ :=
  h.2.1

/-- Color-class difference bound of `SimpleGraph.IsBalancedPairedPathCoverableWith`. -/
theorem IsBalancedPairedPathCoverableWith.natAbs_sub_le {V₁ V₂ : Set V} {k : ℕ}
    (h : G.IsBalancedPairedPathCoverableWith V₁ V₂ k) :
    Int.natAbs ((V₁.ncard : ℤ) - (V₂.ncard : ℤ)) ≤ k :=
  h.2.2.1

/-- A finite graph is balanced paired $k$-to-$k$ disjoint path coverable if there exists a
bipartition `(V₁, V₂)` for which `G.IsBalancedPairedPathCoverableWith V₁ V₂ k` holds. -/
def IsBalancedPairedPathCoverable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ V₁ V₂ : Set V, G.IsBalancedPairedPathCoverableWith V₁ V₂ k

/-- Definitional expansion of `SimpleGraph.IsBalancedPairedPathCoverable`. -/
theorem isBalancedPairedPathCoverable_def (k : ℕ) :
    G.IsBalancedPairedPathCoverable k ↔
      ∃ V₁ V₂ : Set V, G.IsBalancedPairedPathCoverableWith V₁ V₂ k :=
  Iff.rfl

/-- Balanced paired path coverability witnesses finiteness of the vertex type `V`. -/
theorem IsBalancedPairedPathCoverable.finite {k : ℕ} (h : G.IsBalancedPairedPathCoverable k) :
    Finite V :=
  let ⟨_, _, hW⟩ := h; hW.finite

/-- A finite graph is Hamiltonian-laceable if it is balanced paired $1$-to-$1$ disjoint path
coverable. -/
def IsHamiltonianLaceable (G : SimpleGraph V) : Prop :=
  G.IsBalancedPairedPathCoverable 1

/-- Definitional expansion of `SimpleGraph.IsHamiltonianLaceable`. -/
theorem isHamiltonianLaceable_def :
    G.IsHamiltonianLaceable ↔ G.IsBalancedPairedPathCoverable 1 :=
  Iff.rfl

/-- A Hamiltonian-laceable graph has finitely many vertices. -/
theorem IsHamiltonianLaceable.finite (h : G.IsHamiltonianLaceable) : Finite V :=
  IsBalancedPairedPathCoverable.finite h

/-- Side-prescribed paired $k$-to-$k$ disjoint path coverability relative to a bipartition
`(V₁, V₂)`: every choice of injective `k`-tuples `s` in `V₁` and `t` in `V₂` admits a $k$-PDPC. -/
def IsBipartitePairedPathCoverableWith (G : SimpleGraph V) (V₁ V₂ : Set V) (k : ℕ) : Prop :=
  G.IsFullBipartition V₁ V₂ ∧
    ∀ s t : Fin k → V, s.Injective → t.Injective → (∀ i, s i ∈ V₁) → (∀ i, t i ∈ V₂) →
      G.HasPairedPathCover s t

/-- Definitional expansion of `SimpleGraph.IsBipartitePairedPathCoverableWith`. -/
theorem isBipartitePairedPathCoverableWith_def (V₁ V₂ : Set V) (k : ℕ) :
    G.IsBipartitePairedPathCoverableWith V₁ V₂ k ↔
      G.IsFullBipartition V₁ V₂ ∧
        ∀ s t : Fin k → V, s.Injective → t.Injective → (∀ i, s i ∈ V₁) → (∀ i, t i ∈ V₂) →
          G.HasPairedPathCover s t :=
  Iff.rfl

/-- A finite graph is equitable side-prescribed paired $k$-to-$k$ disjoint path coverable if it
admits an equitable bipartition `(V₁, V₂)` satisfying `IsBipartitePairedPathCoverableWith`. -/
def IsBipartitePairedPathCoverable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ V₁ V₂ : Set V, G.IsEquitableBipartition V₁ V₂ ∧ G.IsBipartitePairedPathCoverableWith V₁ V₂ k

/-- Definitional expansion of `SimpleGraph.IsBipartitePairedPathCoverable`. -/
theorem isBipartitePairedPathCoverable_def (k : ℕ) :
    G.IsBipartitePairedPathCoverable k ↔
      ∃ V₁ V₂ : Set V,
        G.IsEquitableBipartition V₁ V₂ ∧ G.IsBipartitePairedPathCoverableWith V₁ V₂ k :=
  Iff.rfl

/-- Equitable side-prescribed paired path coverability witnesses finiteness of `V`. -/
theorem IsBipartitePairedPathCoverable.finite {k : ℕ}
    (h : G.IsBipartitePairedPathCoverable k) : Finite V :=
  let ⟨_, _, hEq, _⟩ := h; hEq.finite

@[simp]
theorem isBalancedPairedPathCoverable_zero_iff :
    G.IsBalancedPairedPathCoverable 0 ↔ IsEmpty V := by
  constructor
  · rintro ⟨V₁, V₂, hfin, _, hdiff, hcov⟩
    have hEqV : V₁.ncard = V₂.ncard := by omega
    have hbal : IsBalancedEndpoints V₁ V₂ (Fin.elim0 : Fin 0 → V) (Fin.elim0 : Fin 0 → V) := by
      refine ⟨hfin, ?_⟩
      simp [hEqV]
    exact (hasPairedPathCover_zero_iff Fin.elim0 Fin.elim0).mp
      (hcov Fin.elim0 Fin.elim0 (Function.injective_of_subsingleton _)
        (Function.injective_of_subsingleton _) (fun i ↦ i.elim0) hbal)
  · intro h
    refine ⟨∅, ∅, Finite.of_subsingleton,
      ⟨⟨Set.disjoint_empty _, fun u ↦ h.elim u⟩, Set.eq_univ_of_forall fun u ↦ h.elim u⟩,
      by simp, fun s t _ _ _ _ ↦ (hasPairedPathCover_zero_iff s t).mpr h⟩

@[simp]
theorem isBipartitePairedPathCoverable_zero_iff :
    G.IsBipartitePairedPathCoverable 0 ↔ IsEmpty V := by
  constructor
  · rintro ⟨V₁, V₂, _, _, hcov⟩
    exact (hasPairedPathCover_zero_iff Fin.elim0 Fin.elim0).mp
      (hcov Fin.elim0 Fin.elim0 (Function.injective_of_subsingleton _)
        (Function.injective_of_subsingleton _) (fun i ↦ i.elim0) (fun i ↦ i.elim0))
  · intro h
    refine ⟨∅, ∅, ⟨Finite.of_subsingleton,
        ⟨⟨Set.disjoint_empty _, fun u ↦ h.elim u⟩, Set.eq_univ_of_forall fun u ↦ h.elim u⟩, rfl⟩,
      ⟨⟨Set.disjoint_empty _, fun u ↦ h.elim u⟩, Set.eq_univ_of_forall fun u ↦ h.elim u⟩,
      fun s t _ _ _ _ ↦ (hasPairedPathCover_zero_iff s t).mpr h⟩

end BipartiteCoverability

end SimpleGraph
