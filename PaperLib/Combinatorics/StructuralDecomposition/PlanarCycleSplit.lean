/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarReduce

import PaperLib.Combinatorics.SimpleGraph.CycleBlockSplit
import PaperLib.Topology.JordanCurve.PlanarGraph.Models

/-!
# Outer-Face Block Decomposition for Planar Circuit Graphs

This module provides a textbook-general outer-face block decomposition interface for planar
circuit graphs (`IsCircuitGraph`):

* `PaperLib.Combinatorics.StructuralDecomposition.OuterBlockDecomp`: packages an active
  `2`-connected circuit block `B` containing a distinguished boundary segment `cIn` from `aT` to `v`
  (disjoint from the complementary outer segment `cOut` starting at `u`) together with the
  outer-cycle splitting paths `pTop` and `pBot`, deleted outer vertices `A ⊆ cOut`, exterior
  reachability, and exclusion of external paths across `B`.
* `PaperLib.Combinatorics.StructuralDecomposition.OuterBlockDecomp.exists_walk_to_cOut_avoiding`:
  every vertex outside `B ∪ cOut` reaches `cOut \ {x}` in `G` without visiting `B ∪ {x}`.
* `PaperLib.Combinatorics.StructuralDecomposition.exists_outerBlockDecomp`: constructs an
  `OuterBlockDecomp` from a circuit block `(D, C_D)` with boundary partition `C = C_out ++ C_in`
  by splitting `C_D` along `C_in` via `PaperLib.SimpleGraph.cycle_split_of_subpath`.
-/

public section

namespace PaperLib.Combinatorics.StructuralDecomposition

open Set _root_.SimpleGraph
open ChenYuPlanar (IsCircuitGraph cycleCurve cycleCurve_reverse cycleCurve_rotate cycleEdgeSet
  cycleEdgeSet_map_val_iff cycleEdgeSet_reverse cycleEdgeSet_rotate mem_of_mem_cycleEdgeSet)
open PaperLib.SimpleGraph (cycle_split_of_subpath)

section OuterBlockDecompDef

variable {V : Type*}

private lemma list_getElem_eq {α : Type*} {L : List α} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

private lemma mem_support_map_induce {G : SimpleGraph V} {s : Set V} {a b : s}
    (q : (G.induce s).Walk a b) {x : V}
    (hx : x ∈ (q.map (Embedding.induce s).toHom).support) :
    ∃ u : s, u ∈ q.support ∧ u.val = x := by
  rw [Walk.support_map, List.mem_map] at hx
  exact hx

private lemma isPath_copy {G : SimpleGraph V} {u v u' v' : V} {p : G.Walk u v}
    (hp : p.IsPath) (hu : u = u') (hv : v = v') : (p.copy hu hv).IsPath := by
  rw [Walk.isPath_def, Walk.support_copy]
  exact hp.support_nodup

/-- Outer-face block decomposition of a planar circuit graph `(G, ν, γ, C)` relative to an outer
edge `s(u, v)`, maintaining a `2`-connected block `B` bounded by outer-cycle paths `pTop` and
`pBot` from `aT` to `v` and an exterior complementary cycle segment `cOut` starting at `u`. -/
structure OuterBlockDecomp (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y))
    (C : List V) (u v : V) where
  /-- Outer boundary vertices already separated from `B` (`u ∈ A ⊆ cOut`). -/
  A : Set V
  /-- Remaining `2`-connected circuit block containing `aT` and `v` (disjoint from `cOut`). -/
  B : Set V
  /-- Outer-cycle segment outside `B`, starting at `u`. -/
  cOut : List V
  /-- Outer-cycle segment inside `B`, starting at `aT` and ending at `v`. -/
  cIn : List V
  /-- Leading boundary vertex where `cIn` enters `B`. -/
  aT : V
  /-- Outer cycle of the induced circuit graph `G.induce B`. -/
  cB : List B
  /-- Boundary path of `B` from `aT` to `v` following `cIn`. -/
  pTop : G.Walk aT v
  /-- Complementary boundary path of `B` from `aT` to `v` separating `B` from `Bᶜ`. -/
  pBot : G.Walk aT v
  /-- Outer cycle partition `C = cOut ++ cIn`. -/
  hC_eq : C = cOut ++ cIn
  /-- The external outer-cycle segment is nonempty. -/
  hCout_ne : cOut ≠ []
  /-- The internal outer-cycle segment is nonempty. -/
  hCin_ne : cIn ≠ []
  /-- The external segment starts at `u`. -/
  hCout_head : cOut.head hCout_ne = u
  /-- The internal segment starts at `aT`. -/
  hCin_head : cIn.head hCin_ne = aT
  /-- The internal segment ends at `v`. -/
  hCin_last : cIn.getLast hCin_ne = v
  /-- The endpoints `aT` and `v` of `cIn` are distinct. -/
  hav : aT ≠ v
  /-- Every vertex of `cOut` lies outside `B`. -/
  hCout_out : ∀ x ∈ cOut, x ∉ B
  /-- Every vertex of `cIn` lies inside `B`. -/
  hCin_in : ∀ x ∈ cIn, x ∈ B
  /-- Separated vertices `A` lie on `cOut`. -/
  hA_sub : ∀ a ∈ A, a ∈ cOut
  /-- The starting outer vertex `u` belongs to `A`. -/
  hu_A : u ∈ A
  /-- Induced circuit-graph drawing on `G.induce B` with outer cycle `cB`. -/
  hB_circ : IsCircuitGraph (G.induce B) (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) cB
  /-- Every vertex outside `B` is embedded in the Jordan exterior of `cB`. -/
  h_out : ∀ x : V, x ∉ B → ν x ∈ TauCeti.jordanOutside (cycleCurve ν γ (cB.map Subtype.val))
  /-- `pTop` is a simple path. -/
  hpTop : pTop.IsPath
  /-- `pBot` is a simple path. -/
  hpBot : pBot.IsPath
  /-- `pTop` is supported on `cIn`. -/
  hpTop_supp : pTop.support = cIn
  /-- `pBot` stays inside `B`. -/
  hpBot_sub : ∀ z ∈ pBot.support, z ∈ B
  /-- `pTop` and `pBot` meet only at `aT` and `v`. -/
  hCB_inter : ∀ x, x ∈ pTop.support → x ∈ pBot.support → x = aT ∨ x = v
  /-- The vertices of `cB` are the union of `pTop` and `pBot`. -/
  hCB_verts : ∀ x, x ∈ cB.map Subtype.val ↔ x ∈ pTop.support ∨ x ∈ pBot.support
  /-- The cycle edges of `cB` are the union of the edges of `pTop` and `pBot`. -/
  hCB_edges : ∀ e : Sym2 V,
    e ∈ cycleEdgeSet (cB.map Subtype.val) ↔ e ∈ pTop.edges ∨ e ∈ pBot.edges
  /-- `pTop` and `pBot` are edge-disjoint. -/
  hCB_disjE : ∀ e, e ∈ pTop.edges → e ∉ pBot.edges
  /-- Every vertex outside `B` is reachable from `u` in `G[Bᶜ]`. -/
  hB_out_reach : ∀ x : V, x ∉ B → ∃ q : G.Walk u x, ∀ z ∈ q.support, z ∉ B
  /-- The only neighbor of `v` outside `B` is `u`. -/
  hv_out_adj : ∀ x : V, x ∉ B → G.Adj x v → x = u
  /-- No simple path of length `≥ 2` between vertices of `B` avoids `A` while keeping all internal
  vertices outside `B`. -/
  hNoExt : ∀ x ∈ B, ∀ y ∈ B, ∀ q : G.Walk x y, q.IsPath → 2 ≤ q.length →
    (∀ a ∈ A, a ∉ q.support) →
    (∀ z ∈ q.support, z ≠ x → z ≠ y → z ∉ B) → False
  /-- If `cOut` is a singleton, `u` is the unique vertex outside `B`. -/
  hCout_one : cOut.length = 1 → ∀ x : V, x ∉ B → x = u

namespace OuterBlockDecomp

variable {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}

/-- The outer boundary vertex `u` belongs to `s.cOut`. -/
lemma u_mem_cOut (s : OuterBlockDecomp G ν γ C u v) : u ∈ s.cOut := by
  have h := List.head_mem s.hCout_ne
  rwa [s.hCout_head] at h

/-- The outer boundary vertex `u` does not belong to `s.B`. -/
lemma u_notMem_B (s : OuterBlockDecomp G ν γ C u v) : u ∉ s.B :=
  s.hCout_out u s.u_mem_cOut

/-- The leading attachment vertex `s.aT` belongs to `s.cIn`. -/
lemma aT_mem_cIn (s : OuterBlockDecomp G ν γ C u v) : s.aT ∈ s.cIn := by
  rw [← s.hCin_head]; exact List.head_mem s.hCin_ne

/-- The leading attachment vertex `s.aT` belongs to `s.B`. -/
lemma aT_mem_B (s : OuterBlockDecomp G ν γ C u v) : s.aT ∈ s.B :=
  s.hCin_in s.aT s.aT_mem_cIn

/-- The target vertex `v` belongs to `s.cIn`. -/
lemma v_mem_cIn (s : OuterBlockDecomp G ν γ C u v) : v ∈ s.cIn := by
  have h := List.getLast_mem s.hCin_ne
  rwa [s.hCin_last] at h

/-- The target vertex `v` belongs to `s.B`. -/
lemma v_mem_B (s : OuterBlockDecomp G ν γ C u v) : v ∈ s.B :=
  s.hCin_in v s.v_mem_cIn

/-- The internal segment `s.cIn` contains at least two vertices (`aT ≠ v`). -/
lemma two_le_cIn_length (s : OuterBlockDecomp G ν γ C u v) : 2 ≤ s.cIn.length := by
  have h1 : 1 ≤ s.cIn.length := List.length_pos_of_ne_nil s.hCin_ne
  by_contra hlt
  have hlen1 : s.cIn.length = 1 := by omega
  have h0 : s.cIn.head s.hCin_ne = s.cIn.getLast s.hCin_ne := by
    rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
    exact list_getElem_eq _ _ (by omega)
  exact s.hav (s.hCin_head.symm.trans (h0.trans s.hCin_last))

/-- The distinguished vertices `u` and `v` are adjacent in `G`. -/
lemma adj_u_v (hG : IsCircuitGraph G ν γ C) (s : OuterBlockDecomp G ν γ C u v) : G.Adj u v := by
  have hC_len : C.length = s.cOut.length + s.cIn.length := by simp [s.hC_eq]
  have hCout_pos : 0 < s.cOut.length := List.length_pos_of_ne_nil s.hCout_ne
  have hCin_pos : 0 < s.cIn.length := List.length_pos_of_ne_nil s.hCin_ne
  have hadj := hG.outer.cycle.2.2 (C.length - 1) (by omega)
  have hmod : (C.length - 1 + 1) % C.length = 0 := by
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hlast : C[C.length - 1]'(by omega) = v := by
    have h1 : (s.cOut ++ s.cIn)[C.length - 1]'(by simp; omega) =
        s.cIn[s.cIn.length - 1]'(by omega) := by
      rw [List.getElem_append_right (by omega)]
      exact list_getElem_eq _ _ (by omega)
    have h2 : C[C.length - 1]'(by omega) =
        (s.cOut ++ s.cIn)[C.length - 1]'(by simp; omega) := by simp only [s.hC_eq]
    rw [h2, h1, ← List.getLast_eq_getElem s.hCin_ne, s.hCin_last]
  have hfirst : C[0]'(by omega) = u := by
    have h1 : (s.cOut ++ s.cIn)[0]'(by simp; omega) = s.cOut[0]'hCout_pos :=
      List.getElem_append_left hCout_pos
    have h2 : C[0]'(by omega) = (s.cOut ++ s.cIn)[0]'(by simp; omega) := by simp only [s.hC_eq]
    rw [h2, h1, ← List.head_eq_getElem_zero s.hCout_ne, s.hCout_head]
  have hvu : G.Adj v u := by
    have hEq :
        C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ hG.outer.cycle.length_pos) = u := by
      rw [← hfirst]
      exact list_getElem_eq _ _ hmod
    rwa [hlast, hEq] at hadj
  exact hvu.symm

/-- The last vertex of `s.cOut` is adjacent in `G` to `s.aT`. -/
lemma adj_last_out_aT (hG : IsCircuitGraph G ν γ C) (s : OuterBlockDecomp G ν γ C u v) :
    G.Adj (s.cOut.getLast s.hCout_ne) s.aT := by
  have hC_len : C.length = s.cOut.length + s.cIn.length := by simp [s.hC_eq]
  have hCout_pos : 0 < s.cOut.length := List.length_pos_of_ne_nil s.hCout_ne
  have hCin_pos : 0 < s.cIn.length := List.length_pos_of_ne_nil s.hCin_ne
  have hadj := hG.outer.cycle.2.2 (s.cOut.length - 1) (by omega)
  have hmod : (s.cOut.length - 1 + 1) % C.length = s.cOut.length := by
    rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
  have hleft : C[s.cOut.length - 1]'(by omega) = s.cOut.getLast s.hCout_ne := by
    have h1 : (s.cOut ++ s.cIn)[s.cOut.length - 1]'(by simp; omega) =
        s.cOut[s.cOut.length - 1]'(by omega) := List.getElem_append_left (by omega)
    have h2 : C[s.cOut.length - 1]'(by omega) =
        (s.cOut ++ s.cIn)[s.cOut.length - 1]'(by simp; omega) := by simp only [s.hC_eq]
    rw [h2, h1, ← List.getLast_eq_getElem s.hCout_ne]
  have hright : C[s.cOut.length]'(by omega) = s.aT := by
    have h1 : (s.cOut ++ s.cIn)[s.cOut.length]'(by simp; omega) = s.cIn[0]'hCin_pos := by
      rw [List.getElem_append_right le_rfl]; simp
    have h2 : C[s.cOut.length]'(by omega) =
        (s.cOut ++ s.cIn)[s.cOut.length]'(by simp; omega) := by simp only [s.hC_eq]
    rw [h2, h1, ← List.head_eq_getElem_zero s.hCin_ne, s.hCin_head]
  have hEq :
      C[(s.cOut.length - 1 + 1) % C.length]'(Nat.mod_lt _ hG.outer.cycle.length_pos) = s.aT := by
    rw [← hright]
    exact list_getElem_eq _ _ hmod
  rwa [hleft, hEq] at hadj

/-- The induced exterior subgraph `G.induce s.Bᶜ` is connected. -/
lemma out_connected (s : OuterBlockDecomp G ν γ C u v) : (G.induce (s.Bᶜ : Set V)).Connected := by
  refine @SimpleGraph.Connected.mk _ (G.induce (s.Bᶜ : Set V)) (fun a b ↦ ?_)
    ⟨⟨u, s.u_notMem_B⟩⟩
  have hto_u : ∀ x : (s.Bᶜ : Set V),
      (G.induce (s.Bᶜ : Set V)).Reachable ⟨u, s.u_notMem_B⟩ x := by
    intro x
    obtain ⟨q, hq⟩ := s.hB_out_reach x.val x.property
    exact ⟨q.induce (s.Bᶜ : Set V) hq⟩
  exact (hto_u a).symm.trans (hto_u b)

/-- Every vertex of `s.B` adjacent to a vertex outside `s.B` lies on the boundary path `s.pBot`. -/
lemma adj_out_mem_pBot (hG : IsCircuitGraph G ν γ C) (s : OuterBlockDecomp G ν γ C u v) :
    ∀ x ∉ s.B, ∀ r ∈ s.B, G.Adj x r → r ∈ s.pBot.support :=
  hG.outer.planar_no_reentry s.hB_circ.outer s.h_out s.hC_eq s.hCout_ne s.hCin_ne s.hCout_out
    s.hCin_head s.hCin_last s.hpTop_supp s.hpBot_sub s.hCB_inter s.hCB_edges s.out_connected

/-- When `V` is finite, the circuit block `s.B` contains at least three vertices. -/
lemma three_le_card_B [Finite V] (s : OuterBlockDecomp G ν γ C u v) : 3 ≤ Nat.card s.B :=
  s.hB_circ.three_le_natCard

/-- When `V` is finite, `s.B` is a proper subset of `V`, so `Nat.card s.B < Nat.card V`. -/
lemma card_B_lt [Finite V] (s : OuterBlockDecomp G ν γ C u v) : Nat.card s.B < Nat.card V := by
  have hsub : s.B ⊂ (univ : Set V) :=
    ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun hEq ↦ s.u_notMem_B (hEq ▸ mem_univ u)⟩
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  exact Set.ncard_lt_ncard hsub (Set.toFinite univ)

/-- Every exterior vertex `z ∉ s.B ∪ s.cOut` reaches some vertex of `s.cOut \ {x}` inside
`V \ (s.B ∪ {x})`. -/
theorem exists_walk_to_cOut_avoiding (hG : IsCircuitGraph G ν γ C)
    (s : OuterBlockDecomp G ν γ C u v) {z x : V}
    (hzB : z ∉ s.B) (hzCout : z ∉ s.cOut) (hzx : z ≠ x) :
    ∃ w ∈ s.cOut, w ≠ x ∧ ∃ q : G.Walk z w,
      (∀ t ∈ q.support, t ∉ s.B) ∧ x ∉ q.support := by
  classical
  by_cases hxB : x ∈ s.B
  · obtain ⟨q, hq⟩ := s.hB_out_reach z hzB
    refine ⟨u, s.u_mem_cOut, fun hEq ↦ s.u_notMem_B (hEq ▸ hxB), q.reverse, ?_, ?_⟩
    · intro t ht
      rw [Walk.support_reverse, List.mem_reverse] at ht
      exact hq t ht
    · intro hxm
      rw [Walk.support_reverse, List.mem_reverse] at hxm
      exact hq x hxm hxB
  · let K : Set V := {t : V | t ∉ s.B ∧ t ≠ x ∧
      ∃ p : G.Walk z t, (∀ w ∈ p.support, w ∉ s.B) ∧ x ∉ p.support}
    have hzK : z ∈ K := ⟨hzB, hzx, Walk.nil,
      fun w hw ↦ (List.mem_singleton.mp hw) ▸ hzB,
      fun hxm ↦ hzx (List.mem_singleton.mp hxm).symm⟩
    by_cases hhit : ∃ w ∈ s.cOut, w ∈ K
    · obtain ⟨w, hwC, -, hwx, q, hqB, hqx⟩ := hhit
      exact ⟨w, hwC, hwx, q, hqB, hqx⟩
    · exfalso
      push Not at hhit
      have hK_disj_C : ∀ t ∈ K, t ∉ C := fun t htK htC ↦ by
        rw [s.hC_eq, List.mem_append] at htC
        rcases htC with h1 | h2
        · exact hhit t h1 htK
        · exact htK.1 (s.hCin_in t h2)
      by_cases htwo : ∃ b₁ ∈ s.B, ∃ b₂ ∈ s.B, b₁ ≠ b₂ ∧
          (∃ k₁ ∈ K, G.Adj k₁ b₁) ∧ (∃ k₂ ∈ K, G.Adj k₂ b₂)
      · obtain ⟨b₁, hb₁, b₂, hb₂, hbne, h1, h2⟩ := htwo
        obtain ⟨k₁, hk₁, hadj₁⟩ := h1
        obtain ⟨k₂, hk₂, hadj₂⟩ := h2
        obtain ⟨-, -, p₁, hp₁B, hp₁x⟩ := hk₁
        obtain ⟨-, -, p₂, hp₂B, hp₂x⟩ := hk₂
        let qK0 : G.Walk k₁ k₂ := p₁.reverse.append p₂
        have hqK0_B : ∀ t ∈ qK0.support, t ∉ s.B := fun t ht ↦ by
          rcases (Walk.mem_support_append_iff _ _).mp ht with ha | hb
          · rw [Walk.support_reverse, List.mem_reverse] at ha; exact hp₁B t ha
          · exact hp₂B t hb
        have hqK0_x : x ∉ qK0.support := fun hxm ↦ by
          rcases (Walk.mem_support_append_iff _ _).mp hxm with ha | hb
          · rw [Walk.support_reverse, List.mem_reverse] at ha; exact hp₁x ha
          · exact hp₂x hb
        have hqK0_K : ∀ t ∈ qK0.support, t ∈ K := fun t ht ↦ by
          have htB : t ∉ s.B := hqK0_B t ht
          have htx : t ≠ x := fun hEq ↦ hqK0_x (hEq ▸ ht)
          rcases (Walk.mem_support_append_iff _ _).mp ht with ha | hb
          · rw [Walk.support_reverse, List.mem_reverse] at ha
            exact ⟨htB, htx, p₁.takeUntil t ha,
              fun w hw ↦ hp₁B w (p₁.support_takeUntil_subset_support ha hw),
              fun hm ↦ hp₁x (p₁.support_takeUntil_subset_support ha hm)⟩
          · exact ⟨htB, htx, p₂.takeUntil t hb,
              fun w hw ↦ hp₂B w (p₂.support_takeUntil_subset_support hb hw),
              fun hm ↦ hp₂x (p₂.support_takeUntil_subset_support hb hm)⟩
        let qK : G.Walk k₁ k₂ := qK0.toPath
        have hqK_path : qK.IsPath := qK0.toPath.property
        have hqK_K : ∀ t ∈ qK.support, t ∈ K := fun t ht ↦
          hqK0_K t (Walk.support_toPath_subset_support qK0 ht)
        have hqK_B : ∀ t ∈ qK.support, t ∉ s.B := fun t ht ↦ (hqK_K t ht).1
        let q1 : G.Walk k₁ b₂ := qK.concat hadj₂
        have hq1_path : q1.IsPath := by
          rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
          refine ⟨hqK_path.support_nodup, List.nodup_singleton _, fun a ha b hb hEq ↦ ?_⟩
          rw [List.mem_singleton.mp hb] at hEq
          exact hqK_B b₂ (hEq ▸ ha) hb₂
        let q : G.Walk b₁ b₂ := Walk.cons hadj₁.symm q1
        have hq_path : q.IsPath := by
          refine (Walk.cons_isPath_iff hadj₁.symm q1).mpr ⟨hq1_path, fun hm ↦ ?_⟩
          rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
          rcases hm with ha | hb
          · exact hqK_B b₁ ha hb₁
          · exact hbne hb
        have hq_len : 2 ≤ q.length := by
          simp only [q, q1, Walk.length_cons, Walk.length_concat]; omega
        have hq_noA : ∀ a ∈ s.A, a ∉ q.support := fun a ha hm ↦ by
          have haC : a ∈ s.cOut := s.hA_sub a ha
          have haB : a ∉ s.B := s.hCout_out a haC
          rw [Walk.support_cons, List.mem_cons] at hm
          rcases hm with rfl | hm'
          · exact haB hb₁
          · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm'
            rcases hm' with h1' | rfl
            · exact hhit a haC (hqK_K a h1')
            · exact haB hb₂
        have hq_int :
            ∀ t ∈ q.support, t ≠ b₁ → t ≠ b₂ → t ∉ s.B := fun t ht h1' h2' ↦ by
          rw [Walk.support_cons, List.mem_cons] at ht
          have ht' := ht.resolve_left h1'
          rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ht'
          exact hqK_B t (ht'.resolve_right h2')
        exact s.hNoExt b₁ hb₁ b₂ hb₂ q hq_path hq_len hq_noA hq_int
      · push Not at htwo
        have hex_b0 : ∃ b₀ ∈ s.B, ∀ k ∈ K, ∀ b ∈ s.B, G.Adj k b → b = b₀ := by
          by_cases hhas : ∃ b₁ ∈ s.B, ∃ k₁ ∈ K, G.Adj k₁ b₁
          · obtain ⟨b₁, hb₁, k₁, hk₁, hadj₁⟩ := hhas
            refine ⟨b₁, hb₁, fun k hk b hb hkb ↦ ?_⟩
            by_contra hne
            exact htwo b hb b₁ hb₁ hne ⟨k, hk, hkb⟩ k₁ hk₁ hadj₁
          · push Not at hhas
            exact ⟨s.aT, s.aT_mem_B, fun k hk b hb hkb ↦ (hhas b hb k hk hkb).elim⟩
        obtain ⟨b₀, hb₀, huniq⟩ := hex_b0
        have hzb0 : z ≠ b₀ := fun hEq ↦ hzB (hEq ▸ hb₀)
        obtain ⟨w, hwC, hwx, hwb0, p, hpx, hpb0⟩ := hG.noInnerTwoCut x b₀ z hzx hzb0
        have hp_K : ∀ t ∈ p.support, t ∈ K := by
          have hstep : ∀ {a b : V} (r : G.Walk a b),
              a ∈ K → x ∉ r.support → b₀ ∉ r.support → ∀ t ∈ r.support, t ∈ K := by
            intro a b r
            induction r with
            | nil =>
              intro ha _ _ t ht
              exact (List.mem_singleton.mp ht) ▸ ha
            | @cons a₁ a₂ b₁ hadj r' ih =>
              intro ha₁ hrx hrb0 t ht
              rw [Walk.support_cons, List.mem_cons] at ht
              rcases ht with rfl | ht'
              · exact ha₁
              · have ha₂_x : a₂ ≠ x := fun hEq ↦ hrx (by
                  rw [Walk.support_cons, List.mem_cons]
                  exact Or.inr (hEq ▸ r'.start_mem_support))
                have ha₂_b0 : a₂ ≠ b₀ := fun hEq ↦ hrb0 (by
                  rw [Walk.support_cons, List.mem_cons]
                  exact Or.inr (hEq ▸ r'.start_mem_support))
                have ha₂_B : a₂ ∉ s.B := fun hB ↦ ha₂_b0 (huniq a₁ ha₁ a₂ hB hadj)
                obtain ⟨-, -, pa₁, hpa₁B, hpa₁x⟩ := ha₁
                have ha₂K : a₂ ∈ K := ⟨ha₂_B, ha₂_x, pa₁.concat hadj,
                  fun w' hw' ↦ by
                    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw'
                    rcases hw' with h1' | rfl
                    · exact hpa₁B w' h1'
                    · exact ha₂_B,
                  fun hm ↦ by
                    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
                    rcases hm with h1' | h2'
                    · exact hpa₁x h1'
                    · exact ha₂_x h2'.symm⟩
                exact ih ha₂K
                  (fun hm ↦ hrx (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hm))
                  (fun hm ↦ hrb0 (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hm))
                  t ht'
          exact hstep p hzK hpx hpb0
        exact hK_disj_C w (hp_K w p.end_mem_support) hwC

end OuterBlockDecomp

/-- Construct an `OuterBlockDecomp` from a circuit block `(D, C_D)` and boundary partition
`C = C_out ++ C_in` by splitting `C_D` along `C_in`. -/
theorem exists_outerBlockDecomp {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (hG : IsCircuitGraph G ν γ C) {A D : Set V} {C_out C_in : List V} {a_t : V}
    (hC_eq : C = C_out ++ C_in) (hCout_ne : C_out ≠ []) (hCin_ne : C_in ≠ [])
    (hCout_head : C_out.head hCout_ne = u) (hCin_head : C_in.head hCin_ne = a_t)
    (hCin_last : C_in.getLast hCin_ne = v) (hav : a_t ≠ v)
    (hCout_out : ∀ x ∈ C_out, x ∉ D) (hCin_in : ∀ x ∈ C_in, x ∈ D)
    (hA_sub : ∀ a ∈ A, a ∈ C_out) (hu_A : u ∈ A)
    {C_D : List D}
    (hD_circ : IsCircuitGraph (G.induce D) (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) C_D)
    (hD_edge : ∀ x y : D, s(x.val, y.val) ∈ cycleEdgeSet C → s(x, y) ∈ cycleEdgeSet C_D)
    (hD_out :
      ∀ x : V, x ∉ D → ν x ∈ TauCeti.jordanOutside (cycleCurve ν γ (C_D.map Subtype.val)))
    (hB_out_reach : ∀ x : V, x ∉ D → ∃ q : G.Walk u x, ∀ z ∈ q.support, z ∉ D)
    (hv_out_adj : ∀ x : V, x ∉ D → G.Adj x v → x = u)
    (hNoExt : ∀ x ∈ D, ∀ y ∈ D, ∀ q : G.Walk x y, q.IsPath → 2 ≤ q.length →
      (∀ a ∈ A, a ∉ q.support) → (∀ z ∈ q.support, z ≠ x → z ≠ y → z ∉ D) → False)
    (hCout_one : C_out.length = 1 → ∀ x : V, x ∉ D → x = u) :
    ∃ s : OuterBlockDecomp G ν γ C u v, s.A = A ∧ s.B = D ∧ s.cOut = C_out := by
  have hCin_len : 2 ≤ C_in.length := by
    have h1 : 1 ≤ C_in.length := List.length_pos_of_ne_nil hCin_ne
    by_contra hlt
    have hlen1 : C_in.length = 1 := by omega
    have h0 : C_in.head hCin_ne = C_in.getLast hCin_ne := by
      rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
      exact list_getElem_eq (by omega) (by omega) (by omega)
    exact hav (hCin_head.symm.trans (h0.trans hCin_last))
  let L_D : List D := C_in.attach.map fun ⟨w, hw⟩ ↦ ⟨w, hCin_in w hw⟩
  have hLD_map : L_D.map Subtype.val = C_in := by simp [L_D, List.map_map]
  have hLD_len_eq : L_D.length = C_in.length := by simp [L_D]
  have hLD_nodup : L_D.Nodup := by
    have hC_nd := hG.outer.cycle.1
    rw [hC_eq] at hC_nd
    have hCin_nd : C_in.Nodup := (List.nodup_append.mp hC_nd).2.1
    rw [← hLD_map] at hCin_nd
    exact hCin_nd.of_map _
  have hLD_len : 2 ≤ L_D.length := by omega
  have hLD_edges : ∀ j (hj : j + 1 < L_D.length),
      s(L_D[j]'(by omega), L_D[j + 1]'hj) ∈ PaperLib.SimpleGraph.cycleEdgeSet C_D := by
    intro j hj
    have hj' : j + 1 < C_in.length := by omega
    have hC_len : C.length = C_out.length + C_in.length := by simp [hC_eq]
    refine hD_edge _ _ ⟨C_out.length + j, by omega, ?_⟩
    have hmod : (C_out.length + j + 1) % C.length = C_out.length + (j + 1) :=
      Nat.mod_eq_of_lt (by omega)
    have hget : ∀ m (hm : m < L_D.length),
        C[C_out.length + m]'(by omega) = (L_D[m]'hm).val := by
      intro m hm
      have hm' : m < C_in.length := by omega
      have h1 : (C_out ++ C_in)[C_out.length + m]'(by simp; omega) = C_in[m]'hm' := by
        rw [List.getElem_append_right (by omega)]; simp
      have h2 : C[C_out.length + m]'(by omega) =
          (C_out ++ C_in)[C_out.length + m]'(by simp; omega) := by simp only [hC_eq]
      have h3 : (L_D[m]'hm).val = C_in[m]'hm' := by simp [L_D]
      rw [h2, h1, h3]
    rw [hget j (by omega)]
    have hright :
        C[(C_out.length + j + 1) % C.length]'(Nat.mod_lt _ hG.outer.cycle.length_pos) =
          (L_D[j + 1]'hj).val := by
      have heq :
          C[(C_out.length + j + 1) % C.length]'(Nat.mod_lt _ hG.outer.cycle.length_pos) =
            C[C_out.length + (j + 1)]'(by omega) :=
        list_getElem_eq _ _ hmod
      exact heq.trans (hget (j + 1) hj)
    rw [hright]
  obtain ⟨C_D1, kD, pTopD, pBotD, hkD, -, hpTopD, hpBotD, hpTopD_supp, -,
      hinterD, hvertsD, hedgesD, hdisjD⟩ :=
    cycle_split_of_subpath
      ⟨hD_circ.outer.cycle.1, hD_circ.outer.cycle.2.1, hD_circ.outer.cycle.2.2⟩
      hLD_nodup hLD_len hLD_edges
  have hD_circ1 :
      IsCircuitGraph (G.induce D) (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) C_D1 := by
    rcases hkD with rfl | rfl
    · exact hD_circ.rotate kD
    · exact (hD_circ.reverse).rotate kD
  have hCD1_curve : cycleCurve ν γ (C_D1.map Subtype.val) =
      cycleCurve ν γ (C_D.map Subtype.val) := by
    rcases hkD with rfl | rfl
    · rw [List.map_rotate, cycleCurve_rotate]
    · rw [List.map_rotate, List.map_reverse, cycleCurve_rotate, cycleCurve_reverse]
  have hCD1_edges_eq : cycleEdgeSet (C_D1.map Subtype.val) =
      cycleEdgeSet (C_D.map Subtype.val) := by
    rcases hkD with rfl | rfl
    · rw [List.map_rotate, cycleEdgeSet_rotate]
    · rw [List.map_rotate, List.map_reverse, cycleEdgeSet_rotate, cycleEdgeSet_reverse]
  have hCD1_verts_eq :
      ∀ x, x ∈ C_D1.map Subtype.val ↔ x ∈ C_D.map Subtype.val := fun x ↦ by
    rcases hkD with rfl | rfl
    · rw [List.map_rotate, List.mem_rotate]
    · rw [List.map_rotate, List.map_reverse, List.mem_rotate, List.mem_reverse]
  have hLD_ne : L_D ≠ [] := fun h0 ↦ by simp [h0] at hLD_len
  have hLD_head : (Embedding.induce (G := G) D).toHom (L_D.head hLD_ne) = a_t := by
    change (L_D.head hLD_ne).val = a_t
    rw [List.head_eq_getElem_zero]
    simp only [L_D, List.getElem_map, List.getElem_attach]
    rw [← List.head_eq_getElem_zero hCin_ne, hCin_head]
  have hLD_last : (Embedding.induce (G := G) D).toHom (L_D.getLast hLD_ne) = v := by
    change (L_D.getLast hLD_ne).val = v
    rw [List.getLast_eq_getElem]
    simp only [L_D, List.getElem_map, List.getElem_attach, List.length_map, List.length_attach]
    rw [← List.getLast_eq_getElem hCin_ne, hCin_last]
  let pTop : G.Walk a_t v :=
    (pTopD.map (Embedding.induce D).toHom).copy hLD_head hLD_last
  let pBot : G.Walk a_t v :=
    (pBotD.map (Embedding.induce D).toHom).copy hLD_head hLD_last
  refine ⟨{
    A := A
    B := D
    cOut := C_out
    cIn := C_in
    aT := a_t
    cB := C_D1
    pTop := pTop
    pBot := pBot
    hC_eq := hC_eq
    hCout_ne := hCout_ne
    hCin_ne := hCin_ne
    hCout_head := hCout_head
    hCin_head := hCin_head
    hCin_last := hCin_last
    hav := hav
    hCout_out := hCout_out
    hCin_in := hCin_in
    hA_sub := hA_sub
    hu_A := hu_A
    hB_circ := hD_circ1
    h_out := fun x hxD ↦ hCD1_curve ▸ hD_out x hxD
    hpTop := isPath_copy (hpTopD.map Subtype.val_injective) hLD_head hLD_last
    hpBot := isPath_copy (hpBotD.map Subtype.val_injective) hLD_head hLD_last
    hpTop_supp := by
      dsimp only [pTop]; rw [Walk.support_copy, Walk.support_map, hpTopD_supp]; exact hLD_map
    hpBot_sub := fun z hz ↦ by
      dsimp only [pBot] at hz
      rw [Walk.support_copy] at hz
      obtain ⟨w, -, rfl⟩ := mem_support_map_induce pBotD hz
      exact w.property
    hCB_inter := fun x hx1 hx2 ↦ by
      dsimp only [pTop] at hx1
      dsimp only [pBot] at hx2
      rw [Walk.support_copy] at hx1 hx2
      obtain ⟨w1, hw1, rfl⟩ := mem_support_map_induce pTopD hx1
      obtain ⟨w2, hw2, hEq⟩ := mem_support_map_induce pBotD hx2
      have hw : w1 = w2 := Subtype.ext hEq.symm
      subst hw
      rcases hinterD w1 hw1 hw2 with rfl | rfl
      · exact Or.inl hLD_head
      · exact Or.inr hLD_last
    hCB_verts := fun x ↦ by
      rw [hCD1_verts_eq, List.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases (hvertsD w).mp hw with h1 | h2
        · left; dsimp only [pTop]; rw [Walk.support_copy, Walk.support_map]
          exact List.mem_map_of_mem h1
        · right; dsimp only [pBot]; rw [Walk.support_copy, Walk.support_map]
          exact List.mem_map_of_mem h2
      · rintro (h1 | h2)
        · dsimp only [pTop] at h1
          rw [Walk.support_copy] at h1
          obtain ⟨w, hw, rfl⟩ := mem_support_map_induce pTopD h1
          exact ⟨w, (hvertsD w).mpr (Or.inl hw), rfl⟩
        · dsimp only [pBot] at h2
          rw [Walk.support_copy] at h2
          obtain ⟨w, hw, rfl⟩ := mem_support_map_induce pBotD h2
          exact ⟨w, (hvertsD w).mpr (Or.inr hw), rfl⟩
    hCB_edges := fun e ↦ by
      rw [hCD1_edges_eq]
      refine Sym2.ind (fun x y ↦ ?_) e
      constructor
      · intro he
        have hxD : x ∈ D := by
          obtain ⟨w, -, rfl⟩ := List.mem_map.mp (mem_of_mem_cycleEdgeSet he).1; exact w.property
        have hyD : y ∈ D := by
          obtain ⟨w, -, rfl⟩ := List.mem_map.mp (mem_of_mem_cycleEdgeSet he).2; exact w.property
        have heD : s((⟨x, hxD⟩ : D), ⟨y, hyD⟩) ∈ cycleEdgeSet C_D :=
          (cycleEdgeSet_map_val_iff (C := C_D)).mp he
        rcases (hedgesD _).mp heD with h1 | h2
        · left; dsimp only [pTop]; rw [Walk.edges_copy, Walk.edges_map]
          exact List.mem_map.mpr ⟨s(⟨x, hxD⟩, ⟨y, hyD⟩), h1, rfl⟩
        · right; dsimp only [pBot]; rw [Walk.edges_copy, Walk.edges_map]
          exact List.mem_map.mpr ⟨s(⟨x, hxD⟩, ⟨y, hyD⟩), h2, rfl⟩
      · intro he
        rcases he with h1 | h2
        · dsimp only [pTop] at h1
          rw [Walk.edges_copy, Walk.edges_map, List.mem_map] at h1
          obtain ⟨eD, heD, hEq⟩ := h1
          refine Sym2.ind (fun a b hab hEq' ↦ ?_) eD heD hEq
          have hmap := (cycleEdgeSet_map_val_iff (C := C_D)).mpr ((hedgesD _).mpr (Or.inl hab))
          simpa [← hEq'] using hmap
        · dsimp only [pBot] at h2
          rw [Walk.edges_copy, Walk.edges_map, List.mem_map] at h2
          obtain ⟨eD, heD, hEq⟩ := h2
          refine Sym2.ind (fun a b hab hEq' ↦ ?_) eD heD hEq
          have hmap := (cycleEdgeSet_map_val_iff (C := C_D)).mpr ((hedgesD _).mpr (Or.inr hab))
          simpa [← hEq'] using hmap
    hCB_disjE := fun e h1 h2 ↦ by
      dsimp only [pTop] at h1
      dsimp only [pBot] at h2
      rw [Walk.edges_copy, Walk.edges_map, List.mem_map] at h1 h2
      obtain ⟨e1, he1, rfl⟩ := h1
      obtain ⟨e2, he2, hEq⟩ := h2
      exact hdisjD e1 he1 ((Sym2.map.injective Subtype.val_injective hEq.symm) ▸ he2)
    hB_out_reach := hB_out_reach
    hv_out_adj := hv_out_adj
    hNoExt := hNoExt
    hCout_one := hCout_one
  }, rfl, rfl, rfl⟩

end OuterBlockDecompDef

section ConcreteWitness

example :
    ∃ (ν : Fin 4 → ℂ)
      (γ : ∀ ⦃x y : Fin 4⦄, (completeGraph (Fin 4)).Adj x y → _root_.Path (ν x) (ν y))
      (C : List (Fin 4)) (u v : Fin 4)
      (s : OuterBlockDecomp (completeGraph (Fin 4)) ν γ C u v),
      Nat.card s.B = 3 ∧ s.A = {u} := by
  have h3 : (completeGraph (Fin 4)).IsVertexConnected 3 := by
    rw [completeGraph_eq_top, isVertexConnected_top_iff]
    norm_num
  obtain ⟨ν, γ, C, hcirc⟩ :=
    ChenYuPlanar.IsCircuitGraph.of_isVertexConnected_three h3
      isTopologicallyPlanar_completeGraph_fin4
  cases hC : C with
  | nil =>
    have := hcirc.outer.cycle.2.1
    simp [hC] at this
  | cons u P =>
    have hcirc' : IsCircuitGraph (completeGraph (Fin 4)) ν γ (u :: P) := hC ▸ hcirc
    have hP_len : 2 ≤ P.length := by
      have := hcirc'.outer.cycle.2.1
      simp only [List.length_cons] at this
      omega
    have hP_ne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hnodup : (u :: P).Nodup := hcirc'.outer.cycle.1
    rw [List.nodup_cons] at hnodup
    obtain ⟨hu_notP, hP_nodup⟩ := hnodup
    let a_t : Fin 4 := P.head hP_ne
    let v : Fin 4 := P.getLast hP_ne
    have ha_t_ne_u : a_t ≠ u := fun hEq ↦ hu_notP (hEq ▸ List.head_mem hP_ne)
    have hav : a_t ≠ v := by
      intro hEq
      have h0 : P[0]'(by omega) = P[P.length - 1]'(by omega) := by
        simpa [a_t, v, List.head_eq_getElem_zero, List.getLast_eq_getElem] using hEq
      have hidx : (⟨0, by omega⟩ : Fin P.length) = ⟨P.length - 1, by omega⟩ :=
        List.nodup_iff_injective_getElem.mp hP_nodup h0
      have : (0 : ℕ) = P.length - 1 := congrArg Fin.val hidx
      omega
    let D : Set (Fin 4) := {x : Fin 4 | x ≠ u}
    have hD_card : Nat.card D = 3 := by
      classical
      rw [Nat.card_eq_fintype_card,
        show Fintype.card D = Fintype.card (Finset.univ.erase u : Finset (Fin 4)) from
          Fintype.card_congr ⟨fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩⟩,
            fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.property).1⟩,
            fun x ↦ by cases x; rfl, fun x ↦ by cases x; rfl⟩,
        Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
    have : Nonempty D := ⟨⟨a_t, ha_t_ne_u⟩⟩
    have hD_conn : ((completeGraph (Fin 4)).induce D).Connected := by
      refine ⟨fun x y ↦ ?_⟩
      by_cases hxy : x = y
      · subst hxy; exact Reachable.refl _
      · exact Adj.reachable (show ((completeGraph (Fin 4)).induce D).Adj x y from
          fun hEq ↦ hxy (Subtype.ext hEq))
    have hD_ncut : ∀ z : D, ¬ ((completeGraph (Fin 4)).induce D).IsCutVertex z := fun z ↦
      ChenYuPlanar.not_isCutVertex_of_forall_avoid fun x y hxz hyz ↦ by
        by_cases hxy : x = y
        · subst hxy; exact ⟨Walk.nil, by simp [hxz.symm]⟩
        · refine ⟨Walk.cons (show ((completeGraph (Fin 4)).induce D).Adj x y from
            fun hEq ↦ hxy (Subtype.ext hEq)) Walk.nil, ?_⟩
          simp [hxz.symm, hyz.symm]
    have hD2 : ((completeGraph (Fin 4)).induce D).IsVertexConnected 2 :=
      ChenYuPlanar.isVertexConnected_two_of_natCard (by omega) hD_conn hD_ncut
    have hreach : ∀ x : Fin 4, x ∉ D →
        ∃ p : (completeGraph (Fin 4)).Walk u x, ∀ z ∈ p.support, z ∉ D := fun x hx ↦ by
      have hxu : x = u := by simpa [D] using hx
      subst hxu
      exact ⟨Walk.nil, fun z hz ↦ by simp [D, List.mem_singleton.mp hz]⟩
    obtain ⟨C_D, hD_circ, -, hD_edge, hD_out, -⟩ :=
      hcirc'.of_outerDeleted_block (a := u) (by simp) (by simp [D]) hD2 hreach
    obtain ⟨s, hsA, hsB, -⟩ := exists_outerBlockDecomp hcirc' (A := {u}) (D := D)
      (C_out := [u]) (C_in := P) (a_t := a_t) (v := v) rfl (List.cons_ne_nil _ _) hP_ne rfl rfl
      rfl hav (fun x hx ↦ by simp [D, List.mem_singleton.mp hx])
      (fun x hx hxu ↦ hu_notP (hxu ▸ hx)) (fun a ha ↦ by simp [mem_singleton_iff.mp ha])
      (mem_singleton u) hD_circ hD_edge hD_out hreach (fun x hx _ ↦ by simpa [D] using hx)
      (fun x _ y _ q hq hq_len hq_noA hq_int ↦ by
        have hlen : 3 ≤ q.support.length := by rw [Walk.length_support]; omega
        let z : Fin 4 := q.support[1]'(by omega)
        have hzx : z ≠ x := fun hEq ↦ by
          have h0 : q.support[1]'(by omega) = q.support[0]'(by omega) := by
            rw [← List.head_eq_getElem_zero q.support_ne_nil, Walk.head_support]; exact hEq
          have hidx : (⟨1, by omega⟩ : Fin q.support.length) = ⟨0, by omega⟩ :=
            List.nodup_iff_injective_getElem.mp hq.support_nodup h0
          have h10 : (1 : ℕ) = 0 := congrArg Fin.val hidx
          omega
        have hzy : z ≠ y := fun hEq ↦ by
          have hlast : q.support[1]'(by omega) = q.support[q.support.length - 1]'(by omega) := by
            rw [← List.getLast_eq_getElem q.support_ne_nil, Walk.getLast_support]; exact hEq
          have hidx : (⟨1, by omega⟩ : Fin q.support.length) =
              ⟨q.support.length - 1, by omega⟩ :=
            List.nodup_iff_injective_getElem.mp hq.support_nodup hlast
          have : (1 : ℕ) = q.support.length - 1 := congrArg Fin.val hidx
          omega
        have hz_notD : z ∉ D := hq_int z (List.getElem_mem (by omega)) hzx hzy
        have hzu : z = u := by simpa [D] using hz_notD
        exact hq_noA u (mem_singleton u) (hzu ▸ List.getElem_mem (by omega)))
      (fun _ x hx ↦ by simpa [D] using hx)
    refine ⟨ν, γ, u :: P, u, v, s, hsB.symm ▸ hD_card, hsA⟩

end ConcreteWitness

end PaperLib.Combinatorics.StructuralDecomposition
