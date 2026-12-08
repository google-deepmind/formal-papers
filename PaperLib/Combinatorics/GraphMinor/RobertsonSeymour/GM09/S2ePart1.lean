/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.DiscDrawing
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2d
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a

/-!
# Graph Minors IX, Section 2 (Part 5): Proof of (2.4)

This file formalizes Theorem (2.4) from Section 2 of
N. Robertson and P. D. Seymour, *Graph Minors. IX. Disjoint crossed paths*,
J. Combin. Theory Ser. B **49** (1990) 40–77 (pages 45–46):
every 3-connected society `(G, Ω)` with no cross or tripod is rural.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM09

open Set Function Topology Metric Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM06 PaperLib.GraphMinor.GM11

universe u v

variable {α : Type u} {β : Type v}

/-! ## Subpaths Indexed by Support Positions and Cyclic Permutations from Nodup Lists -/

theorem nodup_getElem_inj {L : List α} (hnd : L.Nodup) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : L[i] = L[j]) : i = j := by
  induction L generalizing i j with
  | nil => exact (Nat.not_lt_zero i hi).elim
  | cons a L' ih =>
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
        exact (ha (h ▸ List.getElem_mem hj)).elim
    | succ i' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      cases j with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h
        exact (ha (h.symm ▸ List.getElem_mem hi)).elim
      | succ j' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        simp only [List.getElem_cons_succ] at h
        exact congrArg (· + 1) (ih hnd' hi hj h)

theorem walkSubgraph_cons_tail_le {G : Graph α β} {u w v : α} {e : β}
    (hlink : G.IsLink e u w) (W' : GraphWalk G w v) :
    walkSubgraph W' ≤ walkSubgraph (.cons hlink W') := by
  rw [(Compatible.of_le_le (walkSubgraph_le W') (walkSubgraph_le (.cons hlink W'))).le_iff]
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · rw [vertexSet_walkSubgraph] at hx ⊢
    exact List.mem_cons_of_mem u hx
  · rw [edgeSet_walkSubgraph] at hf ⊢
    exact List.mem_cons_of_mem e hf

theorem support_getElem_zero {G : Graph α β} {u v : α} (W : GraphWalk G u v)
    (h0 : 0 < W.support.length) : W.support[0]'h0 = u := by
  cases W <;> rfl

/-- For any simple walk `W : GraphWalk G u v` and indices `i ≤ j < W.support.length`, there is a
subpath `Q ≤ walkSubgraph W` from `W.support[i]` to `W.support[j]` whose vertex set consists of
`W.support[k]` for `i ≤ k ≤ j`. -/
theorem exists_subpath_of_support_indices {G : Graph α β} {u v : α}
    {W : GraphWalk G u v} (hW : W.IsSimple) {i j : ℕ}
    (hij : i ≤ j) (hj : j < W.support.length) :
    ∃ Q : Graph α β, Q ≤ walkSubgraph W ∧
      IsGraphPathWithEnds G Q (W.support[i]'(Nat.lt_of_le_of_lt hij hj)) (W.support[j]'hj) ∧
      V(Q) = {x | ∃ (k : ℕ) (hk : k < W.support.length), i ≤ k ∧ k ≤ j ∧ W.support[k]'hk = x} := by
  induction W generalizing i j with
  | @nil u hu =>
    simp only [GraphWalk.support_nil, List.length_singleton] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0
    refine ⟨walkSubgraph (.nil hu), le_rfl,
      isGraphPathWithEnds_walkSubgraph (by simp [GraphWalk.IsSimple]), ?_⟩
    ext x
    simp only [vertexSet_walkSubgraph, GraphWalk.support_nil, List.mem_singleton, mem_ofPred_eq,
      List.length_singleton]
    constructor
    · rintro rfl
      exact ⟨0, by omega, le_rfl, le_rfl, rfl⟩
    · rintro ⟨k, hk, _, _, rfl⟩
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
  | @cons u w v e hlink W' ih =>
    have hnd : (u :: W'.support).Nodup := hW
    obtain ⟨hu_not, hW'⟩ := List.nodup_cons.mp hnd
    have htail_le : walkSubgraph W' ≤ walkSubgraph (.cons hlink W') :=
      walkSubgraph_cons_tail_le hlink W'
    cases i with
    | zero =>
      cases j with
      | zero =>
        let W₀ : GraphWalk G u u := .nil hlink.left_mem
        have hW₀_le : walkSubgraph W₀ ≤ walkSubgraph (.cons hlink W') := by
          rw [(Compatible.of_le_le (walkSubgraph_le W₀) (walkSubgraph_le (.cons hlink W'))).le_iff]
          refine ⟨fun x hx => ?_, fun f hf => ?_⟩
          · rw [vertexSet_walkSubgraph] at hx ⊢
            simp only [W₀, GraphWalk.support_nil, List.mem_singleton] at hx
            subst hx
            exact List.mem_cons_self
          · rw [edgeSet_walkSubgraph] at hf
            simp [W₀] at hf
        refine ⟨walkSubgraph W₀, hW₀_le,
          isGraphPathWithEnds_walkSubgraph (by simp [W₀, GraphWalk.IsSimple]), ?_⟩
        ext x
        simp only [vertexSet_walkSubgraph, W₀, GraphWalk.support_nil, List.mem_singleton,
          mem_ofPred_eq, GraphWalk.support_cons, List.length_cons]
        constructor
        · rintro rfl
          exact ⟨0, by omega, le_rfl, le_rfl, rfl⟩
        · rintro ⟨k, _, _, hk0, rfl⟩
          have hk_eq : k = 0 := by omega
          subst hk_eq
          rfl
      | succ j' =>
        have hj' : j' < W'.support.length := by
          simp only [GraphWalk.support_cons, List.length_cons] at hj
          omega
        obtain ⟨Q', hQ'_le, hQ'_path, hVQ'⟩ := ih hW' (Nat.zero_le j') hj'
        have hw_mem : w ∈ W'.support := W'.start_mem_support
        have huw_ne : u ≠ w := fun h => hu_not (h ▸ hw_mem)
        let W₁ : GraphWalk G u w := .cons hlink (.nil hlink.right_mem)
        have hW₁_simple : W₁.IsSimple := by simp [W₁, GraphWalk.IsSimple, huw_ne]
        let Q₁ := walkSubgraph W₁
        have hQ₁_le : Q₁ ≤ walkSubgraph (.cons hlink W') := by
          rw [(Compatible.of_le_le (walkSubgraph_le W₁) (walkSubgraph_le (.cons hlink W'))).le_iff]
          refine ⟨fun x hx => ?_, fun f hf => ?_⟩
          · rw [vertexSet_walkSubgraph] at hx ⊢
            simp only [W₁, GraphWalk.support_cons, GraphWalk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem u hw_mem
          · rw [edgeSet_walkSubgraph] at hf ⊢
            simp only [W₁, GraphWalk.edges_cons, GraphWalk.edges_nil, List.mem_singleton] at hf
            subst hf
            exact List.mem_cons_self
        have hQ₁_path : IsGraphPathWithEnds G Q₁ u w := isGraphPathWithEnds_walkSubgraph hW₁_simple
        have hw_eq0 : W'.support[0]'(Nat.zero_lt_of_lt hj') = w :=
          support_getElem_zero W' (Nat.zero_lt_of_lt hj')
        have hQ'_path' : IsGraphPathWithEnds G Q' w (W'.support[j']'hj') := by
          simpa [hw_eq0] using hQ'_path
        have hinter : V(Q₁) ∩ V(Q') = {w} := by
          ext x
          simp only [Q₁, vertexSet_walkSubgraph, W₁, GraphWalk.support_cons, GraphWalk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false, mem_inter_iff, mem_ofPred_eq,
            mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, hxQ'⟩
            · have hxW' : x ∈ W'.support := by
                have := hQ'_le.vertexSet_mono hxQ'
                rwa [vertexSet_walkSubgraph] at this
              exact (hu_not hxW').elim
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, hQ'_path'.left_mem⟩
        refine ⟨subgraphUnion G Q₁ Q',
          (subgraphUnion_le_iff (hQ₁_le.trans (walkSubgraph_le _))
            ((hQ'_le.trans htail_le).trans (walkSubgraph_le _)) (walkSubgraph_le _)).mpr
            ⟨hQ₁_le, hQ'_le.trans htail_le⟩,
          hQ₁_path.subgraphUnion hQ'_path' hinter, ?_⟩
        ext x
        rw [vertexSet_subgraphUnion, hVQ']
        simp only [Q₁, vertexSet_walkSubgraph, W₁, GraphWalk.support_cons, GraphWalk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false, mem_union, mem_ofPred_eq, List.length_cons]
        constructor
        · rintro ((rfl | rfl) | ⟨k', hk', _, hk'j', rfl⟩)
          · exact ⟨0, by omega, le_rfl, by omega, rfl⟩
          · refine ⟨1, by omega, by omega, by omega, ?_⟩
            simpa using hw_eq0
          · exact ⟨k' + 1, by omega, by omega, by omega, rfl⟩
        · rintro ⟨k, hk, _, hkj, rfl⟩
          cases k with
          | zero => exact Or.inl (Or.inl rfl)
          | succ k' =>
            exact Or.inr ⟨k', by omega, Nat.zero_le k', by omega, rfl⟩
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hi'j' : i' ≤ j' := by omega
        have hj' : j' < W'.support.length := by
          simp only [GraphWalk.support_cons, List.length_cons] at hj
          omega
        obtain ⟨Q', hQ'_le, hQ'_path, hVQ'⟩ := ih hW' hi'j' hj'
        refine ⟨Q', hQ'_le.trans htail_le, hQ'_path, ?_⟩
        ext x
        rw [hVQ']
        simp only [GraphWalk.support_cons, List.length_cons, mem_ofPred_eq]
        constructor
        · rintro ⟨k', hk', hi'k', hk'j', rfl⟩
          exact ⟨k' + 1, by omega, by omega, by omega, rfl⟩
        · rintro ⟨k, hk, hik, hkj, rfl⟩
          cases k with
          | zero => omega
          | succ k' =>
            exact ⟨k', by omega, by omega, by omega, rfl⟩

namespace CyclicPerm

/-- For `x ∈ L`, the unique index `i < L.length` such that `L[i] = x`. -/
noncomputable def indexOfMem (L : List α) {x : α} (hx : x ∈ L) : ℕ :=
  Classical.choose (List.mem_iff_getElem.mp hx)

theorem indexOfMem_lt (L : List α) {x : α} (hx : x ∈ L) :
    indexOfMem L hx < L.length :=
  (Classical.choose_spec (List.mem_iff_getElem.mp hx)).1

theorem getElem_indexOfMem (L : List α) {x : α} (hx : x ∈ L) :
    L[indexOfMem L hx]'(indexOfMem_lt L hx) = x :=
  (Classical.choose_spec (List.mem_iff_getElem.mp hx)).2

theorem indexOfMem_getElem {L : List α} (hnd : L.Nodup) {i : ℕ} (hi : i < L.length) :
    indexOfMem L (List.getElem_mem hi) = i :=
  nodup_getElem_inj hnd (indexOfMem_lt L _) hi (getElem_indexOfMem L _)

/-- Underlying map of `ofNodupList`. -/
noncomputable def ofNodupListFun (L : List α) (hne : L ≠ []) (x : α) : α := by
  classical
  exact if hx : x ∈ L then
    L[(indexOfMem L hx + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))
  else x

theorem ofNodupListFun_of_mem (L : List α) (hne : L ≠ []) {x : α} (hx : x ∈ L) :
    ofNodupListFun L hne x =
      L[(indexOfMem L hx + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) := by
  classical
  simp [ofNodupListFun, hx]

theorem ofNodupListFun_getElem (L : List α) (hnd : L.Nodup) (hne : L ≠ [])
    {i : ℕ} (hi : i < L.length) :
    ofNodupListFun L hne (L[i]'hi) =
      L[(i + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) := by
  rw [ofNodupListFun_of_mem L hne (List.getElem_mem hi)]
  congr 1
  rw [indexOfMem_getElem hnd hi]

theorem ofNodupListFun_iterate_getElem (L : List α) (hnd : L.Nodup) (hne : L ≠ [])
    (m : ℕ) {i : ℕ} (hi : i < L.length) :
    ((ofNodupListFun L hne)^[m]) (L[i]'hi) =
      L[(i + m) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.add_zero]
    congr 1
    exact (Nat.mod_eq_of_lt hi).symm
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih,
      ofNodupListFun_getElem L hnd hne (Nat.mod_lt _ (List.length_pos_of_ne_nil hne))]
    congr 1
    rw [Nat.mod_add_mod, Nat.add_assoc]

/-- The cyclic permutation defined by a non-empty duplicate-free list `L`. -/
noncomputable def ofNodupList (L : List α) (hnd : L.Nodup) (hne : L ≠ []) : CyclicPerm α where
  bar := {x | x ∈ L}
  toFun := ofNodupListFun L hne
  finite_bar := by
    classical
    exact L.toFinset.finite_toSet.subset fun x hx => List.mem_toFinset.mpr hx
  bijOn := by
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
    · simp only [mem_ofPred_eq] at hx ⊢
      rw [ofNodupListFun_of_mem L hne hx]
      exact List.getElem_mem _
    · simp only [mem_ofPred_eq] at hx hy
      rw [← getElem_indexOfMem L hx, ← getElem_indexOfMem L hy] at hxy ⊢
      rw [ofNodupListFun_getElem L hnd hne (indexOfMem_lt L hx),
        ofNodupListFun_getElem L hnd hne (indexOfMem_lt L hy)] at hxy
      have hmod := nodup_getElem_inj hnd (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) hxy
      have hi := indexOfMem_lt L hx
      have hj := indexOfMem_lt L hy
      have hij : indexOfMem L hx = indexOfMem L hy := by
        by_cases h1 : indexOfMem L hx + 1 = L.length <;>
          by_cases h2 : indexOfMem L hy + 1 = L.length
        · omega
        · have hm1 : (indexOfMem L hx + 1) % L.length = 0 := by rw [h1, Nat.mod_self]
          have hm2 : (indexOfMem L hy + 1) % L.length = indexOfMem L hy + 1 :=
            Nat.mod_eq_of_lt (by omega)
          omega
        · have hm1 : (indexOfMem L hx + 1) % L.length = indexOfMem L hx + 1 :=
            Nat.mod_eq_of_lt (by omega)
          have hm2 : (indexOfMem L hy + 1) % L.length = 0 := by rw [h2, Nat.mod_self]
          omega
        · have hm1 : (indexOfMem L hx + 1) % L.length = indexOfMem L hx + 1 :=
            Nat.mod_eq_of_lt (by omega)
          have hm2 : (indexOfMem L hy + 1) % L.length = indexOfMem L hy + 1 :=
            Nat.mod_eq_of_lt (by omega)
          omega
      congr 1
    · simp only [mem_ofPred_eq] at hy
      have hj : indexOfMem L hy < L.length := indexOfMem_lt L hy
      let i := (indexOfMem L hy + L.length - 1) % L.length
      have hi : i < L.length := Nat.mod_lt _ hpos
      refine ⟨L[i]'hi, List.getElem_mem hi, ?_⟩
      rw [ofNodupListFun_getElem L hnd hne hi, ← getElem_indexOfMem L hy]
      congr 1
      dsimp [i]
      rw [Nat.mod_add_mod]
      have hsum : indexOfMem L hy + L.length - 1 + 1 = indexOfMem L hy + L.length := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  single_orbit := by
    intro x hx y hy
    simp only [mem_ofPred_eq] at hx hy
    have hi : indexOfMem L hx < L.length := indexOfMem_lt L hx
    have hj : indexOfMem L hy < L.length := indexOfMem_lt L hy
    let k := indexOfMem L hy + L.length - indexOfMem L hx
    refine ⟨k, ?_⟩
    have hx_eq : L[indexOfMem L hx]'hi = x := getElem_indexOfMem L hx
    have hy_eq : L[indexOfMem L hy]'hj = y := getElem_indexOfMem L hy
    calc ((ofNodupListFun L hne)^[k]) x
      _ = ((ofNodupListFun L hne)^[k]) (L[indexOfMem L hx]'hi) := by rw [hx_eq]
      _ = L[(indexOfMem L hx + k) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) :=
        ofNodupListFun_iterate_getElem L hnd hne k hi
      _ = L[indexOfMem L hy]'hj := by
        congr 1
        have hsum : indexOfMem L hx + k = indexOfMem L hy + L.length := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      _ = y := hy_eq

@[simp]
theorem ofNodupList_bar (L : List α) (hnd : L.Nodup) (hne : L ≠ []) :
    (ofNodupList L hnd hne).bar = {x | x ∈ L} := rfl

theorem ofNodupList_toFun_getElem (L : List α) (hnd : L.Nodup) (hne : L ≠ [])
    {i : ℕ} (hi : i < L.length) :
    (ofNodupList L hnd hne).toFun (L[i]'hi) =
      L[(i + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) :=
  ofNodupListFun_getElem L hnd hne hi

theorem ofNodupList_iterate_getElem (L : List α) (hnd : L.Nodup) (hne : L ≠ [])
    (m : ℕ) {i : ℕ} (hi : i < L.length) :
    ((ofNodupList L hnd hne).toFun^[m]) (L[i]'hi) =
      L[(i + m) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) :=
  ofNodupListFun_iterate_getElem L hnd hne m hi

/-- In `ofNodupList L hnd hne`, if `i < j < k < L.length`, then `L[j]` lies in the open interval
`interval (L[i]) (L[k])`. -/
theorem ofNodupList_mem_interval_of_lt (L : List α) (hnd : L.Nodup) (hne : L ≠ [])
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < L.length) :
    (L[j]'(Nat.lt_trans hjk hk)) ∈
      (ofNodupList L hnd hne).interval (L[i]'(Nat.lt_trans (Nat.lt_trans hij hjk) hk)) (L[k]'hk) :=
          by
  have hi : i < L.length := Nat.lt_trans (Nat.lt_trans hij hjk) hk
  have hj : j < L.length := Nat.lt_trans hjk hk
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hne_ik : L[i]'hi ≠ L[k]'hk := fun h => by have := nodup_getElem_inj hnd hi hk h; omega
  have hne_ji : L[j]'hj ≠ L[i]'hi := fun h => by have := nodup_getElem_inj hnd hj hi h; omega
  have hne_jk : L[j]'hj ≠ L[k]'hk := fun h => by have := nodup_getElem_inj hnd hj hk h; omega
  rw [(ofNodupList L hnd hne).mem_interval_iff_firstHitIn
    (List.getElem_mem hi) (List.getElem_mem hk) (List.getElem_mem hj) hne_ik hne_ji hne_jk]
  refine ⟨j - i, by omega, ?_, by simp, fun d hd1 hdj hd_in => ?_⟩
  · rw [ofNodupList_iterate_getElem L hnd hne (j - i) hi]
    congr 1
    have hsum : i + (j - i) = j := by omega
    rw [hsum, Nat.mod_eq_of_lt hj]
  · rw [ofNodupList_iterate_getElem L hnd hne d hi] at hd_in
    have hmod_eq : (i + d) % L.length = i + d := Nat.mod_eq_of_lt (by omega)
    simp only [mem_insert_iff, mem_singleton_iff] at hd_in
    rcases hd_in with h | h | h
    · have := nodup_getElem_inj hnd (Nat.mod_lt _ hpos) hi h; omega
    · have := nodup_getElem_inj hnd (Nat.mod_lt _ hpos) hj h; omega
    · have := nodup_getElem_inj hnd (Nat.mod_lt _ hpos) hk h; omega

/-- In `ofNodupList L hnd hne`, for `i < k < L.length` and `j < L.length` with `j < i ∨ k < j`,
`L[j]` lies in the open interval `interval (L[k]) (L[i])`. -/
theorem ofNodupList_mem_interval_swap_of_lt_or_gt (L : List α) (hnd : L.Nodup) (hne : L ≠ [])
    {i j k : ℕ} (hik : i < k) (hk : k < L.length) (hj : j < L.length)
    (hj_out : j < i ∨ k < j) :
    (L[j]'hj) ∈ (ofNodupList L hnd hne).interval (L[k]'hk) (L[i]'(Nat.lt_trans hik hk)) := by
  rcases hj_out with hji | hkj
  · have h_in := ofNodupList_mem_interval_of_lt L hnd hne hji hik hk
    exact (ofNodupList L hnd hne).mem_interval_rotate_right h_in
  · have h_in := ofNodupList_mem_interval_of_lt L hnd hne hik hkj hj
    exact (ofNodupList L hnd hne).mem_interval_rotate_left h_in

/-- Exact interval characterization in `ofNodupList L hnd hne` for `i < k < L.length`. -/
theorem ofNodupList_mem_interval_iff (L : List α) (hnd : L.Nodup) (hne : L ≠ [])
    {i j k : ℕ} (hik : i < k) (hk : k < L.length) (hj : j < L.length) :
    (L[j]'hj) ∈ (ofNodupList L hnd hne).interval (L[i]'(Nat.lt_trans hik hk)) (L[k]'hk) ↔
      i < j ∧ j < k := by
  have hi : i < L.length := Nat.lt_trans hik hk
  constructor
  · intro h_in
    have hne_ji : j ≠ i := fun h => by
      subst h
      exact (ofNodupList L hnd hne).not_mem_interval_left (L[j]'hj) (L[k]'hk) h_in
    have hne_jk : j ≠ k := fun h => by
      subst h
      exact (ofNodupList L hnd hne).not_mem_interval_right (L[i]'hi) (L[j]'hj) h_in
    by_contra hnot
    have hj_out : j < i ∨ k < j := by omega
    have h_swap := ofNodupList_mem_interval_swap_of_lt_or_gt L hnd hne hik hk hj hj_out
    exact disjoint_left.mp ((ofNodupList L hnd hne).disjoint_interval_swap (L[i]'hi) (L[k]'hk))
      h_in h_swap
  · rintro ⟨hij, hjk⟩
    exact ofNodupList_mem_interval_of_lt L hnd hne hij hjk hk

/-- Exact reverse-interval characterization in `ofNodupList L hnd hne` for `i < k < L.length`. -/
theorem ofNodupList_mem_interval_swap_iff (L : List α) (hnd : L.Nodup) (hne : L ≠ [])
    {i j k : ℕ} (hik : i < k) (hk : k < L.length) (hj : j < L.length) :
    (L[j]'hj) ∈ (ofNodupList L hnd hne).interval (L[k]'hk) (L[i]'(Nat.lt_trans hik hk)) ↔
      j < i ∨ k < j := by
  have hi : i < L.length := Nat.lt_trans hik hk
  constructor
  · intro h_in
    have hne_ji : j ≠ i := fun h => by
      subst h
      exact (ofNodupList L hnd hne).not_mem_interval_right (L[k]'hk) (L[j]'hj) h_in
    have hne_jk : j ≠ k := fun h => by
      subst h
      exact (ofNodupList L hnd hne).not_mem_interval_left (L[j]'hj) (L[i]'hi) h_in
    by_contra hnot
    have hj_mid : i < j ∧ j < k := by omega
    have h_mid := ofNodupList_mem_interval_of_lt L hnd hne hj_mid.1 hj_mid.2 hk
    exact disjoint_left.mp ((ofNodupList L hnd hne).disjoint_interval_swap (L[i]'hi) (L[k]'hk))
      h_mid h_in
  · intro hj_out
    exact ofNodupList_mem_interval_swap_of_lt_or_gt L hnd hne hik hk hj hj_out

/-- Crossing characterization in `ofNodupList L hnd hne` for ordered endpoint pairs `i₁ < j₁` and
`i₂ < j₂`. -/
theorem ofNodupList_crosses_iff (L : List α) (hnd : L.Nodup) (hne : L ≠ [])
    {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (hj₁ : j₁ < L.length)
    (h2 : i₂ < j₂) (hj₂ : j₂ < L.length) :
    (ofNodupList L hnd hne).Crosses
      (L[i₁]'(Nat.lt_trans h1 hj₁)) (L[j₁]'hj₁)
      (L[i₂]'(Nat.lt_trans h2 hj₂)) (L[j₂]'hj₂) ↔
      (i₁ < i₂ ∧ i₂ < j₁ ∧ j₁ < j₂) ∨ (i₂ < i₁ ∧ i₁ < j₂ ∧ j₂ < j₁) := by
  have hi₂ : i₂ < L.length := Nat.lt_trans h2 hj₂
  rw [(ofNodupList L hnd hne).crosses_iff_interval,
    ofNodupList_mem_interval_iff L hnd hne h1 hj₁ hi₂,
    ofNodupList_mem_interval_swap_iff L hnd hne h1 hj₁ hj₂,
    ofNodupList_mem_interval_iff L hnd hne h1 hj₁ hj₂,
    ofNodupList_mem_interval_swap_iff L hnd hne h1 hj₁ hi₂]
  omega

/-- Any non-empty prefix `L₁` of `L = L₁ ++ L₂` is clockwise in `ofNodupList (L₁ ++ L₂) hnd hne`. -/
theorem ofNodupList_isClockwiseSeq_prefix {L₁ L₂ : List α}
    (hnd : (L₁ ++ L₂).Nodup) (hne₁ : L₁ ≠ []) :
    (ofNodupList (L₁ ++ L₂) hnd (List.append_ne_nil_of_left_ne_nil hne₁ L₂)).IsClockwiseSeq L₁ := by
  have hne : L₁ ++ L₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hne₁ L₂
  have hpos₁ : 0 < L₁.length := List.length_pos_of_ne_nil hne₁
  have hpos : 0 < (L₁ ++ L₂).length := List.length_pos_of_ne_nil hne
  have hle : L₁.length ≤ (L₁ ++ L₂).length := by simp
  obtain ⟨hnd₁, _, _⟩ := List.nodup_append.mp hnd
  refine ⟨hnd₁, fun v hv => List.mem_append_left L₂ hv, fun i hi => ?_⟩
  have hiL : i < (L₁ ++ L₂).length := Nat.lt_of_lt_of_le hi hle
  have hget_i : L₁[i]'hi = (L₁ ++ L₂)[i]'hiL := (List.getElem_append_left hi).symm
  by_cases hi_last : i + 1 < L₁.length
  · have hi1L : i + 1 < (L₁ ++ L₂).length := Nat.lt_of_lt_of_le hi_last hle
    have hmod₁ : (i + 1) % L₁.length = i + 1 := Nat.mod_eq_of_lt hi_last
    refine ⟨1, le_rfl, ?_, List.getElem_mem _, fun j hj1 hjlt => by omega⟩
    rw [hget_i, Function.iterate_one, ofNodupList_toFun_getElem (L₁ ++ L₂) hnd hne hiL]
    trans (L₁ ++ L₂)[i + 1]'hi1L
    · congr 1
      exact Nat.mod_eq_of_lt hi1L
    · trans L₁[i + 1]'hi_last
      · exact List.getElem_append_left hi_last
      · congr 1
        exact hmod₁.symm
  · have hi_eq : i + 1 = L₁.length := by omega
    have hmod₁ : (i + 1) % L₁.length = 0 := by rw [hi_eq, Nat.mod_self]
    let m := (L₁ ++ L₂).length - i
    have hm1 : 1 ≤ m := by omega
    refine ⟨m, hm1, ?_, List.getElem_mem _, fun j hj1 hjlt hj_in => ?_⟩
    · rw [hget_i, ofNodupList_iterate_getElem (L₁ ++ L₂) hnd hne m hiL]
      have hsum : (i + m) % (L₁ ++ L₂).length = 0 := by
        have : i + m = (L₁ ++ L₂).length := by omega
        rw [this, Nat.mod_self]
      trans (L₁ ++ L₂)[0]'hpos
      · congr 1
      · trans L₁[0]'hpos₁
        · exact List.getElem_append_left hpos₁
        · congr 1
          exact hmod₁.symm
    · rw [hget_i, ofNodupList_iterate_getElem (L₁ ++ L₂) hnd hne j hiL] at hj_in
      simp only [mem_ofPred_eq] at hj_in
      obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hj_in
      have hkL : k < (L₁ ++ L₂).length := Nat.lt_of_lt_of_le hk hle
      have hk_eqL : (L₁ ++ L₂)[k]'hkL = (L₁ ++ L₂)[(i + j) % (L₁ ++ L₂).length]'(Nat.mod_lt _
          hpos) := by
        trans L₁[k]'hk
        · exact List.getElem_append_left hk
        · exact hk_eq
      have hidx := nodup_getElem_inj hnd hkL (Nat.mod_lt _ hpos) hk_eqL
      have hmod_ij : (i + j) % (L₁ ++ L₂).length = i + j := Nat.mod_eq_of_lt (by omega)
      omega

/-! ## Listing `Ω.interval s t` and Splitting `Ω` Along a Path `P` -/

theorem exists_hitStep (Ω : CyclicPerm α) {s t : α} (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) :
    ∃ k : ℕ, 1 ≤ k ∧ (Ω.toFun^[k]) s = t ∧ ∀ j : ℕ, 1 ≤ j → j < k → (Ω.toFun^[j]) s ≠ t := by
  have hne : (Ω.bar ∩ ({t} : Set α)).Nonempty := ⟨t, ht, mem_singleton t⟩
  obtain ⟨y, k, hk1, hky, hy_in, hmin⟩ := Ω.exists_firstHitIn hs hne
  rw [mem_singleton_iff] at hy_in
  subst hy_in
  exact ⟨k, hk1, hky, fun j hj1 hjk hj_eq => hmin j hj1 hjk (mem_singleton_iff.mpr hj_eq)⟩

/-- The positive step count `k ≥ 1` at which `Ω` first hits `t` starting from `s`. -/
noncomputable def hitStep (Ω : CyclicPerm α) {s t : α} (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) : ℕ :=
  Classical.choose (exists_hitStep Ω hs ht)

theorem hitStep_ge_one (Ω : CyclicPerm α) {s t : α} (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) :
    1 ≤ Ω.hitStep hs ht :=
  (Classical.choose_spec (exists_hitStep Ω hs ht)).1

theorem iterate_hitStep (Ω : CyclicPerm α) {s t : α} (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) :
    (Ω.toFun^[Ω.hitStep hs ht]) s = t :=
  (Classical.choose_spec (exists_hitStep Ω hs ht)).2.1

theorem iterate_ne_of_lt_hitStep (Ω : CyclicPerm α) {s t : α} (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < Ω.hitStep hs ht) :
    (Ω.toFun^[j]) s ≠ t :=
  (Classical.choose_spec (exists_hitStep Ω hs ht)).2.2 j hj1 hjk

theorem iterate_ne_self_of_lt_hitStep (Ω : CyclicPerm α) {s t : α}
    (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) (hst : s ≠ t)
    {d : ℕ} (hd1 : 1 ≤ d) (hdk : d < Ω.hitStep hs ht) :
    (Ω.toFun^[d]) s ≠ s := by
  intro heq
  have hmul : ∀ q : ℕ, (Ω.toFun^[d * q]) s = s := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, heq]
  have hrem : (Ω.toFun^[(Ω.hitStep hs ht) % d]) s = t := by
    trans (Ω.toFun^[Ω.hitStep hs ht]) s
    · conv_rhs => rw [← Nat.div_add_mod (Ω.hitStep hs ht) d, add_comm]
      rw [Function.iterate_add_apply, hmul]
    · exact Ω.iterate_hitStep hs ht
  have hmod_lt : (Ω.hitStep hs ht) % d < d := Nat.mod_lt _ (by omega)
  rcases Nat.eq_zero_or_pos ((Ω.hitStep hs ht) % d) with h0 | hpos
  · rw [h0, Function.iterate_zero_apply] at hrem
    exact hst hrem
  · exact Ω.iterate_ne_of_lt_hitStep hs ht hpos (by omega) hrem

theorem iterate_inj_le_hitStep (Ω : CyclicPerm α) {s t : α}
    (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) (hst : s ≠ t)
    {i j : ℕ} (hi : i ≤ Ω.hitStep hs ht) (hj : j ≤ Ω.hitStep hs ht)
    (heq : (Ω.toFun^[i]) s = (Ω.toFun^[j]) s) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hiter : (Ω.toFun^[i]) ((Ω.toFun^[j - i]) s) = (Ω.toFun^[i]) s := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt), heq]
    have hsub_eq : (Ω.toFun^[j - i]) s = s :=
      Ω.injOn_iterate i (Ω.iterate_mem (j - i) hs) hs hiter
    by_cases hji_eq : j - i = Ω.hitStep hs ht
    · rw [hji_eq, Ω.iterate_hitStep hs ht] at hsub_eq
      exact hst hsub_eq.symm
    · exact Ω.iterate_ne_self_of_lt_hitStep hs ht hst (by omega) (by omega) hsub_eq
  · rfl
  · exfalso
    have hiter : (Ω.toFun^[j]) ((Ω.toFun^[i - j]) s) = (Ω.toFun^[j]) s := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt), ← heq]
    have hsub_eq : (Ω.toFun^[i - j]) s = s :=
      Ω.injOn_iterate j (Ω.iterate_mem (i - j) hs) hs hiter
    by_cases hij_eq : i - j = Ω.hitStep hs ht
    · rw [hij_eq, Ω.iterate_hitStep hs ht] at hsub_eq
      exact hst hsub_eq.symm
    · exact Ω.iterate_ne_self_of_lt_hitStep hs ht hst (by omega) (by omega) hsub_eq

/-- For `0 ≤ j₁ < j₂ < j₃ ≤ hitStep Ω hs ht`, `(Ω.toFun^[j₂]) s` lies in the open interval
`Ω.interval ((Ω.toFun^[j₁]) s) ((Ω.toFun^[j₃]) s)`. -/
theorem iterate_mem_interval_of_lt_hitStep (Ω : CyclicPerm α) {s t : α}
    (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) (hst : s ≠ t)
    {j₁ j₂ j₃ : ℕ} (h12 : j₁ < j₂) (h23 : j₂ < j₃) (h3 : j₃ ≤ Ω.hitStep hs ht) :
    ((Ω.toFun^[j₂]) s) ∈ Ω.interval ((Ω.toFun^[j₁]) s) ((Ω.toFun^[j₃]) s) := by
  have h1 : j₁ ≤ Ω.hitStep hs ht := by omega
  have h2 : j₂ ≤ Ω.hitStep hs ht := by omega
  have hne13 : (Ω.toFun^[j₁]) s ≠ (Ω.toFun^[j₃]) s := fun h => by
    have := Ω.iterate_inj_le_hitStep hs ht hst h1 h3 h; omega
  have hne21 : (Ω.toFun^[j₂]) s ≠ (Ω.toFun^[j₁]) s := fun h => by
    have := Ω.iterate_inj_le_hitStep hs ht hst h2 h1 h; omega
  have hne23 : (Ω.toFun^[j₂]) s ≠ (Ω.toFun^[j₃]) s := fun h => by
    have := Ω.iterate_inj_le_hitStep hs ht hst h2 h3 h; omega
  rw [Ω.mem_interval_iff_firstHitIn
    (Ω.iterate_mem j₁ hs) (Ω.iterate_mem j₃ hs) (Ω.iterate_mem j₂ hs) hne13 hne21 hne23]
  refine ⟨j₂ - j₁, by omega, ?_, by simp, fun d hd1 hdj hd_in => ?_⟩
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  · rw [← Function.iterate_add_apply] at hd_in
    have hdj_le : d + j₁ ≤ Ω.hitStep hs ht := by omega
    simp only [mem_insert_iff, mem_singleton_iff] at hd_in
    rcases hd_in with h | h | h
    · have := Ω.iterate_inj_le_hitStep hs ht hst hdj_le h1 h; omega
    · have := Ω.iterate_inj_le_hitStep hs ht hst hdj_le h2 h; omega
    · have := Ω.iterate_inj_le_hitStep hs ht hst hdj_le h3 h; omega

/-- The list of elements of `Ω.interval s t` in clockwise order from `s` to `t`. -/
noncomputable def intervalList (Ω : CyclicPerm α) {s t : α}
    (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) : List α :=
  (List.range (Ω.hitStep hs ht - 1)).map (fun i => (Ω.toFun^[i + 1]) s)

@[simp]
theorem length_intervalList (Ω : CyclicPerm α) {s t : α} (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) :
    (Ω.intervalList hs ht).length = Ω.hitStep hs ht - 1 := by
  simp [intervalList]

theorem getElem_intervalList (Ω : CyclicPerm α) {s t : α} (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar)
    {i : ℕ} (hi : i < (Ω.intervalList hs ht).length) :
    (Ω.intervalList hs ht)[i]'hi = (Ω.toFun^[i + 1]) s := by
  simp [intervalList]

theorem nodup_intervalList (Ω : CyclicPerm α) {s t : α}
    (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) (hst : s ≠ t) :
    (Ω.intervalList hs ht).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  rw [getElem_intervalList, getElem_intervalList] at heq
  rw [length_intervalList] at hi hj
  have := Ω.iterate_inj_le_hitStep hs ht hst (by omega) (by omega) heq
  omega

theorem mem_intervalList_iff (Ω : CyclicPerm α) {s t : α}
    (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) (hst : s ≠ t) (x : α) :
    x ∈ Ω.intervalList hs ht ↔ x ∈ Ω.interval s t := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [getElem_intervalList]
    rw [length_intervalList] at hi
    have hmem := Ω.iterate_mem_interval_of_lt_hitStep hs ht hst
      (Nat.zero_lt_succ i) (by omega) (le_rfl)
    simpa [Ω.iterate_hitStep hs ht] using hmem
  · intro hx
    have hx_bar : x ∈ Ω.bar := hx.1.1
    have hxs : x ≠ s := fun h => hx.1.2 (by simp [h])
    have hxt : x ≠ t := fun h => hx.1.2 (by simp [h])
    have hhit : Ω.FirstHitIn {s, x, t} s x :=
      (Ω.mem_interval_iff_firstHitIn hs ht hx_bar hst hxs hxt).mp hx
    rcases hhit with ⟨j, hj1, rfl, _, hmin⟩
    have hjk : j < Ω.hitStep hs ht := by
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
      · rw [← heq, Ω.iterate_hitStep hs ht] at hxt
        exact hxt rfl
      · exact hmin (Ω.hitStep hs ht) (Ω.hitStep_ge_one hs ht) hgt
          (by simp [Ω.iterate_hitStep hs ht])
    rw [List.mem_iff_getElem]
    refine ⟨j - 1, ?_, ?_⟩
    · rw [length_intervalList]; omega
    · rw [getElem_intervalList, Nat.sub_add_cancel hj1]

/-- For `a < b < (Ω.intervalList hs ht).length`, `{t, L_W[a]}` crosses `{s, L_W[b]}` in `Ω`. -/
theorem crosses_t_s_intervalList_of_lt (Ω : CyclicPerm α) {s t : α}
    (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) (hst : s ≠ t)
    {a b : ℕ} (hab : a < b) (hb : b < (Ω.intervalList hs ht).length) :
    Ω.Crosses t ((Ω.intervalList hs ht)[a]'(Nat.lt_trans hab hb))
      s ((Ω.intervalList hs ht)[b]'hb) := by
  have ha : a < (Ω.intervalList hs ht).length := Nat.lt_trans hab hb
  rw [getElem_intervalList, getElem_intervalList]
  rw [length_intervalList] at ha hb
  have ha_in_sb : (Ω.toFun^[a + 1]) s ∈ Ω.interval s ((Ω.toFun^[b + 1]) s) :=
    Ω.iterate_mem_interval_of_lt_hitStep hs ht hst (j₁ := 0) (j₂ := a + 1) (j₃ := b + 1)
      (Nat.zero_lt_succ a) (by omega) (by omega)
  have hb_in_st : (Ω.toFun^[b + 1]) s ∈ Ω.interval s t := by
    have h := Ω.iterate_mem_interval_of_lt_hitStep hs ht hst
      (j₁ := 0) (j₂ := b + 1) (j₃ := Ω.hitStep hs ht) (Nat.zero_lt_succ b) (by omega) (le_rfl)
    rwa [Function.iterate_zero_apply, Ω.iterate_hitStep hs ht] at h
  exact (Ω.crosses_iff_interval.mpr (Or.inr ⟨ha_in_sb, Ω.mem_interval_rotate_left hb_in_st⟩)).symm

/-- For `a < b < c < (Ω.intervalList hs ht).length`, `{t, L_W[b]}` crosses `{L_W[a], L_W[c]}` in
`Ω`. -/
theorem crosses_t_intervalList_of_lt (Ω : CyclicPerm α) {s t : α}
    (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) (hst : s ≠ t)
    {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < (Ω.intervalList hs ht).length) :
    Ω.Crosses t ((Ω.intervalList hs ht)[b]'(Nat.lt_trans hbc hc))
      ((Ω.intervalList hs ht)[a]'(Nat.lt_trans (Nat.lt_trans hab hbc) hc))
      ((Ω.intervalList hs ht)[c]'hc) := by
  have ha : a < (Ω.intervalList hs ht).length := Nat.lt_trans (Nat.lt_trans hab hbc) hc
  have hb : b < (Ω.intervalList hs ht).length := Nat.lt_trans hbc hc
  rw [getElem_intervalList, getElem_intervalList, getElem_intervalList]
  rw [length_intervalList] at ha hb hc
  have hb_in_ac : (Ω.toFun^[b + 1]) s ∈ Ω.interval ((Ω.toFun^[a + 1]) s) ((Ω.toFun^[c + 1]) s) :=
    Ω.iterate_mem_interval_of_lt_hitStep hs ht hst (j₁ := a + 1) (j₂ := b + 1) (j₃ := c + 1)
      (by omega) (by omega) (by omega)
  have hc_in_at : (Ω.toFun^[c + 1]) s ∈ Ω.interval ((Ω.toFun^[a + 1]) s) t := by
    have h := Ω.iterate_mem_interval_of_lt_hitStep hs ht hst
      (j₁ := a + 1) (j₂ := c + 1) (j₃ := Ω.hitStep hs ht) (by omega) (by omega) (le_rfl)
    rwa [Ω.iterate_hitStep hs ht] at h
  exact (Ω.crosses_iff_interval.mpr (Or.inr ⟨hb_in_ac, Ω.mem_interval_rotate_left hc_in_at⟩)).symm

/-- For `a < b < c < d < (Ω.intervalList hs ht).length`, `{L_W[a], L_W[c]}` crosses
`{L_W[b], L_W[d]}` in `Ω`. -/
theorem crosses_intervalList_of_lt (Ω : CyclicPerm α) {s t : α}
    (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) (hst : s ≠ t)
    {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < (Ω.intervalList hs ht).length) :
    Ω.Crosses
      ((Ω.intervalList hs ht)[a]'(by omega))
      ((Ω.intervalList hs ht)[c]'(by omega))
      ((Ω.intervalList hs ht)[b]'(by omega))
      ((Ω.intervalList hs ht)[d]'hd) := by
  have hd' : d < Ω.hitStep hs ht - 1 := by rwa [length_intervalList] at hd
  rw [getElem_intervalList, getElem_intervalList, getElem_intervalList, getElem_intervalList]
  have hb_in_ac : (Ω.toFun^[b + 1]) s ∈ Ω.interval ((Ω.toFun^[a + 1]) s) ((Ω.toFun^[c + 1]) s) :=
    Ω.iterate_mem_interval_of_lt_hitStep hs ht hst (by omega) (by omega) (by omega)
  have hc_in_ad : (Ω.toFun^[c + 1]) s ∈ Ω.interval ((Ω.toFun^[a + 1]) s) ((Ω.toFun^[d + 1]) s) :=
    Ω.iterate_mem_interval_of_lt_hitStep hs ht hst (by omega) (by omega) (by omega)
  have hd_in_ca : (Ω.toFun^[d + 1]) s ∈ Ω.interval ((Ω.toFun^[c + 1]) s) ((Ω.toFun^[a + 1]) s) :=
    Ω.mem_interval_rotate_left hc_in_ad
  exact Ω.crosses_iff_interval.mpr (Or.inl ⟨hb_in_ac, hd_in_ca⟩)

end CyclicPerm

/-! ## Splitting `G \ V(P)` into `H₁` and `H₂` Along an Induced Path `P` -/

/-- For a subgraph `P` of `G` and a vertex set `W`, `splitSide G P W` is the union of those
components of `G \ V(P)` of which some vertex belongs to `W`
(Graph Minors IX, (2.4), page 45: "For $i = 1, 2$, let $H_i$ be the union of those components of
$G \setminus V(P)$ of which some vertex is in $W_i$"). -/
def splitSide (G P : Graph α β) (W : Set α) : Graph α β :=
  (deleteVertices G V(P)).induce
    {v ∈ V(deleteVertices G V(P)) | (W ∩ V(reachableComponent (deleteVertices G V(P)) v)).Nonempty}

@[simp]
theorem vertexSet_splitSide (G P : Graph α β) (W : Set α) :
    V(splitSide G P W) =
      {v ∈ V(deleteVertices G V(P)) | (W ∩ V(reachableComponent (deleteVertices G V(P))
          v)).Nonempty} :=
  rfl

theorem splitSide_le_deleteVertices (G P : Graph α β) (W : Set α) :
    splitSide G P W ≤ deleteVertices G V(P) :=
  (deleteVertices G V(P)).induce_le fun _ hv => hv.1

theorem splitSide_le (G P : Graph α β) (W : Set α) :
    splitSide G P W ≤ G :=
  (splitSide_le_deleteVertices G P W).trans (deleteVertices_le G V(P))

theorem disjoint_vertexSet_splitSide_P (G P : Graph α β) (W : Set α) :
    Disjoint V(splitSide G P W) V(P) := by
  rw [disjoint_left]
  intro v hv hvP
  exact hv.1.2 hvP

theorem mem_vertexSet_splitSide_of_mem_W {G P : Graph α β} {W : Set α} {w : α}
    (hwG : w ∈ V(G)) (hwP : w ∉ V(P)) (hwW : w ∈ W) :
    w ∈ V(splitSide G P W) := by
  have hw_del : w ∈ V(deleteVertices G V(P)) := ⟨hwG, hwP⟩
  exact ⟨hw_del, ⟨w, hwW, self_mem_reachableComponent hw_del⟩⟩

theorem isClosedSubgraph_splitSide_deleteVertices (G P : Graph α β) (W : Set α) :
    splitSide G P W ≤c deleteVertices G V(P) := by
  refine IsClosedSubgraph.mk' (splitSide_le_deleteVertices G P W) fun e x hinc hx => ?_
  obtain ⟨y, hxy⟩ := hinc
  have hx_del : x ∈ V(deleteVertices G V(P)) := hx.1
  have hy_del : y ∈ V(deleteVertices G V(P)) := hxy.right_mem
  have hcomp_eq : reachableComponent (deleteVertices G V(P)) x =
      reachableComponent (deleteVertices G V(P)) y := by
    refine isGraphComponent_eq_of_mem_inter
      (isGraphComponent_reachableComponent hx_del)
      (isGraphComponent_reachableComponent hy_del)
      ⟨y, ?_, self_mem_reachableComponent hy_del⟩
    exact (mem_graphComponent_iff_of_isLink
      (isGraphComponent_reachableComponent hx_del) hxy).mp (self_mem_reachableComponent hx_del)
  have hy_in : y ∈ V(splitSide G P W) := ⟨hy_del, hcomp_eq ▸ hx.2⟩
  exact ⟨x, y, hxy, hx, hy_in⟩

theorem mem_splitSide_iff_of_deleteVertices_isLink {G P : Graph α β} {W : Set α}
    {e : β} {x y : α} (hxy : (deleteVertices G V(P)).IsLink e x y) :
    x ∈ V(splitSide G P W) ↔ y ∈ V(splitSide G P W) :=
  (isClosedSubgraph_splitSide_deleteVertices G P W).mem_iff_of_isLink hxy

/-- Every vertex `v ∈ V(splitSide G P W)` has a walk in `splitSide G P W` to some vertex `w ∈ W`. -/
theorem exists_walk_in_splitSide_to_W {G P : Graph α β} {W : Set α} {v : α}
    (hv : v ∈ V(splitSide G P W)) :
    ∃ w ∈ W ∩ V(splitSide G P W), Nonempty (GraphWalk (splitSide G P W) v w) := by
  rcases hv with ⟨hv_del, w, hwW, hw_reach⟩
  have hcomp_v := isGraphComponent_reachableComponent hv_del
  have hle_split : reachableComponent (deleteVertices G V(P)) v ≤ splitSide G P W := by
    have hsubV : V(reachableComponent (deleteVertices G V(P)) v) ⊆ V(splitSide G P W) := by
      intro u hu
      have hu_del : u ∈ V(deleteVertices G V(P)) := (reachableComponent_le _ _).vertexSet_mono hu
      have hcomp_eq : reachableComponent (deleteVertices G V(P)) u =
          reachableComponent (deleteVertices G V(P)) v :=
        isGraphComponent_eq_of_mem_inter (isGraphComponent_reachableComponent hu_del) hcomp_v
          ⟨u, self_mem_reachableComponent hu_del, hu⟩
      exact ⟨hu_del, hcomp_eq.symm ▸ ⟨w, hwW, hw_reach⟩⟩
    rw [(Compatible.of_le_le (reachableComponent_le _ _)
        (splitSide_le_deleteVertices G P W)).le_iff]
    refine ⟨hsubV, fun e he => ?_⟩
    obtain ⟨x, y, hxy⟩ := (reachableComponent (deleteVertices G V(P))
        v).exists_isLink_of_mem_edgeSet he
    exact ⟨x, y, hxy.mono (reachableComponent_le _ _), hsubV hxy.left_mem, hsubV hxy.right_mem⟩
  obtain ⟨W_vw⟩ := hcomp_v.2.1.2 v (self_mem_reachableComponent hv_del) w hw_reach
  obtain ⟨W_vw', _, _⟩ := exists_walk_up_of_le hle_split W_vw
  exact ⟨w, ⟨hwW, hle_split.vertexSet_mono hw_reach⟩, ⟨W_vw'⟩⟩

/-- **Graph Minors IX, (2.4)** (page 45):
"Put $W_1 = \Omega(s, t)$ and $W_2 = \Omega(t, s)$. For $i = 1, 2$, let $H_i$ be the union of those
components of $G \setminus V(P)$ of which some vertex is in $W_i$. Then
$H_1 \cup H_2 = G \setminus V(P)$ since $Z$ catches $G \setminus V(P)$." -/
theorem lemma_2_4_H1_union_H2 (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hcatch : Catches (S.Ω.bar \ {s, t}) (deleteVertices S.G V(P))) :
    subgraphUnion (deleteVertices S.G V(P))
      (splitSide S.G P (S.Ω.interval s t))
      (splitSide S.G P (S.Ω.interval t s)) = deleteVertices S.G V(P) := by
  let K := deleteVertices S.G V(P)
  let H₁ := splitSide S.G P (S.Ω.interval s t)
  let H₂ := splitSide S.G P (S.Ω.interval t s)
  have h₁ : H₁ ≤ K := splitSide_le_deleteVertices S.G P (S.Ω.interval s t)
  have h₂ : H₂ ≤ K := splitSide_le_deleteVertices S.G P (S.Ω.interval t s)
  have hV_eq : V(H₁) ∪ V(H₂) = V(K) := by
    refine Subset.antisymm (union_subset h₁.vertexSet_mono h₂.vertexSet_mono) fun v hv => ?_
    obtain ⟨z, hzZ, hzv⟩ := hcatch.2 (reachableComponent K v)
        (isGraphComponent_reachableComponent hv)
    rw [ ← S.Ω.interval_union_interval_swap hs ht hst] at hzZ
    rcases hzZ with hz1 | hz2
    · exact Or.inl ⟨hv, ⟨z, hz1, hzv⟩⟩
    · exact Or.inr ⟨hv, ⟨z, hz2, hzv⟩⟩
  refine (Compatible.of_le_le (subgraphUnion_le h₁ h₂) le_rfl).ext ?_ ?_
  · rw [vertexSet_subgraphUnion, hV_eq]
  · rw [edgeSet_subgraphUnion h₁ h₂]
    refine Subset.antisymm (union_subset h₁.edgeSet_mono h₂.edgeSet_mono) fun e he => ?_
    obtain ⟨x, y, hxy⟩ := K.exists_isLink_of_mem_edgeSet he
    have hx_in : x ∈ V(H₁) ∪ V(H₂) := hV_eq.symm ▸ hxy.left_mem
    rcases hx_in with hx₁ | hx₂
    · have hy₁ : y ∈ V(H₁) := (mem_splitSide_iff_of_deleteVertices_isLink hxy).mp hx₁
      exact Or.inl ⟨x, y, hxy, hx₁, hy₁⟩
    · have hy₂ : y ∈ V(H₂) := (mem_splitSide_iff_of_deleteVertices_isLink hxy).mp hx₂
      exact Or.inr ⟨x, y, hxy, hx₂, hy₂⟩

/-- **Graph Minors IX, (2.4)** (page 45):
"Moreover, $H_1 \cap H_2$ is null, since $(G, \Omega)$ has no cross." -/
theorem lemma_2_4_H1_disjoint_H2 (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂) :
    Disjoint V(splitSide S.G P (S.Ω.interval s t)) V(splitSide S.G P (S.Ω.interval t s)) ∧
      Disjoint E(splitSide S.G P (S.Ω.interval s t)) E(splitSide S.G P (S.Ω.interval t s)) := by
  have hdisjV :
      Disjoint V(splitSide S.G P (S.Ω.interval s t)) V(splitSide S.G P (S.Ω.interval t s)) := by
    rw [disjoint_left]
    intro v hv₁ hv₂
    rcases hv₁ with ⟨hv_del, w₁, hw₁_int, hw₁_reach⟩
    rcases hv₂ with ⟨_, w₂, hw₂_int, hw₂_reach⟩
    have hcomp := isGraphComponent_reachableComponent hv_del
    obtain ⟨W_12⟩ := hcomp.2.1.2 w₁ hw₁_reach w₂ hw₂_reach
    obtain ⟨W_K, hs_K, _⟩ := exists_walk_up_of_le (reachableComponent_le _ _) W_12
    obtain ⟨W_G, hs_G, _⟩ := exists_walk_up_of_le (deleteVertices_le S.G V(P)) W_K
    obtain ⟨Q, hQ, hVQ, _⟩ := exists_isGraphPathWithEnds_of_walk W_G
    have hdisj_PQ : Disjoint V(P) V(Q) := by
      rw [disjoint_right]
      intro u huQ huP
      have hu_supp : u ∈ W_12.support := by
        have := hVQ huQ
        rwa [mem_ofPred_eq, hs_G, hs_K] at this
      have hu_del : u ∈ V(deleteVertices S.G V(P)) :=
        (reachableComponent_le _ _).vertexSet_mono (W_12.mem_vertexSet_of_mem_support hu_supp)
      exact hu_del.2 huP
    have hcross_ends : S.Ω.Crosses s t w₁ w₂ :=
      S.Ω.crosses_iff_interval.mpr (Or.inl ⟨hw₁_int, hw₂_int⟩)
    have hw₁_ne_w₂ : w₁ ≠ w₂ := hcross_ends.ne_ends.2
    exact hnocross ⟨P, Q, hdisj_PQ, s, t, w₁, w₂,
      ⟨hP, hst, hs, ht⟩, ⟨hQ, hw₁_ne_w₂, hw₁_int.1.1, hw₂_int.1.1⟩, hcross_ends⟩
  refine ⟨hdisjV, disjoint_left.mpr fun e he₁ he₂ => ?_⟩
  obtain ⟨x, _, hxy₁⟩ := (splitSide S.G P (S.Ω.interval s t)).exists_isLink_of_mem_edgeSet he₁
  have hxy₂ := ((splitSide_le S.G P (S.Ω.interval t s)).isLink_iff he₂).mpr
    (hxy₁.mono (splitSide_le S.G P (S.Ω.interval s t)))
  exact disjoint_left.mp hdisjV hxy₁.left_mem hxy₂.left_mem

/-- No edge of `S.G` has one endpoint in `V(H₁)` and the other in `V(H₂)` when `(G, Ω)` has no
cross. -/
theorem no_link_between_splitSides (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂)
    {e : β} {x y : α} (hxy : S.G.IsLink e x y)
    (hx : x ∈ V(splitSide S.G P (S.Ω.interval s t)))
    (hy : y ∈ V(splitSide S.G P (S.Ω.interval t s))) : False := by
  have hxy_del : (deleteVertices S.G V(P)).IsLink e x y :=
    (deleteVertices_isLink S.G V(P)).mpr ⟨hxy, hx.1.2, hy.1.2⟩
  have hy₁ : y ∈ V(splitSide S.G P (S.Ω.interval s t)) :=
    (mem_splitSide_iff_of_deleteVertices_isLink hxy_del).mp hx
  exact disjoint_left.mp (lemma_2_4_H1_disjoint_H2 S hs ht hst hP hnocross).1 hy₁ hy

/-! ## Construction of `(G₁, Ω₁)` and Basic Structural Properties -/

/-- Canonical simple walk of `P` from `t` to `s` for a path `P` in `G` with ends `s, t`. -/
noncomputable def pathWalkTS {G P : Graph α β} {s t : α}
    (hP : IsGraphPathWithEnds G P s t) : GraphWalk P t s :=
  Classical.choose hP.symm.2

theorem isSimple_pathWalkTS {G P : Graph α β} {s t : α}
    (hP : IsGraphPathWithEnds G P s t) : (pathWalkTS hP).IsSimple :=
  (Classical.choose_spec hP.symm.2).1

theorem vertexSet_eq_support_pathWalkTS {G P : Graph α β} {s t : α}
    (hP : IsGraphPathWithEnds G P s t) :
    V(P) = {x | x ∈ (pathWalkTS hP).support} :=
  (Classical.choose_spec hP.symm.2).2.1

theorem edgeSet_eq_edges_pathWalkTS {G P : Graph α β} {s t : α}
    (hP : IsGraphPathWithEnds G P s t) :
    E(P) = {e | e ∈ (pathWalkTS hP).edges} :=
  (Classical.choose_spec hP.symm.2).2.2

theorem walkSubgraph_pathWalkTS {G P : Graph α β} {s t : α}
    (hP : IsGraphPathWithEnds G P s t) :
    walkSubgraph (pathWalkTS hP) = P := by
  refine (Compatible.of_le_le (walkSubgraph_le (pathWalkTS hP)) le_rfl).ext ?_ ?_
  · rw [vertexSet_walkSubgraph, vertexSet_eq_support_pathWalkTS]
  · rw [edgeSet_walkSubgraph, edgeSet_eq_edges_pathWalkTS]

theorem support_getElem_last {G : Graph α β} {u v : α} (W : GraphWalk G u v) :
    W.support[W.support.length - 1]'(by cases W <;> simp) = v := by
  induction W with
  | nil _ => rfl
  | @cons u w v e hlink W' ih =>
    have hpos : 0 < W'.support.length := by cases W' <;> simp
    have hidx : (u :: W'.support).length - 1 = (W'.support.length - 1) + 1 := by
      simp only [List.length_cons]
      omega
    trans (u :: W'.support)[(W'.support.length - 1) + 1]'(by simp; omega)
    · congr 1
    · simpa using ih

/-- The concatenated clockwise list `(pathWalkTS hP).support ++ S.Ω.intervalList hs ht`
defining `Ω₁`. -/
noncomputable def splitList (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hP : IsGraphPathWithEnds S.G P s t) : List α :=
  (pathWalkTS hP).support ++ S.Ω.intervalList hs ht

theorem splitList_ne_nil (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hP : IsGraphPathWithEnds S.G P s t) :
    splitList S hs ht hP ≠ [] := by
  apply List.append_ne_nil_of_left_ne_nil
  cases pathWalkTS hP <;> simp

theorem nodup_splitList (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar) :
    (splitList S hs ht hP).Nodup := by
  rw [splitList, List.nodup_append]
  refine ⟨isSimple_pathWalkTS hP, S.Ω.nodup_intervalList hs ht hst, fun x hx y hy hxy => ?_⟩
  subst hxy
  have hxP : x ∈ V(P) := by rw [vertexSet_eq_support_pathWalkTS hP]; exact hx
  have hxW : x ∈ S.Ω.interval s t := (S.Ω.mem_intervalList_iff hs ht hst x).mp hy
  exact disjoint_left.mp hP_bar ⟨hxP, hxW.1.2⟩ hxW.1.1

/-- The cyclic permutation `Ω₁` on `W₁ ∪ V(P)` from `(2.4)` (page 45). -/
noncomputable def splitCyclicPerm (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar) : CyclicPerm α :=
  CyclicPerm.ofNodupList (splitList S hs ht hP)
    (nodup_splitList S hs ht hst hP hP_bar) (splitList_ne_nil S hs ht hP)

@[simp]
theorem splitCyclicPerm_bar (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar) :
    (splitCyclicPerm S hs ht hst hP hP_bar).bar = S.Ω.interval s t ∪ V(P) := by
  ext x
  simp only [splitCyclicPerm, CyclicPerm.ofNodupList_bar, splitList, List.mem_append,
    S.Ω.mem_intervalList_iff hs ht hst, vertexSet_eq_support_pathWalkTS hP, mem_union,
    mem_ofPred_eq, or_comm]

theorem splitCyclicPerm_isClockwiseSeq_pathWalkTS (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar) :
    (splitCyclicPerm S hs ht hst hP hP_bar).IsClockwiseSeq (pathWalkTS hP).support :=
  CyclicPerm.ofNodupList_isClockwiseSeq_prefix
    (nodup_splitList S hs ht hst hP hP_bar)
    (by cases pathWalkTS hP <;> simp)

/-- The graph `G₁ = (G \ E(P)) \ V(H₂)` from `(2.4)` (page 45). -/
def splitGraph (S : Society α β) (P : Graph α β) (s t : α) : Graph α β :=
  deleteVertices (S.G.restrict (E(S.G) \ E(P))) V(splitSide S.G P (S.Ω.interval t s))

theorem splitGraph_le (S : Society α β) (P : Graph α β) (s t : α) :
    splitGraph S P s t ≤ S.G :=
  (deleteVertices_le _ _).trans restrict_le

@[simp]
theorem vertexSet_splitGraph (S : Society α β) (P : Graph α β) (s t : α) :
    V(splitGraph S P s t) = V(S.G) \ V(splitSide S.G P (S.Ω.interval t s)) :=
  rfl

theorem splitGraph_isLink_iff (S : Society α β) (P : Graph α β) (s t : α) {e : β} {x y : α} :
    (splitGraph S P s t).IsLink e x y ↔
      S.G.IsLink e x y ∧ e ∉ E(P) ∧
      x ∉ V(splitSide S.G P (S.Ω.interval t s)) ∧
      y ∉ V(splitSide S.G P (S.Ω.interval t s)) := by
  unfold splitGraph
  rw [deleteVertices_isLink, restrict_isLink, mem_sdiff]
  refine ⟨fun ⟨⟨⟨_, heP⟩, hxy⟩, hx, hy⟩ => ⟨hxy, heP, hx, hy⟩,
    fun ⟨hxy, heP, hx, hy⟩ => ⟨⟨⟨hxy.edge_mem, heP⟩, hxy⟩, hx, hy⟩⟩

theorem edgeSet_splitGraph_subset (S : Society α β) (P : Graph α β) (s t : α) :
    E(splitGraph S P s t) ⊆ E(S.G) \ E(P) := by
  intro e he
  obtain ⟨x, y, hxy⟩ := (splitGraph S P s t).exists_isLink_of_mem_edgeSet he
  rw [splitGraph_isLink_iff] at hxy
  exact ⟨hxy.1.edge_mem, hxy.2.1⟩

/-- The society `(G₁, Ω₁)` from `(2.4)` (page 45). -/
noncomputable def splitSociety (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂) : Society α β where
  G := splitGraph S P s t
  Ω := splitCyclicPerm S hs ht hst hP hP_bar
  bar_subset := by
    rw [splitCyclicPerm_bar, vertexSet_splitGraph]
    rintro x (hxW₁ | hxP)
    · refine ⟨S.bar_subset hxW₁.1.1, fun hxH₂ => ?_⟩
      have hxH₁ : x ∈ V(splitSide S.G P (S.Ω.interval s t)) :=
        mem_vertexSet_splitSide_of_mem_W (S.bar_subset hxW₁.1.1)
          (fun hxP => disjoint_left.mp hP_bar ⟨hxP, hxW₁.1.2⟩ hxW₁.1.1) hxW₁
      exact disjoint_left.mp (lemma_2_4_H1_disjoint_H2 S hs ht hst hP hnocross).1 hxH₁ hxH₂
    · exact ⟨hP.1.vertexSet_mono hxP, fun hxH₂ => hxH₂.1.2 hxP⟩
  finite_V := S.finite_V.subset (splitGraph_le S P s t).vertexSet_mono
  finite_E := S.finite_E.subset (splitGraph_le S P s t).edgeSet_mono

theorem vertexSet_splitGraph_eq_union (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hcatch : Catches (S.Ω.bar \ {s, t}) (deleteVertices S.G V(P)))
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂) :
    V(splitGraph S P s t) = V(P) ∪ V(splitSide S.G P (S.Ω.interval s t)) := by
  have hunion := congrArg Graph.vertexSet (lemma_2_4_H1_union_H2 S hs ht hst hcatch)
  change V(splitSide S.G P (S.Ω.interval s t)) ∪ V(splitSide S.G P (S.Ω.interval t s)) =
    V(S.G) \ V(P) at hunion
  have hdisj := (lemma_2_4_H1_disjoint_H2 S hs ht hst hP hnocross).1
  ext x
  simp only [vertexSet_splitGraph, mem_sdiff, mem_union]
  constructor
  · rintro ⟨hxG, hx_not_H₂⟩
    by_cases hxP : x ∈ V(P)
    · exact Or.inl hxP
    · have hx_in : x ∈ V(splitSide S.G P (S.Ω.interval s t)) ∪
          V(splitSide S.G P (S.Ω.interval t s)) := by
        rw [hunion]
        exact ⟨hxG, hxP⟩
      exact Or.inr (hx_in.resolve_right hx_not_H₂)
  · rintro (hxP | hxH₁)
    · exact ⟨hP.1.vertexSet_mono hxP, fun hxH₂ => hxH₂.1.2 hxP⟩
    · exact ⟨hxH₁.1.1, disjoint_left.mp hdisj hxH₁⟩

theorem deleteVertices_splitGraph_eq_splitSide (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hcatch : Catches (S.Ω.bar \ {s, t}) (deleteVertices S.G V(P)))
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂) :
    deleteVertices (splitGraph S P s t) V(P) = splitSide S.G P (S.Ω.interval s t) := by
  have hle1 : deleteVertices (splitGraph S P s t) V(P) ≤ S.G :=
    (deleteVertices_le _ _).trans (splitGraph_le S P s t)
  have hle2 : splitSide S.G P (S.Ω.interval s t) ≤ S.G :=
    splitSide_le S.G P (S.Ω.interval s t)
  have hV_eq : V(deleteVertices (splitGraph S P s t) V(P)) =
      V(splitSide S.G P (S.Ω.interval s t)) := by
    change V(splitGraph S P s t) \ V(P) = V(splitSide S.G P (S.Ω.interval s t))
    rw [vertexSet_splitGraph_eq_union S hs ht hst hP hcatch hnocross]
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨hx, hx_not_P⟩ => hx.resolve_left hx_not_P,
      fun hxH₁ => ⟨Or.inr hxH₁, hxH₁.1.2⟩⟩
  have hdisj := (lemma_2_4_H1_disjoint_H2 S hs ht hst hP hnocross).1
  refine (Compatible.of_le_le hle1 hle2).ext hV_eq ?_
  ext e
  constructor
  · intro he
    obtain ⟨x, y, hxy⟩ := (deleteVertices (splitGraph S P s t) V(P)).exists_isLink_of_mem_edgeSet he
    have hxH₁ : x ∈ V(splitSide S.G P (S.Ω.interval s t)) := hV_eq ▸ hxy.left_mem
    have hyH₁ : y ∈ V(splitSide S.G P (S.Ω.interval s t)) := hV_eq ▸ hxy.right_mem
    rw [deleteVertices_isLink, splitGraph_isLink_iff] at hxy
    have hxy_del : (deleteVertices S.G V(P)).IsLink e x y :=
      (deleteVertices_isLink S.G V(P)).mpr ⟨hxy.1.1, hxy.2.1, hxy.2.2⟩
    exact ⟨x, y, hxy_del, hxH₁, hyH₁⟩
  · intro he
    obtain ⟨x, y, hxy⟩ := (splitSide S.G P (S.Ω.interval s t)).exists_isLink_of_mem_edgeSet he
    have hxH₁ : x ∈ V(splitSide S.G P (S.Ω.interval s t)) := hxy.left_mem
    have hyH₁ : y ∈ V(splitSide S.G P (S.Ω.interval s t)) := hxy.right_mem
    have hxyG : S.G.IsLink e x y := hxy.mono hle2
    have he_not_P : e ∉ E(P) := by
      intro heP
      obtain ⟨u, v, huvP⟩ := P.exists_isLink_of_mem_edgeSet heP
      rcases hxyG.left_eq_or_eq (huvP.mono hP.1) with rfl | rfl
      · exact hxH₁.1.2 huvP.left_mem
      · exact hxH₁.1.2 huvP.right_mem
    have hxy_split : (splitGraph S P s t).IsLink e x y :=
      (splitGraph_isLink_iff S P s t).mpr
        ⟨hxyG, he_not_P, disjoint_left.mp hdisj hxH₁, disjoint_left.mp hdisj hyH₁⟩
    exact ((deleteVertices_isLink (splitGraph S P s t) V(P)).mpr
      ⟨hxy_split, hxH₁.1.2, hyH₁.1.2⟩).edge_mem

/-- **Graph Minors IX, (2.4)** (page 45):
"$(G_1, \Omega_1)$, $(G_2, \Omega_2)$ are 3-connected societies, both with fewer edges than $(G,
\Omega)$."
(Part 1: `|E(G₁)| < |E(G)|`.) -/
theorem lemma_2_4_edgeSet_ncard_lt (S : Society α β) {P : Graph α β} {s t : α}
    (hst : s ≠ t) (hP : IsGraphPathWithEnds S.G P s t) :
    E(splitGraph S P s t).ncard < E(S.G).ncard := by
  obtain ⟨e₀, he₀P⟩ := nonempty_edgeSet_of_isGraphPathWithEnds_ne hP hst
  have he₀G : e₀ ∈ E(S.G) := hP.1.edgeSet_mono he₀P
  have he₀_not : e₀ ∉ E(splitGraph S P s t) :=
    fun h => (edgeSet_splitGraph_subset S P s t h).2 he₀P
  exact ncard_lt_ncard
    ⟨(splitGraph_le S P s t).edgeSet_mono, fun h => he₀_not (h he₀G)⟩ S.finite_E

/-- **Graph Minors IX, (2.4)** (page 45):
"Then $(G_1, \Omega_1)$, $(G_2, \Omega_2)$ are 3-connected societies, both with fewer edges than
$(G, \Omega)$." (Part 2: `(G₁, Ω₁)` is 3-connected.) -/
theorem lemma_2_4_isKConnected_three (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    (_hcatch : Catches (S.Ω.bar \ {s, t}) (deleteVertices S.G V(P)))
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂)
    (hconn : S.IsKConnected 3) :
    (splitSociety S hs ht hst hP hP_bar hnocross).IsKConnected 3 := by
  rintro k hk3 A₁ A₂ ⟨⟨hsep, hbar_A₂⟩, hcard_lt, hVA₂_ne⟩
  let G₁ := splitGraph S P s t
  let H₂ := splitSide S.G P (S.Ω.interval t s)
  have hA₁G : A₁ ≤ S.G := hsep.1.trans (splitGraph_le S P s t)
  have hA₂G : A₂ ≤ S.G := hsep.2.1.trans (splitGraph_le S P s t)
  have hbar₁ : S.Ω.interval s t ∪ V(P) ⊆ V(A₂) := by
    rw [← splitCyclicPerm_bar S hs ht hst hP hP_bar]
    exact hbar_A₂
  have hVP_A₂ : V(P) ⊆ V(A₂) := subset_union_right.trans hbar₁
  have hW₁_A₂ : S.Ω.interval s t ⊆ V(A₂) := subset_union_left.trans hbar₁
  have hdisj_A₁_H₂ : Disjoint V(A₁) V(H₂) := by
    rw [disjoint_left]
    intro x hxA₁ hxH₂
    exact (hsep.1.vertexSet_mono hxA₁).2 hxH₂
  let A₂' : Graph α β := (S.G.induce (V(A₂) ∪ V(H₂))).restrict (E(S.G) \ E(A₁))
  have hVA₂_H₂_sub : V(A₂) ∪ V(H₂) ⊆ V(S.G) :=
    union_subset hA₂G.vertexSet_mono (splitSide_le S.G P (S.Ω.interval t s)).vertexSet_mono
  have hA₂'G : A₂' ≤ S.G := restrict_le.trans (S.G.induce_le hVA₂_H₂_sub)
  have hVA₂' : V(A₂') = V(A₂) ∪ V(H₂) := rfl
  have hsep_S : IsGraphSeparation S.G A₁ A₂' := by
    refine ⟨hA₁G, hA₂'G, ?_, ?_, ?_⟩
    · change V(A₁) ∪ (V(A₂) ∪ V(H₂)) = V(S.G)
      rw [← union_assoc, hsep.2.2.1]
      change (V(S.G) \ V(H₂)) ∪ V(H₂) = V(S.G)
      rw [sdiff_union_self,
        union_eq_self_of_subset_right (splitSide_le S.G P (S.Ω.interval t s)).vertexSet_mono]
    · refine Subset.antisymm (union_subset hA₁G.edgeSet_mono hA₂'G.edgeSet_mono) fun e heG => ?_
      by_cases heA₁ : e ∈ E(A₁)
      · exact Or.inl heA₁
      · right
        obtain ⟨x, y, hxyG⟩ := S.G.exists_isLink_of_mem_edgeSet heG
        have hxy_in : x ∈ V(A₂) ∪ V(H₂) ∧ y ∈ V(A₂) ∪ V(H₂) := by
          by_cases heP : e ∈ E(P)
          · obtain ⟨u, v, huvP⟩ := P.exists_isLink_of_mem_edgeSet heP
            have hxP : x ∈ V(P) := by
              rcases hxyG.left_eq_or_eq (huvP.mono hP.1) with rfl | rfl
              · exact huvP.left_mem
              · exact huvP.right_mem
            have hyP : y ∈ V(P) := by
              rcases hxyG.symm.left_eq_or_eq (huvP.mono hP.1) with rfl | rfl
              · exact huvP.left_mem
              · exact huvP.right_mem
            exact ⟨Or.inl (hVP_A₂ hxP), Or.inl (hVP_A₂ hyP)⟩
          · by_cases hxH₂ : x ∈ V(H₂)
            · refine ⟨Or.inr hxH₂, ?_⟩
              by_cases hyP : y ∈ V(P)
              · exact Or.inl (hVP_A₂ hyP)
              · have hxy_del : (deleteVertices S.G V(P)).IsLink e x y :=
                  (deleteVertices_isLink S.G V(P)).mpr ⟨hxyG, hxH₂.1.2, hyP⟩
                exact Or.inr ((mem_splitSide_iff_of_deleteVertices_isLink hxy_del).mp hxH₂)
            · by_cases hyH₂ : y ∈ V(H₂)
              · refine ⟨?_, Or.inr hyH₂⟩
                by_cases hxP : x ∈ V(P)
                · exact Or.inl (hVP_A₂ hxP)
                · have hyx_del : (deleteVertices S.G V(P)).IsLink e y x :=
                    (deleteVertices_isLink S.G V(P)).mpr ⟨hxyG.symm, hyH₂.1.2, hxP⟩
                  exact Or.inr ((mem_splitSide_iff_of_deleteVertices_isLink hyx_del).mp hyH₂)
              · have hxy_G₁ : G₁.IsLink e x y :=
                  (splitGraph_isLink_iff S P s t).mpr ⟨hxyG, heP, hxH₂, hyH₂⟩
                have he_A₁₂ : e ∈ E(A₁) ∪ E(A₂) := hsep.2.2.2.1 ▸ hxy_G₁.edge_mem
                have heA₂ : e ∈ E(A₂) := he_A₁₂.resolve_left heA₁
                have hxy_A₂ : A₂.IsLink e x y := (hsep.2.1.isLink_iff heA₂).mpr hxy_G₁
                exact ⟨Or.inl hxy_A₂.left_mem, Or.inl hxy_A₂.right_mem⟩
        exact ⟨⟨x, y, hxyG, hxy_in.1, hxy_in.2⟩, heG, heA₁⟩
    · rw [disjoint_left]
      intro e heA₁ heA₂'
      exact heA₂'.2.2 heA₁
  have hbar_A₂' : S.Ω.bar ⊆ V(A₂') := by
    intro z hz
    rw [hVA₂']
    by_cases hzs : z = s
    · subst hzs; exact Or.inl (hVP_A₂ hP.left_mem)
    · by_cases hzt : z = t
      · subst hzt; exact Or.inl (hVP_A₂ hP.right_mem)
      · rcases S.Ω.mem_interval_or_interval_swap hs ht hz hst hzs hzt with hz1 | hz2
        · exact Or.inl (hW₁_A₂ hz1)
        · right
          exact mem_vertexSet_splitSide_of_mem_W (S.bar_subset hz)
            (fun hzP => disjoint_left.mp hP_bar ⟨hzP, by simp [hzs, hzt]⟩ hz) hz2
  have hinter_eq : V(A₁) ∩ V(A₂') = V(A₁) ∩ V(A₂) := by
    rw [hVA₂', inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp hdisj_A₁_H₂, union_empty]
  have hVA₂'_ne : V(A₂') ≠ V(S.G) := by
    intro heq
    apply hVA₂_ne
    refine Subset.antisymm hsep.2.1.vertexSet_mono fun x hxG₁ => ?_
    have hx_in : x ∈ V(A₂) ∪ V(H₂) := by
      rw [← hVA₂', heq]
      exact hxG₁.1
    exact hx_in.resolve_right hxG₁.2
  exact hconn k hk3 A₁ A₂' ⟨⟨hsep_S, hbar_A₂'⟩, hinter_eq ▸ hcard_lt, hVA₂'_ne⟩

/-! ## Shrinking Crosses and Indexing `splitList` -/

/-- If `{a₁, b₁}` crosses `{a₂, b₂}` in `Ω` and `z ∈ Ω.bar \ {a₁, b₁, a₂, b₂}`, then either
`{a₁, z}` crosses `{a₂, b₂}` or `{z, b₁}` crosses `{a₂, b₂}`. -/
theorem CyclicPerm.crosses_split_at (Ω : CyclicPerm α) {a₁ b₁ a₂ b₂ z : α}
    (hcross : Ω.Crosses a₁ b₁ a₂ b₂) (hz_bar : z ∈ Ω.bar)
    (hza₁ : z ≠ a₁) (hzb₁ : z ≠ b₁) (hza₂ : z ≠ a₂) (hzb₂ : z ≠ b₂) :
    Ω.Crosses a₁ z a₂ b₂ ∨ Ω.Crosses z b₁ a₂ b₂ := by
  have hsplit : ∀ {u v : α}, Ω.Crosses u v a₂ b₂ → z ∈ Ω.interval u v →
      Ω.Crosses u z a₂ b₂ ∨ Ω.Crosses z v a₂ b₂ := by
    intro u v hc hz_uv
    have hv_zu : v ∈ Ω.interval z u := Ω.mem_interval_rotate_left hz_uv
    have hu_vz : u ∈ Ω.interval v z := Ω.mem_interval_rotate_right hz_uv
    have hsub_zu : Ω.interval v u ⊆ Ω.interval z u := Ω.interval_subset_interval_right hv_zu
    have hsub_vz : Ω.interval v u ⊆ Ω.interval v z := Ω.interval_subset_interval_left hu_vz
    have hunion := Ω.interval_eq_union_of_mem hz_uv
    rw [Ω.crosses_iff_interval] at hc
    rcases hc with ⟨hx_uv, hy_vu⟩ | ⟨hy_uv, hx_vu⟩
    · rw [hunion] at hx_uv
      rcases hx_uv with (hx_uz | hxz) | hx_zv
      · exact Or.inl (Ω.crosses_iff_interval.mpr (Or.inl ⟨hx_uz, hsub_zu hy_vu⟩))
      · rw [mem_singleton_iff] at hxz
        exact (hza₂ hxz.symm).elim
      · exact Or.inr (Ω.crosses_iff_interval.mpr (Or.inl ⟨hx_zv, hsub_vz hy_vu⟩))
    · rw [hunion] at hy_uv
      rcases hy_uv with (hy_uz | hyz) | hy_zv
      · exact Or.inl (Ω.crosses_iff_interval.mpr (Or.inr ⟨hy_uz, hsub_zu hx_vu⟩))
      · rw [mem_singleton_iff] at hyz
        exact (hzb₂ hyz.symm).elim
      · exact Or.inr (Ω.crosses_iff_interval.mpr (Or.inr ⟨hy_zv, hsub_vz hx_vu⟩))
  have ha₁_bar : a₁ ∈ Ω.bar := by
    rcases Ω.crosses_iff_interval.mp hcross with ⟨h, _⟩ | ⟨h, _⟩ <;>
      exact (Ω.isClockwise3_iff.mp h.2).2.2.2.1
  have hb₁_bar : b₁ ∈ Ω.bar := by
    rcases Ω.crosses_iff_interval.mp hcross with ⟨h, _⟩ | ⟨h, _⟩ <;>
      exact (Ω.isClockwise3_iff.mp h.2).2.2.2.2.2.1
  rcases Ω.mem_interval_or_interval_swap ha₁_bar hb₁_bar hz_bar hcross.ne_ends.1 hza₁ hzb₁ with
    hz_ab | hz_ba
  · exact hsplit hcross hz_ab
  · rcases hsplit hcross.swap_left hz_ba with h1 | h2
    · exact Or.inr h1.swap_left
    · exact Or.inl h2.swap_left

/-- Any path `Q₁` in `S'.G` from `a₁` to `b₁` whose ends cross `{a₂, b₂}` (with `a₂, b₂ ∉ V(Q₁)`)
contains a subpath `Q₁' ≤ Q₁` with ends `a₁', b₁' ∈ S'.Ω.bar` that still cross `{a₂, b₂}` and has
`V(Q₁') ∩ S'.Ω.bar = {a₁', b₁'}`. -/
theorem Society.exists_subpath_crosses_disjoint_bar (S' : Society α β)
    {Q₁ : Graph α β} {a₁ b₁ a₂ b₂ : α}
    (hQ₁ : IsGraphPathWithEnds S'.G Q₁ a₁ b₁)
    (ha₂_not : a₂ ∉ V(Q₁)) (hb₂_not : b₂ ∉ V(Q₁))
    (hcross : S'.Ω.Crosses a₁ b₁ a₂ b₂) :
    ∃ Q₁' : Graph α β, ∃ a₁' b₁' : α,
      Q₁' ≤ Q₁ ∧
      IsGraphPathWithEnds S'.G Q₁' a₁' b₁' ∧
      V(Q₁') ∩ S'.Ω.bar = {a₁', b₁'} ∧
      S'.Ω.Crosses a₁' b₁' a₂ b₂ := by
  classical
  have hind : ∀ (n : ℕ) {P : Graph α β} {u v : α},
      P ≤ Q₁ → IsGraphPathWithEnds S'.G P u v → V(P).ncard = n →
      S'.Ω.Crosses u v a₂ b₂ →
      ∃ Q₁' : Graph α β, ∃ a₁' b₁' : α,
        Q₁' ≤ P ∧
        IsGraphPathWithEnds S'.G Q₁' a₁' b₁' ∧
        V(Q₁') ∩ S'.Ω.bar = {a₁', b₁'} ∧
        S'.Ω.Crosses a₁' b₁' a₂ b₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro P u v hPQ₁ hP hcard hc
      by_cases hhit : ∃ z ∈ V(P) ∩ S'.Ω.bar, z ≠ u ∧ z ≠ v
      · obtain ⟨z, ⟨hzP, hz_bar⟩, hzu, hzv⟩ := hhit
        have hza₂ : z ≠ a₂ := fun h => ha₂_not (h ▸ hPQ₁.vertexSet_mono hzP)
        have hzb₂ : z ≠ b₂ := fun h => hb₂_not (h ▸ hPQ₁.vertexSet_mono hzP)
        obtain ⟨P₁, P₂, hP₁P, hP₂P, hpath₁, hpath₂, _, hinter, _⟩ := hP.exists_split_at hzP
        have hv_not_P₁ : v ∉ V(P₁) := by
          intro hv₁
          have : v ∈ V(P₁) ∩ V(P₂) := ⟨hv₁, hpath₂.right_mem⟩
          rw [hinter, mem_singleton_iff] at this
          exact hzv this.symm
        have hu_not_P₂ : u ∉ V(P₂) := by
          intro hu₂
          have : u ∈ V(P₁) ∩ V(P₂) := ⟨hpath₁.left_mem, hu₂⟩
          rw [hinter, mem_singleton_iff] at this
          exact hzu this.symm
        have hlt₁ : V(P₁).ncard < n := by
          rw [← hcard]
          exact ncard_lt_ncard ⟨hP₁P.vertexSet_mono, fun h => hv_not_P₁ (h hP.right_mem)⟩
            hP.vertexSet_finite
        have hlt₂ : V(P₂).ncard < n := by
          rw [← hcard]
          exact ncard_lt_ncard ⟨hP₂P.vertexSet_mono, fun h => hu_not_P₂ (h hP.left_mem)⟩
            hP.vertexSet_finite
        rcases S'.Ω.crosses_split_at hc hz_bar hzu hzv hza₂ hzb₂ with hc₁ | hc₂
        · obtain ⟨Q', a', b', hQ'P₁, hQ', hQ'_bar, hc'⟩ :=
            ih V(P₁).ncard hlt₁ (hP₁P.trans hPQ₁) (hpath₁.mono hP.le) rfl hc₁
          exact ⟨Q', a', b', hQ'P₁.trans hP₁P, hQ', hQ'_bar, hc'⟩
        · obtain ⟨Q', a', b', hQ'P₂, hQ', hQ'_bar, hc'⟩ :=
            ih V(P₂).ncard hlt₂ (hP₂P.trans hPQ₁) (hpath₂.mono hP.le) rfl hc₂
          exact ⟨Q', a', b', hQ'P₂.trans hP₂P, hQ', hQ'_bar, hc'⟩
      · have hu_bar : u ∈ S'.Ω.bar := by
          rcases S'.Ω.crosses_iff_interval.mp hc with ⟨h, _⟩ | ⟨h, _⟩ <;>
            exact (S'.Ω.isClockwise3_iff.mp h.2).2.2.2.1
        have hv_bar : v ∈ S'.Ω.bar := by
          rcases S'.Ω.crosses_iff_interval.mp hc with ⟨h, _⟩ | ⟨h, _⟩ <;>
            exact (S'.Ω.isClockwise3_iff.mp h.2).2.2.2.2.2.1
        refine ⟨P, u, v, le_rfl, hP, ?_, hc⟩
        ext z
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨hzP, hz_bar⟩
          by_contra! hne
          exact hhit ⟨z, ⟨hzP, hz_bar⟩, hne.1, hne.2⟩
        · rintro (rfl | rfl)
          · exact ⟨hP.left_mem, hu_bar⟩
          · exact ⟨hP.right_mem, hv_bar⟩
  exact hind V(Q₁).ncard le_rfl hQ₁ rfl hcross

/-- If a society `S'` has a cross, then it has a reduced cross `(P₁, P₂)` where neither `P₁` nor
`P₂` has any internal vertex in `S'.Ω.bar`. -/
theorem Society.exists_reduced_cross_of_isCross (S' : Society α β) {Q₁ Q₂ : Graph α β}
    (hcross : S'.IsCross Q₁ Q₂) :
    ∃ P₁ P₂ : Graph α β, ∃ s₁ t₁ s₂ t₂ : α,
      Disjoint V(P₁) V(P₂) ∧
      IsGraphPathWithEnds S'.G P₁ s₁ t₁ ∧
      IsGraphPathWithEnds S'.G P₂ s₂ t₂ ∧
      V(P₁) ∩ S'.Ω.bar = {s₁, t₁} ∧
      V(P₂) ∩ S'.Ω.bar = {s₂, t₂} ∧
      S'.Ω.Crosses s₁ t₁ s₂ t₂ := by
  rcases hcross with ⟨hdisj, a₁, b₁, a₂, b₂, hQ₁, hQ₂, hc⟩
  have ha₂_not : a₂ ∉ V(Q₁) := fun h => disjoint_left.mp hdisj h hQ₂.1.left_mem
  have hb₂_not : b₂ ∉ V(Q₁) := fun h => disjoint_left.mp hdisj h hQ₂.1.right_mem
  obtain ⟨P₁, s₁, t₁, hP₁Q₁, hP₁, hP₁_bar, hc₁⟩ :=
    S'.exists_subpath_crosses_disjoint_bar hQ₁.1 ha₂_not hb₂_not hc
  have hdisj₁ : Disjoint V(P₁) V(Q₂) := hdisj.mono_left hP₁Q₁.vertexSet_mono
  have hs₁_not : s₁ ∉ V(Q₂) := fun h => disjoint_left.mp hdisj₁ hP₁.left_mem h
  have ht₁_not : t₁ ∉ V(Q₂) := fun h => disjoint_left.mp hdisj₁ hP₁.right_mem h
  obtain ⟨P₂, s₂, t₂, hP₂Q₂, hP₂, hP₂_bar, hc₂⟩ :=
    S'.exists_subpath_crosses_disjoint_bar hQ₂.1 hs₁_not ht₁_not hc₁.symm
  exact ⟨P₁, P₂, s₁, t₁, s₂, t₂, hdisj₁.mono_right hP₂Q₂.vertexSet_mono,
    hP₁, hP₂, hP₁_bar, hP₂_bar, hc₂.symm⟩

end PaperLib.GraphMinor.GM09
end
