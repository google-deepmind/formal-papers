/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TuttePathDef

import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.CircuitTuttePath
import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterBlockDecomp
import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterIntervalReroute

/-!
# A Tutte Cycle Through Three Outer Vertices

In a circuit graph whose outer cycle contains three vertices, the first adjacent to neither of the
others, such that every 2-vertex cut isolates one of them, there is a cycle through all three
whose complementary components have at most three attachments each. The proof reuses the outer-arc
block decomposition and splicing of Thomassen's Tutte-path theorem; it replaces the three-edge lemma
of Thomas and Yu in the dual argument of Thomassen's planar triangle-forest theorem (C. Thomassen,
*Decomposing a planar graph into degenerate graphs*, J. Combin. Theory Ser. B 65 (1995), 305--314,
Theorem 4.1).
-/

public section

namespace PaperLib.PlanarHamiltonian

open ChenYuPlanar _root_.SimpleGraph

variable {W : Type*}

section

variable {G : SimpleGraph W} {ν : W → ℂ}
  {γ : ∀ ⦃a b : W⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List W}

/-- Starting just after `a`, take the inclusive arc between the other two terminals in
whichever order they occur. Rotating to this arc leaves `a` on the complementary arc. -/
private lemma exists_terminal_arcs (hCG : IsCircuitGraph G ν γ C) {a b c : W}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) :
    ∃ (L₁ L₂ : List W) (h₁ : L₁ ≠ []), IsCircuitGraph G ν γ (L₁ ++ L₂) ∧ a ∈ L₂ ∧
      ((L₁.head h₁ = b ∧ L₁.getLast h₁ = c) ∨ (L₁.head h₁ = c ∧ L₁.getLast h₁ = b)) := by
  obtain ⟨P, k, hrot, -⟩ := exists_rotate_head hCG.outer.cycle ha
  have hmem : ∀ z ∈ C, a ≠ z → z ∈ P := by
    intro z hz haz
    have hz' : z ∈ C.rotate k := List.mem_rotate.mpr hz
    rw [hrot, List.mem_cons] at hz'
    exact hz'.resolve_left (Ne.symm haz)
  obtain ⟨S, T, hP⟩ := List.append_of_mem (hmem b hb hab)
  have hcP := hmem c hc hac
  rw [hP, List.mem_append, List.mem_cons] at hcP
  have horder : ∃ (x y : W) (A B D : List W), P = A ++ x :: (B ++ y :: D) ∧
      ((x = b ∧ y = c) ∨ (x = c ∧ y = b)) := by
    rcases hcP with h | h | h
    · obtain ⟨A, B, hS⟩ := List.append_of_mem h
      exact ⟨c, b, A, B, T, by simp [hP, hS], Or.inr ⟨rfl, rfl⟩⟩
    · exact (hbc h.symm).elim
    · obtain ⟨B, D, hT⟩ := List.append_of_mem h
      exact ⟨b, c, S, B, D, by rw [hP, hT], Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨x, y, A, B, D, hsplit, hxy⟩ := horder
  let L := (x :: B) ++ [y]
  have hL : L ≠ [] := by simp [L]
  have hrot' : C.rotate k = (a :: A) ++ (L ++ D) := by simp [hrot, hsplit, L]
  have h := hCG.rotate k
  rw [hrot'] at h
  have h' := h.rotate (a :: A).length
  rw [List.rotate_append_length_eq, List.append_assoc] at h'
  refine ⟨L, D ++ a :: A, hL, h', List.mem_append_right _ List.mem_cons_self, ?_⟩
  simpa [L] using hxy

/-- A separating set leaves vertices on both sides of the cut. -/
private lemma not_preconnected_of_veSep {v x y : W} {e : Sym2 W} {pL pR : G.Walk x y}
    {S : Set W} (h : IsVESeparatingSet G C v e x y pL pR S) :
    ¬ (G.induce ({x, y}ᶜ : Set W)).Preconnected := by
  intro hconn
  obtain ⟨z, hz, hzx, hzy⟩ := h.exists_internal_pL
  obtain ⟨w, hw, -⟩ := h.exists_notMem_ne
  have hz' : z ∈ ({x, y}ᶜ : Set W) := fun h ↦ h.elim hzx hzy
  have hw' : w ∈ ({x, y}ᶜ : Set W) := by
    rintro (rfl | rfl)
    · exact hw h.left_mem_sideTwo
    · exact hw h.right_mem_sideTwo
  have hclosed : ∀ {u t : ({x, y}ᶜ : Set W)}, (G.induce ({x, y}ᶜ : Set W)).Walk u t →
      u.val ∈ S → t.val ∈ S := by
    intro u t p
    induction p with
    | nil => exact id
    | @cons u t _ hut _ ih =>
      exact fun hu ↦ ih (h.closed_of_ne _ hu (fun he ↦ u.property (Or.inl he))
        (fun he ↦ u.property (Or.inr he)) _ hut)
  obtain ⟨p⟩ := hconn ⟨z, hz'⟩ ⟨w, hw'⟩
  exact hw (hclosed p (h.left_support_subset z hz))

/-- The two joining edges and the consecutive edges of the retained arc. -/
private lemma terminal_arc_edges (hCG : IsCircuitGraph G ν γ (L₁ ++ L₂))
    (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    G.Adj (L₁.getLast h₁) (L₂.head h₂) ∧ G.Adj (L₂.getLast h₂) (L₁.head h₁) ∧
    ∀ (i : ℕ) (hi : i + 1 < L₂.length), G.Adj (L₂[i]'(by omega)) (L₂[i + 1]'hi) := by
  obtain ⟨-, -, hadj⟩ := hCG.outer.cycle
  have h₁' := List.length_pos_iff.mpr h₁
  have h₂' := List.length_pos_iff.mpr h₂
  have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
  have hright (j : ℕ) (hj : j < L₂.length) :
      (L₁ ++ L₂)[L₁.length + j]'(by omega) = L₂[j]'hj := by
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  refine ⟨?_, ?_, ?_⟩
  · have hm : (L₁.length - 1 + 1) % (L₁ ++ L₂).length = L₁.length := by
      rw [Nat.sub_add_cancel h₁', Nat.mod_eq_of_lt (by omega)]
    have h := hadj (L₁.length - 1) (by omega)
    rw [List.getElem_append_left (by omega : L₁.length - 1 < L₁.length)] at h
    simpa only [hm, List.getElem_append_right le_rfl, Nat.sub_self, List.getLast_eq_getElem,
      List.head_eq_getElem_zero] using h
  · have hm : (L₁.length + (L₂.length - 1) + 1) % (L₁ ++ L₂).length = 0 := by
      rw [show L₁.length + (L₂.length - 1) + 1 = (L₁ ++ L₂).length by omega, Nat.mod_self]
    simpa only [hm, hright _ (by omega : L₂.length - 1 < L₂.length),
      List.getElem_append_left h₁', List.getLast_eq_getElem, List.head_eq_getElem_zero] using
      hadj (L₁.length + (L₂.length - 1)) (by omega)
  · intro i hi
    have hm : (L₁.length + i + 1) % (L₁ ++ L₂).length = L₁.length + (i + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa only [hm, hright i (by omega), hright (i + 1) hi] using
      hadj (L₁.length + i) (by omega)

/-- A crossing separator cannot isolate a terminal. Its internal vertex would be the
only neighbor of that terminal on `L₂`. The end terminals have a neighbor at an end of
`L₂`, while `a` has two distinct neighbors on that arc. -/
private lemma no_terminal_separator (hCG : IsCircuitGraph G ν γ (L₁ ++ L₂))
    (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) {a : W} {i : ℕ} (hi : i + 2 < L₂.length)
    (ha : L₂[i + 1]'(by omega) = a)
    (hcut : ∀ r s : W, r ≠ s → ¬ (G.induce ({r, s}ᶜ : Set W)).Preconnected →
      ∃ t : W, (t = a ∨ t = L₁.head h₁ ∨ t = L₁.getLast h₁) ∧ G.neighborSet t = {r, s})
    (x : W) (hx : x ∈ L₁) (k : ℕ) (hk₀ : 0 < k) (hk : k + 1 < L₂.length)
    (pL pR : G.Walk x (L₂[k]'(by omega))) (S : Set W) :
    ¬ IsVESeparatingSet G (L₁ ++ L₂) (L₁.head h₁) s(L₁.getLast h₁, L₂.head h₂)
      x (L₂[k]'(by omega)) pL pR S := by
  intro hsep
  obtain ⟨t, ht, hN⟩ := hcut x _ hsep.ne (not_preconnected_of_veSep hsep)
  obtain ⟨-, hnd, hd⟩ := List.nodup_append.mp hCG.outer.cycle.1
  have hindex (j : ℕ) (hj : j < L₂.length) (hadj : G.Adj t (L₂[j]'hj)) : j = k := by
    have hmem : L₂[j]'hj ∈ G.neighborSet t := hadj
    rw [hN, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact (List.Nodup.getElem_inj_iff hnd).mp
      (hmem.resolve_left (fun h ↦ hd x hx _ (List.getElem_mem hj) h.symm))
  obtain ⟨hjoin, hclose, hchain⟩ := terminal_arc_edges hCG h₁ h₂
  rcases ht with rfl | rfl | rfl
  · rw [← ha] at hindex
    have := hindex i (by omega) (hchain i (by omega)).symm
    have := hindex (i + 2) hi (hchain (i + 1) hi)
    omega
  · rw [List.getLast_eq_getElem] at hclose
    have := hindex _ _ hclose.symm
    omega
  · rw [List.head_eq_getElem_zero] at hjoin
    have := hindex _ _ hjoin
    omega

/-- Closing a path that contains a third vertex, then rotating to that vertex, preserves
the supported set and hence all attachment bounds. -/
private lemma close_terminal_path {a v u : W} {p : G.Walk v u} (hp : IsTuttePath G C p)
    (huv : G.Adj u v) (ha : a ∈ p.support) (hav : a ≠ v) (hau : a ≠ u) :
    ∃ Z : G.Walk a a, Z.IsCycle ∧ (∀ z, z ∈ Z.support ↔ z ∈ p.support) ∧
      ∀ w : W, w ∉ Z.support → (attachOf G {z | z ∈ Z.support} w).ncard ≤ 3 := by
  classical
  let q := Walk.cons huv p
  have hq : q.IsCycle := by
    refine (Walk.cons_isCycle_iff p huv).mpr ⟨hp.isPath, fun he ↦ ?_⟩
    rw [Sym2.eq_swap] at he
    rw [hp.isPath.eq_adj_toWalk_of_mem_edges he] at ha
    simp [Adj.toWalk, hav, hau] at ha
  have haq : a ∈ q.support := List.mem_cons_of_mem _ ha
  have hs : ∀ z, z ∈ (q.rotate a haq).support ↔ z ∈ p.support := by
    intro z
    rw [Walk.mem_support_rotate_iff, Walk.support_cons, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun he ↦ he ▸ p.end_mem_support) id, Or.inr⟩
  refine ⟨q.rotate a haq, hq.rotate haq, hs, ?_⟩
  simpa only [hs] using hp.attach_le_three

end

/-- **Tutte cycle through three outer vertices.** Let `a`, `b`, `c` be distinct vertices on the
outer cycle `C` of a circuit graph such that `a` is adjacent to neither `b` nor `c` and every
2-vertex cut isolates one of them. Then some cycle through `a`, `b` and `c` leaves every
component of the rest of the graph with at most three attachments on it. -/
theorem exists_tutteCycle_of_three_outer [Finite W] {H : _root_.SimpleGraph W} {ν : W → ℂ}
    {γ : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν a) (ν b)} {C : List W}
    (hCG : IsCircuitGraph H ν γ C) {a b c : W} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (haC : a ∈ C) (hbC : b ∈ C) (hcC : c ∈ C) (hnab : ¬ H.Adj a b) (hnac : ¬ H.Adj a c)
    (h2cut : ∀ r s : W, r ≠ s → ¬ (H.induce ({r, s}ᶜ : Set W)).Preconnected →
      ∃ t : W, (t = a ∨ t = b ∨ t = c) ∧ H.neighborSet t = {r, s}) :
    ∃ Z : H.Walk a a, Z.IsCycle ∧ b ∈ Z.support ∧ c ∈ Z.support ∧
      ∀ w : W, w ∉ Z.support → (attachOf H {z | z ∈ Z.support} w).ncard ≤ 3 := by
  -- The cut hypothesis already specifies the entire neighbor set of an isolated terminal.
  -- Only nonadjacency to `a` is needed to put `a` strictly inside the retained arc.
  obtain ⟨L₁, L₂, h₁, hsplit, ha, hends⟩ :=
    exists_terminal_arcs hCG hab hbc hac haC hbC hcC
  have h₂ : L₂ ≠ [] := List.ne_nil_of_mem ha
  obtain ⟨hjoin, hclose, -⟩ := terminal_arc_edges hsplit h₁ h₂
  have havoid : ¬ H.Adj a (L₁.head h₁) ∧ ¬ H.Adj a (L₁.getLast h₁) := by
    rcases hends with ⟨hv, hu⟩ | ⟨hv, hu⟩
    · rw [hv, hu]; exact ⟨hnab, hnac⟩
    · rw [hv, hu]; exact ⟨hnac, hnab⟩
  -- Both neighbors of `a` on the outer cycle lie in the retained arc.
  obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp ha
  have hj₀ : j ≠ 0 := by
    rintro rfl
    rw [← List.head_eq_getElem_zero h₂] at hja
    exact havoid.2 (hja ▸ hjoin.symm)
  have hj₁ : j ≠ L₂.length - 1 := by
    rintro rfl
    rw [← List.getLast_eq_getElem h₂] at hja
    exact havoid.1 (hja ▸ hclose)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
  have hcut : ∀ r s : W, r ≠ s → ¬ (H.induce ({r, s}ᶜ : Set W)).Preconnected →
      ∃ t : W, (t = a ∨ t = L₁.head h₁ ∨ t = L₁.getLast h₁) ∧ H.neighborSet t = {r, s} := by
    intro r s hrs hdis
    obtain ⟨t, ht, hN⟩ := h2cut r s hrs hdis
    refine ⟨t, ?_, hN⟩
    rcases hends with ⟨hv, hu⟩ | ⟨hv, hu⟩
    · rwa [hv, hu]
    · rw [hv, hu]; exact ht.imp_right Or.symm
  obtain ⟨B, hB, hsub, hreach⟩ := exists_outerBlock_of_no_crossing_veSep
    hsplit h₁ h₂ rfl rfl rfl (by omega)
    (no_terminal_separator hsplit h₁ h₂ (i := i) (by omega) hja hcut)
  obtain ⟨-, hnd, hd⟩ := List.nodup_append.mp hsplit.outer.cycle.1
  have hne : L₂.getLast h₂ ≠ L₂.head h₂ := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, ne_eq,
      List.Nodup.getElem_inj_iff hnd]
    omega
  -- The endpoint covers the last vertex, so prescribe the edge entering `a`.
  obtain ⟨p, hp, he, hmark⟩ := exists_tuttePath_of_outerBlock hsplit h₁ h₂ rfl
    (v := L₁.head h₁) rfl (List.getLast_mem h₂) hne (i := i) hj (Or.inr rfl)
    hB hsub hreach (by
      intro U _ K ν' γ' C' _ hG v u hv hu hvu e he
      exact exists_circuit_tuttePath hG hv hu hvu he)
  have hav : a ≠ L₁.head h₁ := fun h ↦ hd _ (List.head_mem h₁) a ha h.symm
  have hau : a ≠ L₂.getLast h₂ := by
    rw [← hja, List.getLast_eq_getElem, ne_eq, List.Nodup.getElem_inj_iff hnd]
    exact hj₁
  obtain ⟨Z, hZ, hs, hbound⟩ := close_terminal_path hp hclose (hja ▸ hmark) hav hau
  have hv := (hs _).mpr p.start_mem_support
  have hu := (hs _).mpr (p.fst_mem_support_of_mem_edges he)
  rcases hends with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨Z, hZ, hx ▸ hv, hy ▸ hu, hbound⟩
  · exact ⟨Z, hZ, hy ▸ hu, hx ▸ hv, hbound⟩

end PaperLib.PlanarHamiltonian
