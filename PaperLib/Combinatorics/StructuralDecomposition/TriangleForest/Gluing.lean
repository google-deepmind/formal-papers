/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.Basic

/-!
# Gluing Triangle-Forest Colorings Along a Separating Triangle

This module proves the gluing step of Thomassen's planar triangle-forest partition theorem
(C. Thomassen, *Decomposing a planar graph into degenerate graphs*, J. Combin. Theory Ser. B 65
(1995), 305--314, proof of Theorem 4.1): if a vertex set `S` induces triangle-forests on both
sides `A` and `B` of a separation whose common part `A ∩ B` is a clique, and no vertex of
`S ∩ (B \ A)` is adjacent to two distinct vertices of `S ∩ A ∩ B`, then `S` induces a
triangle-forest.

## Main declarations

* `isTriangleForest_induce_iff`: cycles of `G.induce s` are the cycles of `G` whose
  support lies in `s`.
* `isTriangleForest_induce_of_separation`: gluing along a clique separator.

## References

* C. Thomassen, *Decomposing a planar graph into degenerate graphs*, J. Combin. Theory Ser. B 65
  (1995), 305--314.
-/

public section

namespace PaperLib.PlanarTriangleForest

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Cycles of `G.induce s` are the cycles of `G` whose support lies in `s`. -/
theorem isTriangleForest_induce_iff {s : Set V} :
    (G.induce s).IsTriangleForest ↔
      ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → (∀ x ∈ c.support, x ∈ s) → c.length = 3 := by
  rw [isTriangleForest_iff]
  constructor
  · intro h u c hc hs
    have hmap : (c.induce s hs).map (Embedding.induce s).toHom = c := Walk.map_induce c hs
    have hc' : (c.induce s hs).IsCycle := Walk.IsCycle.of_map (hmap.symm ▸ hc)
    simpa using h _ hc'
  · intro h u c hc
    have hc' : (c.map (Embedding.induce (G := G) s).toHom).IsCycle :=
      hc.map (Embedding.induce (G := G) s).injective
    have hs : ∀ x ∈ (c.map (Embedding.induce (G := G) s).toHom).support, x ∈ s := by
      intro x hx
      rw [Walk.support_map] at hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact y.property
    have hlen := h _ hc' hs
    rwa [Walk.length_map] at hlen

section Separation

variable {A B : Set V}

/-- Along a path from outside `A` to a vertex of `A`, the first vertex of `A` lies in `A ∩ B`,
and every earlier vertex lies in `B \ A`. -/
private theorem exists_first_mem_of_separation
    (hAB : ∀ x, x ∈ A ∨ x ∈ B)
    (hsep : ∀ x y, x ∈ A → x ∉ B → y ∈ B → y ∉ A → ¬ G.Adj x y) :
    ∀ {s t : V} (p : G.Walk s t), p.IsPath → s ∉ A → t ∈ A →
      ∃ x, x ∈ A ∧ x ∈ B ∧ ∃ q : G.Walk s x, q.IsPath ∧ (∀ z ∈ q.support, z ∈ p.support) ∧
        1 ≤ q.length ∧ ∀ z ∈ q.support, z ≠ x → z ∈ B ∧ z ∉ A
  | _, _, .nil, _, hs, ht => absurd ht hs
  | s, t, .cons (v := s') h p', hp, hs, ht => by
    have hsB : s ∈ B := (hAB s).resolve_left hs
    by_cases hs' : s' ∈ A
    · have hs'B : s' ∈ B := by
        by_contra hnB
        exact hsep s' s hs' hnB hsB hs h.symm
      refine ⟨s', hs', hs'B, .cons h .nil, ?_, ?_, ?_, ?_⟩
      · exact (Walk.cons_isPath_iff h .nil).mpr ⟨Walk.IsPath.nil, by simp [h.ne]⟩
      · intro z hz
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact Walk.start_mem_support _
        · simp
      · simp
      · intro z hz hzx
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨hsB, hs⟩
        · exact absurd rfl hzx
    · have hp' : p'.IsPath := hp.of_cons
      have hsnot : s ∉ p'.support := ((Walk.cons_isPath_iff h p').mp hp).2
      obtain ⟨x, hxA, hxB, q, hq, hqsub, hqlen, hqint⟩ :=
        exists_first_mem_of_separation hAB hsep p' hp' hs' ht
      refine ⟨x, hxA, hxB, .cons h q, ?_, ?_, ?_, ?_⟩
      · exact (Walk.cons_isPath_iff h q).mpr ⟨hq, fun hmem ↦ hsnot (hqsub s hmem)⟩
      · intro z hz
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact Walk.start_mem_support _
        · rw [Walk.support_cons]
          exact List.mem_cons_of_mem _ (hqsub z hz)
      · simp only [Walk.length_cons]
        omega
      · intro z hz hzx
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨hsB, hs⟩
        · exact hqint z hz hzx

/-- A path with both ends in `A` that visits `B \ A` contains an excursion: a subpath between two
distinct vertices of `A ∩ B`, of length at least `2`, whose inner vertices lie in `B \ A`. -/
private theorem exists_excursion_of_separation
    (hAB : ∀ x, x ∈ A ∨ x ∈ B)
    (hsep : ∀ x y, x ∈ A → x ∉ B → y ∈ B → y ∉ A → ¬ G.Adj x y) :
    ∀ {s t : V} (p : G.Walk s t), p.IsPath → s ∈ A → t ∈ A → (∃ b ∈ p.support, b ∉ A) →
      ∃ x y, x ∈ A ∧ x ∈ B ∧ y ∈ A ∧ y ∈ B ∧ x ≠ y ∧
        ∃ Q : G.Walk y x, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ p.support) ∧ 2 ≤ Q.length ∧
          s(x, y) ∉ Q.edges ∧ ∀ z ∈ Q.support, z ≠ x → z ≠ y → z ∈ B ∧ z ∉ A
  | _, _, .nil, _, hs, _, ⟨b, hb, hbA⟩ => by
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    exact absurd hs hbA
  | s, t, .cons (v := s') h p', hp, hs, ht, ⟨b, hb, hbA⟩ => by
    have hp' : p'.IsPath := hp.of_cons
    have hsnot : s ∉ p'.support := ((Walk.cons_isPath_iff h p').mp hp).2
    by_cases hs' : s' ∈ A
    · have hb' : b ∈ p'.support := by
        rw [Walk.support_cons, List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact absurd hs hbA
        · exact hb
      obtain ⟨x, y, hxA, hxB, hyA, hyB, hxy, Q, hQ, hQsub, hQlen, hQe, hQint⟩ :=
        exists_excursion_of_separation hAB hsep p' hp' hs' ht ⟨b, hb', hbA⟩
      refine ⟨x, y, hxA, hxB, hyA, hyB, hxy, Q, hQ, fun z hz ↦ ?_, hQlen, hQe, hQint⟩
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ (hQsub z hz)
    · have hs'B : s' ∈ B := (hAB s').resolve_left hs'
      have hsB : s ∈ B := by
        by_contra hnB
        exact hsep s s' hs hnB hs'B hs' h
      obtain ⟨x, hxA, hxB, q, hq, hqsub, hqlen, hqint⟩ :=
        exists_first_mem_of_separation hAB hsep p' hp' hs' ht
      have hsq : s ∉ q.support := fun hmem ↦ hsnot (hqsub s hmem)
      have hxs : x ≠ s := fun hxs ↦ hsq (hxs ▸ q.end_mem_support)
      refine ⟨x, s, hxA, hxB, hs, hsB, hxs, .cons h q, ?_, ?_, ?_, ?_, ?_⟩
      · exact (Walk.cons_isPath_iff h q).mpr ⟨hq, hsq⟩
      · intro z hz
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact Walk.start_mem_support _
        · rw [Walk.support_cons]
          exact List.mem_cons_of_mem _ (hqsub z hz)
      · simp only [Walk.length_cons]
        omega
      · rw [Walk.edges_cons, List.mem_cons]
        rintro (he | he)
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hxs h1
          · exact hs' (h1 ▸ hxA)
        · exact hsq (Walk.snd_mem_support_of_mem_edges q he)
      · intro z hz hzx hzs
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact absurd rfl hzs
        · exact hqint z hz hzx

/-- **Gluing along a separator.** Let `V = A ∪ B` with no edges between `A \ B` and `B \ A`,
whose common part `A ∩ B` is a clique. If `S` induces triangle-forests inside `A` and inside `B`,
and no vertex of `S ∩ (B \ A)` is adjacent to two distinct vertices of `S ∩ A ∩ B`, then `S`
induces a triangle-forest. -/
theorem isTriangleForest_induce_of_separation {S : Set V}
    (hAB : ∀ x, x ∈ A ∨ x ∈ B)
    (hsep : ∀ x y, x ∈ A → x ∉ B → y ∈ B → y ∉ A → ¬ G.Adj x y)
    (hXadj : ∀ x y, x ∈ A → x ∈ B → y ∈ A → y ∈ B → x ≠ y → G.Adj x y)
    (hA : (G.induce (A ∩ S)).IsTriangleForest)
    (hB : (G.induce (B ∩ S)).IsTriangleForest)
    (hex : ∀ x y z, x ∈ A → x ∈ B → x ∈ S → y ∈ A → y ∈ B → y ∈ S → x ≠ y →
      z ∈ B → z ∉ A → z ∈ S → G.Adj x z → G.Adj z y → False) :
    (G.induce S).IsTriangleForest := by
  classical
  rw [isTriangleForest_induce_iff] at hA hB ⊢
  intro u c hc hcS
  by_cases hcB : ∀ x ∈ c.support, x ∈ B
  · exact hB c hc fun x hx ↦ ⟨hcB x hx, hcS x hx⟩
  by_cases hcA : ∀ x ∈ c.support, x ∈ A
  · exact hA c hc fun x hx ↦ ⟨hcA x hx, hcS x hx⟩
  push Not at hcB hcA
  obtain ⟨a, ha, haB⟩ := hcB
  obtain ⟨b, hb, hbA⟩ := hcA
  have haA : a ∈ A := (hAB a).resolve_right haB
  have hrc : (c.rotate a ha).IsCycle := hc.rotate ha
  have hsup : ∀ x, x ∈ (c.rotate a ha).support ↔ x ∈ c.support :=
    fun x ↦ Walk.mem_support_rotate_iff c a ha
  generalize c.rotate a ha = c' at hrc hsup
  cases c' with
  | nil => exact absurd rfl hrc.ne_nil
  | cons h p =>
    rename_i a₁
    have hp : p.IsPath := ((Walk.cons_isCycle_iff p h).mp hrc).1
    have ha₁A : a₁ ∈ A := by
      by_contra ha₁A
      exact hsep a a₁ haA haB ((hAB a₁).resolve_left ha₁A) ha₁A h
    have hpc : ∀ z ∈ p.support, z ∈ c.support := fun z hz ↦
      (hsup z).mp (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
    have hbp : b ∈ p.support := by
      have hb' := (hsup b).mpr hb
      rw [Walk.support_cons, List.mem_cons] at hb'
      rcases hb' with rfl | hb'
      · exact absurd haA hbA
      · exact hb'
    obtain ⟨x, y, hxA, hxB, hyA, hyB, hxy, Q, hQ, hQsub, hQlen, hQe, hQint⟩ :=
      exists_excursion_of_separation hAB hsep p hp ha₁A haA ⟨b, hbp, hbA⟩
    have hQS : ∀ z ∈ Q.support, z ∈ S := fun z hz ↦ hcS z (hpc z (hQsub z hz))
    have hxS : x ∈ S := hQS x Q.end_mem_support
    have hyS : y ∈ S := hQS y Q.start_mem_support
    have hxyadj : G.Adj x y := hXadj x y hxA hxB hyA hyB hxy
    have hZ : (Walk.cons hxyadj Q).IsCycle := (Walk.cons_isCycle_iff Q hxyadj).mpr ⟨hQ, hQe⟩
    have hZB : ∀ z ∈ (Walk.cons hxyadj Q).support, z ∈ B ∩ S := by
      intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨hxB, hxS⟩
      · refine ⟨?_, hQS z hz⟩
        by_cases hzx : z = x
        · exact hzx ▸ hxB
        by_cases hzy : z = y
        · exact hzy ▸ hyB
        exact (hQint z hz hzx hzy).1
    have hZlen := hB _ hZ hZB
    have hQ2 : Q.length = 2 := by
      rw [Walk.length_cons] at hZlen
      omega
    obtain ⟨z, h1, h2, rfl⟩ :
        ∃ (z : V) (h1 : G.Adj y z) (h2 : G.Adj z x), Q = .cons h1 (.cons h2 .nil) := by
      cases Q with
      | nil => simp at hQ2
      | cons h1 Q1 =>
        cases Q1 with
        | nil => simp at hQ2
        | cons h2 Q2 =>
          cases Q2 with
          | nil => exact ⟨_, h1, h2, rfl⟩
          | cons h3 Q3 =>
            simp only [Walk.length_cons] at hQ2
            omega
    have hnd := hQ.support_nodup
    have hzmem : z ∈ (Walk.cons h1 (Walk.cons h2 Walk.nil)).support := by simp
    have hzx : z ≠ x := by
      rintro rfl
      simp at hnd
    have hzy : z ≠ y := by
      rintro rfl
      simp at hnd
    obtain ⟨hzB, hzA⟩ := hQint z hzmem hzx hzy
    exact (hex x y z hxA hxB hxS hyA hyB hyS hxy hzB hzA (hQS z hzmem) h2.symm h1.symm).elim

end Separation

end PaperLib.PlanarTriangleForest
