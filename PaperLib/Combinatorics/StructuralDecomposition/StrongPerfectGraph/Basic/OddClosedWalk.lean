/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.TypeStar

/-!
# Shortest odd closed walks

A graph that is not bipartite has a closed walk of odd length. A shortest such walk is an induced
cycle: a repeated vertex or a chord would give a shorter closed walk of odd length. So a Berge graph
that is not bipartite has a triangle.

## Main results

* `exists_triangle_of_not_isBipartite`: a Berge graph that is not bipartite has a triangle

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- Let `w` be a shortest closed walk of odd length, and let `q` be a walk between two of its
vertices. Then `q` is at least as long as one of the two parts of `w` between them. The reason is
that `q` closes one of the two parts to a closed walk of odd length. -/
private theorem part_le_length_of_shortest_odd {u : V} (w : G.Walk u u) (hodd : Odd w.length)
    (hmin : ∀ (x : V) (q : G.Walk x x), Odd q.length → w.length ≤ q.length) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ w.length) (q : G.Walk (w.getVert i) (w.getVert j)) :
    w.length ≤ j - i + q.length ∨ j - i ≤ q.length := by
  obtain ⟨a, ha⟩ : ∃ a : G.Walk (w.getVert i) (w.getVert j), a.length = j - i :=
    ⟨((w.drop i).take (j - i)).copy rfl (by rw [SimpleGraph.Walk.drop_getVert,
      Nat.add_sub_cancel' hij]), by
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.drop_length]
      omega⟩
  have h1 := hmin _ (a.append q.reverse)
  have h2 := hmin _ (((w.drop j).append (w.take i)).append q)
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, ha,
    SimpleGraph.Walk.drop_length, SimpleGraph.Walk.take_length, Nat.odd_iff] at h1 h2
  rw [Nat.odd_iff] at hodd
  omega

/-- A Berge graph which is not bipartite contains a triangle. -/
theorem exists_triangle_of_not_isBipartite
    {G : SimpleGraph V} (hB : IsBerge G) (hnb : ¬ G.IsBipartite) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  have hex : ∃ p : Σ x, G.Walk x x, Odd p.2.length := by
    by_contra! h
    exact hnb (SimpleGraph.isBipartite_iff_forall_walk_even_length.mpr fun x q => h ⟨x, q⟩)
  obtain ⟨⟨u, w⟩, hodd, hmin⟩ := exists_min_nat _ (fun p : Σ x, G.Walk x x => p.2.length) hex
  replace hmin : ∀ (x : V) (q : G.Walk x x), Odd q.length → w.length ≤ q.length :=
    fun x q hq => hmin ⟨x, q⟩ hq
  dsimp only at hodd
  have hadj : ∀ i < w.length, G.Adj (w.getVert i) (w.getVert (i + 1)) :=
    fun i hi => w.adj_getVert_succ hi
  have hwrap : w.getVert w.length = w.getVert 0 := by simp
  have hlen : w.length % 2 = 1 := Nat.odd_iff.mp hodd
  rcases (by omega : w.length = 1 ∨ w.length = 3 ∨ 5 ≤ w.length) with h | h | h
  · have h0 := hadj 0 (by omega)
    rw [show 0 + 1 = w.length by omega, hwrap] at h0
    exact (G.irrefl h0).elim
  · have h2 := hadj 2 (by omega)
    rw [show 2 + 1 = w.length by omega, hwrap] at h2
    exact ⟨_, _, _, hadj 0 (by omega), hadj 1 (by omega), h2⟩
  · -- the walk has length at least five, so it is an odd hole
    have hinj : ∀ i j : ℕ, i < j → j < w.length → w.getVert i ≠ w.getVert j := by
      intro i j hij hj he
      have hq := part_le_length_of_shortest_odd w hodd hmin hij.le hj.le
        (SimpleGraph.Walk.nil.copy rfl he)
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil] at hq
      omega
    have hchord : ∀ i j : ℕ, i < j → j < w.length →
        (G.Adj (w.getVert i) (w.getVert j) ↔ j = i + 1 ∨ i = 0 ∧ j + 1 = w.length) := by
      intro i j hij hj
      constructor
      · intro h
        have hq := part_le_length_of_shortest_odd w hodd hmin hij.le hj.le h.toWalk
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hq
        omega
      · rintro (rfl | ⟨rfl, hj'⟩)
        · exact hadj i (by omega)
        · have h' := hadj j hj
          rw [hj', hwrap] at h'
          exact h'.symm
    refine (hB.not_hasOddHole ⟨w.length, hodd, h, ⟨⟨⟨fun i => w.getVert i, ?_⟩, ?_⟩⟩⟩).elim
    · intro i j he
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hinj i j hlt j.isLt he
      · exact hinj j i hlt i.isLt he.symm
    · intro i j
      -- unfold the map `i ↦ w.getVert i` of the embedding
      change G.Adj (w.getVert i) (w.getVert j) ↔ _
      rw [TauCeti.cycleGraph_adj_iff_val (by omega)]
      rcases lt_trichotomy (i : ℕ) j with hlt | he | hlt
      · rw [hchord i j hlt j.isLt]
        omega
      · rw [he]
        exact ⟨fun h' => (G.irrefl h').elim, fun h' => by omega⟩
      · rw [G.adj_comm, hchord j i hlt i.isLt]
        omega

end PaperLib.PerfectGraph
