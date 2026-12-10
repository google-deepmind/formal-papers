/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchFreeSide
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchVerticesReachable
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.NoCrossTrack
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Deleting the ends of an edge

This file shows that deleting the two ends of an edge of a cyclically 3-connected graph leaves a
connected set. A component without a branch-vertex would lie strictly between the two deleted
vertices on one subdividing track, and the adjacency of the two vertices rules this out.

## Main results

* `connected_compl_edge`: deleting the ends of an edge leaves a connected set
* `adjacent_indices`: adjacent vertices of a subdividing track are consecutive

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] [Fintype W] in
/-- Two adjacent vertices on a subdividing track are consecutive on that track. -/
theorem adjacent_indices [Finite W] {n : ℕ} {J : SimpleGraph (Fin n)} {H : SimpleGraph W}
    {ι : Fin n → W} {T : Fin n → Fin n → List W} (hS : IsSubdivisionWith J H ι T)
    {a b : Fin n} (hab : J.Adj a b) {i j : ℕ}
    (hi : i < (T a b).length) (hj : j < (T a b).length)
    (hadj : H.Adj (T a b)[i] (T a b)[j]) : i + 1 = j ∨ j + 1 = i := by
  classical
  have := Fintype.ofFinite W
  have he : s((T a b)[i], (T a b)[j]) ∈ H.edgeSet := hadj
  rw [hS.edges] at he
  simp only [Set.mem_iUnion] at he
  obtain ⟨c, d, hcd, he⟩ := he
  have hmem := mem_of_mem_trackEdges he
  have heq := same_original_edge_of_two_common hS hab hcd hadj.ne
    (List.getElem_mem hi) (List.getElem_mem hj) hmem.1 hmem.2
  have het : s((T a b)[i], (T a b)[j]) ∈ trackEdges (T a b) := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · rwa [hS.rev a b hab, trackEdges_reverse]
          at he
  obtain ⟨k, hk, heq⟩ := het
  obtain ⟨⟨-, hnd, -⟩, -, -⟩ := hS.track a b hab
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hnd.getElem_inj_iff.mp h1
    have := hnd.getElem_inj_iff.mp h2
    omega
  · have := hnd.getElem_inj_iff.mp h1
    have := hnd.getElem_inj_iff.mp h2
    omega

omit [DecidableEq W] [Fintype W] in
/-- Every nonempty set closed outside the ends of an edge contains a branch vertex. -/
private theorem closed_set_has_branch [Finite W] (H : SimpleGraph W)
    (hc3 : CyclicallyThreeConnected H)
    {u v : W} (huv : H.Adj u v) (E : Set W) (hne : E.Nonempty)
    (hES : E ⊆ ({u, v} : Set W)ᶜ)
    (hcl : ∀ x ∈ E, ∀ y ∈ ({u, v} : Set W)ᶜ, H.Adj x y → y ∈ E) :
    ∃ b ∈ E, b ∈ branchVertices H := by
  have := Fintype.ofFinite W
  classical
  by_contra hnone
  have hnb : ∀ b ∈ E, b ∉ branchVertices H := by
    intro b hb hbb
    exact hnone ⟨b, hb, hbb⟩
  obtain ⟨n, J, hJ, hsub⟩ := hc3
  obtain ⟨ι, T, hS⟩ := hsub
  obtain ⟨z, hz⟩ := hne
  obtain ⟨a, b, hab, hzint⟩ : ∃ a b, J.Adj a b ∧ z ∈ trackInterior (T a b) := by
    rcases hS.cover z with ⟨a, rfl⟩ | h
    · exact (hnb _ hz (by rw [branch_eq_range hJ hS]; exact ⟨a, rfl⟩)).elim
    · exact h
  obtain ⟨k, hk, hkz⟩ :=
    (mem_trackInterior_iff (T a b) z).mp hzint
  obtain ⟨i, j, hi, hj, hik, hkj, his, hjs⟩ :=
    separator_hits_both_sides hJ hS {u, v} E hES hcl hnb hab hk (hkz ▸ hz)
  obtain ⟨⟨-, hnd, -⟩, -, -⟩ := hS.track a b hab
  have hij : (T a b)[i]'hi ≠ (T a b)[j]'hj := by
    intro h
    have := hnd.getElem_inj_iff.mp h
    omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at his hjs
  have hadj : H.Adj (T a b)[i] (T a b)[j] := by
    rcases his with his | his <;> rcases hjs with hjs | hjs
    · exact (hij (his.trans hjs.symm)).elim
    · simpa only [his, hjs] using huv
    · simpa only [his, hjs] using huv.symm
    · exact (hij (his.trans hjs.symm)).elim
  have := adjacent_indices hS hab hi hj hadj
  omega

omit [DecidableEq W] [Fintype W] in
/-- Deleting the ends of an edge of a cyclically 3-connected graph leaves a connected set. -/
theorem connected_compl_edge [Finite W] (H : SimpleGraph W) (hc3 : CyclicallyThreeConnected H)
    {u v : W} (huv : H.Adj u v) : ConnectedSet H (({u, v} : Set W)ᶜ) := by
  have := Fintype.ofFinite W
  classical
  let S : Set W := ({u, v} : Set W)ᶜ
  have hreach : ∀ x ∈ S, ∃ b ∈ branchVertices H, ReachableIn H S x b := by
    intro x hx
    let E : Set W := {y | ReachableIn H S x y}
    have hES : E ⊆ S := fun _ h => h.mem_right
    have hcl : ∀ y ∈ E, ∀ z ∈ S, H.Adj y z → z ∈ E := by
      intro y hy z hz hyz
      exact hy.trans (ReachableIn.of_adj hy.mem_right hz hyz)
    obtain ⟨b, hb, hbb⟩ := closed_set_has_branch H hc3 huv E
      ⟨x, ReachableIn.refl hx⟩ hES hcl
    exact ⟨b, hbb, hb⟩
  intro x y
  obtain ⟨a, ha, hxa⟩ := hreach x x.2
  obtain ⟨b, hb, hyb⟩ := hreach y y.2
  have hab := branch_rchIn_compl_pair
    hc3 ha hb hxa.mem_right hyb.mem_right
  exact (hxa.trans (hab.trans hyb.symm)).choose_spec.choose_spec

end PaperLib.PerfectGraph
