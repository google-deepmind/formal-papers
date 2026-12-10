/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.MinimumImperfect.AntitwinClique
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.MinimumImperfect.Complement
import Mathlib.Tactic.TypeStar

/-!
# A dominating stable set beside an antitwin pair

Two vertices `u` and `v` are antitwins if every other vertex is adjacent to exactly one of them.
This file shows that in a minimally imperfect graph with antitwins `u` and `v`, some nonempty stable
set of neighbours of `u` dominates all vertices other than `u` and `v`. It is one of the two sets
used to show that a minimally imperfect graph has no antitwins.

## Main results

* `exists_dominating_stable_set_of_antitwins`: the stable set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `K` be a graph that is not perfect while all its proper induced subgraphs are perfect, and
let `u ≠ v` be such that every other vertex is adjacent to exactly one of them. Then there is a
nonempty stable set `R` of neighbours of `u`, other than `v`, such that every vertex outside `R ∪
{u, v}` has a neighbour in `R`. -/
theorem exists_dominating_stable_set_of_antitwins
    {W : Type*} [Finite W]
    (K : SimpleGraph W)
    (hKnonperfect : ¬ K.IsPerfect)
    (hKproper : ∀ X : Set W, X ≠ Set.univ → (K.induce X).IsPerfect)
    (u v : W) (huv : u ≠ v)
    (hanti : ∀ z : W, z ≠ u → z ≠ v →
      Xor (K.Adj z u) (K.Adj z v)) :
    ∃ R : Set W,
      R ⊆ {z : W | z ≠ u ∧ z ≠ v ∧ K.Adj z u} ∧
      R.Nonempty ∧
      Set.Pairwise R (fun x y => ¬ K.Adj x y) ∧
      ∀ z : W,
        z ∈ (({x : W | x ≠ u ∧ x ≠ v ∧ K.Adj x u} ∪
          {x : W | x ≠ u ∧ x ≠ v ∧ K.Adj x v}) \ R) →
        ∃ r ∈ R, K.Adj z r := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨hKcnonperfect, hKcproper⟩ :=
    not_isPerfect_compl_and_induce_isPerfect K hKnonperfect hKproper
  have hantic : ∀ z : W, z ≠ u → z ≠ v →
      Xor ((Kᶜ).Adj z u) ((Kᶜ).Adj z v) := by
    intro z hzu hzv
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj]
    simp only [ne_eq, hzu, hzv, not_false_eq_true, true_and]
    exact xor_not_not.mpr (hanti z hzu hzv)
  obtain ⟨R, hRsub, hRnonempty, hRclique, hRmax⟩ :=
    exists_maximal_clique_of_antitwins Kᶜ hKcnonperfect hKcproper u v huv
  refine ⟨R, ?_, hRnonempty, ?_, ?_⟩
  · intro z hz
    rcases hRsub hz with ⟨hzu, hzv, hzcv⟩
    rw [SimpleGraph.compl_adj] at hzcv
    refine ⟨hzu, hzv, ?_⟩
    rcases hanti z hzu hzv with hzu' | hzv'
    · exact hzu'.1
    · exact (hzcv.2 hzv'.1).elim
  · simpa only [SimpleGraph.isClique_compl, SimpleGraph.isIndepSet_iff] using hRclique
  · intro z hz
    rcases hz with ⟨hzside, hznotR⟩
    have hzcside :
        z ∈ (({x : W | x ≠ u ∧ x ≠ v ∧ (Kᶜ).Adj x u} ∪
          {x : W | x ≠ u ∧ x ≠ v ∧ (Kᶜ).Adj x v}) \ R) := by
      refine ⟨?_, hznotR⟩
      rcases hzside with hzP | hzQ
      · rcases hzP with ⟨hzu, hzv, hzku⟩
        refine Or.inr ⟨hzu, hzv, ?_⟩
        rw [SimpleGraph.compl_adj]
        refine ⟨hzv, ?_⟩
        rcases hanti z hzu hzv with hzu' | hzv'
        · exact hzu'.2
        · exact (hzv'.2 hzku).elim
      · rcases hzQ with ⟨hzu, hzv, hzkv⟩
        refine Or.inl ⟨hzu, hzv, ?_⟩
        rw [SimpleGraph.compl_adj]
        refine ⟨hzu, ?_⟩
        rcases hanti z hzu hzv with hzu' | hzv'
        · exact (hzu'.2 hzkv).elim
        · exact hzv'.2
    obtain ⟨r, hrR, hzrc⟩ := hRmax z hzcside
    refine ⟨r, hrR, ?_⟩
    have hzr : z ≠ r := by
      intro hzr
      apply hznotR
      simpa only [hzr] using hrR
    by_contra hzrK
    apply hzrc
    rw [SimpleGraph.compl_adj]
    exact ⟨hzr, hzrK⟩

end PaperLib.PerfectGraph
