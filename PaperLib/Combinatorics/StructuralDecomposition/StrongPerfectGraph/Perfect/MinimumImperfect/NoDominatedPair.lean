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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.NotColourable
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No dominated vertex in a minimal imperfect graph

A vertex `q` is dominated by `p` if every neighbour of `q` other than `p` is a neighbour of `p`.
This file shows that a graph that is not perfect, while all its proper induced subgraphs are
perfect, has no dominated vertex.

## Main results

* `not_neighborSet_subset`: no dominated vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A graph that is not perfect, while all its proper induced subgraphs are perfect, has no
nonadjacent dominated pair. -/
private theorem not_dominated_nonadjacent
    {W : Type*} [Finite W]
    (G : SimpleGraph W)
    (hGnonperfect : ¬ G.IsPerfect)
    (hGproper : ∀ X : Set W, X ≠ Set.univ → (G.induce X).IsPerfect)
    (a b : W) (hab : a ≠ b) (hnonadj : ¬ G.Adj a b)
    (hdom : (G.neighborSet b \ ({a} : Set W)) ⊆ (G.neighborSet a \ ({b} : Set W))) : False := by
  classical
  let S : Set W := ({b} : Set W)ᶜ
  have hSproper : S ≠ Set.univ := by
    intro hS
    have hbS : b ∈ S := hS ▸ Set.mem_univ b
    simp [S] at hbS
  have hSperfect : (G.induce S).IsPerfect := hGproper S hSproper
  obtain ⟨C⟩ :=
    (colorable_cliqueNum_of_isPerfect (G.induce S) hSperfect).mono (G.cliqueNum_induce_le S)
  let aS : S := ⟨a, by simpa [S] using hab⟩
  let color : W → Fin G.cliqueNum := fun x =>
    if hx : x = b then C aS else C ⟨x, by simpa [S] using hx⟩
  have hGcolor : G.Colorable G.cliqueNum := by
    refine ⟨SimpleGraph.Coloring.mk color ?_⟩
    intro x y hxy
    by_cases hxb : x = b
    · subst x
      by_cases hyb : y = b
      · subst y; exact (G.irrefl hxy).elim
      · have hya : y ≠ a := fun h => hnonadj (h ▸ hxy).symm
        have hay : G.Adj a y := (hdom ⟨hxy, by simpa using hya⟩).1
        simpa [color, hyb] using C.valid ((SimpleGraph.induce_adj).mpr hay :
          (G.induce S).Adj aS ⟨y, by simpa [S] using hyb⟩)
    · by_cases hyb : y = b
      · subst y
        have hxa : x ≠ a := fun h => hnonadj (h ▸ hxy)
        have hax : G.Adj a x := (hdom ⟨hxy.symm, by simpa using hxa⟩).1
        simpa [color, hxb] using (C.valid ((SimpleGraph.induce_adj).mpr hax :
          (G.induce S).Adj aS ⟨x, by simpa [S] using hxb⟩)).symm
      · simpa [color, hxb, hyb] using C.valid ((SimpleGraph.induce_adj).mpr hxy :
          (G.induce S).Adj ⟨x, by simpa [S] using hxb⟩ ⟨y, by simpa [S] using hyb⟩)
  exact not_colorable_cliqueNum_of_minimal G hGnonperfect hGproper hGcolor

/-- If `K` is not perfect but every proper induced subgraph is perfect, then for distinct `p, q` the
neighbours of `q` other than `p` are not all neighbours of `p`. -/
theorem not_neighborSet_subset
    {W : Type*} [Finite W]
    (K : SimpleGraph W)
    (hKnonperfect : ¬ K.IsPerfect)
    (hKproper : ∀ X : Set W, X ≠ Set.univ → (K.induce X).IsPerfect)
    (p q : W) (hpq : p ≠ q) :
    ¬ ((K.neighborSet q \ ({p} : Set W)) ⊆
      (K.neighborSet p \ ({q} : Set W))) := by
  intro hdom
  by_cases hpqadj : K.Adj p q
  · rcases not_isPerfect_compl_and_induce_isPerfect K hKnonperfect hKproper with
      ⟨hCnonperfect, hCproper⟩
    apply not_dominated_nonadjacent Kᶜ hCnonperfect hCproper q p hpq.symm
    · intro hqp
      exact hqp.2 hpqadj.symm
    · intro z ⟨hzp, hzq⟩
      have hcomp_pz : p ≠ z ∧ ¬ K.Adj p z := hzp
      refine ⟨?_, fun hzp' => hcomp_pz.1 hzp'.symm⟩
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.compl_adj]
      refine ⟨fun hqz => hzq (by simpa using hqz.symm), fun hqz => ?_⟩
      exact hcomp_pz.2 (hdom ⟨hqz, by simpa using hcomp_pz.1.symm⟩).1
  · exact not_dominated_nonadjacent K hKnonperfect hKproper p q hpq hpqadj hdom

end PaperLib.PerfectGraph
