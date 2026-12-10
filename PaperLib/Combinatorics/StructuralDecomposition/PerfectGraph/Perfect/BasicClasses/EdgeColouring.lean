/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.BasicClasses.DeleteMatching
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.BasicClasses.MatchingColour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.BasicClasses.MaxDegreeMatching
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# König's edge colouring theorem

König's theorem says that the edges of a bipartite graph can be coloured with as many colours as its
maximum degree. This file proves it, stated as a colouring of the line graph. Removing a matching
that covers all vertices of maximum degree lowers the maximum degree, which gives the induction. It
is used to show that line graphs of bipartite graphs are perfect.

## Main results

* `colorable_lineGraph_maxDegree`: the line graph is colourable with the maximum degree

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* D. König, *Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre*, Math. Ann.
  77 (1916) 453–465, doi:10.1007/BF01456961
-/

public section

namespace PaperLib.PerfectGraph

/-- The maximum degree does not depend on the chosen decidability instance. -/
private lemma maxDegree_irrel {W : Type*} [Fintype W] (G : SimpleGraph W)
    (i₁ i₂ : DecidableRel G.Adj) :
    @SimpleGraph.maxDegree W G _ i₁ = @SimpleGraph.maxDegree W G _ i₂ := by
  rw [Subsingleton.elim i₁ i₂]

/-- A graph of maximum degree zero has no edges. -/
private lemma eq_bot_of_maxDegree_zero {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (h : G.maxDegree = 0) : G = ⊥ := by
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro huv
  have h1 : 0 < G.degree u := (SimpleGraph.degree_pos_iff_exists_adj G u).2 ⟨v, huv⟩
  have h2 := SimpleGraph.degree_le_maxDegree G u
  omega

/-- The line graph of an edgeless graph is colorable with no colors. -/
private lemma lineGraph_colorable_zero_of_eq_bot {W : Type*} (G : SimpleGraph W)
    (h : G = ⊥) : G.lineGraph.Colorable 0 := by
  subst h
  have : IsEmpty ((⊥ : SimpleGraph W).edgeSet) := by
    constructor
    rintro ⟨e, he⟩
    rw [SimpleGraph.edgeSet_bot] at he
    exact he
  exact SimpleGraph.Colorable.of_isEmpty 0

/-- König's edge-coloring theorem, in the form of an induction on a bound for
the maximum degree. -/
private lemma koenig_aux {W : Type*} [Fintype W] (d : ℕ) :
    ∀ (G : SimpleGraph W) [DecidableRel G.Adj],
      G.IsBipartite → (∀ v : W, G.degree v ≤ d) → G.lineGraph.Colorable d := by
  classical
  induction d with
  | zero =>
      intro G inst hb hd
      have h0 : G.maxDegree = 0 :=
        Nat.le_zero.1 (SimpleGraph.maxDegree_le_of_forall_degree_le G 0 hd)
      exact lineGraph_colorable_zero_of_eq_bot G (eq_bot_of_maxDegree_zero G h0)
  | succ d ih =>
      intro G inst hb hd
      classical
      by_cases h0 : G.maxDegree = 0
      · exact (lineGraph_colorable_zero_of_eq_bot G
          (eq_bot_of_maxDegree_zero G h0)).mono (Nat.zero_le _)
      · have hpos : 0 < G.maxDegree := Nat.pos_of_ne_zero h0
        obtain ⟨M, hM, hcover⟩ :=
          exists_matching_covering_maxDegree G hb hpos
        have hdrop := maxDegree_deleteEdges_le_of_covering_matching G M hM hcover
        have hbmax : G.maxDegree ≤ d + 1 :=
          SimpleGraph.maxDegree_le_of_forall_degree_le G _ hd
        have hb' : (G.deleteEdges M.edgeSet).IsBipartite :=
          SimpleGraph.Colorable.mono_left (SimpleGraph.deleteEdges_le _) hb
        have hd' : ∀ v : W, (G.deleteEdges M.edgeSet).degree v ≤ d := by
          intro v
          have h1 : (G.deleteEdges M.edgeSet).degree v
              ≤ (G.deleteEdges M.edgeSet).maxDegree :=
            SimpleGraph.degree_le_maxDegree _ v
          have h2 : (G.deleteEdges M.edgeSet).maxDegree ≤ G.maxDegree - 1 :=
            le_trans (le_of_eq (maxDegree_irrel _ _ _)) hdrop
          omega
        have hcol : (G.deleteEdges M.edgeSet).lineGraph.Colorable d :=
          ih (G.deleteEdges M.edgeSet) hb' hd'
        exact colorable_lineGraph_add_one_of_matching G M d hM hcol

/-- The line graph of a finite bipartite graph `H` can be coloured with as many colours as the
maximum degree of `H`. -/
theorem colorable_lineGraph_maxDegree
    {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hH : H.IsBipartite) :
    H.lineGraph.Colorable H.maxDegree :=
  open scoped Classical in
  koenig_aux H.maxDegree H hH (fun v => SimpleGraph.degree_le_maxDegree H v)

end PaperLib.PerfectGraph
