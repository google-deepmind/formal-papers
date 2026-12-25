/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedLeap
import Mathlib.Tactic.TypeStar

/-!
# Moving a balanced pair

Let `(A, B)` be a balanced pair in a Berge graph and let `C` be a set outside `A ∪ B`. If `A` is
connected, every vertex of `B` sees `A`, and `A` is anticomplete to `C`, then `(C, B)` is balanced.
If `B` is anticonnected, no vertex of `A` is `B`-complete, and `B` is complete to `C`, then `(A, C)`
is balanced.

## Main results

* `balanced_transfer`: the two transfers

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.7)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- Let `(A, B)` be balanced in a Berge graph. If `B` is anticonnected, no vertex of `A` is
`B`-complete, and `B` is complete to `C`, then `(A, C)` is balanced. -/
private theorem balanced_transfer_of_isCompleteBetween [Finite V] (hG : IsBerge G)
    {A B C : Set V} (hbal : IsBalanced G A B) (hBanti : AnticonnectedSet G B)
    (hnc : ∀ a ∈ A, ¬ VertexComplete G a B) (hBC : G.IsCompleteBetween B C) :
    IsBalanced G A C := by
  refine ⟨fun u v p hu hv huv hp hpint hodd => ?_, fun u v p hu hv huv hp hpint hodd => ?_⟩
  · obtain ⟨w, hw, hwB⟩ := exists_vertexComplete_interior_of_balanced hG hbal hBanti hp hodd
      (hp.two_le_pathLength_of_odd_of_not_adj hodd huv) hpint
      (fun x hx => (hBC hx hu).symm) (fun x hx => (hBC hx hv).symm)
    exact hnc w (hpint w hw) hwB
  · obtain ⟨q, hq, hqint⟩ := hBanti.exists_antipath_interior_in (hnc u hu) (hnc v hv)
    have hsum := even_add_pathLength_of_two_antipaths hG hBC huv hp hpint hq hqint
    exact hbal.2 u v q hu hv huv hq hqint ((Nat.even_add'.mp hsum).mp hodd)

/-- Let `(A, B)` be balanced in a Berge graph and let `C` be outside `A ∪ B`. First, if `A` is
connected, every vertex of `B` has a neighbour in `A`, and `A` is anticomplete to `C`, then `(C, B)`
is balanced. Second, if `B` is anticonnected, no vertex of `A` is `B`-complete, and `B` is complete
to `C`, then `(A, C)` is balanced. This is statement 2.7 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem balanced_transfer [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (A B : Set V)
    (hbal : IsBalanced G A B) (C : Set V) (hC : C ⊆ (A ∪ B)ᶜ) :
    (ConnectedSet G A → (∀ b ∈ B, ∃ a ∈ A, G.Adj b a) → G.IsAntiCompleteBetween A C →
      IsBalanced G C B) ∧
    (AnticonnectedSet G B → (∀ a ∈ A, ¬ VertexComplete G a B) → G.IsCompleteBetween B C →
      IsBalanced G A C) := by
  refine ⟨fun hA hB hAC => ?_, balanced_transfer_of_isCompleteBetween hG hbal⟩
  -- the first statement is the second one in the complement
  refine balanced_compl.mp (balanced_transfer_of_isCompleteBetween hG.compl
    (balanced_compl.mpr hbal) hA.anticonnectedSet_compl (fun b hb hcomp => ?_) fun a ha c hc => ?_)
  · obtain ⟨a, ha, hadj⟩ := hB b hb
    exact ((G.compl_adj b a).mp (hcomp a ha)).2 hadj
  · exact (G.compl_adj a c).mpr ⟨fun h => hC hc (Or.inl (h ▸ ha)), hAC ha hc⟩

end PaperLib.PerfectGraph
