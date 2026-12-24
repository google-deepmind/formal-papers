/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.ReplaceOneRung
import Mathlib.Tactic.TypeStar

/-!
# Different traversals force `K₄`, without distinct ends

This file proves, for the case where the ends `f₁` and `fn` of the path may be equal, that two
choices of rungs with traversals on different edges force `J` to be `K₄`. Let the traversals be `hi`
and `jk`. For any choice of rungs with a traversal, every strip that meets the attachments of `F`
belongs to an edge meeting the traversal edge, and every edge with exactly one end on the traversal
edge has its strip meeting the attachments. Comparing the two choices shows that `h, i, j, k` are
distinct and that each of them is adjacent exactly to the other three.

## Main results

* `k4_neighbourhoods`: `J` is `K₄` on the two traversal edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*}

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. Let `F` be a
set outside the system such that every connected subset of `F` whose attachments are not local
equals `F`. Suppose also that for every choice of rungs forming a line graph `L(H)`, the neighbours
of no vertex of `F` saturate `L(H)`, and `L(H)` is nondegenerate if `J` is isomorphic to `K₄`.
Suppose every broad choice of rungs has a traversal and every choice of rungs is broad. Let `R` have
traversal `hi` and `R'` have traversal `jk`, where `hi` and `jk` are different edges. Then `h, i, j,
k` are distinct, and each of them is adjacent in `J` exactly to the other three. -/
theorem k4_neighbourhoods [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (F : Set V) (f₁ fn : V) (hf₁ : f₁ ∈ F) (hfn : fn ∈ F)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (Rc : U → U → List V) (K : Set V)
        (phi : H.lineGraph ≃g G.induce K),
        K = ⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ Rc a b} →
        FormsLineGraph G J S N Rc H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
              (↑(phi ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (hbroadUnique : ∀ Rc : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc →
      ∃ p q : U, IsTraversal G J N F f₁ fn Rc p q)
    (hallBroad : ∀ Rc : U → U → List V, RungChoice G J S N Rc →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc)
    {R R' : U → U → List V} {h i j k : U}
    (hR : RungChoice G J S N R) (hR' : RungChoice G J S N R')
    (htrav : IsTraversal G J N F f₁ fn R h i)
    (htrav' : IsTraversal G J N F f₁ fn R' j k)
    (hne : s(h, i) ≠ s(j, k)) :
    [h, i, j, k].Nodup ∧
      (∀ w : U, J.Adj h w ↔ (w = i ∨ w = j ∨ w = k)) ∧
      (∀ w : U, J.Adj i w ↔ (w = h ∨ w = j ∨ w = k)) ∧
      (∀ w : U, J.Adj j w ↔ (w = h ∨ w = i ∨ w = k)) ∧
      (∀ w : U, J.Adj k w ↔ (w = h ∨ w = i ∨ w = j)) :=
  k4_of_traversals_meet hJ hf₁ hfn hR hR' htrav htrav' hne
    (fun _ _ huv hK => attachment_edges_meet_traversal G hG J hJ S N hSN F f₁ fn hallNotSat
      hbroadUnique hallBroad R hR h i htrav huv hK)
    fun _ _ huv hK => attachment_edges_meet_traversal G hG J hJ S N hSN F f₁ fn hallNotSat
      hbroadUnique hallBroad R' hR' j k htrav' huv hK

end PaperLib.PerfectGraph
