/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalConnector.Shapes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalConnector.PenultimateAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalConnector.ThirdOnPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalConnector.TriangleLegs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalConnector.UniqueAttachmentShape
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.NearestPathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ThreeTerminals
import Mathlib.Tactic.TypeStar

/-!
# A minimal connector has one of three shapes

Let `F` be a connected set that meets each of three sets `N 0, N 1, N 2`, with no vertex of `F` in
two of them. Suppose no connected subset of `F` with fewer vertices meets all three sets. This file
shows that `F` is a spider, a triangle with legs, or a through-path. The proof combines the other
results on minimal connectors in this folder.

## Main results

* `spider_or_triangleLegs_or_throughPath`: the three shapes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

private theorem getElem_congr_idx {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h
  rfl

/-- Let `F` be connected, meet each of `N 0, N 1, N 2`, and contain no vertex that lies in two of
them. If no connected subset of `F` with fewer vertices meets all three sets, then `F` is a spider,
a triangle with legs, or a through-path. -/
theorem spider_or_triangleLegs_or_throughPath
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V)
    (hFconn : ConnectedSet G F)
    (hmeet : ∀ i : Fin 3, ∃ f ∈ F, f ∈ N i)
    (hsep : ∀ w ∈ F, ∀ i j : Fin 3, i ≠ j → ¬ (w ∈ N i ∧ w ∈ N j))
    (hmin : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ i : Fin 3, ∃ f ∈ S, f ∈ N i) → F.ncard ≤ S.ncard) :
    (∃ v : Fin 3 → V, ∃ u : V, ∃ P : Fin 3 → List V, Spider G F N v u P) ∨
    (∃ v u : Fin 3 → V, ∃ P : Fin 3 → List V, TriangleLegs G F N v u P) ∨
    (∃ i j k : Fin 3, ∃ P : List V, ∃ a b : V, ThroughPath G F N i j k P a b) := by
  classical
  obtain ⟨v, hv, hpair, hfixed⟩ :=
    exists_witnesses_of_minimal_connected
      G F N hmeet hsep hmin
  obtain ⟨Q, hQ, hQF⟩ :=
    exists_isPathFrom_of_connected
      hFconn (hv 0).1 (hv 1).1
  by_cases hv2Q : v 2 ∈ Q
  · right
    right
    exact ⟨0, 1, 2, Q, v 0, v 1,
      throughPath_of_third_mem_path
        G F N v hv hpair hmin hfixed Q hQ hQF hv2Q⟩
  · obtain ⟨R, z, hR, hRF, hzQ, hRlen, hinter, hclean⟩ :=
      exists_nearest_path_attachment
        G F Q (v 2) hFconn hQ.1 hQF (hv 2).1 hv2Q
    have hQconn : ConnectedSet G {w : V | w ∈ Q} :=
      connectedSet_setOf_mem_of_isPathList
          hQ.1
    have hRconn : ConnectedSet G {w : V | w ∈ R} :=
      connectedSet_setOf_mem_of_isPathList
          hR.1
    have hzR : z ∈ R :=
      (isPathFrom_ends_mem hR).2
    have hUconn : ConnectedSet G ({w : V | w ∈ Q} ∪ {w : V | w ∈ R}) :=
      connectedSet_union
        hQconn hRconn (Or.inl ⟨z, hzQ, hzR⟩)
    have hUsub : {w : V | w ∈ Q} ∪ {w : V | w ∈ R} ⊆ F := by
      rintro w (hwQ | hwR)
      · exact hQF w hwQ
      · exact hRF w hwR
    have hcover : F = {w : V | w ∈ Q} ∪ {w : V | w ∈ R} := by
      symm
      apply hfixed _ hUsub hUconn
      intro i
      fin_cases i
      · exact Or.inl (isPathFrom_ends_mem hQ).1
      · exact Or.inl (isPathFrom_ends_mem hQ).2
      · exact Or.inr (isPathFrom_ends_mem hR).1
    obtain ⟨s, hs, hatt⟩ :=
      penultimate_neighbours_on_path_of_minimal
        G F N v hv hmin Q R z hQ hR hzQ hRlen hinter hcover
    have hRlast : R[R.length - 1]'(by omega) = z :=
      getElem_last_of_getLast? hR.2.2 (by omega)
    have hyz : G.Adj (R[R.length - 2]'(by omega)) z := by
      have hadj := path_adj_succ hR.1
        (show (R.length - 2) + 1 < R.length by omega)
      have hidx : R[(R.length - 2) + 1]'(by omega) = z := by
        rw [← hRlast]
        congr 1
        omega
      simpa [hidx] using hadj
    obtain ⟨d, hd, hdz⟩ := List.getElem_of_mem hzQ
    have hyd : G.Adj (R[R.length - 2]'(by omega)) (Q[d]'hd) := by
      simpa [hdz] using hyz
    rcases hatt with ⟨hsingle, _⟩ | ⟨hdouble, _⟩
    · have hds : d = s := (hsingle d hd).mp hyd
      have hzs : z = Q[s]'hs :=
        hdz.symm.trans (getElem_congr_idx hd hs hds)
      rcases spider_or_throughPath_of_unique_attachment
          G F N v hv hpair hmin Q R z s hQ hQF hR hRF hv2Q hzQ hRlen
          hinter hcover hclean hs hzs hsingle with hspider | hthrough
      · left
        exact ⟨v, hspider⟩
      · right
        right
        exact hthrough
    · obtain ⟨hsucc, hdouble⟩ := hdouble
      have hdzs : d = s ∨ d = s + 1 := (hdouble d hd).mp hyd
      have hzlocal : z = Q[s]'(by omega) ∨ z = Q[s + 1]'hsucc := by
        rcases hdzs with hds | hds
        · exact Or.inl (hdz.symm.trans (getElem_congr_idx hd (by omega) hds))
        · exact Or.inr (hdz.symm.trans (getElem_congr_idx hd hsucc hds))
      right
      left
      exact ⟨v,
        exists_triangleLegs_of_double_attachment
          G F N v hv hpair hmin Q R z s hQ hQF hR hRF hzQ hRlen
          hinter hcover hclean hsucc hdouble⟩

end PaperLib.PerfectGraph
