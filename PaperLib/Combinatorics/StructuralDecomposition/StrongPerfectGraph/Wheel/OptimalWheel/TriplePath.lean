/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteTriple
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.OppositeAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OffRimPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoKite
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours

/-!
# A path over three complete vertices

Let `(C, Y)` be an optimal wheel in a graph of the class `F₈` with no balanced skew partition. Then
there are three consecutive `Y`-complete rim vertices `p, q, r` and a path from `p` to `r` off the
wheel. The interior of the path has no `Y`-complete vertex and no rim neighbours other than
`p, q, r`.

The rim has two nonadjacent vertices of opposite wheel parity. So there is a path between two such
vertices whose interior is off the wheel and has no `Y`-complete vertex. The theorem on attachments
of opposite wheel parity, applied to this interior, gives the result.

## Main results

* `exists_path_of_opposite_attachments`: the theorem on attachments, for an optimal wheel
* `exists_triple_path_of_optimalWheel`: the three vertices and the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {C : List V} {Y : Set V}

/-- Let `(C, Y)` be an optimal wheel with no kite in a graph of the class `F₆`. Let `F` be a
connected set off `C` and `Y` with no `Y`-complete vertex. Suppose two rim vertices of opposite
wheel parity have neighbours in `F`, and two distinct nonadjacent rim vertices do. Then there are
consecutive `Y`-complete rim vertices `p, q, r` and a path from `p` to `r` with interior in `F`,
such that the interior has no rim neighbours other than `p, q, r`. This is statement 16.2 of
Chudnovsky, Robertson, Seymour and Thomas (2006) for an optimal wheel with no kite. -/
theorem exists_path_of_opposite_attachments (hG : InF6 G) (hopt : OptimalWheel G C Y)
    (hnokite : ¬ ∃ q, IsKite G C Y q) {F : Set V} (hF : ConnectedSet G F)
    (hFC : ∀ f ∈ F, f ∉ C ∧ f ∉ Y ∧ ¬ VertexComplete G f Y)
    (hopp : ∃ a ∈ attachments G F {u | u ∈ C}, ∃ b ∈ attachments G F {u | u ∈ C},
      OppositeWheelParity G C Y a b)
    (hnadj : ∃ a ∈ attachments G F {u | u ∈ C}, ∃ b ∈ attachments G F {u | u ∈ C},
      a ≠ b ∧ ¬ G.Adj a b) :
    ∃ p q r P, IsTriplePath G C Y F p q r P := by
  rcases wheel_or_triple_of_opposite_attachments hG hopt.toIsWheel hF hFC hopp hnadj with
    ⟨v, hv, hw'⟩ | ⟨v, hv, h4, p, q, r, htriple, -⟩ | h
  · exact (hopt.not_isWheel_union_singleton (hFC v hv).2.1 C hw').elim
  · obtain ⟨hvC, hvY, hvnc⟩ := hFC v hv
    exact (hnokite ⟨v, htriple.isKite hopt.toIsWheel hvC hvY hvnc h4⟩).elim
  · exact h

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Then
there are consecutive `Y`-complete rim vertices `p, q, r` and a path `P` from `p` to `r` such that
no internal vertex of `P` is in `C` or `Y` or is `Y`-complete, and the interior of `P` has no rim
neighbours other than `p, q, r`. This is statement 23.1 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem exists_triple_path_of_optimalWheel (hG : InF8 G) (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (hopt : OptimalWheel G C Y) :
    ∃ p q r P, IsTriplePath G C Y {v | v ∉ C ∧ v ∉ Y ∧ ¬ VertexComplete G v Y} p q r P := by
  have hw := hopt.toIsWheel
  obtain ⟨a', b', c', d', ha, hb, hc, hd, hab, hcd, h1, h2, h3, h4⟩ := hw.exists_edges
  obtain ⟨a, -, b, -, hopp, hnadj⟩ :=
    hw.exists_opposite_not_adj hG.isBerge ha hb hc hd hab hcd h1 h2 h3 h4
  obtain ⟨u, v, R, huv, hnuv, hR, hRint⟩ := hopp.exists_path_off_rim hw hG.toInF6 hbsp hnadj
  have h3 := hR.three_le_length_of_not_adj huv.ne hnuv
  have hu : u ∈ attachments G {w | w ∈ interior R} {w | w ∈ C} :=
    ⟨huv.left_mem, hR.exists_interior_adj_head h3⟩
  have hv : v ∈ attachments G {w | w ∈ interior R} {w | w ∈ C} :=
    ⟨huv.right_mem, hR.exists_interior_adj_last h3⟩
  obtain ⟨p, q, r, Q, h⟩ := exists_path_of_opposite_attachments hG.toInF6 hopt
    (not_exists_kite_of_optimalWheel G hG hbsp C Y hopt) hR.isPathList.connectedSet_interior hRint
    ⟨u, hu, v, hv, huv⟩ ⟨u, hu, v, hv, huv.ne, hnuv⟩
  exact ⟨p, q, r, Q, h.mono hRint⟩

end PaperLib.PerfectGraph
