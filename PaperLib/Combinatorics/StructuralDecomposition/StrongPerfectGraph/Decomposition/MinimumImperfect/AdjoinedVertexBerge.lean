/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AdjoinVertex
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import Mathlib.Tactic.TypeStar

/-!
# Adjoining a vertex keeps the graph Berge

Let `(A, B)` be a balanced pair with `A ∪ B` equal to the whole vertex set, and let `B₁` be an
anticomponent of `B`. This file shows that adding to a Berge graph a new vertex `z` whose neighbours
are exactly the vertices of `B₁` gives a Berge graph. This is the first step in the proof that a
minimum imperfect graph has no balanced skew partition.

An odd hole or odd antihole that avoids `z` comes from the old graph. If a hole contains `z`, then
the two neighbours of `z` on it lie in `B₁`, and no other vertex of `B` is on it. So the rest of the
hole is a path with ends in `B₁` and interior in `A`, and balance makes its length even. If an
antihole contains `z`, then exactly two other vertices of it are nonadjacent to `z`, and the rest of
it is an antipath between these two, with ends in `A` and interior in `B₁`.

## Main results

* `berge_attachCliqueGraph`: the new graph is Berge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Every hole of `G' = G.attachCliqueGraph B₁` that passes through the new vertex `z = none`
has even length. -/
private theorem even_length_attachCliqueGraph {V : Type*}
    {G : SimpleGraph V} {A B B₁ : Set V}
    (hAB : A ∪ B = Set.univ) (hbal : IsBalanced G A B)
    (hB₁ : IsAnticomponent G B B₁)
    {c : List (Option V)} (hc : IsHoleList (G.attachCliqueGraph B₁) c)
    (hz : (none : Option V) ∈ c) :
    Even c.length := by
  by_contra hne
  have hodd : Odd c.length := Nat.not_even_iff_odd.mp hne
  have h5 : 5 ≤ c.length := by
    have := hc.four_le_length
    obtain ⟨k, hk⟩ := hodd
    omega
  obtain ⟨q, x, y, hq, hlen, hx, hy, hint⟩ := hc.exists_path_of_attachCliqueGraph hz
  have hq2 : 2 ≤ pathLength q := by rw [pathLength.eq_1]; omega
  refine hbal.1 x y q (hB₁.subset hx) (hB₁.subset hy) (hq.not_adj_of_two_le_pathLength hq2) hq
    (fun u hu => ?_) (by rw [Nat.odd_iff] at hodd ⊢; rw [pathLength.eq_1]; omega)
  -- a vertex of `B \ B₁` would be adjacent to both ends of the path
  refine (hAB ▸ Set.mem_univ u : u ∈ A ∪ B).resolve_right fun huB => ?_
  have hcompl : G.IsCompleteBetween B₁ (B \ B₁) := hB₁.complete_sdiff
  exact hq.not_adj_both_ends (by omega) (interior_subset hu)
    ⟨hcompl hx ⟨huB, hint u hu⟩, hcompl hy ⟨huB, hint u hu⟩⟩

/-- Every antihole of `G' = G.attachCliqueGraph B₁`, that is, every hole of `(G')ᶜ`, that passes
through the new vertex `z = none` has even length. -/
private theorem even_length_compl_attachCliqueGraph {V : Type*}
    {G : SimpleGraph V} {A B B₁ : Set V}
    (hAB : A ∪ B = Set.univ) (hbal : IsBalanced G A B)
    (hB₁ : IsAnticomponent G B B₁)
    {c : List (Option V)} (hc : IsHoleList ((G.attachCliqueGraph B₁)ᶜ) c)
    (hz : (none : Option V) ∈ c) :
    Even c.length := by
  by_contra hne
  have hodd : Odd c.length := Nat.not_even_iff_odd.mp hne
  have h5 : 5 ≤ c.length := by
    have := hc.four_le_length
    obtain ⟨k, hk⟩ := hodd
    omega
  obtain ⟨q, x, y, hq, hlen, hx, hy, hadj, hint⟩ :=
    hc.exists_antipath_of_attachCliqueGraph_compl hz
  -- an end in `B` would be complete to `B₁`, but it has a nonneighbour in the interior of `q`
  have hcompl : G.IsCompleteBetween B₁ (B \ B₁) := hB₁.complete_sdiff
  obtain ⟨u, hu, hxu⟩ := hq.exists_interior_adj_head (by omega)
  obtain ⟨v, hv, hyv⟩ := hq.exists_interior_adj_last (by omega)
  have hxA : x ∈ A := (hAB ▸ Set.mem_univ x : x ∈ A ∪ B).resolve_right fun hxB =>
    hxu.2 (hcompl (hint u hu) ⟨hxB, hx⟩).symm
  have hyA : y ∈ A := (hAB ▸ Set.mem_univ y : y ∈ A ∪ B).resolve_right fun hyB =>
    hyv.2 (hcompl (hint v hv) ⟨hyB, hy⟩).symm
  exact hbal.2 x y q hxA hyA hadj hq (fun u hu => hB₁.subset (hint u hu))
    (by rw [Nat.odd_iff] at hodd ⊢; rw [pathLength.eq_1]; omega)

/-- Let `G` be Berge, let `(A, B)` be a balanced pair with `A ∪ B` the whole vertex set, and let
`B₁` be an anticomponent of `B`. Then the graph obtained from `G` by adding a new vertex adjacent
exactly to `B₁` is Berge. -/
theorem berge_attachCliqueGraph {V : Type*}
    {G : SimpleGraph V} (hG : IsBerge G) {A B B₁ : Set V}
    (hAB : A ∪ B = Set.univ) (hbal : IsBalanced G A B)
    (hB₁ : IsAnticomponent G B B₁) :
    IsBerge (G.attachCliqueGraph B₁) := by
  refine .of_forall_isHoleList (fun c hc => ?_) fun c hc => ?_
  · by_cases hz : none ∈ c
    · exact even_length_attachCliqueGraph hAB hbal hB₁ hc hz
    · exact even_length_of_attachCliqueGraph_hole hG hc hz
  · by_cases hz : none ∈ c
    · exact even_length_compl_attachCliqueGraph hAB hbal hB₁ hc hz
    · exact even_length_of_attachCliqueGraph_antihole hG hc hz

end PaperLib.PerfectGraph
