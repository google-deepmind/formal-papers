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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.CommonNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.OddPathCompleteEdge
import Mathlib.Tactic.TypeStar

/-!
# No complete vertex next to the start of a path

Let `G` be in `F₁₁`, let `X` be anticonnected, and let `p₁-⋯-pₙ` with `n ≥ 4` be a path whose ends
are `X`-complete and whose internal vertices are not. This file shows that no `X`-complete vertex
`y` is adjacent to both `p₁` and `p₂`. The path has even length, so `n ≥ 5`, and `pₙ` sees neither
`p₂` nor `p₃`. So some `x ∈ X` is nonadjacent to `p₂` and `p₃`. Let `i > 1` be smallest with `x`
adjacent to `pᵢ`. Then `x-p₁-⋯-pᵢ-x` is a hole of length at least six, and `y` is adjacent to its
three consecutive vertices `x, p₁, p₂`. This is impossible in `F₁₁`.

## Main results

* `not_exists_complete_adj_first_edge`: no such vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 24.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Let `G` be in `F₁₁`, let `X` be anticonnected, and let `p₁-⋯-pₙ` be a path with `n ≥ 4` whose
ends are `X`-complete and whose internal vertices are not. Then no `X`-complete vertex is adjacent
to both `p₁` and `p₂`. This is statement 24.3 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem not_exists_complete_adj_first_edge [Finite V] (hG : InF11 G) {X : Set V}
    (hX : AnticonnectedSet G X) {p₁ p₂ pₙ : V} {r : List V}
    (hp : IsPathFrom G (p₁ :: p₂ :: r) p₁ pₙ) (hr : 2 ≤ r.length) (hp₁ : VertexComplete G p₁ X)
    (hpₙ : VertexComplete G pₙ X)
    (hint : ∀ w ∈ interior (p₁ :: p₂ :: r), ¬ VertexComplete G w X) :
    ¬ ∃ y, VertexComplete G y X ∧ G.Adj y p₁ ∧ G.Adj y p₂ := by
  rintro ⟨y, hy, hyp₁, hyp₂⟩
  -- the path has even length, so it has at least five vertices
  have hodd : ¬ Odd (pathLength (p₁ :: p₂ :: r)) := fun hodd =>
    hp.no_completeEdge_of_interior
      (hp.not_adj_of_two_le_pathLength (by simp only [pathLength_cons, List.length_cons]; omega))
      hint (exists_edgeComplete_of_odd_path hG hp hodd hX hp₁ hpₙ)
  obtain ⟨p₃, r, rfl⟩ := List.exists_cons_of_length_pos (show 0 < r.length by omega)
  simp only [pathLength_cons, List.length_cons, Nat.not_odd_iff] at hodd hr
  have hT : IsPathFrom G (p₂ :: p₃ :: r) p₂ pₙ := hp.tail (by simp)
  have hT' : IsPathFrom G (p₃ :: r) p₃ pₙ := hT.tail (by simp)
  have hp₁₂ : G.Adj p₁ p₂ := hp.adj_second (by simp)
  have hp₂₃ : G.Adj p₂ p₃ := hT.adj_second (by simp)
  have hp₂ₙ : ¬ G.Adj p₂ pₙ :=
    hT.not_adj_of_two_le_pathLength (by simp only [pathLength_cons, List.length_cons]; omega)
  have hp₃ₙ : ¬ G.Adj p₃ pₙ :=
    hT'.not_adj_of_two_le_pathLength (by simp only [pathLength_cons]; omega)
  have hmem : ∀ w ∈ p₂ :: p₃ :: r, w ≠ pₙ → w ∈ interior (p₁ :: p₂ :: p₃ :: r) := fun w hw hne =>
    hp.mem_interior_iff.mpr ⟨List.mem_cons_of_mem _ hw, (hp.mem_tail_iff.mp hw).2, hne⟩
  -- some `x ∈ X` misses `p₂` and `p₃`
  obtain ⟨x, hx, hxp₂, hxp₃⟩ := exists_common_nonneighbour hG hX (anticonnectedSet_singleton pₙ)
    (fun x hx w hw => (hw : w = pₙ) ▸ (hpₙ x hx).symm) hp₂₃
    (hint p₂ (hmem p₂ (by simp) fun h => hp₃ₙ (h ▸ hp₂₃.symm)))
    (hint p₃ (hmem p₃ (by simp) fun h => hp₂ₙ (h ▸ hp₂₃)))
    (fun h => hp₂ₙ (h pₙ rfl)) (fun h => hp₃ₙ (h pₙ rfl))
  -- the part of the path from `p₂` to the first neighbour of `x`
  obtain ⟨S, s, hSp, hS, hxS⟩ := hT.exists_prefix_to_first (Q := G.Adj x)
    ⟨pₙ, hT.ends_mem.2, (hpₙ x hx).symm⟩
  have hs := hS.ends_mem.2
  have hxs : G.Adj x s := (hxS s hs).mpr rfl
  have h3 : 3 ≤ S.length := hS.three_le_length_of_not_adj (fun h => hxp₂ (h ▸ hxs.symm)) fun h =>
    hxp₃ (hT.eq_of_adj_head (hSp.subset hs) h (by simp) hp₂₃ ▸ hxs.symm)
  have hp₁S : ∀ w ∈ S, (G.Adj p₁ w ↔ w = p₂) := fun w hw =>
    ⟨fun h => hp.eq_of_adj_head (List.mem_cons_of_mem _ (hSp.subset hw)) h (by simp) hp₁₂,
      fun h => h ▸ hp₁₂⟩
  exact (not_adj_ends_of_two_attachments hG.toInF10 hS h3 (hp₁ x hx) hp₁S hxS hyp₁ (hy x hx)).1 hyp₂

end PaperLib.PerfectGraph
