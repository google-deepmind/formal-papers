/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# Where a complete vertex sees an odd path

Let `X` be an anticonnected set in a Berge graph, and let `P = p₁-⋯-pₙ` be an odd path whose ends
are `X`-complete and with no `X`-complete edge. Then an `X`-complete vertex is adjacent to `p₁` or
`p₂`, or its only neighbour in the interior of `P` is `pₙ₋₁`.

## Main results

* `adj_first_two_or_only_penultimate`: the two outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge, let `X` be anticonnected, and let `P` be a path of odd length from `p₁` to
`pₙ`, such that `p₁` and `pₙ` are `X`-complete, and no edge of `P` is `X`-complete. If `v` is
`X`-complete, then `v` is adjacent to `p₁` or `p₂`, or the only neighbour of `v` in the interior of
`P` is `pₙ₋₁`. This is statement 2.5 of Chudnovsky, Robertson, Seymour and Thomas (2006). It is
false if `X` is not anticonnected.

Otherwise the first neighbour of `v` on `P` is some `p_k` with `3 ≤ k ≤ n - 2`, and `X` contains a
leap `a, b` for `P`. Then `a-p₂-⋯-p_k-v-a` and `b-p₁-⋯-p_k-v-b` are two holes, and the length of one
of them is odd. -/
theorem adj_first_two_or_only_penultimate [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {X : Set V} (hX : AnticonnectedSet G X) {p : List V} {p₁ pn : V} (hp : IsPathFrom G p p₁ pn)
    (hodd : Odd (pathLength p)) (hp₁ : VertexComplete G p₁ X) (hpn : VertexComplete G pn X)
    (hnoedge : ¬ ∃ u ∈ p, ∃ v ∈ p, EdgeComplete G X u v) (hlen : 2 ≤ p.length) {v : V}
    (hv : VertexComplete G v X) :
    (G.Adj v p₁ ∨ G.Adj v p[1]) ∨
      {w : V | w ∈ interior p ∧ G.Adj v w} = {p[p.length - 2]} := by
  by_contra! h
  obtain ⟨⟨h0, h1⟩, hset⟩ := h
  have hpl := hp.isPathList.length_eq_pathLength_add_one
  obtain ⟨w, hw, hvw⟩ := exists_interior_adj_of_vertexComplete hG hX hp hodd hp₁ hpn hnoedge hv
  obtain ⟨k, ⟨hk, hvk⟩, hmin⟩ := exists_isLeast_positions ⟨w, interior_subset hw, hvw⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact h0 (hp.getElem_zero ▸ hvk)
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact h1 hvk
  have hkn : k + 2 < p.length := by
    by_contra hkn
    have hall : ∀ x ∈ interior p, G.Adj v x → x = p[p.length - 2] := by
      intro x hx hvx
      obtain ⟨j, hj, hj1, hj2, rfl⟩ := mem_interior_iff_exists_getElem.mp hx
      have := hmin ⟨hj, hvx⟩
      exact getElem_congr_idx (by omega)
    exact hset (Set.Subset.antisymm (fun x hx => hall x hx.1 hx.2)
      (Set.singleton_subset_iff.mpr (hall w hw hvw ▸ ⟨hw, hvw⟩)))
  obtain ⟨-, a, ha, b, hb, hleap⟩ := ((completeEdge_or_leap_or_short_antipath G hG X hX p p₁ pn hp
    hodd hp₁ hpn).resolve_left hnoedge).resolve_right fun h => by
      have := h.pathLength_eq
      obtain ⟨m, hm⟩ := hodd
      omega
  obtain ⟨hap, hbp⟩ := hleap.notMem
  obtain ⟨-, -, -, -, hA, hB⟩ := hleap
  have hvp : v ∉ (p.drop 0).take (k - 0 + 1) := by
    intro hm
    obtain ⟨j, hj, -, hjk, rfl⟩ := (mem_slice_iff p k.zero_le hk).mp hm
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact h1 (hp.isPathList.adj_succ _)
    · have hj' : j - 1 < p.length := by omega
      have := hmin ⟨hj', (hp.adj_iff hj hj').mpr (by omega)⟩
      omega
  -- a vertex of `X` that sees exactly `p[i]` on `p[i]-⋯-p[k]` closes a hole through `v`
  have hpar : ∀ s i, s ∈ X → s ∉ p → i < k →
      (∀ (j : ℕ) (hj : j < p.length), i ≤ j → j ≤ k → (G.Adj s p[j] ↔ j = i)) → Odd (k - i) := by
    intro s i hs hsp hik hsi
    have hodd' := odd_pathLength_of_two_attachments hG (hp.isPathList.isPathFrom_slice hik.le hk)
      (s := s) (t := v) (by rw [pathLength.eq_1, length_slice p hik.le hk]; omega) (hv s hs).symm ?_
      ?_
    · rwa [pathLength.eq_1, length_slice p hik.le hk, Nat.add_sub_cancel] at hodd'
    · intro x hx
      obtain ⟨j, hj, hij, hjk, rfl⟩ := (mem_slice_iff p hik.le hk).mp hx
      rw [hsi j hj hij hjk, hp.nodup.getElem_inj_iff]
    · intro x hx
      obtain ⟨j, hj, hij, hjk, rfl⟩ := (mem_slice_iff p hik.le hk).mp hx
      refine ⟨fun h => getElem_congr_idx (by have := hmin ⟨hj, h⟩; omega), fun h => h ▸ hvk⟩
  have ha1 := Nat.odd_iff.mp (hpar a 1 ha hap (by omega) fun j hj _ _ => by rw [hA j hj]; omega)
  have hb0 := Nat.odd_iff.mp (hpar b 0 hb hbp (by omega) fun j hj _ _ => by rw [hB j hj]; omega)
  omega

end PaperLib.PerfectGraph
