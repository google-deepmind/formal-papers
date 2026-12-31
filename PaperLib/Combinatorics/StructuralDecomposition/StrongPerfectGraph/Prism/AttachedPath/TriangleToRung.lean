/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# Paths attached to a triangle and a path of a prism

Let `f` be a path from `s` to `t` outside a prism of a Berge graph, and let `s ≠ t`. Suppose all
edges between `f` and the prism end in the triangle `a`, except edges at `t`, and all of them end on
the path `R m`, except edges at `s`. If the attachments of `f` are not local, then `s` is adjacent
to the two vertices `a l` with `l ≠ m`. If `s` were adjacent to only one of them, then this vertex
could be linked onto the triangle `b`.

## Main results

* `joinsTriangleToRung_of_triangle_and_rung`: `s` sees two vertices of the triangle

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V}
  {s t : V}

/-- Let `f` be a path from `s` to `t ≠ s` outside a prism of a Berge graph. Suppose an edge between
them ends in a vertex `a l` unless it starts at `t`, and ends on the path `R m` unless it starts at
`s`. If two nonadjacent vertices on different paths of the prism have neighbours in `f`, then `s` is
adjacent to the two vertices `a l` with `l ≠ m`, and `t` has a neighbour on `R m` other than `a m`.
-/
theorem joinsTriangleToRung_of_triangle_and_rung (hG : IsBerge G)
    (hf : IsPathOutsidePrism G a b R f s t) (hst : s ≠ t) {m : Fin 3}
    (ha : ∀ z ∈ f, z ≠ t → ∀ l, ∀ y ∈ R l, G.Adj z y → y = a l)
    (hm : ∀ z ∈ f, z ≠ s → ∀ l, ∀ y ∈ R l, G.Adj z y → l = m) {i j : Fin 3} (hij : i ≠ j) {x y : V}
    (hx : x ∈ R i) (hfx : ∃ z ∈ f, G.Adj z x) (hy : y ∈ R j) (hfy : ∃ z ∈ f, G.Adj z y)
    (hxy : ¬ G.Adj x y) : JoinsTriangleToRung G a R m f s t := by
  obtain ⟨h, hf, hfR⟩ := hf
  -- one of the two vertices is a vertex `a l` with `l ≠ m`, and the other one is on `R m`
  wlog him : i ≠ m generalizing i j x y
  · exact this hij.symm hy hfy hx hfx (fun hyx => hxy hyx.symm)
      (fun hjm => hij ((not_not.mp him).trans hjm.symm))
  obtain ⟨z, hz, hzx⟩ := hfx
  obtain ⟨w, hw, hwy⟩ := hfy
  obtain rfl : z = s := by_contra fun hzs => him (hm z hz hzs i x hx hzx)
  obtain rfl := ha z hz hst i x hx hzx
  have hya : y ≠ a j := fun he => hxy (he ▸ h.adj_a hij)
  obtain rfl : w = t := by_contra fun hwt => hya (ha w hw hwt j y hy hwy)
  obtain rfl := hm w hw hst.symm j y hy hwy
  -- the third vertex of the triangle is also adjacent to `s`
  have hthird : ∀ l, l ≠ i → l ≠ j → G.Adj z (a l) := by
    intro l hli hlj
    by_contra hzl
    have key := adj_two_of_connectedSets hG (v := a i) (S₁ := ({z | z ∈ R j} \ {a j}) ∪ {z | z ∈ f})
      (S₂ := {z | z ∈ R i} \ {a i}) (S₃ := {z | z ∈ R l}) (a₁ := b j) (a₂ := b i) (a₃ := b l)
      ((h.isPathFrom j).connectedSet_sdiff_first.union hf.isPathList.connectedSet_setOf_mem
        (Or.inr ⟨y, ⟨hy, hya⟩, w, hw, hwy.symm⟩))
      (h.isPathFrom i).connectedSet_sdiff_first
      (h.isPathFrom l).isPathList.connectedSet_setOf_mem
      (Or.inl ⟨h.b_mem j, (h.ne j).symm⟩) ⟨h.b_mem i, (h.ne i).symm⟩ (h.b_mem l) (h.adj_b hij.symm)
      (h.adj_b hlj.symm) (h.adj_b hli.symm) ?_ ?_ ?_ ?_ ?_ ?_ ⟨z, Or.inr hz, hzx.symm⟩ ?_
      ⟨a l, h.a_mem l, h.adj_a hli.symm⟩
    · -- the vertex `a i` is adjacent to at most one vertex of the triangle `b`
      have hb : ∀ k, G.Adj (a i) (b k) → k = i := fun k hk => by_contra fun hki =>
        h.ne i (h.eq_b_of_adj (Ne.symm hki) (h.a_mem i) hk)
      rcases key with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
      exacts [hij (hb j h1).symm, hij (hb j h1).symm, hli (hb l h1)]
    · refine Set.disjoint_left.mpr fun v hv hv' => ?_
      rcases hv with hv | hv
      exacts [h.disjoint hij hv'.1 hv.1, hfR hv i hv'.1]
    · refine Set.disjoint_left.mpr fun v hv hv' => ?_
      rcases hv with hv | hv
      exacts [h.disjoint hlj hv' hv.1, hfR hv l hv']
    · exact Set.disjoint_left.mpr fun v hv hv' => h.disjoint hli hv' hv.1
    · rintro v (hv | hv) u hu hvu
      · exact ((h.adj_iff hij.symm hv.1 hu.1).mp hvu).resolve_left fun hc => hv.2 hc.1
      · by_cases hvw : v = w
        · exact absurd (hm v hv (hvw ▸ hst.symm) i u hu.1 hvu) hij
        · exact absurd (ha v hv hvw i u hu.1 hvu) hu.2
    · rintro v (hv | hv) u hu hvu
      · exact ((h.adj_iff hlj.symm hv.1 hu).mp hvu).resolve_left fun hc => hv.2 hc.1
      · by_cases hvz : v = z
        · subst hvz
          exact absurd (ha v hv hst l u hu hvu ▸ hvu) hzl
        · exact absurd (hm v hv hvz l u hu hvu) hlj
    · exact fun v hv u hu hvu =>
        ((h.adj_iff hli.symm hv.1 hu).mp hvu).resolve_left fun hc => hv.2 hc.1
    · obtain ⟨v, hv, hav⟩ := (h.isPathFrom i).isPathList.exists_adj_mem
        (h.two_le_length i) (h.a_mem i)
      exact ⟨v, ⟨hv, hav.ne'⟩, hav⟩
  refine ⟨fun {l} hl => ?_, ⟨y, hy, hya, hwy⟩, fun {v} hv {l u} hu hne hvu => ?_⟩
  · by_cases hli : l = i
    exacts [hli ▸ hzx, hthird l hli hl]
  · by_cases hvw : v = w
    · exact Or.inr ⟨hvw, hm v hv (hvw ▸ hst.symm) l u hu hvu⟩
    · have hul := ha v hv hvw l u hu hvu
      have hlj : l ≠ j := fun he => hne (he ▸ hul)
      exact Or.inl ⟨by_contra fun hvz => hlj (hm v hv hvz l u hu hvu), hlj, hul⟩

end PaperLib.PerfectGraph
