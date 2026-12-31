/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import Mathlib.Tactic.TypeStar

/-!
# Traversals of a choice of rungs

Let `F` be a set outside a `J`-strip system `(S, N)`, with two chosen vertices `f₁` and `fn`. The
steps in the proof of the attachment theorem look at the edges between `F` and one choice of rungs
`R`. They show that there is an edge `ij` of `J` such that, on all rungs except the one for `ij`,
the only edges to `F` join the vertices in `N i` to `f₁` and the vertices in `N j` to `fn`. This
file calls such an edge a traversal of `R`. The order of `i` and `j` matters, and exchanging `f₁`
and `fn` turns the traversal `ij` into the traversal `ji`.

At the end `i` of a traversal, the first vertex of every other rung is adjacent to `f₁`. Since `J`
is 3-connected, there are therefore two edges of `J` with no common end, one at `i` and one at `j`,
whose rungs both have a neighbour in `F`. The file proves this in a form that also avoids any one
given edge.

## Main definitions

* `IsTraversal`: a traversal of a choice of rungs

## Main results

* `exists_adj_avoiding`: an edge at a vertex that avoids a vertex and an edge
* `exists_disjoint_edges_avoiding`: two disjoint edges at the ends of an edge
* `IsTraversal.symm`: exchanging the two ends
* `IsTraversal.exists_disjoint_edges`: two disjoint edges whose rungs have neighbours in `F`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V} {F : Set V} {f₁ fn : V}
  {R R' : U → U → List V} {i j : U}

/-- Every vertex `v` of a 3-connected graph has a neighbour other than `x` that is not joined to `v`
by the edge `e`. -/
theorem exists_adj_avoiding [Finite U] (hJ : J.IsVertexConnected 3) (v x : U) (e : Sym2 U) :
    ∃ w : U, J.Adj v w ∧ w ≠ x ∧ s(v, w) ≠ e := by
  by_cases hv : v ∈ e
  · obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.mp hv
    obtain ⟨w, hvw, hwx, hwc⟩ := hJ.exists_adj_ne_ne v x c
    exact ⟨w, hvw, hwx, fun h => hwc (Sym2.congr_right.mp h)⟩
  · obtain ⟨w, hvw, hwx, -⟩ := hJ.exists_adj_ne_ne v x x
    refine ⟨w, hvw, hwx, ?_⟩
    rintro rfl
    exact hv (Sym2.mem_mk_left v w)

/-- Let `ij` be an edge of a 3-connected graph `J`, and let `e` be any edge. Then there are edges
`iw` and `jw'` of `J` different from `e` such that `i, w, j, w'` are distinct. -/
theorem exists_disjoint_edges_avoiding [Finite U] (hJ : J.IsVertexConnected 3) (hij : J.Adj i j)
    (e : Sym2 U) : ∃ w w' : U, J.Adj i w ∧ J.Adj j w' ∧ w ≠ j ∧ w' ≠ i ∧ [i, w, j, w'].Nodup ∧
      s(i, w) ≠ e ∧ s(j, w') ≠ e := by
  have hnd : ∀ {w w' : U}, J.Adj i w → J.Adj j w' → w ≠ j → w' ≠ i → w ≠ w' →
      [i, w, j, w'].Nodup := fun hiw hjw' hwj hw'i hww' =>
    by simp [hiw.ne, hij.ne, hw'i.symm, hwj, hww', hjw'.ne]
  by_cases hi : i ∈ e
  · -- the edge `jw'` avoids `i`, so it is different from `e`
    obtain ⟨w, hiw, hwj, hwe⟩ := exists_adj_avoiding hJ i j e
    obtain ⟨w', hjw', hw'i, hw'w⟩ := hJ.exists_adj_ne_ne j i w
    refine ⟨w, w', hiw, hjw', hwj, hw'i, hnd hiw hjw' hwj hw'i hw'w.symm, hwe, ?_⟩
    rintro rfl
    exact (Sym2.mem_iff.mp hi).elim hij.ne hw'i.symm
  · obtain ⟨w', hjw', hw'i, hwe⟩ := exists_adj_avoiding hJ j i e
    obtain ⟨w, hiw, hwj, hww'⟩ := hJ.exists_adj_ne_ne i j w'
    refine ⟨w, w', hiw, hjw', hwj, hw'i, hnd hiw hjw' hwj hw'i hww', ?_, hwe⟩
    rintro rfl
    exact hi (Sym2.mem_mk_left i w)

/-- The edge `ij` of `J` is a traversal of the choice of rungs `R` with respect to `F`, `f₁` and
`fn`: on every rung other than the one for `ij`, the only edges to `F` join the vertices in `N i` to
`f₁` and the vertices in `N j` to `fn`. -/
structure IsTraversal (G : SimpleGraph V) (J : SimpleGraph U) (N : U → Set V) (F : Set V)
    (f₁ fn : V) (R : U → U → List V) (i j : U) : Prop where
  /-- The vertices `i` and `j` are the ends of an edge of `J`. -/
  adj : J.Adj i j
  /-- The edges between `F` and a rung other than the one for `ij`. -/
  adj_iff : ∀ u v : U, J.Adj u v → s(u, v) ≠ s(i, j) → ∀ z ∈ R u v, ∀ f ∈ F,
    (G.Adj z f ↔ (z ∈ N i ∧ f = f₁) ∨ (z ∈ N j ∧ f = fn))

/-- If `ij` is a traversal with respect to `f₁` and `fn`, then `ji` is a traversal with respect to
`fn` and `f₁`. -/
theorem IsTraversal.symm (hT : IsTraversal G J N F f₁ fn R i j) :
    IsTraversal G J N F fn f₁ R j i :=
  ⟨hT.adj.symm, fun u v huv hne z hz f hf =>
    (hT.adj_iff u v huv (fun h => hne (h.trans Sym2.eq_swap)) z hz f hf).trans or_comm⟩

/-- Being a traversal depends only on the rungs of the edges of `J`. -/
theorem IsTraversal.congr (hT : IsTraversal G J N F f₁ fn R i j)
    (h : ∀ u v : U, J.Adj u v → R u v = R' u v) : IsTraversal G J N F f₁ fn R' i j :=
  ⟨hT.adj, fun u v huv hne z hz => hT.adj_iff u v huv hne z (by rwa [h u v huv])⟩

/-- Let `ij` be a traversal of a choice of rungs, and let `f₁` lie in `F`. For every other edge `iw`
at `i`, the rung for `iw` has a vertex in `N i` that is adjacent to `f₁`. -/
theorem IsTraversal.exists_adj_first (hT : IsTraversal G J N F f₁ fn R i j)
    (hR : RungChoice G J S N R) (hf₁ : f₁ ∈ F) {w : U} (hiw : J.Adj i w) (hwj : w ≠ j) :
    ∃ z ∈ R i w, z ∈ N i ∧ G.Adj z f₁ := by
  obtain ⟨z, hz, -, hzN, -⟩ := (hR.isUVRung i w hiw).exists_head
  exact ⟨z, hz, hzN, (hT.adj_iff i w hiw (fun h => hwj (Sym2.congr_right.mp h)) z hz f₁ hf₁).mpr
    (Or.inl ⟨hzN, rfl⟩)⟩

/-- Let `ij` be a traversal of a choice of rungs `R`, let `f₁` and `fn` lie in `F`, and let `e` be
any edge. Then there are edges `iw` and `jw'` of `J` different from `e` and with no common end, such
that the rung for `iw` has a neighbour of `f₁` and the rung for `jw'` has a neighbour of `fn`. -/
theorem IsTraversal.exists_disjoint_edges [Finite U] (hT : IsTraversal G J N F f₁ fn R i j)
    (hJ : J.IsVertexConnected 3) (hR : RungChoice G J S N R) (hf₁ : f₁ ∈ F) (hfn : fn ∈ F)
    (e : Sym2 U) : ∃ w w' : U, J.Adj i w ∧ J.Adj j w' ∧ [i, w, j, w'].Nodup ∧
      s(i, w) ≠ e ∧ s(j, w') ≠ e ∧ (∃ z ∈ R i w, G.Adj z f₁) ∧ ∃ z ∈ R j w', G.Adj z fn := by
  obtain ⟨w, w', hiw, hjw', hwj, hw'i, hnd, he, he'⟩ := exists_disjoint_edges_avoiding hJ hT.adj e
  obtain ⟨z, hz, -, hzf⟩ := hT.exists_adj_first hR hf₁ hiw hwj
  obtain ⟨z', hz', -, hzf'⟩ := hT.symm.exists_adj_first hR hfn hjw' hw'i
  exact ⟨w, w', hiw, hjw', hnd, he, he', ⟨z, hz, hzf⟩, z', hz', hzf'⟩

section Examples

/-- The path `0, 1, 2` and a second path `0, 3, 4, 2`. -/
private def traversalWitness : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(0, 1), (1, 2), (0, 3), (3, 4), (4, 2)]

private instance : DecidableRel traversalWitness.Adj := fun x y => by
  unfold traversalWitness; infer_instance

/-- The path `0, 1, 2, 3`. -/
private def pathWitness : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(0, 1), (1, 2), (2, 3)]

private instance : DecidableRel pathWitness.Adj := fun x y => by
  unfold pathWitness; infer_instance

/-- The first vertices of the rungs at each vertex of `J`. -/
private def headWitness : Fin 4 → List (Fin 5) := ![[0], [0, 1], [1, 2], [2]]

/-- The rungs of the edges `01`, `12` and `23` of `J` are `[0]`, `[1]` and `[2]`. -/
private def rungWitness (u v : Fin 4) : List (Fin 5) :=
  if u = 0 ∨ v = 0 then [0] else if u = 3 ∨ v = 3 then [2] else [1]

private theorem adj_iff_witness : ∀ u v, pathWitness.Adj u v → s(u, v) ≠ s(1, 2) →
    ∀ z ∈ rungWitness u v, (traversalWitness.Adj z 3 ↔ z ∈ headWitness 1) ∧
      (traversalWitness.Adj z 4 ↔ z ∈ headWitness 2) := by
  decide

/-- In `traversalWitness`, the edge `12` is a traversal with respect to `3` and `4`: the vertex `3`
sees the rung of `01`, and the vertex `4` sees the rung of `23`. -/
example : IsTraversal traversalWitness pathWitness (fun u => {x | x ∈ headWitness u}) {3, 4} 3 4
    rungWitness 1 2 := by
  refine ⟨by decide, fun u v huv hne z hz => ?_⟩
  have h := adj_iff_witness u v huv hne z hz
  rintro f (rfl | rfl) <;> simp [h]

end Examples

end PaperLib.PerfectGraph
