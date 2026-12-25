/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import Mathlib.Tactic.TypeStar

/-!
# First facts on a path with nonlocal attachments

Let `P` be a path from `p₁` to `p₂` outside the appearance, with attachments that are not local.
After the choice of a minimal path, the attachments of `P` without `p₂` are local, and so are those
of `P` without `p₁`. This file collects what is common to all cases. If these attachments lie in
sets `A₁` and `A₂`, then `p₁` sees only `A₁`, `p₂` sees only `A₂`, and an internal vertex sees only
vertices in both sets.

Some cases take a path of the appearance whose ends are neighbours of `p₁` and `p₂`, and close it
into a hole through `P`. In a Berge graph this hole is even, so the parity of the number of vertices
of `P` determines that of the path.

## Main results

* `IsNonlocalAttachmentPath.reverse`, `SplitAttachmentPath.reverse`: the hypotheses hold for the
  reversed path
* `SplitAttachmentPath.of_edges`: the hypotheses, read off from sets of edges of `H`
* `SplitAttachmentPath.mem_of_first_adj`, `SplitAttachmentPath.mem_of_last_adj`: where the edges
  seen by `p₁` and `p₂` lie
* `SplitAttachmentPath.exists_first_adj_notMem`: when `A₂` is local, `p₁` sees a vertex outside `A₂`
* `SplitAttachmentPath.edges_except_overlap`: only the ends attach, apart from an overlap vertex
* `SplitAttachmentPath.even_of_pathCompletion`: a completion and `P` have an even number of vertices
  together

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {P : List V} {p₁ p₂ : V}

/-! ### The hypotheses on the path -/

/-- The hypotheses still hold when the path is read backwards. -/
theorem IsNonlocalAttachmentPath.reverse (h : IsNonlocalAttachmentPath J φ P p₁ p₂) :
    IsNonlocalAttachmentPath J φ P.reverse p₂ p₁ :=
  { h with
    notMem := by simpa only [List.mem_reverse] using h.notMem
    not_local := by simpa only [List.mem_reverse] using h.not_local
    isPathFrom := h.isPathFrom.reverse
    ends_ne := h.ends_ne.symm }

namespace IsNonlocalAttachmentPath

variable (h : IsNonlocalAttachmentPath J φ P p₁ p₂)
include h

/-- The graph `H` is a subdivision of `J`. -/
private theorem isSubdivision : IsSubdivision J H := h.isBipartiteSubdivision.1

/-- The graph `H` is bipartite. -/
theorem isBipartite : H.IsBipartite := h.isBipartiteSubdivision.2

/-- The graph `H` is cyclically 3-connected. -/
theorem cyclicallyThreeConnected [Finite U] : CyclicallyThreeConnected H :=
  h.isSubdivision.cyclicallyThreeConnected h.isVertexConnected

/-- The first end of the path lies on the path. -/
theorem first_mem : p₁ ∈ P := h.isPathFrom.ends_mem.1

/-- The path has at least two vertices. -/
theorem two_le_length : 2 ≤ P.length :=
  h.isPathFrom.two_le_length_of_ends_ne h.ends_ne

end IsNonlocalAttachmentPath

/-! ### The two sets of attachments -/

/-- The edges given to the attachments of `A` lie in `S` exactly when the attachments of `A` are
vertices given to edges in `S`. -/
private theorem edgePreimage_attachments_subset_iff {A : Set V} {S : Set (Sym2 W)} :
    edgePreimage φ (attachments G A K) ⊆ S ↔ attachments G A K ⊆ edgeImage φ S :=
  edgePreimage_subset_iff.trans ⟨fun h _ hx => h ⟨hx, hx.1⟩, fun h _ hx => h hx.1⟩

/-- If the edges given to the attachments of the two shortened paths lie in `S₁` and `S₂`, then the
attachments lie in the vertex sets given to `S₁` and `S₂`. -/
theorem SplitAttachmentPath.of_edges {S₁ S₂ : Set (Sym2 W)}
    (h : IsNonlocalAttachmentPath J φ P p₁ p₂)
    (h₁ : edgePreimage φ (attachments G ({x | x ∈ P} \ {p₂}) K) ⊆ S₁)
    (h₂ : edgePreimage φ (attachments G ({x | x ∈ P} \ {p₁}) K) ⊆ S₂) :
    SplitAttachmentPath J φ P p₁ p₂ (edgeImage φ S₁) (edgeImage φ S₂) :=
  ⟨h, edgePreimage_attachments_subset_iff.mp h₁, edgePreimage_attachments_subset_iff.mp h₂⟩

variable {A₁ A₂ : Set V}

/-- The hypotheses still hold when the path is read backwards. -/
theorem SplitAttachmentPath.reverse (h : SplitAttachmentPath J φ P p₁ p₂ A₁ A₂) :
    SplitAttachmentPath J φ P.reverse p₂ p₁ A₂ A₁ :=
  ⟨h.toIsNonlocalAttachmentPath.reverse, by simpa only [List.mem_reverse] using h.last,
    by simpa only [List.mem_reverse] using h.first⟩

namespace SplitAttachmentPath

variable (h : SplitAttachmentPath J φ P p₁ p₂ A₁ A₂)
include h

/-- A neighbour of `p₁` in the appearance lies in `A₁`. -/
theorem first_adj_mem {x : V} (hx : x ∈ K) (ha : G.Adj p₁ x) : x ∈ A₁ :=
  h.first ⟨hx, p₁, ⟨h.first_mem, h.ends_ne⟩, ha.symm⟩

/-- A neighbour of `p₂` in the appearance lies in `A₂`. -/
theorem last_adj_mem {x : V} (hx : x ∈ K) (ha : G.Adj p₂ x) : x ∈ A₂ :=
  h.reverse.first_adj_mem hx ha

/-- A neighbour in the appearance of an internal vertex of the path lies in both sets. -/
theorem mid_adj_mem {z x : V} (hz : z ∈ P) (hz₁ : z ≠ p₁) (hz₂ : z ≠ p₂)
    (hx : x ∈ K) (ha : G.Adj z x) : x ∈ A₁ ∩ A₂ :=
  ⟨h.first ⟨hx, z, ⟨hz, hz₂⟩, ha.symm⟩, h.last ⟨hx, z, ⟨hz, hz₁⟩, ha.symm⟩⟩

/-- If the edges given to `A₂` are local, then `p₁` sees a vertex of `A₁` outside `A₂`. Otherwise
all attachments of the path would lie in `A₂`. -/
theorem exists_first_adj_notMem {S : Set (Sym2 W)} (hS : LocalForLineGraph H S)
    (hA₂ : A₂ = edgeImage φ S) : ∃ x ∈ A₁ \ A₂, G.Adj p₁ x := by
  by_contra! hn
  refine h.not_local (hS.mono (edgePreimage_attachments_subset_iff.mpr ?_))
  rw [← hA₂]
  rintro x ⟨hxK, z, hz, hxz⟩
  by_cases hz₁ : z = p₁
  · subst hz₁
    by_contra hx
    exact hn x ⟨h.first_adj_mem hxK hxz.symm, hx⟩ hxz.symm
  · exact h.last ⟨hxK, z, ⟨hz, hz₁⟩, hxz⟩

/-- Every edge from `P` to the appearance joins `p₁` to `A₁` or `p₂` to `A₂`, or ends in a vertex of
both sets. -/
private theorem edges_cases {x y : V} (hx : x ∈ P) (hy : y ∈ K) (ha : G.Adj x y) :
    (x = p₁ ∧ y ∈ A₁) ∨ (x = p₂ ∧ y ∈ A₂) ∨ y ∈ A₁ ∩ A₂ := by
  by_cases hx₁ : x = p₁
  · exact Or.inl ⟨hx₁, h.first_adj_mem hy (hx₁ ▸ ha)⟩
  by_cases hx₂ : x = p₂
  · exact Or.inr (Or.inl ⟨hx₂, h.last_adj_mem hy (hx₂ ▸ ha)⟩)
  exact Or.inr (Or.inr (h.mid_adj_mem hx hx₁ hx₂ hy ha))

/-- If the two sets share at most the vertex `r`, then every edge from `P` to the appearance that
misses `r` joins `p₁` to `A₁` or `p₂` to `A₂`. -/
theorem edges_except_overlap {r : V} (hoverlap : A₁ ∩ A₂ ⊆ {r}) :
    ∀ x ∈ P, ∀ y ∈ K, y ≠ r → G.Adj x y →
      (x = p₁ ∧ y ∈ A₁ \ {r}) ∨ (x = p₂ ∧ y ∈ A₂ \ {r}) := by
  intro x hx y hy hyr ha
  rcases h.edges_cases hx hy ha with hh | hh | hh
  · exact Or.inl ⟨hh.1, hh.2, hyr⟩
  · exact Or.inr ⟨hh.1, hh.2, hyr⟩
  · exact (hyr (hoverlap hh)).elim

/-- If the two sets are disjoint, then every edge from `P` to the appearance joins `p₁` to `A₁` or
`p₂` to `A₂`. -/
theorem edges_of_disjoint (hdisj : Disjoint A₁ A₂) :
    ∀ x ∈ P, ∀ y ∈ K, G.Adj x y → (x = p₁ ∧ y ∈ A₁) ∨ (x = p₂ ∧ y ∈ A₂) := fun _ hx _ hy ha =>
  (h.edges_cases hx hy ha).imp_right fun hh =>
    hh.resolve_right fun hh => Set.disjoint_left.mp hdisj hh.1 hh.2

/-- Let `S` complete the path `P` and avoid `A₁ ∩ A₂`. Then `S` and `P` have an even number of
vertices together, since `G` is Berge and they form the hole `S ++ P.reverse`. -/
theorem even_of_pathCompletion {S : List V} {a₁ a₂ : V}
    (hc : PathCompletion G K (A₁ ∩ A₂) p₁ p₂ S a₁ a₂) : Even (S.length + P.length) := by
  have := hc.path.two_le_length_of_ends_ne hc.ends_ne
  have := h.two_le_length
  refine even_length_add_of_ends_joined h.isBerge hc.path h.isPathFrom
    (fun x hx hxP => h.notMem _ hxP (hc.subset_K x hx)) (fun x hx y hy => ?_) (by omega)
  constructor
  · intro hadj
    by_cases hy₁ : y = p₁
    · exact Or.inl ⟨hc.only₁ x hx (hy₁ ▸ hadj.symm), hy₁⟩
    by_cases hy₂ : y = p₂
    · exact Or.inr ⟨hc.only₂ x hx (hy₂ ▸ hadj.symm), hy₂⟩
    · exact absurd (h.mid_adj_mem hy hy₁ hy₂ (hc.subset_K x hx) hadj.symm) (hc.avoid x hx)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hc.adj₁.symm
    · exact hc.adj₂.symm

omit h

/-- If the first set is given to the edges in `S`, then `p₁` sees only edges in `S`. -/
theorem mem_of_first_adj {S : Set (Sym2 W)}
    (h : SplitAttachmentPath J φ P p₁ p₂ (edgeImage φ S) A₂) {e : Sym2 W} (he : e ∈ H.edgeSet)
    (hadj : G.Adj p₁ (φ ⟨e, he⟩)) : e ∈ S :=
  (apply_mem_edgeImage_iff he).mp (h.first_adj_mem (φ ⟨e, he⟩).property hadj)

/-- If the second set is given to the edges in `S`, then `p₂` sees only edges in `S`. -/
theorem mem_of_last_adj {S : Set (Sym2 W)}
    (h : SplitAttachmentPath J φ P p₁ p₂ A₁ (edgeImage φ S)) {e : Sym2 W} (he : e ∈ H.edgeSet)
    (hadj : G.Adj p₂ (φ ⟨e, he⟩)) : e ∈ S :=
  h.reverse.mem_of_first_adj he hadj

end SplitAttachmentPath

end PaperLib.PerfectGraph
