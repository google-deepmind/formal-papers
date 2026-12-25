/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedMap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior

/-!
# The antipath of statement 6.1

Let `L(H)` be an appearance in a Berge graph `G` of a 3-connected graph `J`, and let `Y` be an
anticonnected set of major vertices. Suppose that the `Y`-complete vertices of `L(H)` do not
saturate `L(H)`. This file replaces `Y` by a minimal such set. It is the vertex set of an antipath
`Q`, and it stops being such a set when one of the ends `y₁` and `y₂` of `Q` is left out. So the
edges of `H` fall into three classes: the complete edges `X`, and the edges `X₁` and `X₂` whose
vertices are nonadjacent to `y₁` or `y₂` only.

An antipath of `L(H)` from `X₂` to `X₁` with interior in `X` closes `Q` to an antihole. So its
length has the same parity as `Q`.

## Main results

* `exists_majorAntipath`: such an antipath exists in every set `Y` as above
* `MajorAntipath.edgeClasses`: the three classes of edges
* `MajorAntipath.even_add`: the parity of the antipaths of `L(H)` that close `Q`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 6.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {U V W : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {H : SimpleGraph W} {K : Set V}
  {φ : H.lineGraph ≃g G.induce K} {ι : U → W} {T : U → U → List W} {Q : List V} {y₁ y₂ y : V}
  {Y Z : Set V} {e f : Sym2 W}

/-- An edge of `H` is a complete edge for `Z` exactly when its vertex is complete to `Z`. -/
theorem mem_completeEdges (e : H.edgeSet) :
    (e : Sym2 W) ∈ completeEdges φ Z ↔ VertexComplete G (φ e) Z :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨e.property, h⟩⟩

/-- The complete edges for a single vertex are the edges given by its neighbours. -/
theorem completeEdges_singleton : completeEdges φ {y} = edgePreimage φ (G.neighborSet y) := by
  simp [completeEdges, VertexComplete, G.adj_comm y, SimpleGraph.neighborSet]

/-- The complete edges for `Z` and the extra edges for `y` are the complete edges for `Z` without
`y`. -/
theorem completeEdges_union_extraEdges :
    completeEdges φ Z ∪ extraEdges φ Z y = completeEdges φ (Z \ {y}) :=
  Set.union_sdiff_cancel fun _ ⟨he, h⟩ => ⟨he, h.mono Set.sdiff_subset⟩

/-- The vertex of an extra edge for `y` is not adjacent to `y`. -/
theorem not_adj_of_mem_extraEdges {e : H.edgeSet} (he : (e : Sym2 W) ∈ extraEdges φ Z y) :
    ¬ G.Adj (φ e) y := by
  refine fun h => he.2 ((mem_completeEdges e).mpr fun z hz => ?_)
  by_cases hzy : z = y
  exacts [hzy ▸ h, (mem_completeEdges e).mp he.1 z ⟨hz, hzy⟩]

/-- Let `Y` be an anticonnected set of major vertices whose complete vertices do not saturate
`L(H)`. Then some antipath with vertices in `Y` satisfies `MajorAntipath`. -/
theorem exists_majorAntipath [Finite V] (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    (hS : IsSubdivisionWith J H ι T) (hH : H.IsBipartite) (hY : AnticonnectedSet G Y)
    (hmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hsat : ¬ SaturatesLineGraph H (completeEdges φ Y)) :
    ∃ Q y₁ y₂, MajorAntipath J φ ι T Q y₁ y₂ ∧ ∀ y ∈ Q, y ∈ Y := by
  let R : V → V → Prop := fun a b => ∃ z ∈ branchVertices H, ∃ e f : H.edgeSet, e ≠ f ∧
    z ∈ (e : Sym2 W) ∧ z ∈ (f : Sym2 W) ∧ a = φ e ∧ b = φ f
  have hR : ∀ Z : Set V, SaturatesLineGraph H (completeEdges φ Z) ↔
      ∀ a b, R a b → VertexComplete G a Z ∨ VertexComplete G b Z := by
    refine fun Z => ⟨?_, fun h z hz e he f hf => ?_⟩
    · rintro h _ _ ⟨z, hz, e, f, hef, hze, hzf, rfl, rfl⟩
      by_contra! hc
      exact hef (Subtype.ext (h z hz
        ⟨⟨e.property, hze⟩, fun he => hc.1 ((mem_completeEdges e).mp he)⟩
        ⟨⟨f.property, hzf⟩, fun hf => hc.2 ((mem_completeEdges f).mp hf)⟩))
    · by_contra hne
      exact (h _ _ ⟨z, hz, ⟨e, he.1.1⟩, ⟨f, hf.1.1⟩, fun h => hne (congrArg Subtype.val h), he.1.2,
        hf.1.2, rfl, rfl⟩).elim (fun h => he.2 ⟨_, h⟩) fun h => hf.2 ⟨_, h⟩
  obtain ⟨Q, y₁, y₂, hQ, hQY, hbad, hmin⟩ := exists_minimal_antipath (R := R) (by
    rintro _ _ ⟨z, -, e, f, hef, hze, hzf, rfl, rfl⟩
    exact (adj_iff_edges_meet φ).mpr ⟨fun h => hef (Subtype.ext h), z, hze, hzf⟩) hY (by
    simpa [hR] using hsat)
  exact ⟨Q, y₁, y₂, ⟨hG, hJ, hS, hH, hQ, fun y hy => hmajor y (hQY hy), by simpa [hR] using hbad,
    fun y hy => (hR _).mpr (hmin y hy)⟩, hQY⟩

namespace MajorAntipath

/-- The antipath can be read backwards. -/
theorem symm (h : MajorAntipath J φ ι T Q y₁ y₂) : MajorAntipath J φ ι T Q.reverse y₂ y₁ where
  __ := h
  antipath := h.antipath.reverse
  major := by simpa using h.major
  not_saturates := by simpa using h.not_saturates
  saturates := by simpa [or_comm] using h.saturates

/-- The two ends of the antipath are different, since the neighbours of one major vertex saturate
`L(H)`. -/
theorem ne (h : MajorAntipath J φ ι T Q y₁ y₂) : y₁ ≠ y₂ := by
  intro hy
  subst hy
  obtain rfl := h.antipath.eq_singleton_of_self
  refine h.not_saturates ?_
  simpa [completeEdges_singleton] using (h.major y₁ (by simp)).2

/-- The complete edges and the extra edges for the two ends of `Q` are three classes of edges as in
`EdgeClasses`. -/
theorem edgeClasses (h : MajorAntipath J φ ι T Q y₁ y₂) :
    EdgeClasses J H ι T (completeEdges φ {y | y ∈ Q}) (extraEdges φ {y | y ∈ Q} y₁)
      (extraEdges φ {y | y ∈ Q} y₂) where
  threeConnected := h.threeConnected
  subdivision := h.subdivision
  isBipartite := h.isBipartite
  subset := by rintro e ((⟨he, -⟩ | ⟨⟨he, -⟩, -⟩) | ⟨⟨he, -⟩, -⟩) <;> exact he
  disjoint₁ := Set.disjoint_sdiff_right
  disjoint₂ := Set.disjoint_sdiff_right
  disjoint := by
    refine Set.disjoint_left.mpr fun e he₁ he₂ => ?_
    refine not_adj_of_mem_extraEdges (e := ⟨e, he₁.1.1⟩) he₁ ((mem_completeEdges ⟨e, he₁.1.1⟩).mp
      he₂.1 _ ⟨List.mem_of_mem_head? h.antipath.head?_eq, h.ne⟩)
  saturates₁ := completeEdges_union_extraEdges ▸ h.saturates y₁ (Or.inl rfl)
  saturates₂ := completeEdges_union_extraEdges ▸ h.saturates y₂ (Or.inr rfl)
  not_saturates := h.not_saturates

/-- Let `R` be an antipath of `L(H)` from an edge in `X₂` to an edge in `X₁` with interior in `X`.
Then `Q` and `R` close to an antihole, so their lengths have the same parity. -/
theorem even_add (h : MajorAntipath J φ ι T Q y₁ y₂) {R : List H.edgeSet} {e₁ e₂ : H.edgeSet}
    (hR : IsAntipathFrom H.lineGraph R e₂ e₁)
    (h₁ : (e₁ : Sym2 W) ∈ extraEdges φ {y | y ∈ Q} y₁)
    (h₂ : (e₂ : Sym2 W) ∈ extraEdges φ {y | y ∈ Q} y₂)
    (hint : ∀ e ∈ interior R, (e : Sym2 W) ∈ completeEdges φ {y | y ∈ Q}) :
    Even (pathLength Q + pathLength R) := by
  have he : e₂ ≠ e₁ := fun he => Set.disjoint_left.mp h.edgeClasses.disjoint h₁ (he ▸ h₂)
  let f : H.lineGraph ↪g G := φ.toEmbedding.trans (SimpleGraph.Embedding.induce K)
  have hK : ∀ (e : H.edgeSet), ∀ y ∈ Q, (φ e : V) ≠ y := fun e y hy he =>
    (h.major y hy).1 (he ▸ (φ e).property)
  have h2 := hR.two_le_length_of_ends_ne he
  have h2' := h.antipath.two_le_length_of_ends_ne h.ne
  have := even_add_pathLength_of_antipaths_missing_ends h.isBerge h.antipath (Y := {y | y ∈ Q})
    (fun _ hx => hx) (R := R.map f)
    ((isPathFrom_map_iff (SimpleGraph.Embedding.complEquiv f)).mpr hR) (by
      rw [interior_map]
      exact List.forall_mem_map.mpr fun e he => (mem_completeEdges e).mp (hint e he))
    ((mem_completeEdges e₁).mp h₁.1) ((mem_completeEdges e₂).mp h₂.1)
    (not_adj_of_mem_extraEdges h₁) (not_adj_of_mem_extraEdges h₂) (by rw [List.length_map]; omega)
  simpa using this

end MajorAntipath

/-- Two edges are nonadjacent in the line graph exactly when they are disjoint. -/
theorem compl_lineGraph_adj_iff {e f : H.edgeSet} :
    H.lineGraphᶜ.Adj e f ↔ DisjointEdges (e : Sym2 W) f := by
  rw [SimpleGraph.compl_adj, SimpleGraph.lineGraph_adj_iff_exists, DisjointEdges]
  constructor
  · exact fun ⟨hne, h⟩ w hw => h ⟨hne, w, hw⟩
  · exact fun h => ⟨fun hef => h _ ⟨Sym2.out_fst_mem _, hef ▸ Sym2.out_fst_mem _⟩,
      fun ⟨_, w, hw⟩ => h w hw⟩

end PaperLib.PerfectGraph
