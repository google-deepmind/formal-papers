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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import Mathlib.Data.Set.Card
import Mathlib.Tactic.TypeStar

/-!
# The edges at the branch-vertices and the end sets of the rungs

Let a choice of rungs `R` form `L(H)` through an isomorphism `φ`, where `J` is 3-connected. This
file shows that the vertices of `J` correspond to the branch-vertices of `H`. The vertex `u` of `J`
goes to the branch-vertex `ι u` whose edges are exactly the edges that `φ` sends into `N u`. The
first vertices of the rungs at `u` are pairwise adjacent, by the axioms of a strip system, so their
edges of `H` pairwise share a vertex. In a bipartite graph, three such edges have a common vertex,
and this vertex is `ι u`. Counting degrees in the subdivision then shows that no other edge of `H`
has the end `ι u`.

## Main definitions

* `IsIncidenceDictionary`: the map from the vertices of `J` onto the branch-vertices of `H`

## Main results

* `exists_incidence_dictionary`: the edges of `H` at the branch-vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V} {R : U → U → List V} {H : SimpleGraph W}

/-- The map `ι` goes from the vertices of `J` one to one onto the branch-vertices of `H`, and the
edges of `H` at `ι u` are the edges that `φ` sends into `N u`. -/
structure IsIncidenceDictionary {K : Set V} (φ : H.lineGraph ≃g G.induce K) (N : U → Set V)
    (ι : U → W) : Prop where
  /-- Different vertices of `J` go to different vertices of `H`. -/
  injective : Function.Injective ι
  /-- The values of `ι` are the branch-vertices of `H`. -/
  range_eq : Set.range ι = branchVertices H
  /-- The vertex `ι u` lies on an edge exactly when `φ` sends the edge into `N u`. -/
  mem_iff (u : U) (e : H.edgeSet) : ι u ∈ (e : Sym2 W) ↔ (φ e : V) ∈ N u

/-- The vertex `ι u` is a branch-vertex. -/
theorem IsIncidenceDictionary.mem_branchVertices {K : Set V} {φ : H.lineGraph ≃g G.induce K}
    {ι : U → W} (h : IsIncidenceDictionary φ N ι) (u : U) : ι u ∈ branchVertices H :=
  h.range_eq.subset ⟨u, rfl⟩

/-- Let `φ` be an isomorphism from `L(H)` onto the graph that rungs of a `J`-strip system `(S, N)`
form. If `φ` sends the edges `e` and `f` of `H` into `N u` and into the strips of two different
edges of `J` at `u`, then `e` and `f` are different edges with a common vertex. -/
private theorem edges_meet_of_mem_N (hSN : IsJStripSystem G J S N)
    (φ : H.lineGraph ≃g G.induce (rungUnion J R)) {u v w : U} {e f : H.edgeSet} (huv : J.Adj u v)
    (huw : J.Adj u w) (hvw : v ≠ w) (he : (φ e : V) ∈ N u ∩ S u v) (hf : (φ f : V) ∈ N u ∩ S u w) :
    (e : Sym2 W) ≠ f ∧ ∃ x, x ∈ (e : Sym2 W) ∧ x ∈ (f : Sym2 W) :=
  (adj_iff_edges_meet φ).mp (hSN.stripSystemNuv_complete huv huw hvw he hf)

/-- Let `J` be 3-connected and `H` bipartite, let `φ` be an isomorphism from `L(H)` onto the graph
that rungs of a `J`-strip system `(S, N)` form, and let `φ` send the edge `E u v` of `H` into `N u`
and into the strip of `uv`. Then for every vertex `u` of `J`, the edges of `H` that `φ` sends into
`N u` have a common vertex. -/
private theorem exists_mem_of_mem_N [Finite U] (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) (hbip : H.IsBipartite)
    (φ : H.lineGraph ≃g G.induce (rungUnion J R)) {E : U → U → H.edgeSet}
    (hE : ∀ u v, J.Adj u v → (φ (E u v) : V) ∈ N u ∩ S u v) (u : U) :
    ∃ w : W, ∀ e : H.edgeSet, (φ e : V) ∈ N u → w ∈ (e : Sym2 W) := by
  have hmeet : ∀ {a b : U}, J.Adj u a → J.Adj u b → a ≠ b → _ := fun {a b} ha hb hab =>
    edges_meet_of_mem_N hSN φ ha hb hab (hE u a ha) (hE u b hb)
  obtain ⟨v₁, h₁⟩ := hJ.exists_adj u
  obtain ⟨v₂, h₂, h₂₁, -⟩ := hJ.exists_adj_ne_ne u v₁ v₁
  obtain ⟨v₃, h₃, h₃₁, h₃₂⟩ := hJ.exists_adj_ne_ne u v₁ v₂
  have h₁₂ := hmeet h₁ h₂ h₂₁.symm
  have h₁₃ := hmeet h₁ h₃ h₃₁.symm
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := exists_common_of_three hbip (E u v₁).property (E u v₂).property
    (E u v₃).property h₁₂.1 h₁₃.1 h₁₂.2 h₁₃.2 (hmeet h₂ h₃ h₃₂.symm).2
  refine ⟨w, fun e heN => ?_⟩
  obtain ⟨c, huc, he⟩ := hSN.mem_Nuv_of_mem_N heN
  -- `e` shares a vertex with two of the three edges, and these two share only the vertex `w`
  have key : ∀ {a b : U}, J.Adj u a → J.Adj u b → a ≠ b → c ≠ a → c ≠ b →
      w ∈ (E u a : Sym2 W) → w ∈ (E u b : Sym2 W) → w ∈ (e : Sym2 W) := by
    intro a b ha hb hab hca hcb hwa hwb
    have hmea := edges_meet_of_mem_N hSN φ huc ha hca he (hE u a ha)
    have hmeb := edges_meet_of_mem_N hSN φ huc hb hcb he (hE u b hb)
    obtain ⟨z, hze, hza, hzb⟩ := exists_common_of_three hbip e.property (E u a).property
      (E u b).property hmea.1 hmeb.1 hmea.2 hmeb.2 (hmeet ha hb hab).2
    have hzw : z = w := by
      by_contra hne
      exact (hmeet ha hb hab).1 (Sym2.eq_of_ne_mem hne hza hwa hzb hwb)
    rwa [← hzw]
  rcases eq_or_ne c v₁ with hc₁ | hc₁
  · exact key h₂ h₃ h₃₂.symm (hc₁.trans_ne h₂₁.symm) (hc₁.trans_ne h₃₁.symm) hw₂ hw₃
  · rcases eq_or_ne c v₂ with hc₂ | hc₂
    · exact key h₁ h₃ h₃₁.symm hc₁ (hc₂.trans_ne h₃₂.symm) hw₁ hw₃
    · exact key h₁ h₂ h₂₁.symm hc₁ hc₂ hw₁ hw₂

/-- Let `J` be 3-connected, and let `φ` be an isomorphism from `L(H)` onto the graph that rungs of a
`J`-strip system `(S, N)` form, which sends some edge into `N u` and the strip of `uv` for every
edge `uv` of `J`. If for all `u` the vertex `ι u` lies on all edges that `φ` sends into `N u`, then
`ι` is injective. The reason is that two different vertices of `J` lie on disjoint edges, and the
strips of disjoint edges have no edges between them. -/
private theorem injective_of_mem_N [Finite U] (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) (φ : H.lineGraph ≃g G.induce (rungUnion J R))
    {E : U → U → H.edgeSet} (hE : ∀ u v, J.Adj u v → (φ (E u v) : V) ∈ N u ∩ S u v) {ι : U → W}
    (hι : ∀ u (e : H.edgeSet), (φ e : V) ∈ N u → ι u ∈ (e : Sym2 W)) : Function.Injective ι := by
  intro a b hab
  by_contra hne
  obtain ⟨c, hac, hcb, -⟩ := hJ.exists_adj_ne_ne a b b
  obtain ⟨d, hbd, hda, hdc⟩ := hJ.exists_adj_ne_ne b a c
  refine hSN.not_adj_of_disjoint_edges hac hbd
    (by simp [hac.ne, hne, hda.symm, hcb, hdc.symm, hbd.ne])
    (hE a c hac).2 (hE b d hbd).2 ((adj_iff_edges_meet φ).mpr
      ⟨fun h => ?_, ι a, hι a _ (hE a c hac).1, hab ▸ hι b _ (hE b d hbd).1⟩)
  have hS : (φ (E a c) : V) ∈ S b d := Subtype.ext h ▸ (hE b d hbd).2
  rcases Sym2.eq_iff.mp (hSN.edge_eq_of_mem_strips hac hbd (hE a c hac).2 hS) with ⟨h, -⟩ | ⟨h, -⟩
  exacts [hne h, hda h.symm]

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let a choice of rungs `R` form
`L(H)` through `φ`. Then some map `ι` goes from the vertices of `J` one to one onto the
branch-vertices of `H` such that, for every vertex `u` of `J` and every edge `e` of `H`, the vertex
`ι u` lies on `e` exactly when `φ e` lies in `N u`. -/
theorem exists_incidence_dictionary [Finite U] [Finite W] (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) (hForms : FormsLineGraph G J S N R H)
    (φ : H.lineGraph ≃g G.induce (rungUnion J R)) :
    ∃ ι : U → W, IsIncidenceDictionary φ N ι := by
  have := Fintype.ofFinite U
  classical
  have hbip := hForms.isAppearance.isBipartiteSubdivision.2
  -- let `φ` send the edge `E u v` to the first vertex of `R u v`
  have hfirst : ∀ u v : U, J.Adj u v → ∃ e : H.edgeSet, (φ e : V) ∈ N u ∩ S u v := by
    intro u v huv
    obtain ⟨x, hxR, hxS, hxN, -⟩ := (hForms.isUVRung u v huv).exists_head
    refine ⟨φ.symm ⟨x, mem_rungUnion.mpr ⟨u, v, huv, hxR⟩⟩, ?_⟩
    rw [RelIso.apply_symm_apply]
    exact ⟨hxN, hxS⟩
  have : Nonempty H.edgeSet := by
    obtain ⟨u⟩ := hJ.nonempty
    obtain ⟨v, huv⟩ := hJ.exists_adj u
    exact (hfirst u v huv).nonempty
  choose! E hE using hfirst
  choose ι hι using exists_mem_of_mem_N hJ hSN hbip φ hE
  have hinj := injective_of_mem_N hJ hSN φ hE hι
  -- the edges `E u v` are different edges at `ι u`, so `ι u` has degree at least that of `u`
  have hmem : ∀ u v : U, J.Adj u v → (E u v : Sym2 W) ∈ H.incidenceSet (ι u) := fun u v huv =>
    ⟨(E u v).property, hι u _ (hE u v huv).1⟩
  have hinjOn : ∀ u : U, Set.InjOn (fun v => (E u v : Sym2 W)) (J.neighborSet u) := by
    intro u v hv w hw heq
    by_contra hvw
    exact (edges_meet_of_mem_N hSN φ hv hw hvw (hE u v hv) (hE u w hw)).1 heq
  have hdeg := hJ.three_le_ncard_neighborSet
  have hcard : ∀ w : W, (H.incidenceSet w).ncard = (H.neighborSet w).ncard := fun w =>
    Set.ncard_congr' (H.incidenceSetEquivNeighborSet w)
  have hle : ∀ u : U, (J.neighborSet u).ncard ≤ (H.neighborSet (ι u)).ncard := fun u => by
    rw [← hcard (ι u)]
    exact Set.ncard_le_ncard_of_injOn _ (hmem u) (hinjOn u) (Set.toFinite _)
  -- hence `ι` permutes the branch-vertices given by the subdivision
  obtain ⟨ι₀, T, hS₀⟩ := hForms.isAppearance.isBipartiteSubdivision.1
  have hrange₀ : Set.range ι₀ = branchVertices H :=
    Set.Subset.antisymm (hS₀.toSubdivWitness.range_subset_branchVertices hdeg)
      hS₀.branchVertices_subset_range
  have hσ : ∀ u : U, ∃ p : U, ι₀ p = ι u := fun u =>
    hrange₀.superset (mem_branchVertices_iff.mpr ((hdeg u).trans (hle u)))
  choose σ hσ using hσ
  have hσbij : Function.Bijective σ :=
    Finite.injective_iff_bijective.mp fun a b hab => hinj (by rw [← hσ a, ← hσ b, hab])
  have hrange : Set.range ι = branchVertices H := by
    rw [← hrange₀, ← hσbij.surjective.range_comp ι₀]
    exact congrArg Set.range (funext fun u => (hσ u).symm)
  -- the degree of `ι₀ p` is that of `p`, so by summing all these degrees are equal
  have hge : ∀ u : U, (H.neighborSet (ι u)).ncard ≤ (J.neighborSet (σ u)).ncard := fun u => by
    rw [← hσ u]
    exact (hS₀.ncard_neighborSet (σ u)).le
  have hsum : ∑ u : U, (J.neighborSet u).ncard = ∑ u : U, (J.neighborSet (σ u)).ncard :=
    (Fintype.sum_bijective σ hσbij _ _ fun _ => rfl).symm
  have heq : ∀ u : U, (J.neighborSet u).ncard = (J.neighborSet (σ u)).ncard := fun u =>
    (Finset.sum_eq_sum_iff_of_le fun u _ => (hle u).trans (hge u)).mp hsum u (Finset.mem_univ u)
  refine ⟨ι, hinj, hrange, fun u e => ⟨fun hue => ?_, hι u e⟩⟩
  -- so the edges at `ι u` are exactly the edges `E u v`
  have himg : (fun v => (E u v : Sym2 W)) '' J.neighborSet u = H.incidenceSet (ι u) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ ⟨v, hv, rfl⟩
      exact hmem u v hv
    · rw [(hinjOn u).ncard_image, hcard]
      exact (hge u).trans (heq u).ge
  have he : (e : Sym2 W) ∈ H.incidenceSet (ι u) := ⟨e.property, hue⟩
  obtain ⟨v, hv, hve⟩ := himg.superset he
  have hve' : E u v = e := Subtype.ext hve
  rw [← hve']
  exact (hE u v hv).1

end PaperLib.PerfectGraph
