/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.StriationComplement
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedAttachments
import Mathlib.Tactic.TypeStar

/-!
# The vertices off a maximal striation

Let `(S, T)` be a maximal striation, under the hypotheses `MaximalStriationHypotheses`. The other
vertices split into a set `M` of vertices with local neighbours in the striation and a set `N` of
vertices whose neighbours resolve it. This file sets up this partition. Passing to the complement
exchanges `M` and `N`. By the connected set theorem for striations, each component of `M` has local
attachments. In the complement, this says that for each anticomponent `N₁` of `N`, the vertices
complete to `N₁` resolve the striation.

## Main definitions

* `MaximalStriationPartition`: the hypotheses on `G`, the striation and the sets `M` and `N`

## Main results

* `MaximalStriationPartition.compl`: the partition in the complement
* `MaximalStriationPartition.localForStriation_attachments`: the attachments of a component of `M`
  are local
* `MaximalStriationPartition.resolvesStriation_vertexComplete`: the vertices complete to an
  anticomponent of `N` resolve the striation

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {m n : ℕ} {S : Fin m → StripTriple V}
  {T : Fin n → StripTriple V} {M N : Set V}

/-- The graph `G` and the striation `(S, T)` satisfy `MaximalStriationHypotheses`, and the vertices
off the striation are partitioned into sets `M` and `N`. Every vertex of `M` has local neighbours in
the striation, and the neighbours of every vertex of `N` resolve the striation. -/
structure MaximalStriationPartition (G : SimpleGraph V) (S : Fin m → StripTriple V)
    (T : Fin n → StripTriple V) (M N : Set V) : Prop
    extends MaximalStriationHypotheses G S T where
  /-- The sets `M` and `N` cover the vertices off the striation. -/
  union_eq : M ∪ N = (striationVertices S T)ᶜ
  /-- The sets `M` and `N` are disjoint. -/
  disjoint : Disjoint M N
  /-- Every vertex of `M` has local neighbours. -/
  localForStriation {v : V} : v ∈ M →
    LocalForStriation G S T (G.neighborSet v ∩ striationVertices S T)
  /-- The neighbours of every vertex of `N` resolve the striation. -/
  resolvesStriation {v : V} : v ∈ N →
    ResolvesStriation G S T (G.neighborSet v ∩ striationVertices S T)

namespace MaximalStriationPartition

/-- The vertices of `M` lie off the striation. -/
theorem notMem_of_mem_left (h : MaximalStriationPartition G S T M N) {v : V} (hv : v ∈ M) :
    v ∉ striationVertices S T :=
  h.union_eq.subset (Or.inl hv)

/-- The vertices of `N` lie off the striation. -/
theorem notMem_of_mem_right (h : MaximalStriationPartition G S T M N) {v : V} (hv : v ∈ N) :
    v ∉ striationVertices S T :=
  h.union_eq.subset (Or.inr hv)

/-- Every vertex off the striation lies in `M` or in `N`. -/
theorem mem_or_mem (h : MaximalStriationPartition G S T M N) {v : V}
    (hv : v ∉ striationVertices S T) : v ∈ M ∨ v ∈ N :=
  h.union_eq.superset hv

/-- In the complement of `G`, the strips and antistrips are exchanged, and so are `M` and `N`. -/
theorem compl (h : MaximalStriationPartition G S T M N) :
    MaximalStriationPartition Gᶜ T S N M where
  toMaximalStriationHypotheses := h.toMaximalStriationHypotheses.compl
  union_eq := by rw [striationVertices_swap S T, Set.union_comm, h.union_eq]
  disjoint := h.disjoint.symm
  localForStriation hv := by
    rw [striationVertices_swap S T, compl_neighborSet_inter (h.notMem_of_mem_right hv)]
    exact h.toIsStriation.resolves_iff_local_compl.mp (h.resolvesStriation hv)
  resolvesStriation hv := by
    rw [striationVertices_swap S T, compl_neighborSet_inter (h.notMem_of_mem_left hv)]
    exact (h.toIsStriation.local_iff_resolves_compl Set.inter_subset_right).mp
      (h.localForStriation hv)

/-- The attachments of a component of `M` in the striation are local. -/
theorem localForStriation_attachments [Finite V] (h : MaximalStriationPartition G S T M N)
    {F : Set V} (hF : IsComponent G M F) :
    LocalForStriation G S T (attachments G F (striationVertices S T)) :=
  localForStriation_attachments_of_connected h.toMaximalStriationHypotheses
    (fun _ hf => h.notMem_of_mem_left (hF.subset hf)) hF.connectedSet
    fun _ hf => h.localForStriation (hF.subset hf)

/-- If no vertex of `M` has a neighbour in an antistrip, then the attachments of a component of `M`
lie in one strip. -/
theorem attachments_subset_strip [Finite V] (h : MaximalStriationPartition G S T M N)
    (hM : ∀ f ∈ M, ∀ w ∈ ⋃ j, (T j).vertices, ¬ G.Adj f w) {F : Set V}
    (hF : IsComponent G M F) :
    ∃ i, attachments G F (striationVertices S T) ⊆ (S i).vertices := by
  have hstrip : ∀ v ∈ attachments G F (striationVertices S T), ∃ i, v ∈ (S i).vertices := by
    rintro v ⟨hv | hv, f, hf, hvf⟩
    · exact Set.mem_iUnion.mp hv
    · exact (hM f (hF.subset hf) v hv hvf.symm).elim
  by_cases hne : (attachments G F (striationVertices S T)).Nonempty
  · obtain ⟨v, hv⟩ := hne
    obtain ⟨i, hi⟩ := hstrip v hv
    refine ⟨i, fun w hw => ?_⟩
    obtain ⟨k, hk⟩ := hstrip w hw
    rwa [(h.localForStriation_attachments hF).eq_of_nonempty ⟨v, hv, hi⟩ ⟨w, hw, hk⟩]
  · have ⟨i, _⟩ := h.nontrivial_strips
    exact ⟨i, fun v hv => (hne ⟨v, hv⟩).elim⟩

/-- For an anticomponent `N₁` of `N`, the vertices complete to `N₁` resolve the striation. -/
theorem resolvesStriation_vertexComplete [Finite V] (h : MaximalStriationPartition G S T M N)
    {N₁ : Set V} (hN₁ : IsAnticomponent G N N₁) :
    ResolvesStriation G S T {v | VertexComplete G v N₁} := by
  have hatt : attachments Gᶜ N₁ (striationVertices T S) =
      striationVertices S T \ {v | VertexComplete G v N₁} := by
    rw [striationVertices_swap S T]
    refine Set.ext fun v => and_congr_right fun hv => ⟨fun ⟨f, hf, hvf⟩ hcomp =>
      hvf.2 (hcomp f hf), fun hncomp => ?_⟩
    by_contra hnone
    refine hncomp fun f hf => by_contra fun hvf => hnone ⟨f, hf, fun hvf' => ?_, hvf⟩
    exact h.notMem_of_mem_right (hN₁.subset hf) (by rw [← hvf']; exact hv)
  have hloc := h.compl.localForStriation_attachments hN₁
  rw [hatt] at hloc
  exact h.toIsStriation.resolves_iff_local_compl.mpr hloc

end MaximalStriationPartition

end PaperLib.PerfectGraph
