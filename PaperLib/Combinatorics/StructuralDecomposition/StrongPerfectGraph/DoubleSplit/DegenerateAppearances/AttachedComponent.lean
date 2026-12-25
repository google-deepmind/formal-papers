/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.DegenerateAppearances.StriationPartition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.LongAntirung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets
import Mathlib.Tactic.TypeStar

/-!
# Balanced skew partitions from a component

Let `(S, T)` be a maximal striation, and let the other vertices be partitioned into the set `M` of
vertices with local neighbours and the set `N` of vertices that resolve the striation. Let `F` be a
component of `M`. This file finds balanced skew partitions, where `F` is cut off from the rest of
the graph. If the attachments of `F` lie in one strip `Sᵢ`, take a set `Z` that is complete to all
strips and to the rest of `N`. Then `Z` against `Sᵢ` and the rest of `N` is the cutset. The set `Z`
can be an anticomponent of `N`, or a middle vertex of an antistrip if `N` is empty.

If `F` has no attachments and `N` is empty, take an end `a` of a rung. It has neighbours `b` and `c`
in two different antistrips. Then `{a}` against `{b}` is the cutset. The vertex `c` lies outside the
cutset and is complete to `{a}`, so the skew partition is loose, and `G` has a balanced one.

## Main results

* `MaximalStriationPartition.balancedSkewPartition_of_both_kinds`: both `M` and `N` are nonempty
* `MaximalStriationPartition.balancedSkewPartition_of_middle_vertex`: an antistrip has a middle
  vertex
* `MaximalStriationPartition.balancedSkewPartition_of_unattached`: a component has no attachments

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {m n : ℕ} {S : Fin m → StripTriple V}
  {T : Fin n → StripTriple V} {M N : Set V}

namespace MaximalStriationPartition

/-- Let the vertices off a maximal striation be partitioned into `M` and `N` as in
`MaximalStriationPartition`. Let `F` be a nonempty component of `M` with all its attachments in the
strip `Sᵢ`. Let `Z` be a nonempty set disjoint from `M` that is complete to all strips and to the
rest of `N`. Then `G` admits a balanced skew partition. -/
private theorem balancedSkewPartition_of_component [Finite V]
    (h : MaximalStriationPartition G S T M N) {F Z : Set V} (hF : IsComponent G M F)
    (hFne : F.Nonempty) {i : Fin m} (hi : attachments G F (striationVertices S T) ⊆ (S i).vertices)
    (hZne : Z.Nonempty) (hZM : Disjoint Z M) (hZS : ∀ z ∈ Z, ∀ k, ∀ u ∈ (S k).vertices, G.Adj z u)
    (hZN : ∀ z ∈ Z, ∀ v ∈ N, v ∉ Z → G.Adj z v) : AdmitsBalancedSkewPartition G := by
  have hL := h.toIsStriation
  have hYF : Disjoint ((S i).vertices ∪ N \ Z) F := by
    refine Set.disjoint_left.mpr ?_
    rintro v (hv | hv) hvF
    · exact h.notMem_of_mem_left (hF.subset hvF) (strip_subset_striationVertices S T i hv)
    · exact Set.disjoint_left.mp h.disjoint (hF.subset hvF) hv.1
  -- a vertex `v` of another strip is complete to `Z` and lies outside the cutset
  obtain ⟨k, hik⟩ := hL.exists_ne_strip i
  obtain ⟨v, hv⟩ := (hL.isStrip k).vertices_nonempty
  have hvL := strip_subset_striationVertices S T k hv
  have hvXY : v ∉ Z ∪ ((S i).vertices ∪ N \ Z) := by
    rintro (hvZ | hvi | hvN)
    · exact G.irrefl (hZS v hvZ k v hv)
    · exact Set.disjoint_left.mp (hL.disjoint_strips hik) hvi hv
    · exact h.notMem_of_mem_right hvN.1 hvL
  refine balancedSkewPartition_of_cutset h.isBerge hZne
    (((hL.isStrip i).vertices_nonempty).mono Set.subset_union_left) hFne
    (hZM.mono_right hF.subset) hYF
    ⟨v, fun hv' => hv'.elim hvXY fun hvF => h.notMem_of_mem_left (hF.subset hvF) hvL⟩ ?_ ?_
    (Or.inr (Or.inl ⟨v, hvXY, Or.inl fun z hz => (hZS z hz k v hv).symm⟩))
  · rintro z hz w (hw | hw)
    · exact hZS z hz i w hw
    · exact hZN z hz w hw.1 hw.2
  · intro f hf w hfw
    by_cases hwL : w ∈ striationVertices S T
    · exact Or.inl (Or.inr (Or.inl (hi ⟨hwL, f, hf, hfw.symm⟩)))
    · rcases h.mem_or_mem hwL with hwM | hwN
      · exact Or.inr (hF.mem_of_adj hf hwM hfw)
      · by_cases hwZ : w ∈ Z
        · exact Or.inl (Or.inl hwZ)
        · exact Or.inl (Or.inr (Or.inr ⟨hwN, hwZ⟩))

/-- Let the vertices off a maximal striation be partitioned into `M` and `N` as in
`MaximalStriationPartition`. Suppose no vertex of `M` has a neighbour in an antistrip, and every
vertex of `N` is complete to all strips. If `M` and `N` are both nonempty, then `G` admits a
balanced skew partition. -/
theorem balancedSkewPartition_of_both_kinds [Finite V] (h : MaximalStriationPartition G S T M N)
    (hM : ∀ f ∈ M, ∀ w ∈ ⋃ j, (T j).vertices, ¬ G.Adj f w)
    (hN : ∀ f ∈ N, ∀ u ∈ ⋃ i, (S i).vertices, G.Adj f u) (hMne : M.Nonempty)
    (hNne : N.Nonempty) : AdmitsBalancedSkewPartition G := by
  obtain ⟨u, hu⟩ := hMne
  obtain ⟨f, hf⟩ := hNne
  obtain ⟨F, hF, huF⟩ := exists_isComponent_mem G M hu
  obtain ⟨N₁, hN₁, hfN₁⟩ : ∃ N₁, IsAnticomponent G N N₁ ∧ f ∈ N₁ := exists_isComponent_mem Gᶜ N hf
  obtain ⟨i, hi⟩ := h.attachments_subset_strip hM hF
  exact h.balancedSkewPartition_of_component hF ⟨u, huF⟩ hi ⟨f, hfN₁⟩
    (h.disjoint.symm.mono_left hN₁.subset)
    (fun z hz k v hv => hN z (hN₁.subset hz) v (Set.mem_iUnion_of_mem k hv))
    fun z hz v hv hv₁ => (hN₁.vertexComplete_of_notMem hv hv₁ z hz).symm

/-- Let `(S, T)` be a maximal striation and `M` the set of all vertices off it, as in
`MaximalStriationPartition` with `N` empty. So every vertex of `M` has local neighbours. Suppose `M`
is nonempty and no vertex of `M` has a neighbour in an antistrip. If some antistrip has a middle
vertex, then `G` admits a balanced skew partition. -/
theorem balancedSkewPartition_of_middle_vertex [Finite V] (h : MaximalStriationPartition G S T M ∅)
    (hM : ∀ f ∈ M, ∀ w ∈ ⋃ j, (T j).vertices, ¬ G.Adj f w) (hMne : M.Nonempty) {j : Fin n}
    {z : V} (hz : z ∈ (T j).middle) : AdmitsBalancedSkewPartition G := by
  obtain ⟨u, hu⟩ := hMne
  obtain ⟨F, hF, huF⟩ := exists_isComponent_mem G M hu
  obtain ⟨i, hi⟩ := h.attachments_subset_strip hM hF
  refine h.balancedSkewPartition_of_component hF ⟨u, huF⟩ hi (Set.singleton_nonempty z)
    (Set.disjoint_singleton_left.mpr fun hzM => h.notMem_of_mem_left hzM
      (antistrip_subset_striationVertices S T j (StripTriple.middle_subset _ hz))) ?_
    fun _ _ v hv => hv.elim
  rintro _ rfl k v hv
  exact middle_vertex_complete_strip h.isBerge h.toIsStriation k j hz v hv

/-- Let `(S, T)` be a maximal striation and `M` the set of all vertices off it, as in
`MaximalStriationPartition` with `N` empty. So every vertex of `M` has local neighbours. If some
nonempty component of `M` has no attachments, then `G` admits a balanced skew partition. -/
theorem balancedSkewPartition_of_unattached [Finite V] (h : MaximalStriationPartition G S T M ∅)
    {F : Set V} (hF : IsComponent G M F) (hFne : F.Nonempty)
    (hatt : attachments G F (striationVertices S T) = ∅) : AdmitsBalancedSkewPartition G := by
  have hL := h.toIsStriation
  -- an end `a` of a rung has neighbours `b` and `c` in two antistrips
  obtain ⟨i, -⟩ := hL.nontrivial_strips
  obtain ⟨j, j', hj⟩ := hL.nontrivial_antistrips
  obtain ⟨P, hP⟩ := (hL.isStrip i).exists_isSRung
  obtain ⟨a, a', haa', -, -⟩ := hP.exists_ends
  have haP := haa'.ends_mem.1
  have key : ∀ j, ∃ b ∈ (T j).vertices, G.Adj a b := by
    intro j
    obtain ⟨Q, hQ⟩ := (hL.isAntistrip j).exists_isSRung
    obtain ⟨b, hb, hbP⟩ :=
      exists_private_neighbour_on_antirung (hL.parallel_or_coParallel i j) hP (Or.inl haa') hQ
    exact ⟨b, hQ.mem_vertices hb, ((hbP a haP).mpr rfl).symm⟩
  obtain ⟨b, hb, hab⟩ := key j
  obtain ⟨c, hc, hac⟩ := key j'
  have hoff : ∀ {v}, v ∈ striationVertices S T → v ∉ F := fun hv hvF =>
    h.notMem_of_mem_left (hF.subset hvF) hv
  have hbc : c ≠ b := fun hcb =>
    Set.disjoint_left.mp (hL.disjoint_antistrips hj) hb (by rw [← hcb]; exact hc)
  have hcab : c ∉ ({a} ∪ {b} : Set V) := fun hc' => hc'.elim (fun hca => hac.ne hca.symm) hbc
  refine balancedSkewPartition_of_cutset h.isBerge (Set.singleton_nonempty a)
    (Set.singleton_nonempty b) hFne
    (Set.disjoint_singleton_left.mpr (hoff (hP.mem_striationVertices_left haP)))
    (Set.disjoint_singleton_left.mpr (hoff (antistrip_subset_striationVertices S T _ hb)))
    ⟨c, fun hc' => hc'.elim hcab (hoff (antistrip_subset_striationVertices S T j' hc))⟩ ?_ ?_
    (Or.inr (Or.inl ⟨c, hcab, Or.inl ?_⟩))
  · rintro _ rfl _ rfl
    exact hab
  · intro f hf v hfv
    by_cases hvL : v ∈ striationVertices S T
    · exact ((hatt.subset ⟨hvL, f, hf, hfv.symm⟩ : v ∈ (∅ : Set V))).elim
    · exact Or.inr (hF.mem_of_adj hf ((h.mem_or_mem hvL).resolve_right id) hfv)
  · rintro _ rfl
    exact hac.symm

end MaximalStriationPartition

end PaperLib.PerfectGraph
