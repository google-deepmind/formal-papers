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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedTransfer
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets
import Mathlib.Tactic.TypeStar

/-!
# Components that attach to one side of a hyperprism

In a Berge graph, let `F` be a component of the vertices outside a hyperprism, and suppose that all
its attachments are in `A`. Then `A` separates `F` from the rest of the hyperprism. Since the part
of `A` in one strip is complete to the part in the other two strips, this gives a balanced skew
partition.

## Main results

* `IsHyperprism.admitsBalancedSkewPartition`: a component with all attachments in `A` gives a
  balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {S : Fin 3 → Set V} {A B F : Set V}

/-- Let `F` be a set of vertices with no neighbours in `B` and in the strip `S 0` outside `A`. Then
the pair of `F` and `S 0 ∩ A` is balanced. A vertex of `A` in the third strip shows this for the set
`S 0 \ A` with a vertex of `B` in place of `F`, and the general case follows from it. -/
private theorem isBalanced [Finite V] (h : IsHyperprism G S A B) (hG : IsBerge G)
    (hF : ∀ z ∈ F, ∀ i, z ∉ S i) (hanti : ∀ z ∈ F, ∀ i, ∀ v ∈ S i, G.Adj z v → v ∈ A) :
    IsBalanced G F (S 0 ∩ A) := by
  obtain ⟨R, a, b, hR⟩ := h.exists_rungs
  have hbA : b 1 ∉ A := Set.disjoint_right.mp h.disjoint_ends (hR 1).b_mem
  have haB : a 2 ∉ B := Set.disjoint_left.mp h.disjoint_ends (hR 2).a_mem
  have hD : ∀ z ∈ insert (b 1) (S 0 \ A), (z ∈ S 0 ∨ z ∈ S 1) ∧ z ∉ A := by
    rintro z (rfl | hz)
    exacts [⟨Or.inr (hR 1).right_mem, hbA⟩, ⟨Or.inl hz.1, hz.2⟩]
  have hsub : ∀ {p x y}, IsRung G (S 0) A B p x y → {z | z ∈ p} \ {x} ⊆ insert (b 1) (S 0 \ A) :=
    fun hp z hz => Or.inr ⟨hp.subset hz.1, fun hzA => hz.2 ((hp.mem_a_iff hz.1).mp hzA)⟩
  have hbb : ∀ {y}, y ∈ S 0 → y ∈ B → G.Adj y (b 1) := fun hy hyB =>
    (h.adj_iff (by decide) _ hy _ (hR 1).right_mem).mpr (Or.inr ⟨hyB, (hR 1).b_mem⟩)
  refine (balanced_transfer G hG (insert (b 1) (S 0 \ A)) _
    (balanced_of_complete_anticomplete_vertex G hG _ _ (a 2)
      (fun z hz => ?_) fun z hz hadj => ?_) F fun z hz hzD => ?_).1
    (connectedSet_of_reachableIn (b := b 1) ?_) (fun x hx => ?_) fun z hz w hw hzw => (hD z hz).2 ?_
  · exact (h.adj_iff (by decide) _ (hR 2).left_mem z hz.1).mpr (Or.inl ⟨(hR 2).a_mem, hz.2⟩)
  · obtain ⟨hz, hzA⟩ := hD z hz
    have := hz.elim (fun hz => (h.adj_iff (by decide) _ (hR 2).left_mem z hz).mp hadj)
      fun hz => (h.adj_iff (by decide) _ (hR 2).left_mem z hz).mp hadj
    tauto
  · exact hzD.elim (fun hzD => (hD z hzD).1.elim (hF z hz 0) (hF z hz 1)) fun hzD => hF z hz 0 hzD.1
  · rintro z (rfl | hz)
    · exact .refl (Set.mem_insert _ _)
    · obtain ⟨p, x, y, hp, hzp⟩ := h.exists_rung hz.1
      have hzx : z ≠ x := fun he => hz.2 (he ▸ hp.a_mem)
      have hy : y ∈ {z | z ∈ p} \ {x} := ⟨hp.isPathFrom.ends_mem.2, (h.ne hp).symm⟩
      exact (hp.isPathFrom.connectedSet_sdiff_first.reachableIn (hsub hp) ⟨hzp, hzx⟩ hy).trans
        (.of_adj (hsub hp hy) (Set.mem_insert _ _) (hbb hp.right_mem hp.b_mem))
  · obtain ⟨p, y, hp⟩ := h.exists_rung_of_mem_a hx.1 hx.2
    obtain ⟨hxp, hyp⟩ := hp.isPathFrom.ends_mem
    obtain ⟨z, hz, hxz⟩ := hp.isPathFrom.isPathList.connectedSet_setOf_mem.exists_adj hxp hyp
      (h.ne hp)
    exact ⟨z, hsub hp ⟨hz, hxz.ne'⟩, hxz⟩
  · exact (hD z hz).1.elim (fun hz => hanti w hw 0 z hz hzw.symm)
      fun hz => hanti w hw 1 z hz hzw.symm

/-- Let `F` be a nonempty component of the vertices outside a hyperprism in a Berge graph. If all
neighbours of `F` in the hyperprism are in `A`, then the graph admits a balanced skew partition. -/
theorem IsHyperprism.admitsBalancedSkewPartition [Finite V] (h : IsHyperprism G S A B)
    (hG : IsBerge G) (hF : IsComponent G {v | ∀ i, v ∉ S i} F) (hne : F.Nonempty)
    (hatt : ∀ z ∈ F, ∀ i, ∀ v ∈ S i, G.Adj z v → v ∈ A) : AdmitsBalancedSkewPartition G := by
  obtain ⟨R, a, b, hR⟩ := h.exists_rungs
  have hFS : ∀ z ∈ F, ∀ i, z ∉ S i := fun z hz => hF.subset hz
  have hFA : ∀ {X : Set V}, X ⊆ A → Disjoint X F := fun hX => by
    refine Set.disjoint_left.mpr fun z hz hzF => ?_
    obtain ⟨i, hi⟩ := h.exists_mem (Or.inl (hX hz))
    exact hFS z hzF i hi
  refine balancedSkewPartition_of_cutset hG (X := A \ S 0) (Y := S 0 ∩ A)
    ⟨a 1, (hR 1).a_mem, h.disjoint (by decide) (hR 1).left_mem⟩
    ⟨a 0, (hR 0).left_mem, (hR 0).a_mem⟩ hne (hFA Set.sdiff_subset) (hFA Set.inter_subset_right)
    ⟨b 1, ?_⟩ (fun u hu v hv => ?_) (fun z hz v hzv => ?_)
    (Or.inr (Or.inr (isBalanced h hG hFS hatt)))
  · have hbA : b 1 ∉ A := Set.disjoint_right.mp h.disjoint_ends (hR 1).b_mem
    rintro ((hc | hc) | hc)
    exacts [hbA hc.1, hbA hc.2, hFS _ hc 1 (hR 1).right_mem]
  · obtain ⟨i, hi⟩ := h.exists_mem (Or.inl hu.1)
    exact (h.adj_iff (fun he : i = 0 => hu.2 (he ▸ hi)) u hi v hv.1).mpr (Or.inl ⟨hu.1, hv.2⟩)
  · by_cases hv : ∀ i, v ∉ S i
    · exact Or.inr (hF.mem_of_adj hz hv hzv)
    · push Not at hv
      obtain ⟨i, hi⟩ := hv
      have hvA := hatt z hz i v hi hzv
      by_cases hv0 : v ∈ S 0
      exacts [Or.inl (Or.inr ⟨hv0, hvA⟩), Or.inl (Or.inl ⟨hvA, hv0⟩)]

end PaperLib.PerfectGraph
