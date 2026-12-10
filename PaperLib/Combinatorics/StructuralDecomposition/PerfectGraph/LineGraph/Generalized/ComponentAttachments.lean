/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Generalized.AttachmentsInEndSet
import Mathlib.Tactic.TypeStar

/-!
# Components do not attach inside one end set

Let `S` be a `J`-strip system in a Berge graph with no balanced skew partition. This file shows that
a nonempty component outside the strip system cannot have all its attachments in a single set `N u`.
Such a component would give a balanced skew partition. It is one step in the proof about generalized
line graphs.

## Main results

* `not_attachments_subset_N`: no component attaches inside one `N u`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge with no balanced skew partition and let `(S, N)` be a `J`-strip system with `J`
3-connected. If `F` is a nonempty component of a set `Z` disjoint from the strip system, and all
neighbours of `F` outside `F` are in the strip system, then the attachments of `F` do not all lie in
a single `N u`. -/
theorem not_attachments_subset_N
    {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V)
    (hstrip : IsJStripSystem G J S N)
    (Z : Set V) (hZdisj : Disjoint Z (stripSystemVertices J S))
    (F : Set V) (hF : IsComponent G Z F) (hFne : F.Nonempty)
    (hOutside : ∀ f ∈ F, ∀ x : V, x ∉ F → G.Adj f x → x ∈ stripSystemVertices J S)
    (v : U) (hFattach : attachments G F (stripSystemVertices J S) ⊆ N v) :
    AdmitsBalancedSkewPartition G := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  -- `F ⊆ Z`, and `Z` is disjoint from `V(S,N)`.
  have hFdisj : Disjoint F (stripSystemVertices J S) :=
    Set.disjoint_of_subset_left hF.1 hZdisj
  have hFsep : G.IsAntiCompleteBetween F ((F ∪ N v)ᶜ) := by
    intro f hf y hy hadj
    have hyF : y ∉ F := fun hc => hy (Or.inl hc)
    have hyV : y ∈ stripSystemVertices J S := hOutside f hf y hyF hadj
    exact hy (Or.inr (hFattach ⟨hyV, f, hf, hadj.symm⟩))
  exact admitsBalancedSkewPartition_of_attachments_in_N hG hJ hstrip hFne hFdisj
    hFattach hFsep

end PaperLib.PerfectGraph
