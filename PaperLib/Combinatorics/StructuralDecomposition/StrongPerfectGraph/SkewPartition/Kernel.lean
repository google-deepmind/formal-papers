/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Balanced
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Loose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.MixedParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.NotLoose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.PathPairs
import Mathlib.Tactic.TypeStar

/-!
# Kernels and even paths

Let `W` be a kernel of a skew partition `(A, B)` and `A₁` a component of `A`. If nonadjacent
vertices of `W` seeing `A₁` are joined by even paths through `A`, and adjacent vertices of `A₁`
missing part of `W` are joined by even antipaths through `B`, then the graph admits a balanced skew
partition. To prove this we may assume that `(A, B)` is not loose. Then all paths through `A`
between two given nonadjacent vertices of `B` have the same parity, so the even paths rule out odd
ones, and the same holds for antipaths. It follows that `(A₁, W)` is balanced, and then that `(A',
W)` is balanced for every component `A'` of `A`. For the component without `W`-complete vertices,
this rules out path pairs and antipath pairs with an anticomponent of `B` that does not contain `W`.

## Main results

* `balancedSkewPartition_of_kernel_parity`: a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 4.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B W A₁ : Set V}

/-- Let `(A, B)` be a skew partition of a Berge graph that is not loose, let `W ⊆ B`, and let `A₁`
be a component of `A`. Suppose nonadjacent vertices of `W` with neighbours in `A₁` are joined by an
even path with interior in `A`, and adjacent vertices of `A₁` that are not `W`-complete are joined
by an even antipath with interior in `B`. Then `(A₁, W)` is balanced. -/
private theorem balanced_of_kernel_parity (hG : IsBerge G) (hAB : IsSkewPartition G A B)
    (hnl : ¬ IsLooseSkewPartition G A B) (hWB : W ⊆ B) (hA₁ : IsComponent G A A₁)
    (hpath : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v →
      (∃ x ∈ A₁, G.Adj u x) → (∃ x ∈ A₁, G.Adj v x) →
      ∃ p : List V, IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ A) ∧ Even (pathLength p))
    (hantipath : ∀ u ∈ A₁, ∀ v ∈ A₁, G.Adj u v →
      ¬ VertexComplete G u W → ¬ VertexComplete G v W →
      ∃ p : List V, IsAntipathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ B) ∧ Even (pathLength p)) :
    IsBalanced G A₁ W := by
  refine IsBalanced.of_not_vertexComplete ⟨fun u v p hu hv huv hp hint hodd => ?_,
    fun u v q hu hv huv hq hint hodd => ?_⟩
  · obtain ⟨p', hp', hp'A, heven⟩ := hpath u hu v hv huv
      (hAB.exists_adj_of_not_loose hnl (hWB hu) hA₁) (hAB.exists_adj_of_not_loose hnl (hWB hv) hA₁)
    exact Nat.not_even_iff_odd.mpr hodd ((even_pathLength_iff_of_not_loose hG hAB hnl (hWB hu)
      (hWB hv) huv hp (fun x hx => hA₁.subset (hint x hx).1) hp' hp'A).mpr heven)
  · obtain ⟨q', hq', hq'B, heven⟩ := hantipath u hu.1 v hv.1 huv hu.2 hv.2
    exact Nat.not_even_iff_odd.mpr hodd ((even_antipath_iff_of_not_loose hG hAB hnl
      (hA₁.subset hu.1) (hA₁.subset hv.1) huv hq (fun x hx => hWB (hint x hx)) hq' hq'B).mpr heven)

/-- Let `(A, B)` be a skew partition of a Berge graph that is not loose, let `W ⊆ B`, and let `A₁`
and `A'` be components of `A`. If `(A₁, W)` is balanced, then so is `(A', W)`. An odd path through
`A'` can be moved into `A₁`. For an odd antipath with interior in `W` between two vertices of `A'`,
both ends are anticomplete to `A₁`, so some interior vertex is, while every vertex of `W` has a
neighbour in `A₁`. -/
private theorem balanced_other_component [Finite V] (hG : IsBerge G) (hAB : IsSkewPartition G A B)
    (hnl : ¬ IsLooseSkewPartition G A B) (hWB : W ⊆ B) (hA₁ : IsComponent G A A₁)
    (hbal : IsBalanced G A₁ W) {A' : Set V} (hA' : IsComponent G A A') : IsBalanced G A' W := by
  rcases eq_or_ne A' A₁ with rfl | hne
  · exact hbal
  refine ⟨fun u v p hu hv huv hp hint hodd => ?_, fun u v q hu hv huv hq hint hodd => ?_⟩
  · obtain ⟨p', hp', hp'A₁, hodd'⟩ := exists_odd_path_in_component hG hAB hnl (hWB hu) (hWB hv) huv
      hp (fun x hx => hA'.subset (hint x hx)) hodd hA₁
    exact hbal.1 u v p' hu hv huv hp' hp'A₁ hodd'
  · have hcomp : ∀ x ∈ A', VertexComplete Gᶜ x A₁ := fun x hx a ha =>
      ⟨fun h => Set.disjoint_left.mp (hA'.disjoint hA₁ hne) hx (h ▸ ha),
        hA'.anticomplete hA₁ hne hx ha⟩
    obtain ⟨w, hw, hwA₁⟩ := exists_vertexComplete_interior_of_balanced hG.compl
      (balanced_compl.mpr hbal) hA₁.connectedSet.anticonnectedSet_compl hq hodd
      (hq.two_le_pathLength_of_odd_of_not_adj hodd fun h => h.2 huv) hint (hcomp u hu) (hcomp v hv)
    obtain ⟨a, ha, hwa⟩ := hAB.exists_adj_of_not_loose hnl (hWB (hint w hw)) hA₁
    exact (hwA₁ a ha).2 hwa

/-- Let `G` be Berge with a skew partition `(A, B)` and a kernel `W`, and let `A₁` be a component of
`A`. Suppose any two nonadjacent vertices of `W` with neighbours in `A₁` are joined by an even path
with interior in `A`, and any two adjacent vertices of `A₁` with nonneighbours in `W` are joined by
an even antipath with interior in `B`. Then `G` admits a balanced skew partition. This is statement
4.6 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_kernel_parity [Finite V] (hG : IsBerge G) (hW : IsKernel G A B W)
    (hA₁ : IsComponent G A A₁)
    (hpath : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v →
      (∃ x ∈ A₁, G.Adj u x) → (∃ x ∈ A₁, G.Adj v x) →
      ∃ p : List V, IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ A) ∧ Even (pathLength p))
    (hantipath : ∀ u ∈ A₁, ∀ v ∈ A₁, G.Adj u v →
      ¬ VertexComplete G u W → ¬ VertexComplete G v W →
      ∃ p : List V, IsAntipathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ B) ∧ Even (pathLength p)) :
    AdmitsBalancedSkewPartition G := by
  have hAB := hW.toIsSkewPartition
  by_cases hnl : IsLooseSkewPartition G A B
  · exact balancedSkewPartition_of_loose hG hnl
  obtain ⟨-, hWanti, hWB, A₀, hA₀, hnc⟩ := hW
  have hbal : IsBalanced G A₀ W := balanced_other_component hG hAB hnl hWB hA₁
    (balanced_of_kernel_parity hG hAB hnl hWB hA₁ hpath hantipath) hA₀
  -- let `B₁` be the anticomponent of `B` that contains `W`, and `B₂` another one
  obtain ⟨B₁, hB₁, hWB₁⟩ := hWanti.exists_isComponent_superset hWB
  obtain ⟨B₂, hB₂, hne⟩ := exists_isComponent_ne hAB.not_anticonnectedSet B₁
  rcases loose_or_balanced_or_pairs G hG A B hAB with (h | h) | h | h
  · exact absurd h hnl
  · exact ⟨A, B, h⟩
  · -- the ends of the odd path are `W`-complete, so some interior vertex is, which lies in `A₀`
    obtain ⟨-, -, -, p, u, v, hu, hv, huv, hp, hint, hodd⟩ := h A₀ B₂ hA₀ hB₂
    have hcomp : ∀ x ∈ B₂, VertexComplete G x W := fun x hx =>
      (IsAnticomponent.vertexComplete_of_notMem hB₁ (hB₂.subset hx)
        (Set.disjoint_left.mp (hB₂.disjoint hB₁ hne) hx)).mono hWB₁
    obtain ⟨w, hw, hwW⟩ := exists_vertexComplete_interior_of_balanced hG hbal hWanti hp hodd
      (hp.two_le_pathLength_of_odd_of_not_adj hodd huv) hint (hcomp u hu) (hcomp v hv)
    exact absurd hwW (hnc w (hint w hw))
  · -- the ends of the odd antipath are not `W`-complete, so there is also one through `W`
    obtain ⟨-, -, -, q, u, v, hu, hv, huv, hq, hint, hodd⟩ := h A₀ B₂ hA₀ hB₂
    obtain ⟨q', hq', hq'W⟩ := hWanti.exists_antipath_interior_in (hnc u hu) (hnc v hv)
    refine absurd (Nat.not_even_iff_odd.mp fun heven => Nat.not_even_iff_odd.mpr hodd
      ((even_antipath_iff_of_not_loose hG hAB hnl (hA₀.subset hu) (hA₀.subset hv) huv hq
        (fun x hx => hB₂.subset (hint x hx)) hq' fun x hx => hWB (hq'W x hx)).mpr heven))
      (hbal.2 u v q' hu hv huv hq' hq'W)

end PaperLib.PerfectGraph
