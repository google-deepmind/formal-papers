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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.BalancedSkewFromSeparation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.ConnectedLinkBetweenSides
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.DominantOfOvershadowed
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.DominantOutsideLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.SeparationFromNoLink
import Mathlib.Tactic.TypeStar

/-!
# Overshadowed appearances

This file proves the main result about overshadowed appearances of line graphs. If a Berge graph has
an overshadowed appearance of a 3-connected graph `J`, then some `J`-enlargement has a nondegenerate
appearance or the graph has a balanced skew partition.

## Main results

* `enlargement_or_balancedSkewPartition_of_overshadowed`: an overshadowed appearance gives a
  nondegenerate enlargement or a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge and let `L(H)` be an overshadowed appearance of a 3-connected graph `J` in `G`.
Then some `J`-enlargement has a nondegenerate appearance in `G` or `G` admits a balanced skew
partition.

See M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
Math. 164 (2006) 51–229. -/
theorem enlargement_or_balancedSkewPartition_of_overshadowed [Finite V] {U W : Type*} [Finite U]
    [Finite W] (G : SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (hover : IsOvershadowedAppearance G H K φ) :
    (∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
        ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
          IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H') ∨
      AdmitsBalancedSkewPartition G := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  by_contra hcon
  have hnoenl : ¬ (∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H') := fun h => hcon (Or.inl h)
  have hnobal : ¬ AdmitsBalancedSkewPartition G := fun h => hcon (Or.inr h)
  obtain ⟨B, c₁, c₂, hbranch, hfrom, hodd, hlen, v₀, hv₀₁, hv₀₂⟩ := hover
  set N₁ : Set V := NSet G H K φ c₁ with hN₁
  set N₂ : Set V := NSet G H K φ c₂ with hN₂
  have hdom₀ : IsDominantFor G N₁ N₂ v₀ :=
    ⟨nset_nonneighbours_subsingleton
        G H K φ c₁ v₀ hv₀₁,
     nset_nonneighbours_subsingleton
        G H K φ c₂ v₀ hv₀₂⟩
  obtain ⟨Y, hv₀Y, hYanti, hYdom, hYmax⟩ :=
    exists_maximal_anticonnected (G := G)
      (fun v => IsDominantFor G N₁ N₂ v) v₀ hdom₀
  have hYne : Y.Nonempty := ⟨v₀, hv₀Y⟩
  set X : Set V := {x : V | VertexComplete G x Y} with hX
  set Rset : Set V := {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
    e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)} with hRset
  set X₀ : Set V := X \ K with hX₀
  set X₁ : Set V := X ∩ (N₁ ∪ N₂) with hX₁
  set S : Set V := Rset \ X₁ with hS
  set T : Set V := (K \ Rset) \ X₁ with hT
  -- `V(Rc₁c₂) ⊆ V(L(H))`: the vertices of the rung are values of `φ`, hence lie in `K`.
  have hRK : Rset ⊆ K := by
    rintro x ⟨e, he, -, rfl⟩
    exact Subtype.coe_prop _
  -- No vertex of `L(H)` is `Bc₁c₂`-dominant, so `Y` is disjoint from `V(L(H))`.
  have hYK : ∀ y ∈ Y, y ∉ K := fun y hy =>
    dominant_not_mem_appearance
      G J hJ H K φ happ B c₁ c₂ hbranch hfrom hlen y (hYdom y hy)
  -- `S` and `T` are disjoint from the cutset `X₀ ∪ X₁ ∪ Y`.
  have hSZ : ∀ x ∈ S, x ∉ (X₀ ∪ X₁ ∪ Y) := by
    rintro x ⟨hxR, hxX₁⟩ ((⟨-, hxK⟩ | hx₁) | hxY)
    · exact hxK (hRK hxR)
    · exact hxX₁ hx₁
    · exact hYK x hxY (hRK hxR)
  have hTZ : ∀ x ∈ T, x ∉ (X₀ ∪ X₁ ∪ Y) := by
    rintro x ⟨⟨hxK, -⟩, hxX₁⟩ ((⟨-, hxK'⟩ | hx₁) | hxY)
    · exact hxK' hxK
    · exact hxX₁ hx₁
    · exact hYK x hxY hxK
  have hSTdisj : Disjoint S T := by
    refine Set.disjoint_left.2 ?_
    rintro x ⟨hxR, -⟩ ⟨⟨-, hxR'⟩, -⟩
    exact hxR' hxR
  have hno : ∀ F : Set V, ConnectedSet G F → (∀ x ∈ F, x ∉ (X₀ ∪ X₁ ∪ Y)) →
      (∃ s ∈ S, ∃ f ∈ F, G.Adj s f) → (∃ t ∈ T, ∃ f ∈ F, G.Adj t f) → False := by
    intro F hFconn hFdisj hSF hTF
    exact hcon (enlargement_or_balancedSkewPartition_of_connected_link G hG J hJ H K φ happ B c₁
        c₂
      hbranch hfrom hodd hlen Y hYne hYanti hYdom hYmax X X₀ X₁ Rset S T hX hRset hX₀ hX₁ hS hT
      F hFconn hFdisj hSF hTF)
  obtain ⟨L, M, hLM, hLMdisj, hLManti, hSL, hTM⟩ :=
    exists_anticomplete_partition_of_no_link G (X₀ ∪ X₁ ∪ Y) S T hSZ hTZ
        hSTdisj hno
  exact hnobal (balancedSkewPartition_of_rung_separation G hG J hJ H K φ
      happ B c₁ c₂
    hbranch hfrom hodd hlen Y hYne hYanti hYdom hYmax X X₀ X₁ Rset S T hX hRset hX₀ hX₁ hS hT
    L M hLM hLMdisj hLManti hSL hTM)

end PaperLib.PerfectGraph
