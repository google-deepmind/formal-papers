/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.DominantVertices
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.DominanceViaTriangles
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.EndCliquesNearlyComplete
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.SidesAnticomplete
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchEnds
import Mathlib.Tactic.TypeStar

/-!
# Data of a replaced appearance

This file packages a new appearance of `J` with its distinguished odd branch. It also records that
the end cliques of the new branch are disjoint, have at least three vertices, and are nearly
complete to `Y`.

## Main definitions

* `BranchAppearance`: an appearance with a distinguished branch
* `leftClique`: the end clique at the first end
* `rightClique`: the end clique at the second end
* `rung`: the rung of the distinguished branch
* `SameBranchReplacementData`: the data of a rung replacement on the distinguished branch

## Main results

* `three_le_cliques`: the end cliques have at least three vertices
* `cliques_disjoint`: the end cliques are disjoint
* `sides_anticomplete`: the two sides are anticomplete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- A new appearance with its distinguished odd branch. -/
structure BranchAppearance {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U) where
  /-- The number of vertices of the subdivision graph `H`. -/
  m : ℕ
  /-- The subdivision graph whose line graph gives the new appearance of `J`. -/
  H : SimpleGraph (Fin m)
  /-- The vertex set of the new appearance in `G`. -/
  K : Set V
  /-- The graph isomorphism from `L(H)` to `G[K]`. -/
  φ : H.lineGraph ≃g G.induce K
  happ : IsAppearance G J H K
  /-- The distinguished odd branch of `H`, listed as its vertex sequence. -/
  B : List (Fin m)
  /-- The first endpoint of the distinguished branch `B`. -/
  c₁ : Fin m
  /-- The second endpoint of the distinguished branch `B`. -/
  c₂ : Fin m
  hbranch : IsBranch H B
  hfrom : IsTrackFrom H B c₁ c₂
  hodd : Odd (trackLength B)
  hlen : 3 ≤ trackLength B

namespace BranchAppearance

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}

/-- The clique of edges incident with the first distinguished branch end. -/
@[expose] def leftClique (a : BranchAppearance G J) : Set V := NSet G a.H a.K a.φ a.c₁

/-- The clique of edges incident with the second distinguished branch end. -/
@[expose] def rightClique (a : BranchAppearance G J) : Set V := NSet G a.H a.K a.φ a.c₂

/-- The vertices of the distinguished rung in the new appearance. -/
@[expose] def rung (a : BranchAppearance G J) : Set V :=
  {x | ∃ (e : Sym2 (Fin a.m)) (he : e ∈ a.H.edgeSet),
    e ∈ trackEdges a.B ∧ x = (↑(a.φ ⟨e, he⟩) : V)}

/-- The two endpoint cliques have at least three vertices. -/
theorem three_le_cliques [Finite U] [Finite V] (a : BranchAppearance G J)
    (hJ : IsKConnected J 3) : 3 ≤ a.leftClique.ncard ∧ 3 ≤ a.rightClique.ncard := by
  have := Fintype.ofFinite U
  obtain ⟨_, hc₁, hc₂, _⟩ := branchEnds_ne_and_not_adj
    J hJ a.H a.happ.isBipartiteSubdivision.1 a.B a.c₁ a.c₂ a.hbranch a.hfrom
    (by have := a.hlen; omega)
  exact ⟨three_le_nset_ncard G a.H a.K a.φ a.c₁ hc₁,
    three_le_nset_ncard G a.H a.K a.φ a.c₂ hc₂⟩

/-- The endpoint cliques of a distinguished branch of length at least three are disjoint.
A common rung vertex would represent the edge directly joining the two branch ends. -/
theorem cliques_disjoint [Finite U] (a : BranchAppearance G J)
    (hJ : IsKConnected J 3) : Disjoint a.leftClique a.rightClique := by
  have := Fintype.ofFinite U
  obtain ⟨hne, _, _, hnadj⟩ := branchEnds_ne_and_not_adj
    J hJ a.H a.happ.isBipartiteSubdivision.1 a.B a.c₁ a.c₂ a.hbranch a.hfrom
    (by have := a.hlen; omega)
  apply Set.disjoint_left.mpr
  rintro x ⟨e, he, hec, hxe⟩ ⟨f, hf, hfc, hxf⟩
  have hef : (⟨e, he⟩ : a.H.edgeSet) = ⟨f, hf⟩ :=
    a.φ.injective (Subtype.ext (hxe.symm.trans hxf))
  have heq : e = f := congrArg Subtype.val hef
  have hce : a.c₁ ∈ f := heq ▸ hec.2
  have hfends : f = s(a.c₁, a.c₂) := (Sym2.mem_and_mem_iff hne).mp ⟨hce, hfc.2⟩
  apply hnadj
  have hedge : s(a.c₁, a.c₂) ∈ a.H.edgeSet := hfends ▸ hf
  exact hedge

/-- For a new appearance, each end clique of the distinguished branch has at most one vertex that is
not `Y`-complete. -/
theorem cliques_diff_complete_subsingleton [Finite V] [Finite U]
    (a : BranchAppearance G J) (hG : IsBerge G) (hJ : IsKConnected J 3)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYdom : ∀ y ∈ Y, IsDominantFor G a.leftClique a.rightClique y) :
    (a.leftClique \ {x | VertexComplete G x Y}).Subsingleton ∧
      (a.rightClique \ {x | VertexComplete G x Y}).Subsingleton :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  endCliques_not_complete_subsingleton G hG J hJ a.H a.K a.φ a.happ
    a.B a.c₁ a.c₂ a.hbranch a.hfrom a.hodd a.hlen Y hYanti hYdom

/-- If each end clique has at most one vertex outside `X`, then the rung side and the rest of the
new appearance are anticomplete once the vertices of `X` in the end cliques are removed. -/
theorem sides_anticomplete [Finite V]
    (a : BranchAppearance G J) (X : Set V)
    (hsmall : (a.leftClique \ X).Subsingleton ∧ (a.rightClique \ X).Subsingleton) :
    G.IsAntiCompleteBetween (a.rung \ (X ∩ (a.leftClique ∪ a.rightClique)))
      ((a.K \ a.rung) \ (X ∩ (a.leftClique ∪ a.rightClique))) :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  rung_side_anticomplete_other_side
    G a.H a.K a.φ a.B a.c₁ a.c₂ a.hbranch a.hfrom X
    (X ∩ (a.leftClique ∪ a.rightClique)) a.rung
    (a.rung \ (X ∩ (a.leftClique ∪ a.rightClique)))
    ((a.K \ a.rung) \ (X ∩ (a.leftClique ∪ a.rightClique))) rfl rfl rfl rfl hsmall

end BranchAppearance

/-- The data of a rung replacement of the distinguished branch: the old rung ends `r₁, r₂`, the
replacing path `P` in `F` with ends `p₁, p₂`, and the new end cliques. One end of `P` has no
neighbour in the old `T`. -/
structure SameBranchReplacementData {V U : Type*} (G : SimpleGraph V)
    (N₁ N₂ K Rset T F : Set V) {J : SimpleGraph U} (a : BranchAppearance G J) where
  /-- The unique vertex of the old rung `Rset` in the first endpoint clique `N₁`. -/
  r₁ : V
  /-- The unique vertex of the old rung `Rset` in the second endpoint clique `N₂`. -/
  r₂ : V
  /-- The first endpoint of the replacement path `P`, replacing `r₁` in `N₁`. -/
  p₁ : V
  /-- The second endpoint of the replacement path `P`, replacing `r₂` in `N₂`. -/
  p₂ : V
  /-- The replacement path in `F` from `p₁` to `p₂` forming the new distinguished rung. -/
  P : List V
  hP : IsPathFrom G P p₁ p₂
  hPF : ∀ x ∈ P, x ∈ F
  hr₁ : N₁ ∩ Rset = {r₁}
  hr₂ : N₂ ∩ Rset = {r₂}
  h₁ : ∀ x ∈ N₁ \ {r₁}, G.Adj p₁ x
  h₂ : ∀ x ∈ N₂ \ {r₂}, G.Adj p₂ x
  hno : ∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
    (x = p₁ ∧ y ∈ N₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N₂ \ {r₂}) ∨
      (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)
  hno_T : (∀ x ∈ T, ¬ G.Adj p₁ x) ∨ (∀ x ∈ T, ¬ G.Adj p₂ x)
  hleft : a.leftClique = (N₁ \ {r₁}) ∪ {p₁}
  hright : a.rightClique = (N₂ \ {r₂}) ∪ {p₂}
  hrung : a.rung = {x | x ∈ P}

end PaperLib.PerfectGraph
