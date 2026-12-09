/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm75Setup
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm75Claim1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm75Claim2STAnticomplete

/-!
# Appearance data for 7.5 claim (2)

PAPER (printed p. 37): *"we obtain another appearance of J in G, say L(H')"*.

The distinguished branch is retained when the replaced branch is different. Otherwise it is
the new branch. Its odd length and its two endpoint cliques are the data used by claim (1).
-/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm75Claim2Five82AppearanceData

open PaperLib.PerfectGraph.Types.Core.SPGT PaperLib.PerfectGraph.Types.Tracks.SPGT
open PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.ProofLemmas.Thm75Setup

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
def leftClique (a : BranchAppearance G J) : Set V := NSet G a.H a.K a.φ a.c₁

/-- The clique of edges incident with the second distinguished branch end. -/
def rightClique (a : BranchAppearance G J) : Set V := NSet G a.H a.K a.φ a.c₂

/-- The vertices of the distinguished rung in the new appearance. -/
def rung (a : BranchAppearance G J) : Set V :=
  {x | ∃ (e : Sym2 (Fin a.m)) (he : e ∈ a.H.edgeSet),
    e ∈ trackEdges a.B ∧ x = (↑(a.φ ⟨e, he⟩) : V)}

/-- The two endpoint cliques have at least three vertices. -/
theorem three_le_cliques [Fintype U] [Finite V] (a : BranchAppearance G J)
    (hJ : IsKConnected J 3) : 3 ≤ a.leftClique.ncard ∧ 3 ≤ a.rightClique.ncard := by
  obtain ⟨_, hc₁, hc₂, _⟩ := PaperLib.PerfectGraph.ProofLemmas.Thm75BranchEnds.thm75BranchEnds
    J hJ a.H a.happ.1.1 a.B a.c₁ a.c₂ a.hbranch a.hfrom (by have := a.hlen; omega)
  exact ⟨PaperLib.PerfectGraph.Thm75DominanceTriangles.three_le_nset_ncard G a.H a.K a.φ a.c₁ hc₁,
    PaperLib.PerfectGraph.Thm75DominanceTriangles.three_le_nset_ncard G a.H a.K a.φ a.c₂ hc₂⟩

/-- The endpoint cliques of a distinguished branch of length at least three are disjoint.
A common rung vertex would represent the edge directly joining the two branch ends. -/
theorem cliques_disjoint [Fintype U] (a : BranchAppearance G J)
    (hJ : IsKConnected J 3) : Disjoint a.leftClique a.rightClique := by
  obtain ⟨hne, _, _, hnadj⟩ := PaperLib.PerfectGraph.ProofLemmas.Thm75BranchEnds.thm75BranchEnds
    J hJ a.H a.happ.1.1 a.B a.c₁ a.c₂ a.hbranch a.hfrom (by have := a.hlen; omega)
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

/-- Claim (1) for a new appearance. -/
theorem cliques_diff_complete_subsingleton [Finite V] [Fintype U]
    (a : BranchAppearance G J) (hG : Berge G) (hJ : IsKConnected J 3)
    (Y : Set V) (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hYdom : ∀ y ∈ Y, IsDominantFor G a.leftClique a.rightClique y) :
    (a.leftClique \ {x | VertexComplete G x Y}).Subsingleton ∧
      (a.rightClique \ {x | VertexComplete G x Y}).Subsingleton :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  PaperLib.PerfectGraph.ProofLemmas.Thm75Claim1.thm75Claim1 G hG J hJ a.H a.K a.φ a.happ
    a.B a.c₁ a.c₂ a.hbranch a.hfrom a.hodd a.hlen Y hYne hYanti hYdom

/-- The two new sides are anticomplete by claim (1). -/
theorem sides_anticomplete [Finite V]
    (a : BranchAppearance G J) (X : Set V)
    (hsmall : (a.leftClique \ X).Subsingleton ∧ (a.rightClique \ X).Subsingleton) :
    Anticomplete G (a.rung \ (X ∩ (a.leftClique ∪ a.rightClique)))
      ((a.K \ a.rung) \ (X ∩ (a.leftClique ∪ a.rightClique))) :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  PaperLib.PerfectGraph.ProofLemmas.Thm75Claim2STAnticomplete.thm75Claim2STAnticomplete
    G a.H a.K a.φ a.B a.c₁ a.c₂ a.hbranch a.hfrom X
    (X ∩ (a.leftClique ∪ a.rightClique)) a.rung
    (a.rung \ (X ∩ (a.leftClique ∪ a.rightClique)))
    ((a.K \ a.rung) \ (X ∩ (a.leftClique ∪ a.rightClique))) rfl rfl rfl rfl hsmall

end BranchAppearance

/-- PAPER (printed pp. 37--38): *"So case 2 applies ... N'ci = (Nci \\ {ri}) ∪ {r'i}"*.
One end of the replacement path has no neighbour in the old `T`, as in
*"From the minimality of F, r'₁ has no neighbour in T"*. The disjunction records the symmetry
used by the paper when orienting this path. -/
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

end PaperLib.PerfectGraph.ProofLemmas.Thm75Claim2Five82AppearanceData
