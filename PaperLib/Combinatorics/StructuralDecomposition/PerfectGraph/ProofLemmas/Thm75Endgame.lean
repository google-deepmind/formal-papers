/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm75EndgamePart1
public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Tracks
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm75Setup
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.SkewTools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.SubdivisionCounting
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.SubdivisionCompose
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.SubdivisionTrackExpansion
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ConnectedSetHasEndpointCleanTrack
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.TrackGlueAtCommonEndpoint
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.TrackToRungPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm75BranchEnds
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm75Claim1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm75AnticonnectedUnion
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm75DominantOutsideLineGraph
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.MinimalConnectedIsPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ComponentsOfSetBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S04.Thm_4_2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S04.Thm_4_3
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S04.Thm_4_6

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm75Endgame`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm75EndgamePart1`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.ProofLemmas.Thm75Endgame
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Tracks PaperLib.PerfectGraph.Types.Tracks.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT
open PaperLib.PerfectGraph.Types.SkewTools PaperLib.PerfectGraph.Types.SkewTools.SPGT
open PaperLib.PerfectGraph.ProofLemmas.Thm75Setup
open PaperLib.PerfectGraph.Thm75EndgameHelpers

theorem thm75Endgame_of_claim3 {V U W : Type*} [Finite V] [Fintype U]
    [Finite W]
    (G : SimpleGraph V) (hG : Berge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List W) (c₁ c₂ : W)
    (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (trackLength B)) (hlen : 3 ≤ trackLength B)
    (Y : Set V) (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hYdom : ∀ y ∈ Y, IsDominantFor G (NSet G H K φ c₁) (NSet G H K φ c₂) y)
    (hYmax : ∀ Y' : Set V, Y ⊆ Y' → AnticonnectedSet G Y' →
      (∀ y ∈ Y', IsDominantFor G (NSet G H K φ c₁) (NSet G H K φ c₂) y) → Y' = Y)
    (X X₀ X₁ Rset S T : Set V)
    (hX : X = {x : V | VertexComplete G x Y})
    (hRset : Rset = {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
      e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (hX₀ : X₀ = X \ K)
    (hX₁ : X₁ = X ∩ (NSet G H K φ c₁ ∪ NSet G H K φ c₂))
    (hS : S = Rset \ X₁) (hT : T = (K \ Rset) \ X₁)
    (L M : Set V)
    (hLM : L ∪ M = (X₀ ∪ X₁ ∪ Y)ᶜ) (hLMdisj : Disjoint L M)
    (hLManti : Anticomplete G L M) (hSL : S ⊆ L) (hTM : T ⊆ M)
    (hclaim3 : ∀ r₁ r₂ : V,
      NSet G H K φ c₁ ∩ Rset = {r₁} → NSet G H K φ c₂ ∩ Rset = {r₂} →
      X ∩ (K \ (NSet G H K φ c₁ ∪ NSet G H K φ c₂)) = ∅ →
      (NSet G H K φ c₁ \ {r₁} ⊆ X₁) ∧
        (NSet G H K φ c₂ \ {r₂} ⊆ X₁)) :
    AdmitsBalancedSkewPartition G := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  by_contra hgoal
  obtain ⟨col⟩ := happ.1.2
  obtain ⟨hc₁₂, hc₁b, hc₂b, hnadj⟩ :=
    PaperLib.PerfectGraph.ProofLemmas.Thm75BranchEnds.thm75BranchEnds J hJ H happ.1.1 B c₁ c₂
        hbranch hfrom
      (by omega)
  have hcol : col c₁ ≠ col c₂ := colour_ne_of_odd col hfrom hodd
  have hBlen2 : 1 < B.length := by simp only [trackLength] at hlen; omega
  obtain ⟨r₁, r₂, hr₁, hr₂⟩ := rung_ends G K φ hfrom hBlen2 Rset hRset
  -- `Y` lies outside the line graph
  have hYK : ∀ y ∈ Y, y ∉ K := fun y hy =>
    PaperLib.PerfectGraph.ProofLemmas.Thm75DominantOutsideLineGraph.thm75DominantOutsideLineGraph
      G J hJ H K φ happ B c₁ c₂ hbranch hfrom hlen y (hYdom y hy)
  -- membership in the two sides
  have hmemA : ∀ x : V, x ∈ L ∪ M ↔ x ∉ X₀ ∪ X₁ ∪ Y := by
    intro x; rw [hLM]; exact Iff.rfl
  have hXsub : X₀ ∪ X₁ ⊆ X := by
    rintro x (h | h)
    · rw [hX₀] at h; exact h.1
    · rw [hX₁] at h; exact h.1
  -- `S` is nonempty
  obtain ⟨e₀, he₀B, he₀c₁, he₀c₂⟩ := exists_rung_middle hfrom hlen
  have he₀E : e₀ ∈ H.edgeSet := trackEdges_subset_edgeSet hfrom.1 he₀B
  have hs₀X₁ : (↑(φ ⟨e₀, he₀E⟩) : V) ∉ X₁ := by
    rw [hX₁]
    rintro ⟨-, h | h⟩
    · exact not_mem_nset_of_not_mem G K φ c₁ he₀E he₀c₁ h
    · exact not_mem_nset_of_not_mem G K φ c₂ he₀E he₀c₂ h
  have hs₀S : (↑(φ ⟨e₀, he₀E⟩) : V) ∈ S := by
    rw [hS]
    exact ⟨by rw [hRset]; exact ⟨e₀, he₀E, he₀B, rfl⟩, hs₀X₁⟩
  have hs₀A : (↑(φ ⟨e₀, he₀E⟩) : V) ∈ L ∪ M := Or.inl (hSL hs₀S)
  have hLne : L.Nonempty := ⟨_, hSL hs₀S⟩
  -- `T` is nonempty
  obtain ⟨g₀, hg₀E, hg₀B, hg₀c₁, hg₀c₂⟩ :=
    exists_far_edge hJ happ.1.1 hbranch hfrom hc₁b hc₂b hc₁₂
  have ht₀X₁ : (↑(φ ⟨g₀, hg₀E⟩) : V) ∉ X₁ := by
    rw [hX₁]
    rintro ⟨-, h | h⟩
    · exact not_mem_nset_of_not_mem G K φ c₁ hg₀E hg₀c₁ h
    · exact not_mem_nset_of_not_mem G K φ c₂ hg₀E hg₀c₂ h
  have ht₀R : (↑(φ ⟨g₀, hg₀E⟩) : V) ∉ Rset := by
    rw [hRset]
    rintro ⟨f, hf, hfB, hxf⟩
    exact hg₀B (by rw [phi_inj φ hg₀E hf hxf]; exact hfB)
  have ht₀T : (↑(φ ⟨g₀, hg₀E⟩) : V) ∈ T := by
    rw [hT]
    exact ⟨⟨Subtype.coe_prop _, ht₀R⟩, ht₀X₁⟩
  have hMne : M.Nonempty := ⟨_, hTM ht₀T⟩
  -- `X₁` is nonempty, by claim (1)
  obtain ⟨hcl1, -⟩ :=
    PaperLib.PerfectGraph.ProofLemmas.Thm75Claim1.thm75Claim1 G hG J hJ H K φ happ B c₁ c₂ hbranch
        hfrom
      hodd hlen Y hYne hYanti hYdom
  obtain ⟨n, n', hn, hn', hnn'⟩ := nset_two G H K φ c₁ hc₁b
  have hX₁ne : X₁.Nonempty := by
    by_cases hnX : n ∈ {x : V | VertexComplete G x Y}
    · exact ⟨n, by rw [hX₁, hX]; exact ⟨hnX, Or.inl hn⟩⟩
    · by_cases hn'X : n' ∈ {x : V | VertexComplete G x Y}
      · exact ⟨n', by rw [hX₁, hX]; exact ⟨hn'X, Or.inl hn'⟩⟩
      · exact absurd (hcl1 ⟨hn, hnX⟩ ⟨hn', hn'X⟩) hnn'
  -- the skew partition
  have hsepXY : ∀ p ∈ X₀ ∪ X₁, ∀ q ∈ Y, ¬ Gᶜ.Adj p q := by
    intro p hp q hq hadj
    have hpX : p ∈ X := hXsub hp
    rw [hX] at hpX
    exact ((SimpleGraph.compl_adj G p q).mp hadj).2 (hpX q hq)
  have hdisjXY : Disjoint (X₀ ∪ X₁) Y := by
    rw [Set.disjoint_left]
    intro p hp hq
    have hpX : p ∈ X := hXsub hp
    rw [hX] at hpX
    exact G.irrefl (hpX p hq)
  have hAB : IsSkewPartition G (L ∪ M) (X₀ ∪ X₁ ∪ Y) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hLM]; exact Set.compl_union_self _
    · rw [hLM]; exact disjoint_compl_left
    · exact not_connectedSet_of_split G L M hLManti hLne hMne hLMdisj
    · exact not_connectedSet_of_split Gᶜ (X₀ ∪ X₁) Y hsepXY
        (hX₁ne.mono Set.subset_union_right) hYne hdisjXY
  -- 4.2: we may assume the skew partition is not loose
  by_cases hloose : IsLooseSkewPartition G (L ∪ M) (X₀ ∪ X₁ ∪ Y)
  · exact hgoal (PaperLib.PerfectGraph.Statements.S04.SPGT.thm_4_2 G hG ⟨_, _, hloose⟩)
  -- `Y` is an anticomponent of the cutset
  have hYcomp : IsAnticomponent G (X₀ ∪ X₁ ∪ Y) Y := by
    refine ⟨Set.subset_union_right, hYanti, ?_⟩
    intro D hYD hDB hDconn
    have hsep : ∀ p ∈ D \ Y, ∀ q ∈ Y, ¬ Gᶜ.Adj p q := by
      rintro p ⟨hpD, hpY⟩ q hq
      rcases hDB hpD with h | h
      · exact hsepXY p h q hq
      · exact absurd h hpY
    have hDsub : D ⊆ (D \ Y) ∪ Y := by
      intro x hx
      by_cases h : x ∈ Y
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    rcases sep_split Gᶜ (D \ Y) Y D hsep hDsub hDconn with h | h
    · obtain ⟨y, hy⟩ := hYne
      exact absurd hy (h y (hYD hy)).2
    · exact Set.Subset.antisymm h hYD
  -- hence `X₂` is empty
  have hX₂ : X ∩ (K \ (NSet G H K φ c₁ ∪ NSet G H K φ c₂)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxX, hxK, hxN⟩
    refine hloose ⟨hAB, Or.inr ⟨x, ?_, Y, hYcomp, ?_⟩⟩
    · rw [hmemA]
      rintro ((h | h) | h)
      · rw [hX₀] at h; exact h.2 hxK
      · rw [hX₁] at h; exact hxN h.2
      · exact hYK x h hxK
    · rw [hX] at hxX; exact hxX
  -- claim (3)
  obtain ⟨h3₁, h3₂⟩ := hclaim3 r₁ r₂ hr₁ hr₂ hX₂
  -- the kernel `W = (Nc₁ \ {r₁}) ∪ (Nc₂ \ {r₂})`
  have hNanti : Anticomplete G (NSet G H K φ c₁) (NSet G H K φ c₂) :=
    nset_anticomplete col G K φ hcol hnadj
  have hP₁ne : (NSet G H K φ c₁ \ {r₁}).Nonempty := by
    obtain ⟨x, hx, hxr⟩ := nset_ne G H K φ c₁ hc₁b r₁
    exact ⟨x, hx, hxr⟩
  have hP₂ne : (NSet G H K φ c₂ \ {r₂}).Nonempty := by
    obtain ⟨x, hx, hxr⟩ := nset_ne G H K φ c₂ hc₂b r₂
    exact ⟨x, hx, hxr⟩
  have hPanti : Anticomplete G (NSet G H K φ c₁ \ {r₁}) (NSet G H K φ c₂ \ {r₂}) :=
    fun x hx y hy => hNanti x hx.1 y hy.1
  have hWanti : AnticonnectedSet G ((NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂})) :=
    PaperLib.PerfectGraph.ProofLemmas.Thm75AnticonnectedUnion.thm75AnticonnectedUnion G _ _ hPanti
        hP₁ne
      hP₂ne
  have hWsub : (NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂}) ⊆ X₀ ∪ X₁ ∪ Y := by
    rintro x (hx | hx)
    · exact Or.inl (Or.inr (h3₁ hx))
    · exact Or.inl (Or.inr (h3₂ hx))
  have hPdisj12 : ∀ x, x ∈ NSet G H K φ c₁ \ {r₁} → x ∉ NSet G H K φ c₂ \ {r₂} :=
    fun x hx hx2 => nset_disjoint G K φ hc₁₂ hnadj x hx.1 hx2.1
  -- PAPER: *"every `W`-complete vertex is `Bc₁c₂`-dominant, and so belongs to `X ∪ Y`"*
  have hnoWcomp : ∀ v ∈ L ∪ M,
      ¬ VertexComplete G v ((NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂})) := by
    intro v hv hcomp
    have hdom : IsDominantFor G (NSet G H K φ c₁) (NSet G H K φ c₂) v := by
      constructor
      · intro x hx y hy
        have hxr : x = r₁ := by
          by_contra hne
          exact hx.2 (hcomp x (Or.inl ⟨hx.1, hne⟩))
        have hyr : y = r₁ := by
          by_contra hne
          exact hy.2 (hcomp y (Or.inl ⟨hy.1, hne⟩))
        rw [hxr, hyr]
      · intro x hx y hy
        have hxr : x = r₂ := by
          by_contra hne
          exact hx.2 (hcomp x (Or.inr ⟨hx.1, hne⟩))
        have hyr : y = r₂ := by
          by_contra hne
          exact hy.2 (hcomp y (Or.inr ⟨hy.1, hne⟩))
        rw [hxr, hyr]
    by_cases hvX : v ∈ X
    · refine (hmemA v).mp hv ?_
      by_cases hvK : v ∈ K
      · by_cases hvN : v ∈ NSet G H K φ c₁ ∪ NSet G H K φ c₂
        · exact Or.inl (Or.inr (by rw [hX₁]; exact ⟨hvX, hvN⟩))
        · exfalso
          have hmem : v ∈ X ∩ (K \ (NSet G H K φ c₁ ∪ NSet G H K φ c₂)) := ⟨hvX, hvK, hvN⟩
          rw [hX₂] at hmem
          exact hmem
      · exact Or.inl (Or.inl (by rw [hX₀]; exact ⟨hvX, hvK⟩))
    · rw [hX] at hvX
      have hvX' : ¬ VertexComplete G v Y := hvX
      have hvY : ∃ y ∈ Y, ¬ G.Adj v y := by
        by_contra hcon
        refine hvX' ?_
        intro y hy
        by_contra h
        exact hcon ⟨y, hy, h⟩
      obtain ⟨y₀, hy₀Y, hy₀⟩ := hvY
      have hvy : v ≠ y₀ := by
        intro hcon
        exact (hmemA v).mp hv (Or.inr (by rw [hcon]; exact hy₀Y))
      have hanti' : AnticonnectedSet G (Y ∪ {v}) :=
        anticonnected_union_singleton G Y hYanti hy₀Y hy₀ hvy
      have hall : ∀ z ∈ Y ∪ ({v} : Set V),
          IsDominantFor G (NSet G H K φ c₁) (NSet G H K φ c₂) z := by
        rintro z (hz | hz)
        · exact hYdom z hz
        · have hzv : z = v := hz
          rw [hzv]; exact hdom
      have heq := hYmax (Y ∪ {v}) Set.subset_union_left hanti' hall
      have hvYm : v ∈ Y := by rw [← heq]; exact Or.inr rfl
      exact (hmemA v).mp hv (Or.inr hvYm)
  -- a component of the big side, and the kernel
  obtain ⟨A₁, hA₁comp, hs₀A₁⟩ :=
    PaperLib.PerfectGraph.ProofLemmas.ComponentsOfSetBasics.exists_isComponent_mem G (L ∪ M) hs₀A
  have hkernel : IsKernel G (L ∪ M) (X₀ ∪ X₁ ∪ Y)
      ((NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂})) :=
    ⟨hAB, hWanti, hWsub, A₁, hA₁comp, fun v hv => hnoWcomp v (hA₁comp.1 hv)⟩
  -- PAPER: the even path of `L(H)` between the two parts of `W`
  have hpathgen : ∀ u ∈ NSet G H K φ c₁ \ {r₁}, ∀ v ∈ NSet G H K φ c₂ \ {r₂},
      ∃ p : List V, IsPathFrom G p u v ∧ (∀ x ∈ SPGT.interior p, x ∈ L ∪ M) ∧
        Even (pathLength p) := by
    rintro u ⟨hu, hur⟩ v ⟨hv, hvr⟩
    obtain ⟨e, he, hec, rfl⟩ := hu
    obtain ⟨f, hf, hfc, rfl⟩ := hv
    have hn₁ : e ∉ trackEdges B := by
      intro hcon
      have hmem : (↑(φ ⟨e, he⟩) : V) ∈ NSet G H K φ c₁ ∩ Rset :=
        ⟨⟨e, he, hec, rfl⟩, by rw [hRset]; exact ⟨e, he, hcon, rfl⟩⟩
      rw [hr₁] at hmem
      exact hur hmem
    have hn₂ : f ∉ trackEdges B := by
      intro hcon
      have hmem : (↑(φ ⟨f, hf⟩) : V) ∈ NSet G H K φ c₂ ∩ Rset :=
        ⟨⟨f, hf, hfc, rfl⟩, by rw [hRset]; exact ⟨f, hf, hcon, rfl⟩⟩
      rw [hr₂] at hmem
      exact hvr hmem
    obtain ⟨p, hp, hpe, _hplen, hpK, hpint, _hpstart, _hpend⟩ :=
      exists_even_rung_path G hJ happ.1.1 col K φ hbranch hfrom hcol hc₁b hc₂b hc₁₂
        (by omega) he hf hec.2 hfc.2 hn₁ hn₂
    refine ⟨p, hp, ?_, hpe⟩
    intro x hx
    obtain ⟨hxN₁, hxN₂⟩ := hpint x hx
    have hxK : x ∈ K := hpK x (mem_of_mem_interior hx)
    rw [hmemA]
    rintro ((h | h) | h)
    · rw [hX₀] at h; exact h.2 hxK
    · rw [hX₁] at h; rcases h.2 with h' | h'; exacts [hxN₁ h', hxN₂ h']
    · exact hYK x h hxK
  -- the first hypothesis of 4.6
  have hpath : ∀ u ∈ (NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂}),
      ∀ v ∈ (NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂}), ¬ G.Adj u v →
      (∃ x ∈ A₁, G.Adj u x) → (∃ x ∈ A₁, G.Adj v x) →
      ∃ p : List V, IsPathFrom G p u v ∧ (∀ x ∈ SPGT.interior p, x ∈ L ∪ M) ∧
        Even (pathLength p) := by
    intro u hu v hv hnadjuv _ _
    by_cases huv : u = v
    · subst huv
      refine ⟨[u], ⟨⟨by simp, by simp, ?_⟩, by simp, by simp⟩, ?_, ?_⟩
      · intro i j hi hj
        simp only [List.length_cons, List.length_nil] at hi hj
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0
        simp
      · simp [SPGT.interior]
      · simp [pathLength]
    · rcases hu with hu1 | hu2
      · rcases hv with hv1 | hv2
        · exact absurd (nset_clique G H K φ c₁ u hu1.1 v hv1.1 huv) hnadjuv
        · exact hpathgen u hu1 v hv2
      · rcases hv with hv1 | hv2
        · obtain ⟨p, hp, hpint, hpe⟩ := hpathgen v hv1 u hu2
          refine ⟨p.reverse, PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathFrom_reverse hp, ?_,
              ?_⟩
          · intro x hx
            exact hpint x (PaperLib.PerfectGraph.ProofLemmas.PathBasics.mem_interior_reverse.mp hx)
          · simpa [pathLength] using hpe
        · exact absurd (nset_clique G H K φ c₂ u hu2.1 v hv2.1 huv) hnadjuv
  -- the structure of `Ḡ|W`: a complete bipartite graph between the two cliques
  have hpart : ∀ x ∈ (NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂}),
      ∀ y ∈ (NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂}), Gᶜ.Adj x y →
      (x ∈ NSet G H K φ c₁ \ {r₁} ∧ y ∈ NSet G H K φ c₂ \ {r₂}) ∨
      (x ∈ NSet G H K φ c₂ \ {r₂} ∧ y ∈ NSet G H K φ c₁ \ {r₁}) := by
    rintro x (hx | hx) y (hy | hy) hadj
    · exact absurd (nset_clique G H K φ c₁ x hx.1 y hy.1
        ((SimpleGraph.compl_adj G x y).mp hadj).1) ((SimpleGraph.compl_adj G x y).mp hadj).2
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact absurd (nset_clique G H K φ c₂ x hx.1 y hy.1
        ((SimpleGraph.compl_adj G x y).mp hadj).1) ((SimpleGraph.compl_adj G x y).mp hadj).2
  have hcross : ∀ x ∈ NSet G H K φ c₁ \ {r₁}, ∀ y ∈ NSet G H K φ c₂ \ {r₂}, Gᶜ.Adj x y := by
    intro x hx y hy
    rw [SimpleGraph.compl_adj]
    exact ⟨fun h => hPdisj12 x hx (by rw [h]; exact hy), hNanti x hx.1 y hy.1⟩
  -- the second hypothesis of 4.6
  have hantipath : ∀ u ∈ A₁, ∀ v ∈ A₁, G.Adj u v →
      (∃ w ∈ (NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂}), ¬ G.Adj u w) →
      (∃ w ∈ (NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂}), ¬ G.Adj v w) →
      ∃ p : List V, IsAntipathFrom G p u v ∧
        (∀ x ∈ SPGT.interior p, x ∈ X₀ ∪ X₁ ∪ Y) ∧ Even (pathLength p) := by
    rintro u hu v hv hadjuv ⟨wu, hwu, hnu⟩ ⟨wv, hwv, hnv⟩
    have huA : u ∈ L ∪ M := hA₁comp.1 hu
    have hvA : v ∈ L ∪ M := hA₁comp.1 hv
    have huW : u ∉ (NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂}) :=
      fun h => (hmemA u).mp huA (hWsub h)
    have hvW : v ∉ (NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂}) :=
      fun h => (hmemA v).mp hvA (hWsub h)
    have hnadjc : ¬ Gᶜ.Adj u v := fun h => ((SimpleGraph.compl_adj G u v).mp h).2 hadjuv
    have hattu : ∃ f ∈ (NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂}), Gᶜ.Adj u f := by
      refine ⟨wu, hwu, ?_⟩
      rw [SimpleGraph.compl_adj]
      exact ⟨fun h => huW (by rw [h]; exact hwu), hnu⟩
    have hattv : ∃ f ∈ (NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂}), Gᶜ.Adj v f := by
      refine ⟨wv, hwv, ?_⟩
      rw [SimpleGraph.compl_adj]
      exact ⟨fun h => hvW (by rw [h]; exact hwv), hnv⟩
    obtain ⟨p, hp, h3, hint, -, -, -⟩ :=
      PaperLib.PerfectGraph.ProofLemmas.MinimalConnectedIsPath.exists_path_interior_attached
        (G := Gᶜ) hWanti hadjuv.ne hnadjc huW hvW hattu hattv
    rcases Nat.even_or_odd (pathLength p) with hev | hod
    · exact ⟨p, hp, fun x hx => hWsub (hint x hx), hev⟩
    · exfalso
      have hnd : p.Nodup := hp.1.2.1
      have h4 : 4 ≤ p.length := by
        obtain ⟨k, hk⟩ := hod
        simp only [pathLength] at hk
        omega
      have he0 : p[0]'(by omega) = u :=
        PaperLib.PerfectGraph.ProofLemmas.PathBasics.getElem_zero_of_head? hp.2.1 (by omega)
      by_cases hlen4 : p.length = 4
      · -- PAPER: *"it can be reordered to be an odd path that we have already shown impossible"*
        have he3 : p[3]'(by omega) = v := by
          have h := PaperLib.PerfectGraph.ProofLemmas.PathBasics.getElem_last_of_getLast? hp.2.2
            (show 0 < p.length by omega)
          rw [PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.getElem_eq_of_index_eq p
            (show p.length - 1 = 3 by omega) (by omega) (by omega)] at h
          exact h
        have hw1 : p[1]'(by omega) ∈ (NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂}) :=
          hint _ (PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.mem_trackInterior_getElem p
              0
            (by omega))
        have hw2 : p[2]'(by omega) ∈ (NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂}) :=
          hint _ (PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.mem_trackInterior_getElem p
              1
            (by omega))
        have a01 : Gᶜ.Adj (p[0]'(by omega)) (p[1]'(by omega)) :=
          (hp.1.2.2 0 1 (by omega) (by omega)).mpr (Or.inl rfl)
        have a12 : Gᶜ.Adj (p[1]'(by omega)) (p[2]'(by omega)) :=
          (hp.1.2.2 1 2 (by omega) (by omega)).mpr (Or.inl rfl)
        have a23 : Gᶜ.Adj (p[2]'(by omega)) (p[3]'(by omega)) :=
          (hp.1.2.2 2 3 (by omega) (by omega)).mpr (Or.inl rfl)
        have n02 : ¬ Gᶜ.Adj (p[0]'(by omega)) (p[2]'(by omega)) := by
          intro h
          have := (hp.1.2.2 0 2 (by omega) (by omega)).mp h
          omega
        have n13 : ¬ Gᶜ.Adj (p[1]'(by omega)) (p[3]'(by omega)) := by
          intro h
          have := (hp.1.2.2 1 3 (by omega) (by omega)).mp h
          omega
        -- distinctness
        have d01 : p[0]'(by omega) ≠ p[1]'(by omega) := fun h => by
          have := hnd.getElem_inj_iff.mp h; omega
        have d02 : p[0]'(by omega) ≠ p[2]'(by omega) := fun h => by
          have := hnd.getElem_inj_iff.mp h; omega
        have d03 : p[0]'(by omega) ≠ p[3]'(by omega) := fun h => by
          have := hnd.getElem_inj_iff.mp h; omega
        have d12 : p[1]'(by omega) ≠ p[2]'(by omega) := fun h => by
          have := hnd.getElem_inj_iff.mp h; omega
        have d13 : p[1]'(by omega) ≠ p[3]'(by omega) := fun h => by
          have := hnd.getElem_inj_iff.mp h; omega
        have d23 : p[2]'(by omega) ≠ p[3]'(by omega) := fun h => by
          have := hnd.getElem_inj_iff.mp h; omega
        -- the reordered odd path `w₁-v-u-w₂`
        have g13 : G.Adj (p[1]'(by omega)) (p[3]'(by omega)) := by
          by_contra h
          exact n13 ((SimpleGraph.compl_adj G _ _).mpr ⟨d13, h⟩)
        have g02 : G.Adj (p[0]'(by omega)) (p[2]'(by omega)) := by
          by_contra h
          exact n02 ((SimpleGraph.compl_adj G _ _).mpr ⟨d02, h⟩)
        have ng01 : ¬ G.Adj (p[0]'(by omega)) (p[1]'(by omega)) :=
          ((SimpleGraph.compl_adj G _ _).mp a01).2
        have ng12 : ¬ G.Adj (p[1]'(by omega)) (p[2]'(by omega)) :=
          ((SimpleGraph.compl_adj G _ _).mp a12).2
        have ng23 : ¬ G.Adj (p[2]'(by omega)) (p[3]'(by omega)) :=
          ((SimpleGraph.compl_adj G _ _).mp a23).2
        have hq : IsPathList G [p[1]'(by omega), p[3]'(by omega), p[0]'(by omega),
            p[2]'(by omega)] :=
          isPathList_four G _ _ _ _ g13 (by rw [he0, he3]; exact hadjuv.symm) g02
            (fun h => ng01 h.symm) (fun h => ng23 h.symm) ng12
            d13 (Ne.symm d01) d12 (Ne.symm d03) (Ne.symm d23) d02
        have hqfrom : IsPathFrom G [p[1]'(by omega), p[3]'(by omega), p[0]'(by omega),
            p[2]'(by omega)] (p[1]'(by omega)) (p[2]'(by omega)) := ⟨hq, by simp, by simp⟩
        -- the even path between the same two ends
        obtain ⟨p', hp'from, hp'int, hp'even⟩ :=
          hpath _ hw1 _ hw2 ng12 ⟨v, hv, by rw [← he3]; exact g13⟩
            ⟨u, hu, by rw [← he0]; exact g02.symm⟩
        refine hgoal (PaperLib.PerfectGraph.Statements.S04.SPGT.thm_4_3 G hG (L ∪ M)
            (X₀ ∪ X₁ ∪ Y) hAB
          (Or.inl ⟨_, _, _, p', hWsub hw1, hWsub hw2, hqfrom, ?_, ?_, hp'from, hp'int,
            hp'even⟩)).2
        · intro x hx
          have hx' : x ∈ [p[3]'(by omega), p[0]'(by omega)] := by
            simpa [SPGT.interior] using hx
          rcases (by simpa using hx' : x = p[3]'(by omega) ∨ x = p[0]'(by omega)) with h | h
          · rw [h, he3]; exact hvA
          · rw [h, he0]; exact huA
        · exact ⟨1, by simp [pathLength]⟩
      · -- PAPER: *"then `G|W` contains an antipath of length 3, which is impossible since its
        -- components are cliques"*
        have h6 : 6 ≤ p.length := by
          obtain ⟨k, hk⟩ := hod
          simp only [pathLength] at hk
          omega
        have hm1 := hint _
            (PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.mem_trackInterior_getElem
          p 0 (by omega))
        have hm2 := hint _
            (PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.mem_trackInterior_getElem
          p 1 (by omega))
        have hm3 := hint _
            (PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.mem_trackInterior_getElem
          p 2 (by omega))
        have hm4 := hint _
            (PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.mem_trackInterior_getElem
          p 3 (by omega))
        have a12 : Gᶜ.Adj (p[1]'(by omega)) (p[2]'(by omega)) :=
          (hp.1.2.2 1 2 (by omega) (by omega)).mpr (Or.inl rfl)
        have a23 : Gᶜ.Adj (p[2]'(by omega)) (p[3]'(by omega)) :=
          (hp.1.2.2 2 3 (by omega) (by omega)).mpr (Or.inl rfl)
        have a34 : Gᶜ.Adj (p[3]'(by omega)) (p[4]'(by omega)) :=
          (hp.1.2.2 3 4 (by omega) (by omega)).mpr (Or.inl rfl)
        have n14 : ¬ Gᶜ.Adj (p[1]'(by omega)) (p[4]'(by omega)) := by
          intro h
          have := (hp.1.2.2 1 4 (by omega) (by omega)).mp h
          omega
        rcases hpart _ hm1 _ hm2 a12 with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · rcases hpart _ hm2 _ hm3 a23 with ⟨q2', q3⟩ | ⟨q2', q3⟩
          · exact hPdisj12 _ q2' q2
          · rcases hpart _ hm3 _ hm4 a34 with ⟨q3', q4⟩ | ⟨q3', q4⟩
            · exact n14 (hcross _ q1 _ q4)
            · exact hPdisj12 _ q3 q3'
        · rcases hpart _ hm2 _ hm3 a23 with ⟨q2', q3⟩ | ⟨q2', q3⟩
          · rcases hpart _ hm3 _ hm4 a34 with ⟨q3', q4⟩ | ⟨q3', q4⟩
            · exact hPdisj12 _ q3' q3
            · exact n14 ((hcross _ q4 _ q1).symm)
          · exact hPdisj12 _ q2 q2'
  exact hgoal (PaperLib.PerfectGraph.Statements.S04.SPGT.thm_4_6 G hG (L ∪ M) (X₀ ∪ X₁ ∪ Y)
    ((NSet G H K φ c₁ \ {r₁}) ∪ (NSet G H K φ c₂ \ {r₂})) A₁ hAB hkernel hA₁comp hpath
    hantipath)

end PaperLib.PerfectGraph.ProofLemmas.Thm75Endgame
