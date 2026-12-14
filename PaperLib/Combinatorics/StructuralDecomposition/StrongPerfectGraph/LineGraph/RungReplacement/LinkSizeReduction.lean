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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalConnector.MinimalBridge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.AppearanceTransport
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungLength
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.BranchAppearanceReverse
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DistinguishedRungReplacement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominanceUnderCliqueSwap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DoubleCliqueSwap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.OtherBranchRungReplacement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.ReplacedAppearanceData
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.SecondCliqueComplete
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.SmallerLink
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.WindowEdgeStructure
import Mathlib.Tactic.TypeStar

/-!
# The induction step for a link

This file proves the step of the link argument where the link has exactly `n + 1` vertices and the
small attachment theorem returns a rung replacement. It builds a new appearance with a smaller link,
so that the induction hypothesis applies.

## Main results

* `enlargement_or_balancedSkewPartition_of_exact_size_link`: the induction step for a link of a
  given size

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- The data needed for the next use of the induction hypothesis: a possibly new appearance with a
distinguished odd branch, the sets `X`, `X₀`, `X₁`, `S`, `T` for it, and a connected link `F` with
at most `n` vertices that is disjoint from `X₀ ∪ X₁ ∪ Y` and has neighbours in `S` and in `T`. -/
private structure SmallerLinkInstance {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (G : SimpleGraph V) (J : SimpleGraph U) (n : ℕ) (Y : Set V) where
  /-- The number of vertices of the host graph `H`. -/
  m : ℕ
  /-- The host graph whose line graph gives the new appearance of `J` in `G`. -/
  H : SimpleGraph (Fin m)
  /-- The vertex set of the new appearance `L(H)` in `G`. -/
  K : Set V
  /-- The graph isomorphism identifying `L(H)` with the subgraph of `G` induced by `K`. -/
  φ : H.lineGraph ≃g G.induce K
  happ : IsAppearance G J H K
  /-- The distinguished odd branch of `H` of length at least three. -/
  B : List (Fin m)
  /-- The first endpoint of the distinguished branch `B`. -/
  c₁ : Fin m
  /-- The second endpoint of the distinguished branch `B`. -/
  c₂ : Fin m
  hbranch : IsBranch H B
  hfrom : IsTrackFrom H B c₁ c₂
  hodd : Odd (trackLength B)
  hlen : 3 ≤ trackLength B
  hYdom : ∀ y ∈ Y, IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y
  hYmax : ∀ Y' : Set V, Y ⊆ Y' → AnticonnectedSet G Y' →
    (∀ y ∈ Y', IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y) → Y' = Y
  /-- The set of vertices in `G` that are complete to `Y`. -/
  X : Set V
  /-- The vertices of `X` outside `K`. -/
  X₀ : Set V
  /-- The vertices of `X` lying in the endpoint cliques `N(c₁)` or `N(c₂)` of `B`. -/
  X₁ : Set V
  /-- The vertex set in `G` of the rung corresponding to the distinguished branch `B`. -/
  Rset : Set V
  /-- The vertices of the distinguished rung `Rset` outside `X₁`. -/
  S : Set V
  /-- The vertices of `K \ Rset` outside `X₁`. -/
  T : Set V
  /-- The connected set of size at most `n`, disjoint from `X₀ ∪ X₁ ∪ Y`, with
  neighbours in both `S` and `T`. -/
  F : Set V
  hX : X = {x : V | VertexComplete G x Y}
  hRset : Rset = {x : V | ∃ (e : Sym2 (Fin m)) (he : e ∈ H.edgeSet),
    e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)}
  hX₀ : X₀ = X \ K
  hX₁ : X₁ = X ∩ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂)
  hS : S = Rset \ X₁
  hT : T = (K \ Rset) \ X₁
  hFcard : F.ncard ≤ n
  hFconn : ConnectedSet G F
  hFdisj : ∀ x ∈ F, x ∉ X₀ ∪ X₁ ∪ Y
  hSF : ∃ s ∈ S, ∃ f ∈ F, G.Adj s f
  hTF : ∃ t ∈ T, ∃ f ∈ F, G.Adj t f

/-- The input to a rung replacement step: an appearance with a distinguished odd branch, a maximal
anticonnected set `Y` of dominant vertices, a minimal link `F` with `n + 1` vertices, and a path in
`F` that can replace the rung of some branch. -/
private structure LinkReplacementContext {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (n : ℕ) (Y : Set V) where
  /-- The number of vertices of the host graph `H`. -/
  m : ℕ
  /-- The host graph whose line graph gives the appearance of `J` in `G`. -/
  H : SimpleGraph (Fin m)
  /-- The vertex set of the appearance `L(H)` in `G`. -/
  K : Set V
  /-- The graph isomorphism identifying `L(H)` with the subgraph of `G` induced by `K`. -/
  φ : H.lineGraph ≃g G.induce K
  happ : IsAppearance G J H K
  /-- The distinguished odd branch of `H` of length at least three. -/
  B : List (Fin m)
  /-- The first endpoint of the distinguished branch `B`. -/
  c₁ : Fin m
  /-- The second endpoint of the distinguished branch `B`. -/
  c₂ : Fin m
  hbranch : IsBranch H B
  hfrom : IsTrackFrom H B c₁ c₂
  hodd : Odd (trackLength B)
  hlen : 3 ≤ trackLength B
  hYne : Y.Nonempty
  hYanti : AnticonnectedSet G Y
  hYdom : ∀ y ∈ Y, IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y
  hYmax : ∀ Y' : Set V, Y ⊆ Y' → AnticonnectedSet G Y' →
    (∀ y ∈ Y', IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y) → Y' = Y
  /-- The set of vertices in `G` that are complete to `Y`. -/
  X : Set V
  /-- The vertices of `X` outside `K`. -/
  X₀ : Set V
  /-- The vertices of `X` lying in the endpoint cliques `N(c₁)` or `N(c₂)` of `B`. -/
  X₁ : Set V
  /-- The vertex set in `G` of the rung corresponding to the distinguished branch `B`. -/
  Rset : Set V
  /-- The vertices of the distinguished rung `Rset` outside `X₁`. -/
  S : Set V
  /-- The vertices of `K \ Rset` outside `X₁`. -/
  T : Set V
  hX : X = {x : V | VertexComplete G x Y}
  hRset : Rset = {x : V | ∃ (e : Sym2 (Fin m)) (he : e ∈ H.edgeSet),
    e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)}
  hX₀ : X₀ = X \ K
  hX₁ : X₁ = X ∩ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂)
  hS : S = Rset \ X₁
  hT : T = (K \ Rset) \ X₁
  /-- The minimal connected set of cardinality `n + 1`, disjoint from `K` and
  `X₀ ∪ X₁ ∪ Y`, with neighbours in both `S` and `T`. -/
  F : Set V
  hFcard : F.ncard = n + 1
  hFconn : ConnectedSet G F
  hFdisj : ∀ x ∈ F, x ∉ X₀ ∪ X₁ ∪ Y
  hFK : ∀ x ∈ F, x ∉ K
  hSF : ∃ s ∈ S, ∃ f ∈ F, G.Adj s f
  hTF : ∃ t ∈ T, ∃ f ∈ F, G.Adj t f
  hmin : ∀ F' : Set V, F' ⊆ F → F' ≠ F → ConnectedSet G F' →
    (∀ x ∈ F', x ∉ X₀ ∪ X₁ ∪ Y) → (∃ s ∈ S, ∃ f ∈ F', G.Adj s f) →
    (∃ t ∈ T, ∃ f ∈ F', G.Adj t f) → False
  /-- The attachment path in `F` between `p₁` and `p₂`. -/
  P : List V
  /-- The first endpoint of the path `P`. -/
  p₁ : V
  /-- The second endpoint of the path `P`. -/
  p₂ : V
  hP : IsPathFrom G P p₁ p₂
  hPF : ∀ x ∈ P, x ∈ F
  /-- The first branch-vertex endpoint of the branch `q` being replaced. -/
  b₁ : Fin m
  /-- The second branch-vertex endpoint of the branch `q` being replaced. -/
  b₂ : Fin m
  /-- The branch of `H` between `b₁` and `b₂` whose rung is replaced. -/
  q : List (Fin m)
  /-- The rung in `G` corresponding to the branch `q`. -/
  R : List V
  /-- The unique vertex of the rung `R` lying in the endpoint clique `N(b₁)`. -/
  r₁ : V
  /-- The unique vertex of the rung `R` lying in the endpoint clique `N(b₂)`. -/
  r₂ : V
  hb₁ : b₁ ∈ branchVertices H
  hb₂ : b₂ ∈ branchVertices H
  hq : IsBranch H q
  hqf : IsTrackFrom H q b₁ b₂
  hR : IsPathList G R
  hRs : {x : V | x ∈ R} =
    {x : V | ∃ (e : Sym2 (Fin m)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges q ∧ x = (↑(φ ⟨e, he⟩) : V)}
  hr₁ : vertexStar G H K φ b₁ ∩ {x : V | x ∈ R} = {r₁}
  hr₂ : vertexStar G H K φ b₂ ∩ {x : V | x ∈ R} = {r₂}
  hcases :
    ((∀ x ∈ vertexStar G H K φ b₁ \ {r₁}, G.Adj p₁ x) ∧
      (∃ x ∈ {y : V | y ∈ R} \ {r₁}, G.Adj p₂ x) ∧
      (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
        (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
        (x = p₂ ∧ y ∈ {z : V | z ∈ R} \ {r₁}))) ∨
    ((∀ x ∈ vertexStar G H K φ b₁ \ {r₁}, G.Adj p₁ x) ∧
      (∀ x ∈ vertexStar G H K φ b₂ \ {r₂}, G.Adj p₂ x) ∧
      (∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
        (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
        (x = p₂ ∧ y ∈ vertexStar G H K φ b₂ \ {r₂}) ∨
        (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)) ∧
      (Even (pathLength P) ↔ Even (pathLength R))) ∨
    (p₁ = p₂ ∧
      (∀ x ∈ (vertexStar G H K φ b₁ ∪ vertexStar G H K φ b₂) \ {r₁, r₂}, G.Adj p₁ x) ∧
      (∀ y ∈ K, G.Adj p₁ y →
        y ∈ vertexStar G H K φ b₁ ∪ vertexStar G H K φ b₂ ∪ {z : V | z ∈ R}) ∧
      Even (pathLength R)) ∨
    (r₁ = r₂ ∧ (∀ x ∈ vertexStar G H K φ b₁ \ {r₁}, G.Adj p₁ x) ∧
      (∀ x ∈ vertexStar G H K φ b₂ \ {r₂}, G.Adj p₂ x) ∧
      (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
        (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
        (x = p₂ ∧ y ∈ vertexStar G H K φ b₂ \ {r₂})) ∧
      Even (pathLength P))

namespace LinkReplacementContext

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
variable {G : SimpleGraph V} {hG : IsBerge G} {J : SimpleGraph U} {hJ : IsKConnected J 3}
variable {n : ℕ} {Y : Set V}

/-- The original appearance, in the same data format as the replacement. -/
private def oldAppearance (ctx : LinkReplacementContext G hG J hJ n Y) : BranchAppearance G J where
  m := ctx.m
  H := ctx.H
  K := ctx.K
  φ := ctx.φ
  isAppearance := ctx.happ
  B := ctx.B
  c₁ := ctx.c₁
  c₂ := ctx.c₂
  isBranch := ctx.hbranch
  isTrackFrom := ctx.hfrom
  odd_trackLength := ctx.hodd
  three_le_trackLength := ctx.hlen

private theorem not_mem_X (ctx : LinkReplacementContext G hG J hJ n Y)
    {x : V} (hx : x ∈ ctx.F) : x ∉ ctx.X := by
  intro hxX
  apply ctx.hFdisj x hx
  left; left
  rw [ctx.hX₀]
  exact ⟨hxX, ctx.hFK x hx⟩

/-- No vertex of `F` is a common neighbour of `Y`. -/
private theorem not_complete (ctx : LinkReplacementContext G hG J hJ n Y)
    {x : V} (hx : x ∈ ctx.F) : ¬ VertexComplete G x Y := by
  intro hcomplete
  exact ctx.not_mem_X hx (ctx.hX ▸ hcomplete)

/-- The old endpoint cliques lie in `K`. -/
private theorem clique_subset_K (ctx : LinkReplacementContext G hG J hJ n Y)
    (c : Fin ctx.m) : vertexStar G ctx.H ctx.K ctx.φ c ⊆ ctx.K := by
  rintro x ⟨e, he, _, rfl⟩
  exact (ctx.φ ⟨e, he⟩).property

/-- A dominant vertex of `F` would enlarge the maximal anticonnected set `Y`.
This rules out case 3 when the replaced branch is the distinguished branch. -/
private theorem not_dominant (ctx : LinkReplacementContext G hG J hJ n Y)
    {x : V} (hx : x ∈ ctx.F) :
    ¬ IsDominantFor G (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁)
      (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂) x := by
  intro hdom
  have hxc := ctx.not_complete hx
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ Y, ¬ G.Adj x y := by
    by_contra hnone
    exact hxc (fun y hy => by
      by_contra hxy
      exact hnone ⟨y, hy, hxy⟩)
  have hne : x ≠ y := by
    intro heq
    exact ctx.hFdisj x hx (Or.inr (heq ▸ hy))
  have hanti := anticonnected_union_singleton G Y
      ctx.hYanti hy hxy hne
  have heq := ctx.hYmax (Y ∪ {x}) Set.subset_union_left hanti (by
    rintro z (hz | rfl)
    · exact ctx.hYdom z hz
    · exact hdom)
  exact ctx.hFdisj x hx (Or.inr (heq ▸ (show x ∈ Y ∪ {x} from Or.inr rfl)))

private theorem rung_ends_ne_of_same_branch (ctx : LinkReplacementContext G hG J hJ n Y)
    (hb₁ : ctx.b₁ = ctx.c₁) (hb₂ : ctx.b₂ = ctx.c₂) : ctx.r₁ ≠ ctx.r₂ := by
  have hr₁ : ctx.r₁ ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.c₁ := by
    have hmem : ctx.r₁ ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.b₁ ∩ {x | x ∈ ctx.R} :=
      ctx.hr₁.symm ▸ Set.mem_singleton ctx.r₁
    simpa only [hb₁] using hmem.1
  have hr₂ : ctx.r₂ ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.c₂ := by
    have hmem : ctx.r₂ ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.b₂ ∩ {x | x ∈ ctx.R} :=
      ctx.hr₂.symm ▸ Set.mem_singleton ctx.r₂
    simpa only [hb₂] using hmem.1
  intro heq
  exact Set.disjoint_left.mp (ctx.oldAppearance.cliques_disjoint hJ) hr₁ (heq ▸ hr₂)

private theorem not_case_three_of_same_branch (ctx : LinkReplacementContext G hG J hJ n Y)
    (hb₁ : ctx.b₁ = ctx.c₁) (hb₂ : ctx.b₂ = ctx.c₂)
    (hadj : ∀ x ∈ (vertexStar G ctx.H ctx.K ctx.φ ctx.b₁ ∪
      vertexStar G ctx.H ctx.K ctx.φ ctx.b₂) \ {ctx.r₁, ctx.r₂}, G.Adj ctx.p₁ x) : False := by
  have hr₁ : ctx.r₁ ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.c₁ := by
    have hmem := ctx.hr₁.symm ▸ Set.mem_singleton ctx.r₁
    exact hb₁ ▸ hmem.1
  have hr₂ : ctx.r₂ ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.c₂ := by
    have hmem := ctx.hr₂.symm ▸ Set.mem_singleton ctx.r₂
    exact hb₂ ▸ hmem.1
  have hdisj := Set.disjoint_left.mp (ctx.oldAppearance.cliques_disjoint hJ)
  have hdom : IsDominantFor G (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁)
      (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂) ctx.p₁ := by
    apply dominant_of_complete_remainders G
      (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁) (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂)
      {ctx.p₁} ctx.r₁ ctx.r₂ ?_ ?_ ctx.p₁ rfl
    · intro x hx y hy
      have hy' : y = ctx.p₁ := hy
      rw [hy']
      apply SimpleGraph.Adj.symm
      apply hadj x
      refine ⟨Or.inl (hb₁.symm ▸ hx.1), ?_⟩
      rintro (hxr | hxr)
      · exact hx.2 hxr
      · exact hdisj hx.1 (hxr ▸ hr₂)
    · intro x hx y hy
      have hy' : y = ctx.p₁ := hy
      rw [hy']
      apply SimpleGraph.Adj.symm
      apply hadj x
      refine ⟨Or.inr (hb₂.symm ▸ hx.1), ?_⟩
      rintro (hxr | hxr)
      · exact hdisj (hxr ▸ hr₁) hx.1
      · exact hx.2 hxr
  exact ctx.not_dominant
    (ctx.hPF ctx.p₁ (isPathFrom_ends_mem ctx.hP).1)
        hdom

/-- When the replaced branch shares the endpoints of `B`, it has the same edge set and rung. -/
private theorem trackEdges_and_rset_of_same_branch (ctx : LinkReplacementContext G hG J hJ n Y)
    (hb₁ : ctx.b₁ = ctx.c₁) (hb₂ : ctx.b₂ = ctx.c₂) :
    trackEdges ctx.q = trackEdges ctx.B ∧ ctx.Rset = {x : V | x ∈ ctx.R} := by
  classical
  have hr₁mem : ctx.r₁ ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.b₁ ∩ {x : V | x ∈ ctx.R} := by
    rw [ctx.hr₁]; rfl
  have hqlen2 : 2 ≤ ctx.q.length := by
    have hmem : ctx.r₁ ∈ {x : V | ∃ (e : Sym2 (Fin ctx.m)) (he : e ∈ ctx.H.edgeSet),
        e ∈ trackEdges ctx.q ∧ x = (↑(ctx.φ ⟨e, he⟩) : V)} := ctx.hRs ▸ hr₁mem.2
    obtain ⟨e, -, ⟨i, hi, -⟩, -⟩ := hmem
    omega
  obtain ⟨ιJ, TJ, hιJ, htrackJ, hlenJ, hrevJ, hdisjintJ, hnewJ, hcoverJ, hedgesJ⟩ :=
    ctx.happ.isBipartiteSubdivision.1
  have hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard :=
    three_le_degree_of_three_connected J hJ
  have hBlen2 : 2 ≤ ctx.B.length := by
    have := ctx.hlen; simp only [trackLength] at this; omega
  have hqB : trackEdges ctx.q = trackEdges ctx.B :=
    trackEdges_eq_of_same_ends
      hιJ htrackJ hlenJ hrevJ hdisjintJ hnewJ hcoverJ hedgesJ hdeg
      ctx.hq hqlen2 ctx.hqf ctx.hbranch hBlen2 ctx.hfrom ctx.hb₁ ctx.hb₂
      (Or.inl ⟨hb₁.symm, hb₂.symm⟩)
  exact ⟨hqB, by rw [ctx.hRset, ctx.hRs, hqB]⟩

/-- Two vertices of `F` complete to the two endpoint clique remainders must be distinct. -/
private theorem ends_ne_of_adj_remainders (ctx : LinkReplacementContext G hG J hJ n Y)
    {p₁ p₂ r₁ r₂ : V} (hp₁F : p₁ ∈ ctx.F)
    (h₁ : ∀ x ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.c₁ \ {r₁}, G.Adj p₁ x)
    (h₂ : ∀ x ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.c₂ \ {r₂}, G.Adj p₂ x) : p₁ ≠ p₂ := by
  intro heq
  refine ctx.not_dominant hp₁F ⟨?_, ?_⟩
  · rintro x ⟨hx, hxn⟩ y ⟨hy, hyn⟩
    have hxr : x = r₁ := by
      by_contra hxr
      exact hxn (h₁ x ⟨hx, hxr⟩)
    have hyr : y = r₁ := by
      by_contra hyr
      exact hyn (h₁ y ⟨hy, hyr⟩)
    rw [hxr, hyr]
  · rintro x ⟨hx, hxn⟩ y ⟨hy, hyn⟩
    have hxr : x = r₂ := by
      by_contra hxr
      exact hxn (heq ▸ h₂ x ⟨hx, hxr⟩)
    have hyr : y = r₂ := by
      by_contra hyr
      exact hyn (heq ▸ h₂ y ⟨hy, hyr⟩)
    rw [hxr, hyr]

/-- At least one of two distinct vertices in the minimal link `F` has no neighbour in `T`. -/
private theorem no_adj_T_of_ends_ne (ctx : LinkReplacementContext G hG J hJ n Y)
    {p₁ p₂ : V} (hp₁F : p₁ ∈ ctx.F) (hp₂F : p₂ ∈ ctx.F)
    (hp₁p₂ : p₁ ≠ p₂) :
    (∀ x ∈ ctx.T, ¬ G.Adj p₁ x) ∨ (∀ x ∈ ctx.T, ¬ G.Adj p₂ x) := by
  have hsub := t_attachment_vertices_subsingleton_of_minimal_bridge
    (G := G) ctx.S ctx.T ctx.F (ctx.X₀ ∪ ctx.X₁ ∪ Y) ctx.hFconn ctx.hFdisj ctx.hSF ctx.hmin
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨t₁, ht₁, ha₁⟩, ⟨t₂, ht₂, ha₂⟩⟩ := hcon
  exact hp₁p₂ (hsub ⟨hp₁F, t₁, ht₁, ha₁.symm⟩ ⟨hp₂F, t₂, ht₂, ha₂.symm⟩)

end LinkReplacementContext

/-- The geometric result of replacing a rung: a new appearance with its distinguished odd branch,
its end cliques, where the new rung lies relative to the old one, and the prisms related by rung
replacement or the explicit clique swaps. It does not include dominance or the smaller link. -/
private structure ReplacementGeometry {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {G : SimpleGraph V} {hG : IsBerge G} {J : SimpleGraph U} {hJ : IsKConnected J 3}
    {n : ℕ} {Y : Set V} (ctx : LinkReplacementContext G hG J hJ n Y) where
  /-- The new appearance of `J` in `G` together with its distinguished odd branch. -/
  appearance : BranchAppearance G J
  hcliques : (appearance.leftClique ∪ appearance.rightClique) ∩ ctx.K ⊆
    vertexStar G ctx.H ctx.K ctx.φ ctx.c₁ ∪ vertexStar G ctx.H ctx.K ctx.φ ctx.c₂
  hlocation :
    (appearance.rung = ctx.Rset ∧ ctx.Rset ⊆ appearance.K ∧
      (ctx.F ∩ (appearance.K \ ctx.Rset)).Nonempty) ∨
    (ctx.K \ ctx.Rset ⊆ appearance.K ∧ appearance.rung ∩ ctx.K ⊆ ctx.Rset ∧
      (ctx.F ∩ appearance.rung).Nonempty)
  hcases : OneCliqueReplacement G
      (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁) (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂)
      appearance.leftClique appearance.rightClique ∨
    ∃ (r₁ r₂ p₁ p₂ : V) (P : List V), IsSameBranchReplacement G
      (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁) (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂)
      ctx.K ctx.Rset ctx.T ctx.F appearance r₁ r₂ p₁ p₂ P

private theorem gap_same_branch_case_one {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (n : ℕ) (Y : Set V) (ctx : LinkReplacementContext G hG J hJ n Y)
    (hb₁ : ctx.b₁ = ctx.c₁) (hb₂ : ctx.b₂ = ctx.c₂)
    (hcase : (∀ x ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.b₁ \ {ctx.r₁}, G.Adj ctx.p₁ x) ∧
      (∃ x ∈ {y : V | y ∈ ctx.R} \ {ctx.r₁}, G.Adj ctx.p₂ x) ∧
      (∀ x ∈ ctx.P, ∀ y ∈ ctx.K, y ≠ ctx.r₁ → G.Adj x y →
        (x = ctx.p₁ ∧ y ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.b₁ \ {ctx.r₁}) ∨
        (x = ctx.p₂ ∧ y ∈ {z : V | z ∈ ctx.R} \ {ctx.r₁}))) :
    Nonempty (ReplacementGeometry ctx) := by
  classical
  obtain ⟨hcase₁, hcase₂, hcaseNo⟩ := hcase
  obtain ⟨hqB, hRsetEq⟩ := ctx.trackEdges_and_rset_of_same_branch hb₁ hb₂
  have hRsB : {x : V | x ∈ ctx.R} = {x : V | ∃ (e : Sym2 (Fin ctx.m)) (he : e ∈ ctx.H.edgeSet),
      e ∈ trackEdges ctx.B ∧ x = (↑(ctx.φ ⟨e, he⟩) : V)} := by
    rw [ctx.hRs, hqB]
  have hPK : ∀ x ∈ ctx.P, x ∉ ctx.K := fun x hx => ctx.hFK x (ctx.hPF x hx)
  obtain ⟨a, hleft, hright, hswap, hKsub, hrungK, hp₁rung⟩ :=
    distinguished_rung_replacement_outcome
      G hG J hJ ctx.m ctx.H ctx.K ctx.φ ctx.happ ctx.B ctx.c₁ ctx.c₂ ctx.hbranch ctx.hfrom
      ctx.hodd ctx.hlen ctx.R hRsB ctx.r₁ ctx.r₂ (by rw [← hb₁]; exact ctx.hr₁)
      (by rw [← hb₂]; exact ctx.hr₂) ctx.P ctx.p₁ ctx.p₂ ctx.hP hPK
      ⟨by rw [← hb₁]; exact hcase₁, hcase₂, by rw [← hb₁]; exact hcaseNo⟩
  have hp₁F : ctx.p₁ ∈ ctx.F :=
    ctx.hPF ctx.p₁ (isPathFrom_ends_mem ctx.hP).1
  have hp₁K : ctx.p₁ ∉ ctx.K := ctx.hFK ctx.p₁ hp₁F
  refine ⟨{
    appearance := a
    hcliques := ?_
    hlocation := Or.inr ⟨by rw [hRsetEq]; exact hKsub, by rw [hRsetEq]; exact hrungK,
      ⟨ctx.p₁, hp₁F, hp₁rung⟩⟩
    hcases := Or.inl (Or.inr (Or.inl ⟨hright, hswap⟩)) }⟩
  rintro x ⟨hx, hxK⟩
  rcases hx with hx | hx
  · rw [hleft] at hx
    rcases hx with hx | hx
    · exact Or.inl hx.1
    · exact absurd hxK ((show x = ctx.p₁ from hx) ▸ hp₁K)
  · exact Or.inr (hright ▸ hx)

/-- The output is the same-branch witness `IsSameBranchReplacement`: the new appearance replaces
both endpoint cliques by exchanging the two old rung ends for the two ends of `P`, and its
distinguished rung is `P` itself.  `P` is even by the case hypothesis (`Rc₁c₂` is even because
`Bc₁c₂` is odd), so the new distinguished branch is again odd, and it has length at least three
because `p₁ ≠ p₂`.  The proof constructs `H'` and its clique dictionary, and gives the
minimality argument for the attachment-free end. -/
private theorem gap_same_branch_case_two {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (n : ℕ) (Y : Set V) (ctx : LinkReplacementContext G hG J hJ n Y)
    (hb₁ : ctx.b₁ = ctx.c₁) (hb₂ : ctx.b₂ = ctx.c₂)
    (hcase : (∀ x ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.b₁ \ {ctx.r₁}, G.Adj ctx.p₁ x) ∧
      (∀ x ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.b₂ \ {ctx.r₂}, G.Adj ctx.p₂ x) ∧
      (∀ x ∈ ctx.P, ∀ y ∈ ctx.K, G.Adj x y →
        (x = ctx.p₁ ∧ y ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.b₁ \ {ctx.r₁}) ∨
        (x = ctx.p₂ ∧ y ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.b₂ \ {ctx.r₂}) ∨
        (x = ctx.p₁ ∧ y = ctx.r₁) ∨ (x = ctx.p₂ ∧ y = ctx.r₂)) ∧
      (Even (pathLength ctx.P) ↔ Even (pathLength ctx.R))) :
    ∃ a : BranchAppearance G J, ctx.K \ ctx.Rset ⊆ a.K ∧
      IsSameBranchReplacement G
        (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁) (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂)
        ctx.K ctx.Rset ctx.T ctx.F a ctx.r₁ ctx.r₂ ctx.p₁ ctx.p₂ ctx.P := by
  classical
  obtain ⟨hcase₁, hcase₂, hcaseNo, hcasePar⟩ := hcase
  -- The two endpoint cliques are named by `b₁, b₂` in the case hypothesis and by `c₁, c₂` in
  -- the conclusion; in this branch of the argument they are the same two vertices.
  have hN₁ : vertexStar G ctx.H ctx.K ctx.φ ctx.c₁ = vertexStar G ctx.H ctx.K ctx.φ ctx.b₁ := by
    rw [hb₁]
  have hN₂ : vertexStar G ctx.H ctx.K ctx.φ ctx.c₂ = vertexStar G ctx.H ctx.K ctx.φ ctx.b₂ := by
    rw [hb₂]
  have hr₁R : ctx.r₁ ∈ ctx.R := (ctx.hr₁.symm ▸ Set.mem_singleton ctx.r₁).2
  have hr₂R : ctx.r₂ ∈ ctx.R := (ctx.hr₂.symm ▸ Set.mem_singleton ctx.r₂).2
  obtain ⟨-, hRsetEq⟩ := ctx.trackEdges_and_rset_of_same_branch hb₁ hb₂
  have hReven : Even (pathLength ctx.R) :=
    even_pathLength_of_odd_trackLength
      ctx.φ ctx.B ctx.hbranch.1 ctx.hodd ctx.R ctx.hR (hRsetEq.symm.trans ctx.hRset)
  have hPeven : Even (pathLength ctx.P) := hcasePar.mpr hReven
  have hp₁F : ctx.p₁ ∈ ctx.F := ctx.hPF ctx.p₁ (isPathFrom_ends_mem ctx.hP).1
  have hp₂F : ctx.p₂ ∈ ctx.F := ctx.hPF ctx.p₂ (isPathFrom_ends_mem ctx.hP).2
  have hp₁p₂ : ctx.p₁ ≠ ctx.p₂ :=
    ctx.ends_ne_of_adj_remainders hp₁F (fun x hx => hcase₁ x ⟨hN₁ ▸ hx.1, hx.2⟩)
      (fun x hx => hcase₂ x ⟨hN₂ ▸ hx.1, hx.2⟩)
  -- `P` is even and has distinct ends, so it has at least two edges.
  have hPlen : 2 ≤ pathLength ctx.P := by
    have h2 := two_le_length_of_isPathFrom_of_ne ctx.hP hp₁p₂
    have hpos : 1 ≤ pathLength ctx.P := by simp only [pathLength]; omega
    rcases hPeven with ⟨k, hk⟩
    omega
  have hdisj : ∀ x ∈ ctx.P, x ∈ ctx.K → x ∈ ctx.R := fun x hx hxK =>
    absurd hxK (ctx.hFK x (ctx.hPF x hx))
  have hboundary : ∀ x ∈ ctx.P, ∀ y ∈ ctx.K, y ∉ ctx.R →
      (G.Adj x y ↔
        (x = ctx.p₁ ∧ y ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.b₁ \ {ctx.r₁}) ∨
        (x = ctx.p₂ ∧ y ∈ vertexStar G ctx.H ctx.K ctx.φ ctx.b₂ \ {ctx.r₂})) := by
    intro x hx y hy hyR
    constructor
    · intro hadj
      rcases hcaseNo x hx y hy hadj with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h.2 ▸ hr₁R) hyR
      · exact absurd (h.2 ▸ hr₂R) hyR
    · rintro (⟨rfl, hy'⟩ | ⟨rfl, hy'⟩)
      · exact hcase₁ y hy'
      · exact hcase₂ y hy'
  obtain ⟨m', H', K', φ', ι, q', res⟩ := exists_isRungReplacement
    G J hJ ctx.H ctx.K ctx.φ ctx.happ ctx.q ctx.b₁ ctx.b₂ ctx.hb₁ ctx.hb₂ ctx.hq ctx.hqf
    ctx.R ctx.hR ctx.hRs ctx.r₁ ctx.r₂ ctx.hr₁ ctx.hr₂
    ctx.P ctx.p₁ ctx.p₂ ctx.hP hdisj hboundary hcasePar
  have hno_T := ctx.no_adj_T_of_ends_ne hp₁F hp₂F hp₁p₂
  refine ⟨⟨m', H', K', φ', res.isAppearance, q', ι ctx.b₁, ι ctx.b₂,
      res.isBranch, res.isTrackFrom, ?_, ?_⟩, ?_, ?_⟩
  · rw [res.trackLength_eq]; exact hPeven.add_one
  · rw [res.trackLength_eq]; omega
  · rintro x ⟨hxK, hxR⟩
    rw [hRsetEq] at hxR
    -- unfold the goal: the steps below need this form
    change x ∈ K'
    rw [res.K'_eq]
    exact Or.inl ⟨hxK, hxR⟩
  · exact {
      isPathFrom := ctx.hP
      mem_F := ctx.hPF
      N₁_inter_Rset := by rw [hN₁, hRsetEq]; exact ctx.hr₁
      N₂_inter_Rset := by rw [hN₂, hRsetEq]; exact ctx.hr₂
      p₁_adj := fun x hx => hcase₁ x ⟨hN₁ ▸ hx.1, hx.2⟩
      p₂_adj := fun x hx => hcase₂ x ⟨hN₂ ▸ hx.1, hx.2⟩
      adj_K_cases := by
        intro x hx y hy hadj
        rcases hcaseNo x hx y hy hadj with h | h | h | h
        · exact Or.inl ⟨h.1, hN₁ ▸ h.2⟩
        · exact Or.inr (Or.inl ⟨h.1, hN₂ ▸ h.2⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      not_adj_T := hno_T
      leftClique_eq := by
        -- unfold the goal: the steps below need this form
        change vertexStar G H' K' φ' (ι ctx.b₁) = _
        rw [res.vertexStar_left, hN₁]
      rightClique_eq := by
        -- unfold the goal: the steps below need this form
        change vertexStar G H' K' φ' (ι ctx.b₂) = _
        rw [res.vertexStar_right, hN₂]
      rung_eq := res.rungSet_eq }

/-- The geometry of the same-branch case 2 follows from the replaced appearance: the two new
cliques meet `K` inside the two old ones because the ends of `R'` lie in `F`, the old
complement of the rung survives, and `F` meets the new rung because the new rung *is* `R'`. -/
private theorem replacement_geometry_of_same_branch_case_two {V U : Type*} [Fintype V]
    [DecidableEq V]
    [Fintype U] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U)
    (hJ : IsKConnected J 3) (n : ℕ) (Y : Set V) (ctx : LinkReplacementContext G hG J hJ n Y)
    (a : BranchAppearance G J) (hK : ctx.K \ ctx.Rset ⊆ a.K)
    {r₁ r₂ p₁ p₂ : V} {P : List V}
    (d : IsSameBranchReplacement G
      (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁) (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂)
      ctx.K ctx.Rset ctx.T ctx.F a r₁ r₂ p₁ p₂ P) :
    Nonempty (ReplacementGeometry ctx) := by
  have hp₁F : p₁ ∈ ctx.F :=
    d.mem_F p₁ (isPathFrom_ends_mem d.isPathFrom).1
  have hp₂F : p₂ ∈ ctx.F :=
    d.mem_F p₂ (isPathFrom_ends_mem d.isPathFrom).2
  have hrungF : ∀ x ∈ a.rung, x ∈ ctx.F := by
    intro x hx
    rw [d.rung_eq] at hx
    exact d.mem_F x hx
  refine ⟨{
    appearance := a
    hcliques := ?_
    hlocation := ?_
    hcases := Or.inr ⟨r₁, r₂, p₁, p₂, P, d⟩ }⟩
  · rintro x ⟨hx, hxK⟩
    rcases hx with hx | hx
    · rw [d.leftClique_eq] at hx
      rcases hx with hx | hx
      · exact Or.inl hx.1
      · exact absurd hxK (ctx.hFK x (hx ▸ hp₁F))
    · rw [d.rightClique_eq] at hx
      rcases hx with hx | hx
      · exact Or.inr hx.1
      · exact absurd hxK (ctx.hFK x (hx ▸ hp₂F))
  · refine Or.inr ⟨hK, ?_, ?_⟩
    · rintro x ⟨hx, hxK⟩
      exact absurd hxK (ctx.hFK x (hrungF x hx))
    · refine ⟨p₁, hp₁F, ?_⟩
      rw [d.rung_eq]
      exact (isPathFrom_ends_mem d.isPathFrom).1

/-- Here the distinguished branch and both of its endpoint cliques survive the replacement, so the
`OneCliqueReplacement` alternative is the trivial one, and the new appearance keeps the old
distinguished rung while `F` meets the new rung `R'`.  The construction of `H'`, that is, the
subdivision replacement and its clique dictionary, is
`other_branch_rung_replacement_outcome`. -/
private theorem gap_other_branch_geometry {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (n : ℕ) (Y : Set V) (ctx : LinkReplacementContext G hG J hJ n Y)
    (hdiff : s(ctx.b₁, ctx.b₂) ≠ s(ctx.c₁, ctx.c₂)) :
    ∃ a : BranchAppearance G J,
      (a.leftClique ∪ a.rightClique) ∩ ctx.K ⊆
        vertexStar G ctx.H ctx.K ctx.φ ctx.c₁ ∪ vertexStar G ctx.H ctx.K ctx.φ ctx.c₂ ∧
      OneCliqueReplacement G (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁)
        (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂) a.leftClique a.rightClique ∧
      a.rung = ctx.Rset ∧ ctx.Rset ⊆ a.K ∧
      (ctx.F ∩ (a.K \ ctx.Rset)).Nonempty := by
  classical
  have hPK : ∀ x ∈ ctx.P, x ∉ ctx.K := fun x hx => ctx.hFK x (ctx.hPF x hx)
  obtain ⟨a, hcl, hone, hrung, hsub, hp₁mem⟩ :=
    other_branch_rung_replacement_outcome
      G hG J hJ ctx.m ctx.H ctx.K ctx.φ ctx.happ ctx.B ctx.c₁ ctx.c₂ ctx.hbranch ctx.hfrom
      ctx.hodd ctx.hlen ctx.q ctx.b₁ ctx.b₂ ctx.hb₁ ctx.hb₂ ctx.hq ctx.hqf hdiff
      ctx.R ctx.hR ctx.hRs ctx.r₁ ctx.r₂ ctx.hr₁ ctx.hr₂ ctx.P ctx.p₁ ctx.p₂ ctx.hP hPK
      ctx.hcases
  have hp₁F : ctx.p₁ ∈ ctx.F :=
    ctx.hPF ctx.p₁ (isPathFrom_ends_mem ctx.hP).1
  have hp₁K : ctx.p₁ ∉ ctx.K := ctx.hFK ctx.p₁ hp₁F
  have hRsetK : ctx.Rset ⊆ ctx.K := by
    rw [ctx.hRset]; rintro x ⟨e, he, -, rfl⟩; exact (ctx.φ ⟨e, he⟩).property
  refine ⟨a, hcl, hone, ?_, ?_, ⟨ctx.p₁, hp₁F, hp₁mem, fun hc => hp₁K (hRsetK hc)⟩⟩
  · rw [ctx.hRset]; exact hrung
  · rw [ctx.hRset]; exact hsub

/-- When the replaced branch is not the distinguished one, both endpoint cliques and the
distinguished rung are unchanged, so the replacement is the trivial one-clique replacement and
`F` meets the complement of the rung in the new appearance. -/
private theorem replacement_geometry_of_other_branch {V U : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U)
    (hJ : IsKConnected J 3) (n : ℕ) (Y : Set V) (ctx : LinkReplacementContext G hG J hJ n Y)
    (a : BranchAppearance G J)
    (hleft : a.leftClique = vertexStar G ctx.H ctx.K ctx.φ ctx.c₁)
    (hright : a.rightClique = vertexStar G ctx.H ctx.K ctx.φ ctx.c₂)
    (hrung : a.rung = ctx.Rset) (hsub : ctx.Rset ⊆ a.K)
    (hmeet : (ctx.F ∩ (a.K \ ctx.Rset)).Nonempty) :
    Nonempty (ReplacementGeometry ctx) := by
  refine ⟨{
    appearance := a
    hcliques := ?_
    hlocation := Or.inl ⟨hrung, hsub, hmeet⟩
    hcases := Or.inl (Or.inl ⟨hleft, hright⟩) }⟩
  rintro x ⟨hx, -⟩
  rcases hx with hx | hx
  · exact Or.inl (hleft ▸ hx)
  · exact Or.inr (hright ▸ hx)

/-- The general consumer of the other-branch outcome: the distinguished rung survives, and the
two endpoint cliques are related to the old ones by a one-clique replacement. -/
private theorem replacement_geometry_of_other_branch_general {V U : Type*} [Fintype V]
    [DecidableEq V]
    [Fintype U] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U)
    (hJ : IsKConnected J 3) (n : ℕ) (Y : Set V) (ctx : LinkReplacementContext G hG J hJ n Y)
    (a : BranchAppearance G J)
    (hcliques : (a.leftClique ∪ a.rightClique) ∩ ctx.K ⊆
      vertexStar G ctx.H ctx.K ctx.φ ctx.c₁ ∪ vertexStar G ctx.H ctx.K ctx.φ ctx.c₂)
    (hone : OneCliqueReplacement G (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁)
      (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂) a.leftClique a.rightClique)
    (hrung : a.rung = ctx.Rset) (hsub : ctx.Rset ⊆ a.K)
    (hmeet : (ctx.F ∩ (a.K \ ctx.Rset)).Nonempty) :
    Nonempty (ReplacementGeometry ctx) :=
  ⟨{ appearance := a
     hcliques := hcliques
     hlocation := Or.inl ⟨hrung, hsub, hmeet⟩
     hcases := Or.inl hone }⟩

private def revContext {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {G : SimpleGraph V} {hG : IsBerge G} {J : SimpleGraph U} {hJ : IsKConnected J 3}
    {n : ℕ} {Y : Set V} (ctx : LinkReplacementContext G hG J hJ n Y) :
    LinkReplacementContext G hG J hJ n Y where
  m := ctx.m
  H := ctx.H
  K := ctx.K
  φ := ctx.φ
  happ := ctx.happ
  B := ctx.B.reverse
  c₁ := ctx.c₂
  c₂ := ctx.c₁
  hbranch := isBranch_list_reverse ctx.hbranch
  hfrom := isTrackFrom_reverse ctx.hfrom
  hodd := by
    rw [show trackLength ctx.B.reverse = trackLength ctx.B by simp [trackLength]]
    exact ctx.hodd
  hlen := by
    rw [show trackLength ctx.B.reverse = trackLength ctx.B by simp [trackLength]]
    exact ctx.hlen
  hYne := ctx.hYne
  hYanti := ctx.hYanti
  hYdom := fun y hy => ⟨(ctx.hYdom y hy).2, (ctx.hYdom y hy).1⟩
  hYmax := fun Y' h1 h2 h3 =>
    ctx.hYmax Y' h1 h2 (fun y hy => ⟨(h3 y hy).2, (h3 y hy).1⟩)
  X := ctx.X
  X₀ := ctx.X₀
  X₁ := ctx.X₁
  Rset := ctx.Rset
  S := ctx.S
  T := ctx.T
  hX := ctx.hX
  hRset := by
    rw [ctx.hRset, trackEdges_reverse]
  hX₀ := ctx.hX₀
  hX₁ := by rw [ctx.hX₁, Set.union_comm]
  hS := ctx.hS
  hT := ctx.hT
  F := ctx.F
  hFcard := ctx.hFcard
  hFconn := ctx.hFconn
  hFdisj := ctx.hFdisj
  hFK := ctx.hFK
  hSF := ctx.hSF
  hTF := ctx.hTF
  hmin := ctx.hmin
  P := ctx.P
  p₁ := ctx.p₁
  p₂ := ctx.p₂
  hP := ctx.hP
  hPF := ctx.hPF
  b₁ := ctx.b₁
  b₂ := ctx.b₂
  q := ctx.q
  R := ctx.R
  r₁ := ctx.r₁
  r₂ := ctx.r₂
  hb₁ := ctx.hb₁
  hb₂ := ctx.hb₂
  hq := ctx.hq
  hqf := ctx.hqf
  hR := ctx.hR
  hRs := ctx.hRs
  hr₁ := ctx.hr₁
  hr₂ := ctx.hr₂
  hcases := ctx.hcases

/-- Transporting the geometric output back across that exchange. -/
private theorem replacementGeometry_of_rev {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {G : SimpleGraph V} {hG : IsBerge G} {J : SimpleGraph U} {hJ : IsKConnected J 3}
    {n : ℕ} {Y : Set V} (ctx : LinkReplacementContext G hG J hJ n Y)
    (rep : ReplacementGeometry (revContext ctx)) : Nonempty (ReplacementGeometry ctx) := by
  classical
  set a := rep.appearance with ha
  have hcl := rep.hcliques
  have hloc := rep.hlocation
  have hcs := rep.hcases
  refine ⟨{
    appearance := BranchAppearance.rev a
    hcliques := ?_
    hlocation := ?_
    hcases := ?_ }⟩
  · rw [rev_leftClique,
      rev_rightClique, Set.union_comm]
    intro x hx
    exact (Set.union_comm _ _) ▸ hcl hx
  · rw [rev_rung]
    exact hloc
  · rcases hcs with h | h
    · exact Or.inl
        (oneCliqueReplacement_swap h)
    · obtain ⟨r₁, r₂, p₁, p₂, P, d⟩ := h
      exact Or.inr ⟨r₂, r₁, p₂, p₁, P.reverse, d.rev⟩

private theorem geometry_of_same_branch {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (n : ℕ) (Y : Set V) (ctx : LinkReplacementContext G hG J hJ n Y)
    (hb₁ : ctx.b₁ = ctx.c₁) (hb₂ : ctx.b₂ = ctx.c₂) :
    Nonempty (ReplacementGeometry ctx) := by
  rcases ctx.hcases with hcase | hcase | hcase | hcase
  · exact gap_same_branch_case_one G hG J hJ n Y ctx hb₁ hb₂ hcase
  · obtain ⟨a, hK, d⟩ := gap_same_branch_case_two G hG J hJ n Y ctx hb₁ hb₂ hcase
    exact replacement_geometry_of_same_branch_case_two G hG J hJ n Y ctx a hK d
  · exact (ctx.not_case_three_of_same_branch hb₁ hb₂ hcase.2.1).elim
  · exact ((ctx.rung_ends_ne_of_same_branch hb₁ hb₂) hcase.1).elim

private theorem gap_replacement_geometry {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (n : ℕ) (Y : Set V) (ctx : LinkReplacementContext G hG J hJ n Y) :
    Nonempty (ReplacementGeometry ctx) := by
  by_cases hsame : ctx.b₁ = ctx.c₁ ∧ ctx.b₂ = ctx.c₂
  · exact geometry_of_same_branch G hG J hJ n Y ctx hsame.1 hsame.2
  · by_cases hswap : ctx.b₁ = ctx.c₂ ∧ ctx.b₂ = ctx.c₁
    · -- The replaced branch is the distinguished branch with the two ends named the other way
      -- round; reverse the distinguished branch and its names, and transport the result back.
      obtain ⟨rep⟩ :=
        geometry_of_same_branch G hG J hJ n Y (revContext ctx) hswap.1 hswap.2
      exact replacementGeometry_of_rev ctx rep
    · have hdiff : s(ctx.b₁, ctx.b₂) ≠ s(ctx.c₁, ctx.c₂) := by
        intro hc
        rcases Sym2.eq_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hsame ⟨h1, h2⟩
        · exact hswap ⟨h1, h2⟩
      obtain ⟨a, hcl, hone, hrung, hsub, hmeet⟩ :=
        gap_other_branch_geometry G hG J hJ n Y ctx hdiff
      exact replacement_geometry_of_other_branch_general G hG J hJ n Y ctx a hcl hone
        hrung hsub hmeet

private theorem gap_second_clique_complete {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (n : ℕ) (Y : Set V) (ctx : LinkReplacementContext G hG J hJ n Y)
    (a : BranchAppearance G J)
    {r₁ r₂ p₁ p₂ : V} {P : List V}
    (d : IsSameBranchReplacement G
      (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁) (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂)
      ctx.K ctx.Rset ctx.T ctx.F a r₁ r₂ p₁ p₂ P)
    (hcomplete : (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁ \ {r₁} ⊆ ctx.X) ∨
      (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂ \ {r₂} ⊆ ctx.X)) :
    (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁ \ {r₁} ⊆ ctx.X) ∧
      (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂ \ {r₂} ⊆ ctx.X) := by
  classical
  have hFXnot : ∀ x ∈ ctx.F, x ∉ ctx.X := fun x hx => ctx.not_mem_X hx
  have hp₁₂ : p₁ ≠ p₂ :=
    ctx.ends_ne_of_adj_remainders (d.mem_F p₁ (isPathFrom_ends_mem d.isPathFrom).1) d.p₁_adj
      d.p₂_adj
  rcases hcomplete with hleft | hright
  · exact ⟨hleft,
      secondClique_diff_subset_of_firstClique_diff_subset
        G hG J hJ ctx.H ctx.K ctx.φ ctx.happ ctx.B ctx.c₁ ctx.c₂ ctx.hbranch ctx.hfrom
        ctx.hodd ctx.hlen Y ctx.hYanti ctx.hYdom ctx.X ctx.Rset ctx.F ctx.hX
        ctx.hRset hFXnot ctx.hFK r₁ r₂ p₁ p₂ P d.isPathFrom d.mem_F hp₁₂ d.N₁_inter_Rset
        d.N₂_inter_Rset d.p₁_adj d.p₂_adj d.adj_K_cases hleft⟩
  · -- the case where the branch runs between `b₁ = c₁` and `b₂ = c₂`
    have hbr : IsBranch ctx.H ctx.B.reverse :=
      isBranch_list_reverse ctx.hbranch
    have hfr : IsTrackFrom ctx.H ctx.B.reverse ctx.c₂ ctx.c₁ :=
      isTrackFrom_reverse ctx.hfrom
    have htl : trackLength ctx.B.reverse = trackLength ctx.B := by simp [trackLength]
    have hRsetR : ctx.Rset = {x : V | ∃ (e : Sym2 (Fin ctx.m)) (he : e ∈ ctx.H.edgeSet),
        e ∈ trackEdges ctx.B.reverse ∧ x = (↑(ctx.φ ⟨e, he⟩) : V)} := by
      rw [ctx.hRset, trackEdges_reverse]
    refine ⟨secondClique_diff_subset_of_firstClique_diff_subset
      G hG J hJ ctx.H ctx.K ctx.φ ctx.happ ctx.B.reverse ctx.c₂ ctx.c₁ hbr hfr
      (by rw [htl]; exact ctx.hodd) (by rw [htl]; exact ctx.hlen) Y ctx.hYanti
      (fun y hy => ⟨(ctx.hYdom y hy).2, (ctx.hYdom y hy).1⟩) ctx.X ctx.Rset ctx.F ctx.hX
      hRsetR hFXnot ctx.hFK r₂ r₁ p₂ p₁ P.reverse ?_ ?_
      (fun h => hp₁₂ h.symm) d.N₂_inter_Rset d.N₁_inter_Rset d.p₂_adj d.p₁_adj ?_ hright, hright⟩
    · exact isPathFrom_reverse d.isPathFrom
    · exact fun x hx => d.mem_F x (List.mem_reverse.mp hx)
    · intro x hx y hy hadj
      rcases d.adj_K_cases x (List.mem_reverse.mp hx) y hy hadj with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))

/-- Dominance and maximality follow from the geometric witnesses. -/
private theorem replacement_dominance {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (n : ℕ) (Y : Set V) (ctx : LinkReplacementContext G hG J hJ n Y)
    (rep : ReplacementGeometry ctx) :
    (∀ y ∈ Y, IsDominantFor G rep.appearance.leftClique rep.appearance.rightClique y) ∧
      (∀ Y' : Set V, Y ⊆ Y' → AnticonnectedSet G Y' →
        (∀ y ∈ Y', IsDominantFor G rep.appearance.leftClique rep.appearance.rightClique y) →
        Y' = Y) := by
  rcases rep.hcases with hsingle | ⟨r₁, r₂, p₁, p₂, P, d⟩
  · have hold := ctx.oldAppearance.three_le_cliques hJ
    have hnew := rep.appearance.three_le_cliques hJ
    have hequiv := dominant_iff_of_one_clique_replacement G hG
      (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁) (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂)
      rep.appearance.leftClique rep.appearance.rightClique hold.1 hold.2 hnew.1 hnew.2 hsingle
    refine ⟨fun y hy => (hequiv y).mp (ctx.hYdom y hy), ?_⟩
    intro Y' hYY' hanti hdom
    exact ctx.hYmax Y' hYY' hanti (fun y hy => (hequiv y).mpr (hdom y hy))
  · have hX₁ : ctx.X₁ ⊆ ctx.X := by rw [ctx.hX₁]; exact Set.inter_subset_left
    have hfirst : (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁ \ {r₁} ⊆ ctx.X) ∨
        (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂ \ {r₂} ⊆ ctx.X) := by
      rcases d.not_adj_T with hleft | hright
      · exact Or.inl (clique_remainder_subset_of_no_T G
          (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁) ctx.K ctx.Rset ctx.X ctx.X₁ ctx.T r₁ p₁
          (ctx.clique_subset_K ctx.c₁) d.N₁_inter_Rset hX₁ ctx.hT d.p₁_adj hleft)
      · exact Or.inr (clique_remainder_subset_of_no_T G
          (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂) ctx.K ctx.Rset ctx.X ctx.X₁ ctx.T r₂ p₂
          (ctx.clique_subset_K ctx.c₂) d.N₂_inter_Rset hX₁ ctx.hT d.p₂_adj hright)
    obtain ⟨hc₁, hc₂⟩ := gap_second_clique_complete G hG J hJ n Y ctx rep.appearance d hfirst
    exact dominance_and_maximality_of_double_swap G hG J hJ
      (vertexStar G ctx.H ctx.K ctx.φ ctx.c₁) (vertexStar G ctx.H ctx.K ctx.φ ctx.c₂)
      ctx.K ctx.Rset ctx.T ctx.F Y rep.appearance d
      (ctx.clique_subset_K ctx.c₁) (ctx.clique_subset_K ctx.c₂) ctx.hFK
      (fun _ hx => ctx.not_complete hx) ctx.hYmax
      (fun _ hx => by simpa only [ctx.hX, Set.mem_ofPred_eq] using hc₁ hx)
      (fun _ hx => by simpa only [ctx.hX, Set.mem_ofPred_eq] using hc₂ hx)

/-- The old attachment on the retained side remains an attachment, and `F` meets the
opposite new side. All new forbidden vertices are in `X`, which `F` avoids. -/
private theorem replacement_bridge {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {G : SimpleGraph V} {hG : IsBerge G} {J : SimpleGraph U} {hJ : IsKConnected J 3}
    {n : ℕ} {Y : Set V} (ctx : LinkReplacementContext G hG J hJ n Y)
    (rep : ReplacementGeometry ctx) :
    let X₁' := ctx.X ∩ (rep.appearance.leftClique ∪ rep.appearance.rightClique)
    let S' := rep.appearance.rung \ X₁'
    let T' := (rep.appearance.K \ rep.appearance.rung) \ X₁'
    ((ctx.F ∩ S').Nonempty ∧ ∃ t ∈ T', ∃ f ∈ ctx.F, G.Adj t f) ∨
      ((ctx.F ∩ T').Nonempty ∧ ∃ s ∈ S', ∃ f ∈ ctx.F, G.Adj s f) := by
  dsimp only
  have hX₁old (x : V) (hxK : x ∈ ctx.K)
      (hxnew : x ∈ ctx.X ∩ (rep.appearance.leftClique ∪ rep.appearance.rightClique)) :
      x ∈ ctx.X₁ := by
    rw [ctx.hX₁]
    exact ⟨hxnew.1, rep.hcliques ⟨hxnew.2, hxK⟩⟩
  have hnoX₁ (x : V) (hxF : x ∈ ctx.F) :
      x ∉ ctx.X ∩ (rep.appearance.leftClique ∪ rep.appearance.rightClique) :=
    fun hx => ctx.not_mem_X hxF hx.1
  rcases rep.hlocation with ⟨hR, _, x, hxF, hxK, hxR⟩ | ⟨hK, hR, x, hxF, hxR⟩
  · right
    refine ⟨⟨x, hxF, ⟨hxK, ?_⟩, hnoX₁ x hxF⟩, ?_⟩
    · rwa [hR]
    · obtain ⟨s, hs, f, hf, hsf⟩ := ctx.hSF
      rw [ctx.hS] at hs
      have hsK : s ∈ ctx.K := by
        obtain ⟨e, he, _, hse⟩ := ctx.hRset ▸ hs.1
        rw [hse]
        exact (ctx.φ ⟨e, he⟩).property
      exact ⟨s, ⟨hR.symm ▸ hs.1, fun h => hs.2 (hX₁old s hsK h)⟩, f, hf, hsf⟩
  · left
    refine ⟨⟨x, hxF, hxR, hnoX₁ x hxF⟩, ?_⟩
    obtain ⟨t, ht, f, hf, htf⟩ := ctx.hTF
    rw [ctx.hT] at ht
    refine ⟨t, ⟨⟨hK ht.1, ?_⟩, fun h => ht.2 (hX₁old t ht.1.1 h)⟩, f, hf, htf⟩
    exact fun htR => ht.1.2 (hR ⟨htR, ht.1.1⟩)

/-- After the rung replacement there is a smaller instance of the link problem, as in
`SmallerLinkInstance`. -/
private theorem nonempty_smallerLinkInstance {V U : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U)
    (hJ : IsKConnected J 3) (n : ℕ) (Y : Set V)
    (ctx : LinkReplacementContext G hG J hJ n Y) :
    Nonempty (SmallerLinkInstance G J n Y) := by
  obtain ⟨rep⟩ := gap_replacement_geometry G hG J hJ n Y ctx
  obtain ⟨hdom, hmax⟩ := replacement_dominance G hG J hJ n Y ctx rep
  let a := rep.appearance
  let X₁' := ctx.X ∩ (a.leftClique ∪ a.rightClique)
  let S' := a.rung \ X₁'
  let T' := (a.K \ a.rung) \ X₁'
  have hsmall : (a.leftClique \ ctx.X).Subsingleton ∧
      (a.rightClique \ ctx.X).Subsingleton := by
    rw [ctx.hX]
    exact a.cliques_diff_complete_subsingleton hG hJ Y ctx.hYanti hdom
  have hanti : G.IsAntiCompleteBetween S' T' := a.sides_anticomplete ctx.X hsmall
  obtain ⟨F', hproper, hconn, hSF', hTF'⟩ := smaller_connected_of_meets_either
    G S' T' ctx.F ctx.hFconn hanti (replacement_bridge ctx rep)
  refine ⟨{
    m := a.m
    H := a.H
    K := a.K
    φ := a.φ
    happ := a.isAppearance
    B := a.B
    c₁ := a.c₁
    c₂ := a.c₂
    hbranch := a.isBranch
    hfrom := a.isTrackFrom
    hodd := a.odd_trackLength
    hlen := a.three_le_trackLength
    hYdom := hdom
    hYmax := hmax
    X := ctx.X
    X₀ := ctx.X \ a.K
    X₁ := X₁'
    Rset := a.rung
    S := S'
    T := T'
    F := F'
    hX := ctx.hX
    hRset := rfl
    hX₀ := rfl
    hX₁ := rfl
    hS := rfl
    hT := rfl
    hFcard := ncard_le_of_ssubset ctx.hFcard hproper
    hFconn := hconn
    hFdisj := ?_
    hSF := hSF'
    hTF := hTF'
  }⟩
  intro x hx hbad
  have hxF := hproper.subset hx
  rcases hbad with (hxX₀ | hxX₁) | hxY
  · exact ctx.not_mem_X hxF hxX₀.1
  · exact ctx.not_mem_X hxF hxX₁.1
  · exact ctx.hFdisj x hxF (Or.inr hxY)

/-- If the link has `n + 1` vertices, the small attachment theorem gives a rung replacement, and the
result holds for all links with at most `n` vertices, then some `J`-enlargement has a nondegenerate
appearance in `G` or `G` admits a balanced skew partition. -/
theorem enlargement_or_balancedSkewPartition_of_exact_size_link {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3) (n : ℕ)
    (ih : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) (K : Set V) (φ : H.lineGraph ≃g G.induce K),
      IsAppearance G J H K →
      ∀ (B : List (Fin m)) (c₁ c₂ : Fin m), IsBranch H B → IsTrackFrom H B c₁ c₂ →
        Odd (trackLength B) → 3 ≤ trackLength B →
      ∀ (Y : Set V), Y.Nonempty → AnticonnectedSet G Y →
        (∀ y ∈ Y, IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y) →
        (∀ Y' : Set V, Y ⊆ Y' → AnticonnectedSet G Y' →
          (∀ y ∈ Y', IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y) → Y' = Y) →
      ∀ (X X₀ X₁ Rset S T F : Set V),
        X = {x : V | VertexComplete G x Y} →
        Rset = {x : V | ∃ (e : Sym2 (Fin m)) (he : e ∈ H.edgeSet),
          e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)} →
        X₀ = X \ K →
        X₁ = X ∩ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂) →
        S = Rset \ X₁ →
        T = (K \ Rset) \ X₁ →
        F.ncard ≤ n → ConnectedSet G F → (∀ x ∈ F, x ∉ X₀ ∪ X₁ ∪ Y) →
        (∃ s ∈ S, ∃ f ∈ F, G.Adj s f) → (∃ t ∈ T, ∃ f ∈ F, G.Adj t f) →
        ((∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
            ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
              IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H') ∨
          AdmitsBalancedSkewPartition G))
    (m : ℕ) (H : SimpleGraph (Fin m)) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List (Fin m)) (c₁ c₂ : Fin m)
    (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (trackLength B)) (hlen : 3 ≤ trackLength B)
    (Y : Set V) (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hYdom : ∀ y ∈ Y, IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y)
    (hYmax : ∀ Y' : Set V, Y ⊆ Y' → AnticonnectedSet G Y' →
      (∀ y ∈ Y', IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y) → Y' = Y)
    (X X₀ X₁ Rset S T : Set V)
    (hX : X = {x : V | VertexComplete G x Y})
    (hRset : Rset = {x : V | ∃ (e : Sym2 (Fin m)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (hX₀ : X₀ = X \ K)
    (hX₁ : X₁ = X ∩ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂))
    (hS : S = Rset \ X₁) (hT : T = (K \ Rset) \ X₁)
    (F : Set V) (hFcard : F.ncard = n + 1) (hFconn : ConnectedSet G F)
    (hFdisj : ∀ x ∈ F, x ∉ X₀ ∪ X₁ ∪ Y) (hFK : ∀ x ∈ F, x ∉ K)
    (hSF : ∃ s ∈ S, ∃ f ∈ F, G.Adj s f) (hTF : ∃ t ∈ T, ∃ f ∈ F, G.Adj t f)
    (hmin : ∀ F' : Set V, F' ⊆ F → F' ≠ F → ConnectedSet G F' →
      (∀ x ∈ F', x ∉ X₀ ∪ X₁ ∪ Y) → (∃ s ∈ S, ∃ f ∈ F', G.Adj s f) →
      (∃ t ∈ T, ∃ f ∈ F', G.Adj t f) → False)
    (P : List V) (p₁ p₂ : V) (hP : IsPathFrom G P p₁ p₂) (hPF : ∀ x ∈ P, x ∈ F)
    (b₁ b₂ : Fin m) (q : List (Fin m)) (R : List V) (r₁ r₂ : V)
    (hb₁ : b₁ ∈ branchVertices H) (hb₂ : b₂ ∈ branchVertices H)
    (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂)
    (hR : IsPathList G R)
    (hRs : {x : V | x ∈ R} =
      {x : V | ∃ (e : Sym2 (Fin m)) (he : e ∈ H.edgeSet),
        e ∈ trackEdges q ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (hr₁ : vertexStar G H K φ b₁ ∩ {x : V | x ∈ R} = {r₁})
    (hr₂ : vertexStar G H K φ b₂ ∩ {x : V | x ∈ R} = {r₂})
    (hcases :
      ((∀ x ∈ vertexStar G H K φ b₁ \ {r₁}, G.Adj p₁ x) ∧
        (∃ x ∈ {y : V | y ∈ R} \ {r₁}, G.Adj p₂ x) ∧
        (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
          (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
          (x = p₂ ∧ y ∈ {z : V | z ∈ R} \ {r₁}))) ∨
      ((∀ x ∈ vertexStar G H K φ b₁ \ {r₁}, G.Adj p₁ x) ∧
        (∀ x ∈ vertexStar G H K φ b₂ \ {r₂}, G.Adj p₂ x) ∧
        (∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
          (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
          (x = p₂ ∧ y ∈ vertexStar G H K φ b₂ \ {r₂}) ∨
          (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)) ∧
        (Even (pathLength P) ↔ Even (pathLength R))) ∨
      (p₁ = p₂ ∧
        (∀ x ∈ (vertexStar G H K φ b₁ ∪ vertexStar G H K φ b₂) \ {r₁, r₂}, G.Adj p₁ x) ∧
        (∀ y ∈ K, G.Adj p₁ y →
          y ∈ vertexStar G H K φ b₁ ∪ vertexStar G H K φ b₂ ∪ {z : V | z ∈ R}) ∧
        Even (pathLength R)) ∨
      (r₁ = r₂ ∧ (∀ x ∈ vertexStar G H K φ b₁ \ {r₁}, G.Adj p₁ x) ∧
        (∀ x ∈ vertexStar G H K φ b₂ \ {r₂}, G.Adj p₂ x) ∧
        (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
          (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
          (x = p₂ ∧ y ∈ vertexStar G H K φ b₂ \ {r₂})) ∧
        Even (pathLength P))) :
    ((∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
        ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
          IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H') ∨
      AdmitsBalancedSkewPartition G) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  let ctx : LinkReplacementContext G hG J hJ n Y := {
    m := m
    H := H
    K := K
    φ := φ
    happ := happ
    B := B
    c₁ := c₁
    c₂ := c₂
    hbranch := hbranch
    hfrom := hfrom
    hodd := hodd
    hlen := hlen
    hYne := hYne
    hYanti := hYanti
    hYdom := hYdom
    hYmax := hYmax
    X := X
    X₀ := X₀
    X₁ := X₁
    Rset := Rset
    S := S
    T := T
    hX := hX
    hRset := hRset
    hX₀ := hX₀
    hX₁ := hX₁
    hS := hS
    hT := hT
    F := F
    hFcard := hFcard
    hFconn := hFconn
    hFdisj := hFdisj
    hFK := hFK
    hSF := hSF
    hTF := hTF
    hmin := hmin
    P := P
    p₁ := p₁
    p₂ := p₂
    hP := hP
    hPF := hPF
    b₁ := b₁
    b₂ := b₂
    q := q
    R := R
    r₁ := r₁
    r₂ := r₂
    hb₁ := hb₁
    hb₂ := hb₂
    hq := hq
    hqf := hqf
    hR := hR
    hRs := hRs
    hr₁ := hr₁
    hr₂ := hr₂
    hcases := hcases
  }
  obtain ⟨inst⟩ := nonempty_smallerLinkInstance G hG J hJ n Y ctx
  exact ih inst.m inst.H inst.K inst.φ inst.happ inst.B inst.c₁ inst.c₂ inst.hbranch
    inst.hfrom inst.hodd inst.hlen Y hYne hYanti inst.hYdom inst.hYmax inst.X inst.X₀
    inst.X₁ inst.Rset inst.S inst.T inst.F inst.hX inst.hRset inst.hX₀ inst.hX₁ inst.hS
    inst.hT inst.hFcard inst.hFconn inst.hFdisj inst.hSF inst.hTF

end PaperLib.PerfectGraph
