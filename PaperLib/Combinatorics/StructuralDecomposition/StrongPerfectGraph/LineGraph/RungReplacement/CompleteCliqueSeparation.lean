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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.AppearanceTransport
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AnticompleteUnionAnticonnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.AppearanceCliqueFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantOutsideLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.EndCliquesNearlyComplete
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Kernel.KernelParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Loose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.MixedParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.TypeStar

/-!
# A balanced skew partition when the end cliques are complete

This file proves that the separation of the overshadowed appearance argument gives a balanced skew
partition, once the end cliques minus their rung ends are known to lie in `X`.

## Main results

* `balancedSkewPartition_of_separation_of_cliques_complete`: a separation gives a balanced skew
  partition once the cliques are complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)

/-- No vertex of `L ∪ M` is complete to `(N c₁ \ {r₁}) ∪ (N c₂ \ {r₂})`. -/
private theorem not_vertexComplete_of_mem_L_union_M {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g SimpleGraph.induce K G}
    {c₁ c₂ : W} {Y : Set V} (hYanti : AnticonnectedSet G Y)
    (hYdom : ∀ y ∈ Y, IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y)
    (hYmax : ∀ (Y' : Set V), Y ⊆ Y' → AnticonnectedSet G Y' → (∀ y ∈ Y',
      IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y) → Y' = Y) {X X₀ X₁ : Set V}
    (hX : X = {x : V | VertexComplete G x Y}) (hX₀ : X₀ = X \ K)
    (hX₁ : X₁ = X ∩ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂)) {L M : Set V} {r₁ r₂ : V}
    (hmemA : ∀ (x : V), x ∈ L ∪ M ↔ x ∉ X₀ ∪ X₁ ∪ Y)
    (hX₂ : X ∩ (K \ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂)) = ∅) :
    ∀ v ∈ L ∪ M, ¬VertexComplete G v (vertexStar G H K φ c₁ \ {r₁} ∪ vertexStar G H K φ c₂ \
        {r₂}) := by
  intro v hv hcomp
  have hdom : IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) v := by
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
    · by_cases hvN : v ∈ vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂
      · exact Or.inl (Or.inr (by rw [hX₁]; exact ⟨hvX, hvN⟩))
      · exfalso
        have hmem : v ∈ X ∩ (K \ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂)) := ⟨hvX, hvK, hvN⟩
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
        IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) z := by
      rintro z (hz | hz)
      · exact hYdom z hz
      · have hzv : z = v := hz
        rw [hzv]; exact hdom
    have heq := hYmax (Y ∪ {v}) Set.subset_union_left hanti' hall
    have hvYm : v ∈ Y := by rw [← heq]; exact Or.inr rfl
    exact (hmemA v).mp hv (Or.inr hvYm)

/-- Any vertex of `N c₁ \ {r₁}` and any vertex of `N c₂ \ {r₂}` are joined by an even path with
interior in `L ∪ M`. -/
private theorem exists_even_path_through_L_union_M {V U W : Type*} [Finite U] [Finite W]
    {G : SimpleGraph V} {J : SimpleGraph U} (hJ : IsKConnected J 3) {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} (happ : IsAppearance G J H K) {B : List W}
    {c₁ c₂ : W} (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂) (hlen : 3 ≤ pathLength B)
    {Y X X₀ X₁ Rset : Set V}
    (hRset : Rset = {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges B ∧
      x = ↑(φ ⟨e, he⟩)}) (hX₀ : X₀ = X \ K) (hX₁ : X₁ = X ∩ (vertexStar G H K φ c₁ ∪ vertexStar G H
          K φ c₂))
    {L M : Set V} {col : H.Coloring (Fin 2)} (hc₁₂ : c₁ ≠ c₂) (hc₁b : c₁ ∈ branchVertices H)
    (hc₂b : c₂ ∈ branchVertices H) (hcol : col c₁ ≠ col c₂) {r₁ r₂ : V}
    (hr₁ : vertexStar G H K φ c₁ ∩ Rset = {r₁}) (hr₂ : vertexStar G H K φ c₂ ∩ Rset = {r₂})
    (hYK : ∀ y ∈ Y, y ∉ K) (hmemA : ∀ (x : V), x ∈ L ∪ M ↔ x ∉ X₀ ∪ X₁ ∪ Y) :
    ∀ u ∈ vertexStar G H K φ c₁ \ {r₁}, ∀ v ∈ vertexStar G H K φ c₂ \ {r₂}, ∃ (p : List V),
      IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ L ∪ M) ∧ Even (pathLength p) := by
  rintro u ⟨hu, hur⟩ v ⟨hv, hvr⟩
  obtain ⟨e, he, hec, rfl⟩ := hu
  obtain ⟨f, hf, hfc, rfl⟩ := hv
  have hn₁ : e ∉ trackEdges B := by
    intro hcon
    have hmem : (↑(φ ⟨e, he⟩) : V) ∈ vertexStar G H K φ c₁ ∩ Rset :=
      ⟨⟨e, he, hec, rfl⟩, by rw [hRset]; exact ⟨e, he, hcon, rfl⟩⟩
    rw [hr₁] at hmem
    exact hur hmem
  have hn₂ : f ∉ trackEdges B := by
    intro hcon
    have hmem : (↑(φ ⟨f, hf⟩) : V) ∈ vertexStar G H K φ c₂ ∩ Rset :=
      ⟨⟨f, hf, hfc, rfl⟩, by rw [hRset]; exact ⟨f, hf, hcon, rfl⟩⟩
    rw [hr₂] at hmem
    exact hvr hmem
  obtain ⟨p, hp, hpe, _hplen, hpK, hpint, _hpstart, _hpend⟩ :=
    exists_even_rung_path G hJ happ.isBipartiteSubdivision.1 col K φ hbranch hfrom hcol hc₁b hc₂b
      hc₁₂ (by omega) he hf hec.2 hfc.2 hn₁ hn₂
  refine ⟨p, hp, ?_, hpe⟩
  intro x hx
  obtain ⟨hxN₁, hxN₂⟩ := hpint x hx
  have hxK : x ∈ K := hpK x (interior_subset hx)
  rw [hmemA]
  rintro ((h | h) | h)
  · rw [hX₀] at h; exact h.2 hxK
  · rw [hX₁] at h; rcases h.2 with h' | h'; exacts [hxN₁ h', hxN₂ h']
  · exact hYK x h hxK

/-- An induced 4-vertex antipath between adjacent vertices `u, v ∈ A₁` with interior in the kernel
`W` reorders to an odd path `w₁-v-u-w₂` that pairs with an even path to yield a balanced skew
partition. -/
private theorem false_of_odd_antipath_len_four {V W : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G)
    {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g SimpleGraph.induce K G} {c₁ c₂ : W}
    {Y X₀ X₁ L M : Set V} (hgoal : ¬AdmitsBalancedSkewPartition G) {r₁ r₂ : V}
    (hAB : IsSkewPartition G (L ∪ M) (X₀ ∪ X₁ ∪ Y))
    (hWsub : vertexStar G H K φ c₁ \ {r₁} ∪ vertexStar G H K φ c₂ \ {r₂} ⊆ X₀ ∪ X₁ ∪ Y)
    {A₁ : Set V} (hA₁comp : IsComponent G (L ∪ M) A₁)
    (hpath : ∀ u ∈ vertexStar G H K φ c₁ \ {r₁} ∪ vertexStar G H K φ c₂ \ {r₂},
      ∀ v ∈ vertexStar G H K φ c₁ \ {r₁} ∪ vertexStar G H K φ c₂ \ {r₂}, ¬G.Adj u v →
      (∃ x ∈ A₁, G.Adj u x) → (∃ x ∈ A₁, G.Adj v x) →
      ∃ (p : List V), IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ L ∪ M) ∧ Even (pathLength p))
    {u v : V} (hu : u ∈ A₁) (hv : v ∈ A₁) (hadjuv : G.Adj u v)
    {p : List V} (hp : IsPathFrom Gᶜ p u v) (hlen4 : p.length = 4)
    (hint : ∀ x ∈ interior p, x ∈ vertexStar G H K φ c₁ \ {r₁} ∪ vertexStar G H K φ c₂ \ {r₂}) :
    False := by
  have hnd : p.Nodup := hp.nodup
  have he0 : p[0]'(by omega) = u := getElem_zero_of_head? hp.head?_eq (by omega)
  have he3 : p[3]'(by omega) = v := by
    have h := getElem_last_of_getLast? hp.getLast?_eq (by omega : 0 < p.length)
    rwa [getElem_eq_of_index_eq p (by omega : p.length - 1 = 3) (by omega) (by omega)] at h
  have hw1 : p[1]'(by omega) ∈ (vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \ {r₂}) :=
    hint _ (getElem_succ_mem_interior p 0 (by omega))
  have hw2 : p[2]'(by omega) ∈ (vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \ {r₂}) :=
    hint _ (getElem_succ_mem_interior p 1 (by omega))
  have a01 : Gᶜ.Adj (p[0]'(by omega)) (p[1]'(by omega)) :=
    (hp.adj_iff (i := 0) (j := 1) (by omega) (by omega)).mpr (Or.inl rfl)
  have a12 : Gᶜ.Adj (p[1]'(by omega)) (p[2]'(by omega)) :=
    (hp.adj_iff (i := 1) (j := 2) (by omega) (by omega)).mpr (Or.inl rfl)
  have a23 : Gᶜ.Adj (p[2]'(by omega)) (p[3]'(by omega)) :=
    (hp.adj_iff (i := 2) (j := 3) (by omega) (by omega)).mpr (Or.inl rfl)
  have n02 : ¬ Gᶜ.Adj (p[0]'(by omega)) (p[2]'(by omega)) := fun h => by
    have := (hp.adj_iff (i := 0) (j := 2) (by omega) (by omega)).mp h; omega
  have n13 : ¬ Gᶜ.Adj (p[1]'(by omega)) (p[3]'(by omega)) := fun h => by
    have := (hp.adj_iff (i := 1) (j := 3) (by omega) (by omega)).mp h; omega
  have hne : ∀ (i j : ℕ) (hi : i < p.length) (hj : j < p.length), i ≠ j → p[i]'hi ≠ p[j]'hj :=
    fun i j hi hj hij h => hij (hnd.getElem_inj_iff.mp h)
  have g13 : G.Adj (p[1]'(by omega)) (p[3]'(by omega)) := by
    by_contra h
    exact n13 ((SimpleGraph.compl_adj G _ _).mpr ⟨hne 1 3 (by omega) (by omega) (by omega), h⟩)
  have g02 : G.Adj (p[0]'(by omega)) (p[2]'(by omega)) := by
    by_contra h
    exact n02 ((SimpleGraph.compl_adj G _ _).mpr ⟨hne 0 2 (by omega) (by omega) (by omega), h⟩)
  have ng01 : ¬ G.Adj (p[0]'(by omega)) (p[1]'(by omega)) :=
    ((SimpleGraph.compl_adj G _ _).mp a01).2
  have ng12 : ¬ G.Adj (p[1]'(by omega)) (p[2]'(by omega)) :=
    ((SimpleGraph.compl_adj G _ _).mp a12).2
  have ng23 : ¬ G.Adj (p[2]'(by omega)) (p[3]'(by omega)) :=
    ((SimpleGraph.compl_adj G _ _).mp a23).2
  have hq : IsPathList G [p[1]'(by omega), p[3]'(by omega), p[0]'(by omega), p[2]'(by omega)] :=
    isPathList_of_four_vertices G _ _ _ _ g13 (by rw [he0, he3]; exact hadjuv.symm) g02
      (fun h => ng01 h.symm) (fun h => ng23 h.symm) ng12
      (hne 1 3 (by omega) (by omega) (by omega)) (hne 1 0 (by omega) (by omega) (by omega))
      (hne 1 2 (by omega) (by omega) (by omega)) (hne 3 0 (by omega) (by omega) (by omega))
      (hne 3 2 (by omega) (by omega) (by omega)) (hne 0 2 (by omega) (by omega) (by omega))
  have hqfrom : IsPathFrom G [p[1]'(by omega), p[3]'(by omega), p[0]'(by omega), p[2]'(by omega)]
      (p[1]'(by omega)) (p[2]'(by omega)) := ⟨hq, by simp, by simp⟩
  obtain ⟨p', hp'from, hp'int, hp'even⟩ :=
    hpath _ hw1 _ hw2 ng12 ⟨v, hv, by rw [← he3]; exact g13⟩ ⟨u, hu, by rw [← he0]; exact g02.symm⟩
  refine hgoal (isLoose_and_balanced_of_mixed_parity G hG (L ∪ M) (X₀ ∪ X₁ ∪ Y) hAB
    (Or.inl ⟨_, _, _, p', hWsub hw1, hWsub hw2, hqfrom, ?_, ⟨1, by simp [pathLength]⟩,
      hp'from, hp'int, hp'even⟩)).2
  intro x hx
  have hx' : x ∈ [p[3]'(by omega), p[0]'(by omega)] := by simpa [interior] using hx
  rcases (by simpa using hx' : x = p[3]'(by omega) ∨ x = p[0]'(by omega)) with h | h
  · rw [h, he3]; exact hA₁comp.1 hv
  · rw [h, he0]; exact hA₁comp.1 hu

/-- No induced path in `Gᶜ` of length at least 6 can have its interior in a complete bipartite
induced subgraph of `Gᶜ`. -/
private theorem false_of_antipath_length_ge_six {V : Type*} {G : SimpleGraph V}
    {P₁ P₂ : Set V} (hdisj : ∀ x ∈ P₁, x ∉ P₂)
    (hpart : ∀ x ∈ P₁ ∪ P₂, ∀ y ∈ P₁ ∪ P₂, Gᶜ.Adj x y → (x ∈ P₁ ∧ y ∈ P₂) ∨ (x ∈ P₂ ∧ y ∈ P₁))
    (hcross : ∀ x ∈ P₁, ∀ y ∈ P₂, Gᶜ.Adj x y) {p : List V} {u v : V}
    (hp : IsPathFrom Gᶜ p u v) (h6 : 6 ≤ p.length) (hint : ∀ x ∈ interior p, x ∈ P₁ ∪ P₂) :
    False := by
  have hm1 := hint _ (getElem_succ_mem_interior p 0 (by omega))
  have hm2 := hint _ (getElem_succ_mem_interior p 1 (by omega))
  have hm3 := hint _ (getElem_succ_mem_interior p 2 (by omega))
  have hm4 := hint _ (getElem_succ_mem_interior p 3 (by omega))
  have a12 : Gᶜ.Adj (p[1]'(by omega)) (p[2]'(by omega)) :=
    (hp.adj_iff (i := 1) (j := 2) (by omega) (by omega)).mpr (Or.inl rfl)
  have a23 : Gᶜ.Adj (p[2]'(by omega)) (p[3]'(by omega)) :=
    (hp.adj_iff (i := 2) (j := 3) (by omega) (by omega)).mpr (Or.inl rfl)
  have a34 : Gᶜ.Adj (p[3]'(by omega)) (p[4]'(by omega)) :=
    (hp.adj_iff (i := 3) (j := 4) (by omega) (by omega)).mpr (Or.inl rfl)
  have n14 : ¬ Gᶜ.Adj (p[1]'(by omega)) (p[4]'(by omega)) := fun h => by
    have := (hp.adj_iff (i := 1) (j := 4) (by omega) (by omega)).mp h; omega
  rcases hpart _ hm1 _ hm2 a12 with ⟨q1, q2⟩ | ⟨q1, q2⟩
  · rcases hpart _ hm2 _ hm3 a23 with ⟨q2', q3⟩ | ⟨q2', q3⟩
    · exact hdisj _ q2' q2
    · rcases hpart _ hm3 _ hm4 a34 with ⟨q3', q4⟩ | ⟨q3', q4⟩
      · exact n14 (hcross _ q1 _ q4)
      · exact hdisj _ q3 q3'
  · rcases hpart _ hm2 _ hm3 a23 with ⟨q2', q3⟩ | ⟨q2', q3⟩
    · rcases hpart _ hm3 _ hm4 a34 with ⟨q3', q4⟩ | ⟨q3', q4⟩
      · exact hdisj _ q3' q3
      · exact n14 (hcross _ q4 _ q1).symm
    · exact hdisj _ q2 q2'

/-- Two adjacent vertices of `A₁` that each miss some vertex of `(N c₁ \ {r₁}) ∪ (N c₂ \ {r₂})` are
joined by an even antipath with interior in `X₀ ∪ X₁ ∪ Y`. -/
private theorem exists_even_antipath_of_adj {V W : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g SimpleGraph.induce K G}
    {c₁ c₂ : W} {Y X₀ X₁ L M : Set V} (hgoal : ¬AdmitsBalancedSkewPartition G) {r₁ r₂ : V}
    (hmemA : ∀ (x : V), x ∈ L ∪ M ↔ x ∉ X₀ ∪ X₁ ∪ Y) (hAB : IsSkewPartition G (L ∪ M) (X₀ ∪ X₁ ∪ Y))
    (hWanti : AnticonnectedSet G (vertexStar G H K φ c₁ \ {r₁} ∪ vertexStar G H K φ c₂ \ {r₂}))
    (hWsub : vertexStar G H K φ c₁ \ {r₁} ∪ vertexStar G H K φ c₂ \ {r₂} ⊆ X₀ ∪ X₁ ∪ Y)
    (hPdisj12 : ∀ x ∈ vertexStar G H K φ c₁ \ {r₁}, x ∉ vertexStar G H K φ c₂ \ {r₂}) {A₁ : Set V}
    (hA₁comp : IsComponent G (L ∪ M) A₁)
    (hpath : ∀ u ∈ vertexStar G H K φ c₁ \ {r₁} ∪ vertexStar G H K φ c₂ \ {r₂},
      ∀ v ∈ vertexStar G H K φ c₁ \ {r₁} ∪ vertexStar G H K φ c₂ \ {r₂}, ¬G.Adj u v → (∃ x ∈ A₁,
          G.Adj u x) →
      (∃ x ∈ A₁, G.Adj v x) → ∃ (p : List V), IsPathFrom G p u v ∧ (∀ x ∈ interior p,
      x ∈ L ∪ M) ∧ Even (pathLength p))
    (hpart : ∀ x ∈ vertexStar G H K φ c₁ \ {r₁} ∪ vertexStar G H K φ c₂ \ {r₂},
      ∀ y ∈ vertexStar G H K φ c₁ \ {r₁} ∪ vertexStar G H K φ c₂ \ {r₂}, Gᶜ.Adj x y →
      x ∈ vertexStar G H K φ c₁ \ {r₁} ∧ y ∈ vertexStar G H K φ c₂ \ {r₂} ∨ x ∈ vertexStar G H K φ
          c₂ \ {r₂} ∧
      y ∈ vertexStar G H K φ c₁ \ {r₁})
    (hcross : ∀ x ∈ vertexStar G H K φ c₁ \ {r₁}, ∀ y ∈ vertexStar G H K φ c₂ \ {r₂}, Gᶜ.Adj x y) :
    ∀ u ∈ A₁, ∀ v ∈ A₁, G.Adj u v → (∃ w ∈ vertexStar G H K φ c₁ \ {r₁} ∪ vertexStar G H K φ c₂
        \ {r₂},
      ¬G.Adj u w) → (∃ w ∈ vertexStar G H K φ c₁ \ {r₁} ∪ vertexStar G H K φ c₂ \ {r₂}, ¬G.Adj
          v w) →
      ∃ (p : List V), IsAntipathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ X₀ ∪ X₁ ∪ Y) ∧
      Even (pathLength p) := by
  rintro u hu v hv hadjuv ⟨wu, hwu, hnu⟩ ⟨wv, hwv, hnv⟩
  have huW : u ∉ (vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \ {r₂}) :=
    fun h => (hmemA u).mp (hA₁comp.1 hu) (hWsub h)
  have hvW : v ∉ (vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \ {r₂}) :=
    fun h => (hmemA v).mp (hA₁comp.1 hv) (hWsub h)
  have hnadjc : ¬ Gᶜ.Adj u v := fun h => ((SimpleGraph.compl_adj G u v).mp h).2 hadjuv
  have hattu : ∃ f ∈ (vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \ {r₂}), Gᶜ.Adj u f :=
    ⟨wu, hwu, (SimpleGraph.compl_adj G u wu).mpr ⟨fun h => huW (h ▸ hwu), hnu⟩⟩
  have hattv : ∃ f ∈ (vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \ {r₂}), Gᶜ.Adj v f :=
    ⟨wv, hwv, (SimpleGraph.compl_adj G v wv).mpr ⟨fun h => hvW (h ▸ hwv), hnv⟩⟩
  obtain ⟨p, hp, h3, hint, -, -, -⟩ :=
    exists_path_interior_attached (G := Gᶜ) hWanti hadjuv.ne hnadjc hattu hattv
  rcases Nat.even_or_odd (pathLength p) with hev | hod
  · exact ⟨p, hp, fun x hx => hWsub (hint x hx), hev⟩
  · exfalso
    have h4 : 4 ≤ p.length := by obtain ⟨k, hk⟩ := hod; simp only [pathLength] at hk; omega
    by_cases hlen4 : p.length = 4
    · exact false_of_odd_antipath_len_four hG hgoal hAB hWsub hA₁comp hpath hu hv hadjuv hp
        hlen4 hint
    · have h6 : 6 ≤ p.length := by obtain ⟨k, hk⟩ := hod; simp only [pathLength] at hk; omega
      exact false_of_antipath_length_ge_six hPdisj12 hpart hcross hp h6 hint

/-- From the separation `(L, M)` outside `X₀ ∪ X₁ ∪ Y`, build the skew partition
`(L ∪ M, X₀ ∪ X₁ ∪ Y)`, prove `Y` is an anticomponent of the cutset, and witness a vertex in
`L ∪ M`. -/
private theorem skewPartition_and_anticomponent_of_separation {V U W : Type*} [Finite V] [Finite U]
    [Finite W] {G : SimpleGraph V} (hG : IsBerge G) {J : SimpleGraph U} (hJ : IsKConnected J 3)
    {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g G.induce K} (happ : IsAppearance G J H K)
    {B : List W} {c₁ c₂ : W} (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (pathLength B)) (hlen : 3 ≤ pathLength B) (hc₁₂ : c₁ ≠ c₂)
    (hc₁b : c₁ ∈ branchVertices H) (hc₂b : c₂ ∈ branchVertices H)
    {Y : Set V} (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hYdom : ∀ y ∈ Y, IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y)
    {X X₀ X₁ Rset S T L M : Set V} (hX : X = {x : V | VertexComplete G x Y})
    (hRset : Rset = {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
      e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (hX₀ : X₀ = X \ K) (hX₁ : X₁ = X ∩ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂))
    (hS : S = Rset \ X₁) (hT : T = (K \ Rset) \ X₁)
    (hLM : L ∪ M = (X₀ ∪ X₁ ∪ Y)ᶜ) (hLMdisj : Disjoint L M)
    (hLManti : G.IsAntiCompleteBetween L M) (hSL : S ⊆ L) (hTM : T ⊆ M) :
    (L ∪ M).Nonempty ∧ IsSkewPartition G (L ∪ M) (X₀ ∪ X₁ ∪ Y) ∧
      IsAnticomponent G (X₀ ∪ X₁ ∪ Y) Y := by
  classical
  have hXsub : X₀ ∪ X₁ ⊆ X := by
    rintro x (h | h)
    · rw [hX₀] at h; exact h.1
    · rw [hX₁] at h; exact h.1
  obtain ⟨e₀, he₀B, he₀c₁, he₀c₂⟩ := exists_rung_middle hfrom hlen
  have he₀E : e₀ ∈ H.edgeSet := trackEdges_subset_edgeSet hfrom.isTrackList he₀B
  have hs₀X₁ : (↑(φ ⟨e₀, he₀E⟩) : V) ∉ X₁ := by
    rw [hX₁]
    rintro ⟨-, h | h⟩
    · exact not_mem_nset_of_not_mem G K φ c₁ he₀E he₀c₁ h
    · exact not_mem_nset_of_not_mem G K φ c₂ he₀E he₀c₂ h
  have hs₀S : (↑(φ ⟨e₀, he₀E⟩) : V) ∈ S := by
    rw [hS]; exact ⟨by rw [hRset]; exact ⟨e₀, he₀E, he₀B, rfl⟩, hs₀X₁⟩
  have hLne : L.Nonempty := ⟨_, hSL hs₀S⟩
  obtain ⟨g₀, hg₀E, hg₀B, hg₀c₁, hg₀c₂⟩ :=
    exists_far_edge hJ happ.isBipartiteSubdivision.1 hbranch hfrom hc₁b hc₂b hc₁₂
  have ht₀X₁ : (↑(φ ⟨g₀, hg₀E⟩) : V) ∉ X₁ := by
    rw [hX₁]
    rintro ⟨-, h | h⟩
    · exact not_mem_nset_of_not_mem G K φ c₁ hg₀E hg₀c₁ h
    · exact not_mem_nset_of_not_mem G K φ c₂ hg₀E hg₀c₂ h
  have ht₀R : (↑(φ ⟨g₀, hg₀E⟩) : V) ∉ Rset := by
    rw [hRset]
    rintro ⟨f, hf, hfB, hxf⟩
    exact hg₀B (phi_inj φ hg₀E hf hxf ▸ hfB)
  have ht₀T : (↑(φ ⟨g₀, hg₀E⟩) : V) ∈ T := by rw [hT]; exact ⟨⟨Subtype.coe_prop _, ht₀R⟩, ht₀X₁⟩
  have hMne : M.Nonempty := ⟨_, hTM ht₀T⟩
  obtain ⟨hcl1, -⟩ :=
    endCliques_not_complete_subsingleton G hG J hJ H K φ happ B c₁ c₂ hbranch hfrom
      hodd hlen Y hYanti hYdom
  obtain ⟨n, n', hn, hn', hnn'⟩ := nset_two G H K φ c₁ hc₁b
  have hX₁ne : X₁.Nonempty := by
    by_cases hnX : n ∈ {x : V | VertexComplete G x Y}
    · exact ⟨n, by rw [hX₁, hX]; exact ⟨hnX, Or.inl hn⟩⟩
    · by_cases hn'X : n' ∈ {x : V | VertexComplete G x Y}
      · exact ⟨n', by rw [hX₁, hX]; exact ⟨hn'X, Or.inl hn'⟩⟩
      · exact absurd (hcl1 ⟨hn, hnX⟩ ⟨hn', hn'X⟩) hnn'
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
  have hAB : IsSkewPartition G (L ∪ M) (X₀ ∪ X₁ ∪ Y) :=
    ⟨by rw [hLM]; exact Set.compl_union_self _, by rw [hLM]; exact disjoint_compl_left,
      not_connectedSet_of_split G L M hLManti hLne hMne hLMdisj,
      not_connectedSet_of_split Gᶜ (X₀ ∪ X₁) Y hsepXY
        (hX₁ne.mono Set.subset_union_right) hYne hdisjXY⟩
  refine ⟨⟨_, Or.inl (hSL hs₀S)⟩, hAB, Set.subset_union_right, hYanti, ?_⟩
  intro D hYD hDB hDconn
  have hsep : ∀ p ∈ D \ Y, ∀ q ∈ Y, ¬ Gᶜ.Adj p q := by
    rintro p ⟨hpD, hpY⟩ q hq
    rcases hDB hpD with h | h
    · exact hsepXY p h q hq
    · exact absurd h hpY
  have hDsub : D ⊆ (D \ Y) ∪ Y := fun x hx => by
    by_cases h : x ∈ Y
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  rcases sep_split Gᶜ (D \ Y) Y D hsep hDsub hDconn with h | h
  · obtain ⟨y, hy⟩ := hYne; exact absurd hy (h y (hYD hy)).2
  · exact Set.Subset.antisymm h hYD

/-- Any two nonadjacent vertices in the kernel `(N c₁ \ {r₁}) ∪ (N c₂ \ {r₂})` are joined by an
even path with interior in `L ∪ M`. -/
private theorem even_path_in_kernel_of_nonadj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : Set V} {φ : H.lineGraph ≃g G.induce K} {c₁ c₂ : W} {r₁ r₂ : V} {L M : Set V}
    (hpathgen : ∀ u ∈ vertexStar G H K φ c₁ \ {r₁}, ∀ v ∈ vertexStar G H K φ c₂ \ {r₂},
      ∃ p : List V, IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ L ∪ M) ∧ Even (pathLength p)) :
    ∀ u ∈ (vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \ {r₂}),
      ∀ v ∈ (vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \ {r₂}), ¬ G.Adj u v →
      ∃ p : List V, IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ L ∪ M) ∧ Even (pathLength p) := by
  intro u hu v hv hnadjuv
  by_cases huv : u = v
  · subst huv
    exact ⟨[u], ⟨isPathList_singleton G u, rfl, rfl⟩, by simp [interior], by simp [pathLength]⟩
  · rcases hu with hu1 | hu2
    · rcases hv with hv1 | hv2
      · exact absurd (nset_clique G H K φ c₁ u hu1.1 v hv1.1 huv) hnadjuv
      · exact hpathgen u hu1 v hv2
    · rcases hv with hv1 | hv2
      · obtain ⟨p, hp, hpint, hpe⟩ := hpathgen v hv1 u hu2
        exact ⟨p.reverse, isPathFrom_reverse hp, fun x hx => hpint x (mem_interior_reverse.mp hx),
          by simpa [pathLength] using hpe⟩
      · exact absurd (nset_clique G H K φ c₂ u hu2.1 v hv2.1 huv) hnadjuv

/-- Suppose the vertices outside `X₀ ∪ X₁ ∪ Y` split into anticomplete sets `L` and `M` with `S ⊆ L`
and `T ⊆ M`, and that whenever no vertex of `X` lies in `K` outside the end cliques, each end clique
minus its rung end lies in `X₁`. Then `G` admits a balanced skew partition. -/
theorem balancedSkewPartition_of_separation_of_cliques_complete {V U W : Type*} [Finite V]
    [Finite U]
    [Finite W]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List W) (c₁ c₂ : W)
    (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (pathLength B)) (hlen : 3 ≤ pathLength B)
    (Y : Set V) (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hYdom : ∀ y ∈ Y, IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y)
    (hYmax : ∀ Y' : Set V, Y ⊆ Y' → AnticonnectedSet G Y' →
      (∀ y ∈ Y', IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y) → Y' = Y)
    (X X₀ X₁ Rset S T : Set V)
    (hX : X = {x : V | VertexComplete G x Y})
    (hRset : Rset = {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
      e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (hX₀ : X₀ = X \ K)
    (hX₁ : X₁ = X ∩ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂))
    (hS : S = Rset \ X₁) (hT : T = (K \ Rset) \ X₁)
    (L M : Set V)
    (hLM : L ∪ M = (X₀ ∪ X₁ ∪ Y)ᶜ) (hLMdisj : Disjoint L M)
    (hLManti : G.IsAntiCompleteBetween L M) (hSL : S ⊆ L) (hTM : T ⊆ M)
    (hsideSubset : ∀ r₁ r₂ : V,
      vertexStar G H K φ c₁ ∩ Rset = {r₁} → vertexStar G H K φ c₂ ∩ Rset = {r₂} →
      X ∩ (K \ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂)) = ∅ →
      (vertexStar G H K φ c₁ \ {r₁} ⊆ X₁) ∧
        (vertexStar G H K φ c₂ \ {r₂} ⊆ X₁)) :
    AdmitsBalancedSkewPartition G := by
  classical
  by_contra hgoal
  obtain ⟨col⟩ := happ.isBipartiteSubdivision.2
  obtain ⟨hc₁₂, hc₁b, hc₂b, hnadj⟩ :=
    branchEnds_ne_and_not_adj J hJ H happ.isBipartiteSubdivision.1 B c₁ c₂ hbranch hfrom (by omega)
  have hcol : col c₁ ≠ col c₂ := colour_ne_of_odd col hfrom hodd
  have hBlen2 : 1 < B.length := by simp only [pathLength] at hlen; omega
  obtain ⟨r₁, r₂, hr₁, hr₂⟩ := rung_meets_end_cliques_once G K φ hfrom hBlen2 Rset hRset
  have hYK : ∀ y ∈ Y, y ∉ K := fun y hy =>
    dominant_not_mem_appearance G J hJ H K φ happ B c₁ c₂ hbranch hfrom hlen y (hYdom y hy)
  have hmemA : ∀ x : V, x ∈ L ∪ M ↔ x ∉ X₀ ∪ X₁ ∪ Y := fun x => by rw [hLM]; exact Iff.rfl
  obtain ⟨⟨s₀, hs₀A⟩, hAB, hYcomp⟩ :=
    skewPartition_and_anticomponent_of_separation hG hJ happ hbranch hfrom hodd hlen hc₁₂ hc₁b hc₂b
      hYne hYanti hYdom hX hRset hX₀ hX₁ hS hT hLM hLMdisj hLManti hSL hTM
  by_cases hloose : IsLooseSkewPartition G (L ∪ M) (X₀ ∪ X₁ ∪ Y)
  · exact hgoal (balancedSkewPartition_of_loose G hG ⟨_, _, hloose⟩)
  have hX₂ : X ∩ (K \ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxX, hxK, hxN⟩
    refine hloose ⟨hAB, Or.inr ⟨x, ?_, Y, hYcomp, by rw [hX] at hxX; exact hxX⟩⟩
    rw [hmemA]
    rintro ((h | h) | h)
    · rw [hX₀] at h; exact h.2 hxK
    · rw [hX₁] at h; exact hxN h.2
    · exact hYK x h hxK
  obtain ⟨h3₁, h3₂⟩ := hsideSubset r₁ r₂ hr₁ hr₂ hX₂
  have hNanti : G.IsAntiCompleteBetween (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) :=
    nset_anticomplete col G K φ hcol hnadj
  have hP₁ne : (vertexStar G H K φ c₁ \ {r₁}).Nonempty := by
    obtain ⟨x, hx, hxr⟩ := nset_ne G H K φ c₁ hc₁b r₁; exact ⟨x, hx, hxr⟩
  have hP₂ne : (vertexStar G H K φ c₂ \ {r₂}).Nonempty := by
    obtain ⟨x, hx, hxr⟩ := nset_ne G H K φ c₂ hc₂b r₂; exact ⟨x, hx, hxr⟩
  have hWanti : AnticonnectedSet G ((vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \
      {r₂})) :=
    anticonnectedSet_union_of_anticomplete G _ _ (fun x hx y hy => hNanti hx.1 hy.1) hP₁ne hP₂ne
  have hWsub : (vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \ {r₂}) ⊆ X₀ ∪ X₁ ∪ Y := by
    rintro x (hx | hx)
    · exact Or.inl (Or.inr (h3₁ hx))
    · exact Or.inl (Or.inr (h3₂ hx))
  have hPdisj12 : ∀ x, x ∈ vertexStar G H K φ c₁ \ {r₁} → x ∉ vertexStar G H K φ c₂ \ {r₂} :=
    fun x hx hx2 => nset_disjoint G K φ hc₁₂ hnadj x hx.1 hx2.1
  have hnoWcomp := not_vertexComplete_of_mem_L_union_M (r₁ := r₁) (r₂ := r₂)
    hYanti hYdom hYmax hX hX₀ hX₁ hmemA hX₂
  obtain ⟨A₁, hA₁comp, -⟩ := exists_isComponent_mem G (L ∪ M) hs₀A
  have hkernel : IsKernel G (L ∪ M) (X₀ ∪ X₁ ∪ Y)
      ((vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \ {r₂})) :=
    ⟨hAB, hWanti, hWsub, A₁, hA₁comp, fun v hv => hnoWcomp v (hA₁comp.1 hv)⟩
  have hpathgen := exists_even_path_through_L_union_M hJ happ hbranch hfrom hlen hRset hX₀ hX₁
    hc₁₂ hc₁b hc₂b hcol hr₁ hr₂ hYK hmemA
  have hpath : ∀ u ∈ (vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \ {r₂}),
      ∀ v ∈ (vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \ {r₂}), ¬ G.Adj u v →
      (∃ x ∈ A₁, G.Adj u x) → (∃ x ∈ A₁, G.Adj v x) →
      ∃ p : List V, IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ L ∪ M) ∧ Even (pathLength p) :=
    fun u hu v hv hnadjuv _ _ => even_path_in_kernel_of_nonadj hpathgen u hu v hv hnadjuv
  have hpart : ∀ x ∈ (vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \ {r₂}),
      ∀ y ∈ (vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \ {r₂}), Gᶜ.Adj x y →
      (x ∈ vertexStar G H K φ c₁ \ {r₁} ∧ y ∈ vertexStar G H K φ c₂ \ {r₂}) ∨
      (x ∈ vertexStar G H K φ c₂ \ {r₂} ∧ y ∈ vertexStar G H K φ c₁ \ {r₁}) := by
    rintro x (hx | hx) y (hy | hy) hadj
    · exact absurd (nset_clique G H K φ c₁ x hx.1 y hy.1
        ((SimpleGraph.compl_adj G x y).mp hadj).1) ((SimpleGraph.compl_adj G x y).mp hadj).2
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact absurd (nset_clique G H K φ c₂ x hx.1 y hy.1
        ((SimpleGraph.compl_adj G x y).mp hadj).1) ((SimpleGraph.compl_adj G x y).mp hadj).2
  have hcross : ∀ x ∈ vertexStar G H K φ c₁ \ {r₁}, ∀ y ∈ vertexStar G H K φ c₂ \ {r₂}, Gᶜ.Adj
      x y :=
    fun x hx y hy => (SimpleGraph.compl_adj G x y).mpr
      ⟨fun h => hPdisj12 x hx (h ▸ hy), hNanti hx.1 hy.1⟩
  have hantipath :=
    exists_even_antipath_of_adj hG hgoal hmemA hAB hWanti hWsub hPdisj12 hA₁comp hpath hpart hcross
  exact hgoal (balancedSkewPartition_of_kernel_parity G hG (L ∪ M) (X₀ ∪ X₁ ∪ Y)
    ((vertexStar G H K φ c₁ \ {r₁}) ∪ (vertexStar G H K φ c₂ \ {r₂})) A₁ hAB hkernel hA₁comp hpath
    hantipath)

end PaperLib.PerfectGraph
