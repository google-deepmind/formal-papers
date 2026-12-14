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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.MinimumImperfect.TwoJoin.BlocksPerfect
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.MinimumImperfect.TwoJoin.DegreeTwoVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.IsoInvariance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.NoDegreeTwo
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.SmallerPerfect
import Mathlib.Tactic.TypeStar

/-!
# Minimum imperfect graphs have no proper 2-join

Cornuéjols and Cunningham showed that a minimum imperfect graph admits no proper 2-join. Each block
of a 2-join keeps one side and replaces the other side by a shortest path between its two special
sets, and the graph is perfect exactly when both blocks are perfect. If both blocks are smaller than
the graph, they are perfect, and then the graph is perfect, which is impossible. Otherwise the
shortest path uses every vertex of its side, and this gives a vertex with exactly two neighbours,
which a minimum imperfect graph cannot have.

## Main results

* `not_admitsProper2Join_of_minimumImperfect`: no proper 2-join

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* G. Cornuéjols, W. H. Cunningham, *Compositions for perfect graphs*, Discrete Math. 55 (1985)
  245–254, doi:10.1016/S0012-365X(85)80001-7
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `A ⊆ X` be nonempty, and let every component of `X` meet `B`. Then there is a path inside
`X` from `A` to `B` that is as short as possible among all such paths. -/
private theorem exists_min_path_in [Finite V] {G : SimpleGraph V} {X A B : Set V} (hA : A ⊆ X)
    (hAne : A.Nonempty) (hcomp : ∀ C, IsComponent G X C → ∃ b, b ∈ C ∧ b ∈ B) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ Q : List V, IsPathFrom G Q a b ∧ (∀ z ∈ Q, z ∈ X) ∧
      ∀ a' ∈ A, ∀ b' ∈ B, ∀ p : List V, IsPathFrom G p a' b' → (∀ z ∈ p, z ∈ X) →
        pathLength Q ≤ pathLength p := by
  classical
  have hex : ∃ n : ℕ, ∃ a ∈ A, ∃ b ∈ B, ∃ p : List V,
      IsPathFrom G p a b ∧ (∀ z ∈ p, z ∈ X) ∧ pathLength p = n := by
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨C, hC, haC⟩ := exists_isComponent_mem G X (hA ha)
    obtain ⟨b, hbC, hb⟩ := hcomp C hC
    obtain ⟨p, hp, hpC⟩ := exists_isPathFrom_of_connected hC.2.1 haC hbC
    exact ⟨pathLength p, a, ha, b, hb, p, hp, fun z hz => hC.1 (hpC z hz), rfl⟩
  obtain ⟨a, ha, b, hb, Q, hQ, hQX, hQlen⟩ := Nat.find_spec hex
  refine ⟨a, ha, b, hb, Q, hQ, hQX, ?_⟩
  intro a' ha' b' hb' p hp hpX
  rw [hQlen]
  exact Nat.find_min' hex ⟨a', ha', b', hb', p, hp, hpX, rfl⟩

/-- Let `G` be minimum imperfect, and let the vertices of `Q` lie in a set `Y` disjoint from `X`. If
`G[X ∪ Q]` is not perfect, then `X ∪ Q` is all of `V(G)`, so the vertices of `Q` are exactly `Y`. -/
private theorem setOf_mem_eq_of_not_isPerfect [Finite V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) {X Y : Set V} {Q : List V} (hDisj : Disjoint X Y)
    (hQY : ∀ x ∈ Q, x ∈ Y) (hbad : ¬ (G.induce (X ∪ {v : V | v ∈ Q})).IsPerfect) :
    {v : V | v ∈ Q} = Y := by
  have hcover : X ∪ {v : V | v ∈ Q} = Set.univ := by
    by_contra hproper
    exact hbad (isPerfect_induce_of_ne_univ hG hproper)
  apply Set.Subset.antisymm
  · intro x hx
    exact hQY x hx
  · intro x hx
    have hall : x ∈ X ∪ {v : V | v ∈ Q} := by
      rw [hcover]
      trivial
    rcases hall with hxX | hxQ
    · exact False.elim ((Set.disjoint_left.1 hDisj) hxX hx)
    · exact hxQ

/-- A minimum imperfect graph admits no proper 2-join. This is a result of Cornuéjols and
Cunningham. -/
theorem not_admitsProper2Join_of_minimumImperfect [Finite V]
    (G : SimpleGraph V) (hG : MinimumImperfect G) :
    ¬ AdmitsProper2Join G := by
  classical
  intro hJoin
  have hNotPerfect : ¬ G.IsPerfect :=
    minimumImperfect_not_perfect hG
  have hBerge : IsBerge G :=
    minimumImperfect_berge hG
  rcases hJoin with
    ⟨X₁, X₂, hUnion, hDisj, A₁, B₁, A₂, B₂,
      hA₁, hB₁, hA₂, hB₂, hA₁ne, hB₁ne, hA₂ne, hB₂ne,
      hAB₁, hAB₂, hcross, hcomp₁, hcomp₂, hsidepath₁, hsidepath₂⟩
  obtain ⟨a₁, ha₁, b₁, hb₁, Q₁, hQ₁, hQ₁X₁, hmin₁⟩ :=
    exists_min_path_in hA₁ hA₁ne (fun C hC => (hcomp₁ C hC).2)
  obtain ⟨a₂, ha₂, b₂, hb₂, Q₂, hQ₂, hQ₂X₂, hmin₂⟩ :=
    exists_min_path_in hA₂ hA₂ne (fun C hC => (hcomp₂ C hC).2)
  have hblocks := isPerfect_iff_blocks_isPerfect
    G X₁ X₂ A₁ B₁ A₂ B₂ hUnion hDisj hA₁ hB₁ hA₂ hB₂
    hAB₁ hAB₂ hcross
    Q₁ Q₂ a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hQ₁ hQ₂
    hQ₁X₁ hQ₂X₂ hmin₁ hmin₂
  have hnotBoth : ¬ ((G.induce (X₁ ∪ {v : V | v ∈ Q₂})).IsPerfect ∧
      (G.induce (X₂ ∪ {v : V | v ∈ Q₁})).IsPerfect) := by
    intro h
    exact hNotPerfect (hblocks.mpr h)
  rw [not_and_or] at hnotBoth
  rcases hnotBoth with hbad₁ | hbad₂
  · have hspan₂ := setOf_mem_eq_of_not_isPerfect hG hDisj hQ₂X₂ hbad₁
    have houtside : ∀ z ∈ X₂, z ∉ A₂ → z ∉ B₂ →
        ∀ u, u ∉ X₂ → ¬ G.Adj z u := by
      intro z hzX₂ hzA₂ hzB₂ u huX₂ hzu
      have huX₁ : u ∈ X₁ := by
        have hu : u ∈ X₁ ∪ X₂ := by
          rw [hUnion]
          trivial
        exact hu.resolve_right huX₂
      rcases (hcross u huX₁ z hzX₂).mp hzu.symm with hA | hB
      · exact hzA₂ hA.2
      · exact hzB₂ hB.2
    obtain ⟨v, hv⟩ :=
      exists_degree_two_of_spanning_min_path
        G X₂ A₂ B₂ a₂ b₂ Q₂ hA₂ hB₂ ha₂ hb₂ hAB₂ hQ₂ hmin₂
        hspan₂ hsidepath₂ houtside
    exact (neighborSet_ncard_ne_two G hG v) hv
  · have hspan₁ := setOf_mem_eq_of_not_isPerfect hG hDisj.symm hQ₁X₁ hbad₂
    have houtside : ∀ z ∈ X₁, z ∉ A₁ → z ∉ B₁ →
        ∀ u, u ∉ X₁ → ¬ G.Adj z u := by
      intro z hzX₁ hzA₁ hzB₁ u huX₁ hzu
      have huX₂ : u ∈ X₂ := by
        have hu : u ∈ X₁ ∪ X₂ := by
          rw [hUnion]
          trivial
        exact hu.resolve_left huX₁
      rcases (hcross z hzX₁ u huX₂).mp hzu with hA | hB
      · exact hzA₁ hA.1
      · exact hzB₁ hB.1
    obtain ⟨v, hv⟩ :=
      exists_degree_two_of_spanning_min_path
        G X₁ A₁ B₁ a₁ b₁ Q₁ hA₁ hB₁ ha₁ hb₁ hAB₁ hQ₁ hmin₁
        hspan₁ hsidepath₁ houtside
    exact (neighborSet_ncard_ne_two G hG v) hv

end PaperLib.PerfectGraph
