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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Kernel
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.MixedParity
import Mathlib.Tactic.TypeStar

/-!
# A kernel that is the union of two cliques

Let `(A, B)` be a skew partition of a Berge graph. Let `B` contain two cliques with no edge between
them, such that no vertex of `A` is complete to their union. If each vertex of the first clique is
joined to each vertex of the second one by an even path through `A`, then the graph admits a
balanced skew partition. The union of the two cliques is a kernel, and an odd antipath through it
has length three, so its complement gives an odd path through `A` with the ends of an even one.

## Main results

* `balancedSkewPartition_of_two_cliques`: a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B C D : Set V}

/-- Let `C` and `D` be cliques with no edge between them, and let `p` be an odd antipath between
adjacent vertices with interior in `C ∪ D`. Then `p` has four vertices. A longer antipath has four
consecutive vertices in its interior, and these alternate between `C` and `D`. Then the first and
the last of them are not adjacent, which is not possible in an antipath. -/
private theorem length_eq_four_of_isAntipathFrom (hC : G.IsClique C) (hD : G.IsClique D)
    (hCD : G.IsAntiCompleteBetween C D) (hdisj : Disjoint C D) {p : List V} {u v : V}
    (hp : IsAntipathFrom G p u v) (huv : G.Adj u v) (hodd : Odd (pathLength p))
    (hint : ∀ x ∈ interior p, x ∈ C ∪ D) : p.length = 4 := by
  have hlen := hp.isPathList.length_eq_pathLength_add_one
  have h1 : pathLength p ≠ 1 := fun h => (hp.adj_ends_iff.mpr h).2 huv
  by_contra h4
  have h6 : 6 ≤ p.length := by
    obtain ⟨k, hk⟩ := hodd
    omega
  -- two interior vertices are consecutive exactly when they are in different cliques
  have key : ∀ i j (hi : i + 2 < p.length) (hj : j + 2 < p.length), i ≠ j →
      ((i + 1 = j ∨ j + 1 = i) ↔ ¬ (p[i + 1] ∈ C ↔ p[j + 1] ∈ C)) := by
    intro i j hi hj hij
    have hne : p[i + 1] ≠ p[j + 1] := fun h => hij (by simpa using hp.nodup.getElem_inj_iff.mp h)
    have hadj : Gᶜ.Adj p[i + 1] p[j + 1] ↔ i + 1 = j ∨ j + 1 = i := by
      rw [hp.adj_iff]
      omega
    rw [← hadj, SimpleGraph.compl_adj, and_iff_right hne]
    have hnot : ∀ {x}, x ∈ D → x ∉ C := fun hD hC => Set.disjoint_left.mp hdisj hC hD
    rcases hint _ (getElem_mem_interior (k := i + 1) (by omega) hi) with hi' | hi' <;>
      rcases hint _ (getElem_mem_interior (k := j + 1) (by omega) hj) with hj' | hj'
    · simp [hi', hj', hC hi' hj' hne]
    · simp [hi', hnot hj', hCD hi' hj']
    · simpa [hj', hnot hi'] using fun h => hCD hj' hi' (SimpleGraph.Adj.symm h)
    · simp [hnot hi', hnot hj', hD hi' hj' hne]
  have h01 := key 0 1 (by omega) (by omega) (by omega)
  have h12 := key 1 2 (by omega) (by omega) (by omega)
  have h23 := key 2 3 (by omega) (by omega) (by omega)
  have h03 := key 0 3 (by omega) (by omega) (by omega)
  norm_num at h01 h12 h23 h03
  tauto

/-- Let `(A, B)` be a skew partition of a Berge graph, and let `C` and `D` be nonempty disjoint
cliques in `B` with no edge between them. Suppose that every vertex of `C` is joined to every vertex
of `D` by an even path with interior in `A`, and that no vertex of `A` is complete to `C ∪ D`. Then
the graph admits a balanced skew partition. -/
theorem balancedSkewPartition_of_two_cliques [Finite V] (hG : IsBerge G)
    (hAB : IsSkewPartition G A B) (hCB : C ⊆ B) (hDB : D ⊆ B) (hCne : C.Nonempty)
    (hDne : D.Nonempty) (hC : G.IsClique C) (hD : G.IsClique D) (hCD : G.IsAntiCompleteBetween C D)
    (hdisj : Disjoint C D) (hA : ∀ a ∈ A, ¬ VertexComplete G a (C ∪ D))
    (hpath : ∀ u ∈ C, ∀ v ∈ D,
      ∃ p, IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ A) ∧ Even (pathLength p)) :
    AdmitsBalancedSkewPartition G := by
  by_contra hbal
  have hW : C ∪ D ⊆ B := Set.union_subset hCB hDB
  have hWanti := anticonnectedSet_union_of_anticomplete hCD hCne hDne
  obtain ⟨a, ha⟩ : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    exact hAB.not_connectedSet fun x => x.property.elim
  obtain ⟨A₁, hA₁, -⟩ := exists_isComponent_mem G A ha
  -- nonadjacent vertices of `C ∪ D` are joined by even paths
  have hpath' : ∀ u ∈ C ∪ D, ∀ v ∈ C ∪ D, ¬ G.Adj u v →
      ∃ p, IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ A) ∧ Even (pathLength p) := by
    intro u hu v hv huv
    by_cases hne : u = v
    · subst hne
      exact ⟨[u], ⟨isPathList_singleton G u, rfl, rfl⟩, by simp [interior], by simp [pathLength]⟩
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact absurd (hC hu hv hne) huv
    · exact hpath u hu v hv
    · obtain ⟨p, hp, hpA, heven⟩ := hpath v hv u hu
      exact ⟨p.reverse, hp.reverse, fun x hx => hpA x (mem_interior_reverse.mp hx),
        (pathLength_reverse p).symm ▸ heven⟩
    · exact absurd (hD hu hv hne) huv
  refine hbal (balancedSkewPartition_of_kernel_parity hG
    ⟨hAB, hWanti, hW, A₁, hA₁, fun v hv => hA v (hA₁.subset hv)⟩ hA₁
    (fun u hu v hv huv _ _ => hpath' u hu v hv huv) fun u hu v hv huv hu' hv' => ?_)
  -- an antipath through `C ∪ D` is even, or it has four vertices and gives an odd path through `A`
  have hatt : ∀ {x}, x ∈ A₁ → ¬ VertexComplete G x (C ∪ D) → ∃ f ∈ C ∪ D, Gᶜ.Adj x f := by
    intro x hx hxW
    obtain ⟨f, hf, hxf⟩ := not_vertexComplete_iff.mp hxW
    exact ⟨f, hf, fun h => Set.disjoint_left.mp hAB.isCompl.disjoint (hA₁.subset hx) (hW (h ▸ hf)),
      hxf⟩
  obtain ⟨p, hp, -, hint, -, -, -⟩ := hWanti.exists_path_interior_attached huv.ne
    (fun h => h.2 huv) (hatt hu hu') (hatt hv hv')
  refine (Nat.even_or_odd (pathLength p)).elim (fun h => ⟨p, hp, fun x hx => hW (hint x hx), h⟩)
    fun hodd => ?_
  obtain ⟨x, a, b, y, rfl⟩ := List.length_eq_four.mp
    (length_eq_four_of_isAntipathFrom hC hD hCD hdisj hp huv hodd hint)
  obtain rfl : x = u := by simpa using hp.head?_eq
  obtain rfl : y = v := by simpa using hp.getLast?_eq
  have ha' := hint a (by simp [interior])
  have hb' := hint b (by simp [interior])
  obtain ⟨-, hab, -⟩ := isPathList_four_iff.mp hp.isPathList
  obtain ⟨q, hq, hqA, hqeven⟩ := hpath' a ha' b hb' hab.2
  have hint' : ∀ z ∈ interior [a, y, x, b], z ∈ A := by
    simpa [interior] using ⟨hA₁.subset hv, hA₁.subset hu⟩
  exact absurd (isLoose_and_balanced_of_mixed_parity G hG A B hAB (Or.inl ⟨a, b, [a, y, x, b], q,
    hW ha', hW hb', ⟨by simpa using hp.isPathList.compl_four, rfl, rfl⟩, hint', ⟨1, rfl⟩, hq, hqA,
    hqeven⟩)).2 hbal

end PaperLib.PerfectGraph
