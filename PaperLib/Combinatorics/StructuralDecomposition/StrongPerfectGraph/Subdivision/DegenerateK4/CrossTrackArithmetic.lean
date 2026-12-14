/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.K33FromSixVertices
import Mathlib.Tactic.TypeStar

/-!
# The index computation for a cross track

Let `P` and `Q` be disjoint tracks of a bipartite graph whose four ends are joined by four edges,
and let `R` be a further track from `P` to `Q`. When the subdivision of `K₄` built from `P`, `Q` and
`R` is degenerate, a four-cycle through the ends of `R` must exist. This file does the index
arithmetic showing that `P` and `Q` then have three vertices each and `R` joins their middle
vertices, and that these six vertices span `K₃,₃`.

## Main results

* `cross_track_indices`: the index computation
* `exists_k33_of_len3`: the six vertices span `K₃,₃`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- A bipartite graph has no triangle. -/
theorem bipartite_no_triangle {H : SimpleGraph W} (hbip : H.IsBipartite) {x y z : W}
    (h1 : H.Adj x y) (h2 : H.Adj x z) (h3 : H.Adj y z) : False := by
  obtain ⟨col⟩ := hbip
  have v1 := (col x).isLt
  have v2 := (col y).isLt
  have v3 := (col z).isLt
  have n1 : ((col x : ℕ)) ≠ ((col y : ℕ)) := fun h => col.valid h1 (Fin.val_injective h)
  have n2 : ((col x : ℕ)) ≠ ((col z : ℕ)) := fun h => col.valid h2 (Fin.val_injective h)
  have n3 : ((col y : ℕ)) ≠ ((col z : ℕ)) := fun h => col.valid h3 (Fin.val_injective h)
  omega

/-- The index computation behind the cross track. The hypothesis `hcase` lists the two possible
degenerate four-cycles that remain after excluding triangles. The first would make `R` the edge
between the first vertices of `P` and `Q`, which is excluded. The second forces `t = 2`, `i = m - 2`
and `j = n - 2`. -/
theorem cross_track_indices {m n t i j : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hi : i ≤ m - 2) (hj : j ≤ n - 2) (ht : 2 ≤ t)
    (hnotp1q1 : ¬ (t = 2 ∧ i = 0 ∧ j = 0))
    (hcase : (t - 1 = 1 ∧ j + 1 = 1 ∧ i + 1 = 1) ∨
      (t - 1 = 1 ∧ n - 1 - j = 1 ∧ m - 1 - i = 1)) :
    t = 2 ∧ i = m - 2 ∧ j = n - 2 := by
  omega

/-- Let `P` and `Q` be disjoint tracks with three vertices each, whose ends are joined by the four
edges between their ends, and whose middle vertices are adjacent. Then these six vertices span a
subgraph isomorphic to `K₃,₃`. -/
theorem exists_k33_of_len3 {H : SimpleGraph W} {P Q : List W}
    (hP : IsTrackList H P) (hQ : IsTrackList H Q)
    (hPlen : P.length = 3) (hQlen : Q.length = 3)
    (hdisj : ∀ x ∈ P, x ∉ Q)
    (e11 : H.Adj P[0] Q[0]) (e1n : H.Adj P[0] Q[2])
    (em1 : H.Adj P[2] Q[0]) (emn : H.Adj P[2] Q[2])
    (eR : H.Adj P[1] Q[1]) :
    ∃ J : H.Subgraph, Nonempty (J.coe ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  obtain ⟨p₀, p₁, p₂, rfl⟩ := List.length_eq_three.mp hPlen
  obtain ⟨q₀, q₁, q₂, rfl⟩ := List.length_eq_three.mp hQlen
  -- the two tracks have no repeated vertex and share no vertex
  have hnd : ([p₀, p₁, p₂] ++ [q₀, q₁, q₂]).Nodup :=
    List.nodup_append.mpr ⟨hP.nodup, hQ.nodup, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩
  exact exists_k33_subgraph_of_six p₀ p₁ p₂ q₀ q₁ q₂ hnd e11 e1n (hP.adj 0 (by simp)) em1 emn
    (hP.adj 1 (by simp)).symm (hQ.adj 0 (by simp)).symm (hQ.adj 1 (by simp)) eR.symm

end PaperLib.PerfectGraph
