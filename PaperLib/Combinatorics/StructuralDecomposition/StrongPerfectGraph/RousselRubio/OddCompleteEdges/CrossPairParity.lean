/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import Mathlib.Tactic.TypeStar

/-!
# Parity of an antipath between two deleted vertices

Let `u` be complete to `X \ {x₁}` but not to `x₁`, and `v` complete to `X \ {x₂}` but not to `x₂`.
An antipath from `x₁` to `x₂` in `X` closes an antihole with `u` and `v`. Its parity depends on
whether `u` and `v` are adjacent.

## Main results

* `cross_pair_parity`: the parity of the antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- A vertex complete to `X \ {x}` but not to `X` is not adjacent to `x`. -/
theorem not_adj_of_vertexComplete_diff (G : SimpleGraph V) (X : Set V) (u x : V)
    (hc : VertexComplete G u (X \ {x})) (hn : ¬ VertexComplete G u X) :
    ¬ G.Adj u x := by
  classical
  intro hux
  apply hn
  intro w hw
  by_cases he : w = x
  · simpa [he] using hux
  · exact hc w ⟨hw, he⟩

/-- Let `G` be Berge, and let `Q` be an antipath in `X` from `x₁` to `x₂`. Let `u` and `v` be
distinct vertices outside `X`, with `u` complete to `X \ {x₁}` and missing `x₁`, and `v` complete to
`X \ {x₂}` and missing `x₂`. Let `z` be complete to `X` and adjacent to neither `u` nor `v`. If `u`
and `v` are not adjacent, `Q` has odd length. If they are adjacent, `Q` has even length. -/
theorem cross_pair_parity (G : SimpleGraph V) (hG : IsBerge G)
    (X : Set V) (x₁ x₂ : V) (hne : x₁ ≠ x₂)
    (Q : List V) (hQ : IsAntipathFrom G Q x₁ x₂) (hQX : ∀ w ∈ Q, w ∈ X)
    (u v z : V) (hu : u ∉ X) (hv : v ∉ X) (huv : u ≠ v)
    (huc : VertexComplete G u (X \ {x₁}))
    (hvc : VertexComplete G v (X \ {x₂}))
    (humiss : ¬ G.Adj u x₁) (hvmiss : ¬ G.Adj v x₂)
    (hzX : VertexComplete G z X) (hzu : ¬ G.Adj z u) (hzv : ¬ G.Adj z v)
    (hznu : z ≠ u) (hznv : z ≠ v) :
    (¬ G.Adj u v → Odd (pathLength Q)) ∧
    (G.Adj u v → Even (pathLength Q)) := by
  have hx₁X := hQX x₁ (List.mem_of_mem_head? hQ.head?_eq)
  have hx₂X := hQX x₂ (List.mem_of_mem_getLast? hQ.getLast?_eq)
  have huQ : u ∉ Q := fun h => hu (hQX u h)
  have hvQ : v ∉ Q := fun h => hv (hQX v h)
  have hux : Gᶜ.Adj u x₁ := ⟨fun he => hu (he ▸ hx₁X), humiss⟩
  have hvx : Gᶜ.Adj v x₂ := ⟨fun he => hv (he ▸ hx₂X), hvmiss⟩
  have huother : ∀ w ∈ Q, w ≠ x₁ → ¬ Gᶜ.Adj u w := fun w hw hn hc =>
    hc.2 (huc w ⟨hQX w hw, hn⟩)
  have hvother : ∀ w ∈ Q, w ≠ x₂ → ¬ Gᶜ.Adj v w := fun w hw hn hc =>
    hc.2 (hvc w ⟨hQX w hw, hn⟩)
  have hQlen : 1 ≤ pathLength Q := by
    have hpos := path_length_pos hQ.isAntipathList
    by_contra hn
    have hlen : Q.length = 1 := by simp only [pathLength] at hn; omega
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hlen
    have h1 : w = x₁ := by simpa only [List.head?_cons, Option.some.injEq] using hQ.head?_eq
    have h2 : w = x₂ := by simpa only [List.getLast?_singleton, Option.some.injEq] using
      hQ.getLast?_eq
    exact hne (h1.symm.trans h2)
  constructor
  · intro hnuv
    have huvc : Gᶜ.Adj u v := ⟨huv, hnuv⟩
    have hhole := isHoleList_of_path_add_two_vertices hQ hQlen
      hux hvx huvc huQ hvQ
      (huother x₂ (List.mem_of_mem_getLast? hQ.getLast?_eq) hne.symm)
      (hvother x₁ (List.mem_of_mem_head? hQ.head?_eq) hne)
      (fun w hw => huother w (interior_subset hw)
        ((mem_interior_iff_of_pathFrom hQ).mp hw).2.1)
      (fun w hw => hvother w (interior_subset hw)
        ((mem_interior_iff_of_pathFrom hQ).mp hw).2.2)
    have he := hG.even_of_isHoleList_compl hhole
    rw [length_cons_cons_eq_pathLength_add_three u v hQ.ne_nil, Nat.even_iff] at he
    rw [Nat.odd_iff]
    omega
  · intro huvAdj
    have hpath := isPathFrom_cons_concat hQ hux hvx
      (fun h => h.2 huvAdj) huv huQ hvQ huother hvother
    have hzQ : z ∉ Q := fun h => G.irrefl (hzX z (hQX z h))
    have hzout : z ∉ u :: (Q ++ [v]) := by simp [hznu, hzQ, hznv]
    have hlen : pathLength (u :: (Q ++ [v])) = pathLength Q + 2 := by
      have hpos := path_length_pos hQ.isAntipathList
      simp only [pathLength, List.length_cons, List.length_append, List.length_nil]
      omega
    have hzuc : Gᶜ.Adj z u := ⟨hznu, hzu⟩
    have hzvc : Gᶜ.Adj z v := ⟨hznv, hzv⟩
    have hhole := isHoleList_of_path_add_vertex hpath (by omega) hzuc hzvc hzout (by
      intro w hw hc
      have hwQ : w ∈ Q := by simpa [interior] using hw
      exact hc.2 (hzX w (hQX w hwQ)))
    have he := hG.even_of_isHoleList_compl hhole
    rw [length_cons_eq_pathLength_add_two z hpath.ne_nil, hlen, Nat.even_iff] at he
    rw [Nat.even_iff]
    omega

end PaperLib.PerfectGraph
