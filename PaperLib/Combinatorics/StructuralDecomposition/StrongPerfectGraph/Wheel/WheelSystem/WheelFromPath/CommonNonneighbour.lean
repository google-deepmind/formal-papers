/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.AntipathAcrossPath
import Mathlib.Tactic.TypeStar

/-!
# A common nonneighbour in `X`

Let `p` be a path with at least five vertices whose ends are complete to an anticonnected set `X`.
If two adjacent vertices of `p` are not `X`-complete, this file finds a vertex of `X` adjacent to
neither.

## Main results

* `exists_common_nonneighbour_of_path`: the common nonneighbour

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₆`, let `X` be anticonnected, and let `p` be a path with at least five vertices
whose ends are `X`-complete. If two vertices of `p` are adjacent and not `X`-complete, then some
vertex of `X` is adjacent to neither of them. -/
theorem exists_common_nonneighbour_of_path [Finite V] {G : SimpleGraph V} (hG : InF6 G) {X : Set V}
    (hX : AnticonnectedSet G X) {p : List V} {a b x y : V} (hp : IsPathFrom G p a b)
    (hlen : 5 ≤ p.length) (ha : VertexComplete G a X) (hb : VertexComplete G b X) (hx : x ∈ p)
    (hy : y ∈ p) (hxy : G.Adj x y) (hxX : ¬ VertexComplete G x X) (hyX : ¬ VertexComplete G y X) :
    ∃ z ∈ X, ¬ G.Adj z x ∧ ¬ G.Adj z y := by
  obtain ⟨q, hq, hqX⟩ := hX.exists_antipath_interior_in hxX hyX
  have hq3 : 3 ≤ q.length := hq.three_le_length_of_adj hxy
  have hint : ∀ w ∈ p, ¬ VertexComplete G w X → w ∈ interior p := fun w hw hwX =>
    hp.mem_interior_iff.mpr ⟨hw, fun h => hwX (h ▸ ha), fun h => hwX (h ▸ hb)⟩
  have hqle : q.length ≤ 3 := by
    by_contra h
    have := (odd_and_eq_four_of_antipath_across_path hG hp (hint x hx hxX) (hint y hy hyX) hxy hq
      (by rw [pathLength]; omega) fun v hv => ⟨ha v (hqX v hv), hb v (hqX v hv)⟩).2
    omega
  obtain ⟨z, rfl, hxz, hzy⟩ :=
    hq.exists_eq_triple_of_length_two (G := Gᶜ) (by have := pathLength.eq_1 q; omega)
  exact ⟨z, hqX z (by simp [interior]), fun h => hxz.2 h.symm, hzy.2⟩

end PaperLib.PerfectGraph
