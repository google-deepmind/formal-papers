/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import Mathlib.Tactic.TypeStar

/-!
# A rung in a hole through a vertex outside the system

Let `L` be an `hj`-rung of positive length whose end `r` in `N h` is its only vertex adjacent to a
vertex `f` outside the strip system. Let `b` be a vertex of `N j` in another strip `S i j` that is
also adjacent to `f`. This file shows that `L` has odd length. The end of `L` in `N j` is adjacent
to `b`, by the axioms of a strip system. So the ends of the path `L` are joined to the ends of the
edge `fb`, and in a Berge graph two such paths have lengths of the same parity.

## Main results

* `odd_pathLength_rung_of_adj_ends`: the rung has odd length

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*}

/-- Let `G` be Berge with a `J`-strip system `(S, N)`, let `ij` be an edge of `J`, and let `h ≠ i`.
Let `L` be an `hj`-rung of positive length, and let `f` lie outside the system. Suppose `r` is a
vertex of `L` in `N h` that is adjacent to `f`, and no other vertex of `L` is adjacent to `f`. If
some `b ∈ N j ∩ S i j` is adjacent to `f`, then `L` has odd length. -/
theorem odd_pathLength_rung_of_adj_ends {G : SimpleGraph V} (hG : IsBerge G) {J : SimpleGraph U}
    {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N) {h i j : U}
    (hij : J.Adj i j) (hhi : h ≠ i) {L : List V} (hL : IsUVRung G J S N h j L) {f r b : V}
    (hf : f ∉ stripSystemVertices J S) (hrL : r ∈ L) (hrN : r ∈ N h) (hrf : G.Adj r f)
    (hruniq : ∀ x ∈ L, G.Adj x f → x = r) (hbN : b ∈ N j) (hbS : b ∈ S i j) (hbf : G.Adj b f)
    (hpos : 0 < pathLength L) : Odd (pathLength L) := by
  obtain ⟨hhj, hLS, s, t, hpath, hsN, htN⟩ := hL
  obtain rfl : r = s := (hsN r hrL).mp hrN
  have hbL : b ∉ L := fun hb =>
    hhi (Sym2.congr_left.mp (hSN.edge_eq_of_mem_strips hhj hij (hLS b hb) hbS))
  have hfL : f ∉ L := fun hfL => hf (strip_subset_vertices hhj (hLS f hfL))
  -- the other path from the neighbours of `r` and `t` is the edge `fb`
  have hiff := even_pathLength_iff_of_ends_joined hG hpath (isPathFrom_pair hbf.symm)
    (fun x hx hx' => ?_) (fun x hx y hy => ?_) ?_
  · rw [← Nat.not_even_iff_odd, hiff]
    simp [pathLength]
  · rcases List.mem_pair.mp hx' with rfl | rfl
    exacts [hfL hx, hbL hx]
  · have hxf : G.Adj x f ↔ x = r := ⟨hruniq x hx, fun e => e ▸ hrf⟩
    have hxb : G.Adj x b ↔ x ∈ N j ∧ b ∈ N j :=
      hSN.adj_iff_mem_N hhj.symm hij.symm hhi ((hSN.symm h j hhj).subset (hLS x hx))
        ((hSN.symm i j hij).subset hbS)
    rcases List.mem_pair.mp hy with rfl | rfl
    · simp [hxf, hbf.ne']
    · simp [hxb, htN x hx, hbN, hbf.ne]
  · simp only [pathLength] at hpos
    simp only [List.length_cons, List.length_nil]
    omega

end PaperLib.PerfectGraph
